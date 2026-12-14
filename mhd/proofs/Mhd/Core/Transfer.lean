import Mhd.Generated.TransverseSlots
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring

namespace Mhd

open Aeneas Aeneas.Std Result WP
open scoped BigOperators

/-- The machine index has the requested absolute value within the component block. -/
def SlotInBlock (base count offset index : Usize) : Prop :=
  index.val = base.val + offset.val ∧
    base.val ≤ index.val ∧ index.val < base.val + count.val

/-- Valid component-local inputs produce four indices in that same component. -/
theorem transverse_slots_in_block
    (base count tail tailBack head headBack : Usize)
    (endFits : base.val + count.val ≤ Usize.max + 1)
    (tailInside : tail.val < count.val) (tailBackInside : tailBack.val < count.val)
    (headInside : head.val < count.val) (headBackInside : headBack.val < count.val) :
    ∃ a b c d : Usize,
      Generated.transverse_slots base tail tailBack head headBack = .ok (a, b, c, d) ∧
      SlotInBlock base count tail a ∧ SlotInBlock base count tailBack b ∧
      SlotInBlock base count head c ∧ SlotInBlock base count headBack d := by
  have addSlot (offset : Usize) (inside : offset.val < count.val) :
      ∃ index : Usize, base + offset = ok index ∧ SlotInBlock base count offset index := by
    obtain ⟨index, added, value⟩ := spec_imp_exists (Usize.add_spec
      (x := base) (y := offset) (by omega))
    exact ⟨index, added, value, by omega, by omega⟩
  obtain ⟨a, addA, valueA⟩ := addSlot tail tailInside
  obtain ⟨b, addB, valueB⟩ := addSlot tailBack tailBackInside
  obtain ⟨c, addC, valueC⟩ := addSlot head headInside
  obtain ⟨d, addD, valueD⟩ := addSlot headBack headBackInside
  refine ⟨a, b, c, d, ?_, valueA, valueB, valueC, valueD⟩
  simp [Generated.transverse_slots, addA, addB, addC, addD]

/-- The four entries of a tangential transfer row in native slot order. -/
structure TransverseRow (size : Nat) where
  tail : Fin size
  tailBack : Fin size
  head : Fin size
  headBack : Fin size

/-- A single scatter contribution, including a signed weight. -/
def atSlot {size : Nat} (slot : Fin size) (contribution : ℚ) (index : Fin size) : ℚ :=
  if index = slot then contribution else 0

def TransverseRow.gather {size : Nat} (row : TransverseRow size) (faces : Fin size → ℚ) : ℚ :=
  faces row.tail / 4 + faces row.tailBack / 4 + faces row.head / 4 + faces row.headBack / 4

def TransverseRow.scatter {size : Nat} (row : TransverseRow size) (load : ℚ)
    (index : Fin size) : ℚ :=
  atSlot row.tail (load / 4) index + atSlot row.tailBack (load / 4) index +
    atSlot row.head (load / 4) index + atSlot row.headBack (load / 4) index

/-- A normal row gathers the face value and scatters the full load. -/
theorem normal_pairing {size : Nat} (faces : Fin size → ℚ) (slot : Fin size) (load : ℚ) :
    faces slot * load = ∑ j, faces j * atSlot slot load j := by
  simp [atSlot, mul_ite]

/-- The tangential gather and scatter pair exactly, including repeated slots. -/
theorem transverse_pairing {size : Nat} (row : TransverseRow size)
    (faces : Fin size → ℚ) (load : ℚ) :
    row.gather faces * load = ∑ j, faces j * row.scatter load j := by
  simp only [TransverseRow.gather, TransverseRow.scatter, mul_add, Finset.sum_add_distrib,
    ← normal_pairing]
  ring

/-- The exact rational pairing holds at the slots returned by the captured Rust function. -/
theorem captured_transverse_pairing {size : Nat} (faces : Fin size → ℚ) (load : ℚ)
    (base count tail tailBack head headBack : Usize)
    (endFits : base.val + count.val ≤ Usize.max + 1)
    (blockFits : base.val + count.val ≤ size)
    (tailInside : tail.val < count.val) (tailBackInside : tailBack.val < count.val)
    (headInside : head.val < count.val) (headBackInside : headBack.val < count.val) :
    ∃ (a b c d : Usize) (row : TransverseRow size),
      Generated.transverse_slots base tail tailBack head headBack = .ok (a, b, c, d) ∧
      row.tail.val = a.val ∧ row.tailBack.val = b.val ∧
      row.head.val = c.val ∧ row.headBack.val = d.val ∧
      row.gather faces * load = ∑ j, faces j * row.scatter load j := by
  obtain ⟨a, b, c, d, run, aInside, bInside, cInside, dInside⟩ :=
    transverse_slots_in_block base count tail tailBack head headBack endFits
      tailInside tailBackInside headInside headBackInside
  let row : TransverseRow size :=
    ⟨⟨a.val, aInside.2.2.trans_le blockFits⟩, ⟨b.val, bInside.2.2.trans_le blockFits⟩,
      ⟨c.val, cInside.2.2.trans_le blockFits⟩, ⟨d.val, dInside.2.2.trans_le blockFits⟩⟩
  exact ⟨a, b, c, d, row, run, rfl, rfl, rfl, rfl, transverse_pairing row faces load⟩

/-! ## Signed quadratic transfer

We model each tap by its position in the returned tuple. Slots need not be
distinct. The caller supplies valid neighbor indices. Pairing is over exact
rationals before any rounding or mass division.
-/

/-- Signed numerators of the coefficients at offsets -1, 0, 1. -/
def quadraticWeight : Fin 3 → I32
  | 0 => (-1)#i32
  | 1 => 6#i32
  | 2 => 3#i32

theorem quadratic_weight_values :
    (quadraticWeight 0).val = -1 ∧ (quadraticWeight 1).val = 6 ∧
      (quadraticWeight 2).val = 3 := by decide

def quadraticOffsets (back center forward : Usize) : Fin 3 → Usize
  | 0 => back
  | 1 => center
  | 2 => forward

def quadraticResult (slots : Fin 3 → Usize) :=
  ((slots 0, quadraticWeight 0), (slots 1, quadraticWeight 1), (slots 2, quadraticWeight 2))

/-- Successful captured additions, absolute slots and the three exact signed words. -/
theorem quadratic_taps_in_block
    (base count back center forward : Usize)
    (endFits : base.val + count.val ≤ Usize.max + 1)
    (backInside : back.val < count.val) (centerInside : center.val < count.val)
    (forwardInside : forward.val < count.val) :
    ∃ slots : Fin 3 → Usize,
      Generated.quadratic_taps base back center forward = .ok (quadraticResult slots) ∧
      ∀ i, SlotInBlock base count (quadraticOffsets back center forward i) (slots i) := by
  have addSlot (offset : Usize) (inside : offset.val < count.val) :
      ∃ index : Usize, base + offset = ok index ∧ SlotInBlock base count offset index := by
    obtain ⟨index, added, value⟩ := spec_imp_exists (Usize.add_spec
      (x := base) (y := offset) (by omega))
    exact ⟨index, added, value, by omega, by omega⟩
  obtain ⟨a, addA, ha⟩ := addSlot back backInside
  obtain ⟨b, addB, hb⟩ := addSlot center centerInside
  obtain ⟨c, addC, hc⟩ := addSlot forward forwardInside
  refine ⟨quadraticOffsets a b c, ?_, ?_⟩
  · simp only [Generated.quadratic_taps, addA, addB, addC]
    rfl
  · intro i
    match i with
    | 0 => exact ha
    | 1 => exact hb
    | 2 => exact hc

/-- Sum over incidences so collisions contribute with their multiplicity. -/
def signedGather {size : Nat} {κ : Type} [Fintype κ] (slots : κ → Fin size)
    (weights : κ → ℚ) (faces : Fin size → ℚ) : ℚ :=
  ∑ i, faces (slots i) * weights i

def signedScatter {size : Nat} {κ : Type} [Fintype κ] (slots : κ → Fin size)
    (weights : κ → ℚ) (load : ℚ) (j : Fin size) : ℚ :=
  ∑ i, atSlot (slots i) (weights i * load) j

theorem signed_pairing {size : Nat} {κ : Type} [Fintype κ] (slots : κ → Fin size)
    (weights : κ → ℚ) (faces : Fin size → ℚ) (load : ℚ) :
    signedGather slots weights faces * load =
      ∑ j, faces j * signedScatter slots weights load j := by
  simp only [signedGather, signedScatter, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin size)))]
  simp only [← normal_pairing, mul_assoc]

/-- A bounded rational row using the actual machine outputs. -/
def CapturedQuadratic {size : Nat} (base count back center forward : Usize)
    (row : Fin 3 → Fin size) : Prop :=
  ∃ slots : Fin 3 → Usize,
    Generated.quadratic_taps base back center forward = .ok (quadraticResult slots) ∧
    ∀ i, SlotInBlock base count (quadraticOffsets back center forward i) (slots i) ∧
      (row i).val = (slots i).val

def quadraticCoefficient (i : Fin 3) : ℚ := (quadraticWeight i).val / (8 : ℚ)

theorem captured_quadratic_pairing {size : Nat} (faces : Fin size → ℚ) (load : ℚ)
    (base count back center forward : Usize)
    (endFits : base.val + count.val ≤ Usize.max + 1)
    (blockFits : base.val + count.val ≤ size)
    (backInside : back.val < count.val) (centerInside : center.val < count.val)
    (forwardInside : forward.val < count.val) :
    ∃ row : Fin 3 → Fin size, CapturedQuadratic base count back center forward row ∧
      signedGather row quadraticCoefficient faces * load =
        ∑ j, faces j * signedScatter row quadraticCoefficient load j := by
  obtain ⟨slots, run, inside⟩ :=
    quadratic_taps_in_block base count back center forward endFits backInside centerInside
      forwardInside
  let row : Fin 3 → Fin size := fun i => ⟨(slots i).val, (inside i).2.2.trans_le blockFits⟩
  exact ⟨row, ⟨slots, run, fun i => ⟨inside i, rfl⟩⟩,
    signed_pairing row quadraticCoefficient faces load⟩

/-- The signed product is formed before the one division by 64. -/
def quadraticTensorCoefficient (ij : Fin 3 × Fin 3) : ℚ :=
  ((quadraticWeight ij.1).val * (quadraticWeight ij.2).val : Int) / (64 : ℚ)

/-- The signed product also fits the machine type used by the caller. -/
theorem quadratic_tensor_product (i j : Fin 3) :
    ∃ w : I32, quadraticWeight i * quadraticWeight j = ok w ∧
      w.val = (quadraticWeight i).val * (quadraticWeight j).val ∧
      quadraticTensorCoefficient (i, j) = w.val / (64 : ℚ) := by
  have fits : ∀ a b : Fin 3, I32.min ≤ (quadraticWeight a).val * (quadraticWeight b).val ∧
      (quadraticWeight a).val * (quadraticWeight b).val ≤ I32.max := by
    simp only [I32.min_eq, I32.max_eq]
    decide
  obtain ⟨w, run, value⟩ := spec_imp_exists (I32.mul_spec (x := quadraticWeight i)
    (y := quadraticWeight j) (fits i j).1 (fits i j).2)
  exact ⟨w, run, value, by rw [value]; rfl⟩

/-- Applying both one-dimensional interpolants agrees with the single sum
over all nine incidences, with no intervening rounding. -/
theorem quadratic_tensor_gather {size : Nat} (rows : Fin 3 → Fin 3 → Fin size)
    (faces : Fin size → ℚ) :
    (∑ i, signedGather (rows i) quadraticCoefficient faces * quadraticCoefficient i) =
      signedGather (Function.uncurry rows) quadraticTensorCoefficient faces := by
  simp only [signedGather, quadraticCoefficient, quadraticTensorCoefficient,
    Fintype.sum_prod_type, Function.uncurry_apply_pair, Finset.sum_mul, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The normal axis starts with the preceding tail, the tail and the head.
For each returned cell the transverse axis goes in reverse, so the positive
neighbor is the first tap. Neighbor bounds are caller hypotheses. -/
theorem captured_quadratic_tensor_pairing {size : Nat}
    (faces : Fin size → ℚ) (load : ℚ)
    (base count prev tail head : Usize) (plus minus : Usize → Usize)
    (endFits : base.val + count.val ≤ Usize.max + 1)
    (blockFits : base.val + count.val ≤ size)
    (prevInside : prev.val < count.val) (tailInside : tail.val < count.val)
    (headInside : head.val < count.val)
    (plusInside : ∀ c : Usize, c.val < count.val → (plus c).val < count.val)
    (minusInside : ∀ c : Usize, c.val < count.val → (minus c).val < count.val) :
    ∃ (cells : Fin 3 → Usize) (rows : Fin 3 → Fin 3 → Fin size),
      Generated.quadratic_taps 0#usize prev tail head = .ok (quadraticResult cells) ∧
      (∀ i, SlotInBlock 0#usize count (quadraticOffsets prev tail head i) (cells i) ∧
        CapturedQuadratic base count (plus (cells i)) (cells i) (minus (cells i)) (rows i)) ∧
      signedGather (Function.uncurry rows) quadraticTensorCoefficient faces * load =
        ∑ j, faces j * signedScatter (Function.uncurry rows) quadraticTensorCoefficient load j := by
  have hz : (0#usize).val = 0 := by rfl
  obtain ⟨cells, run, inside⟩ := quadratic_taps_in_block 0#usize count prev tail head
    (by omega) prevInside tailInside headInside
  have inner (i : Fin 3) : ∃ row : Fin 3 → Fin size,
      CapturedQuadratic base count (plus (cells i)) (cells i) (minus (cells i)) row := by
    have hi : (cells i).val < count.val := by
      have := (inside i).2.2
      omega
    obtain ⟨row, captured, _⟩ := captured_quadratic_pairing faces load base count
      (plus (cells i)) (cells i) (minus (cells i)) endFits blockFits
      (plusInside _ hi) hi (minusInside _ hi)
    exact ⟨row, captured⟩
  let rows := fun i => Classical.choose (inner i)
  exact ⟨cells, rows, run, fun i => ⟨inside i, Classical.choose_spec (inner i)⟩,
    signed_pairing (Function.uncurry rows) quadraticTensorCoefficient faces load⟩

/-- On local cell indices, normal offsets act forward and component offsets
act by their inverses. For a periodic axis the three permutations are the
preceding shift, identity and following shift. -/
def quadraticCellSlots {n : Nat} (X Y : Fin 3 → Equiv.Perm (Fin n)) (x : Fin n)
    (ij : Fin 3 × Fin 3) : Fin n :=
  (Y ij.2).symm (X ij.1 x)

/-- The implementation can evaluate the scatter by gathering with the axes
exchanged. The inverse-neighbor model suffices, even for aliased taps.
No commutation between the two families of permutations is needed. -/
theorem quadratic_scatter_eq_swapped_gather {n : Nat}
    (X Y : Fin 3 → Equiv.Perm (Fin n)) (loads : Fin n → ℚ) (y : Fin n) :
    (∑ x, signedScatter (quadraticCellSlots X Y x) quadraticTensorCoefficient (loads x) y) =
      signedGather (quadraticCellSlots Y X y) quadraticTensorCoefficient loads := by
  unfold signedScatter signedGather
  rw [Finset.sum_comm]
  apply Fintype.sum_equiv (Equiv.prodComm (Fin 3) (Fin 3))
  rintro ⟨i, j⟩
  have e (x : Fin n) : y = (Y j).symm (X i x) ↔ x = (X i).symm (Y j y) := by
    rw [Equiv.eq_symm_apply, Equiv.eq_symm_apply, eq_comm]
  simp only [quadraticCellSlots, atSlot, e, Equiv.prodComm_apply, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, quadraticTensorCoefficient]
  rw [mul_comm (quadraticWeight i).val, mul_comm]
  rfl

/-- Exact work in a pair of transverse blocks using the same gather routine
in both directions. -/
theorem quadratic_swapped_pairing {n : Nat}
    (X Y : Fin 3 → Equiv.Perm (Fin n)) (faces loads : Fin n → ℚ) :
    (∑ x, signedGather (quadraticCellSlots X Y x) quadraticTensorCoefficient faces * loads x) =
      ∑ y, faces y * signedGather (quadraticCellSlots Y X y) quadraticTensorCoefficient loads := by
  simp only [signed_pairing, ← quadratic_scatter_eq_swapped_gather X Y loads, Finset.mul_sum]
  exact Finset.sum_comm

/-- info: 'Mhd.transverse_slots_in_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transverse_slots_in_block

/-- info: 'Mhd.normal_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_pairing

/-- info: 'Mhd.captured_transverse_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms captured_transverse_pairing

/-- info: 'Mhd.quadratic_weight_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_weight_values

/-- info: 'Mhd.quadratic_taps_in_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_taps_in_block

/-- info: 'Mhd.captured_quadratic_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms captured_quadratic_pairing

/-- info: 'Mhd.quadratic_tensor_gather' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_tensor_gather

/-- info: 'Mhd.captured_quadratic_tensor_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms captured_quadratic_tensor_pairing

/-- info: 'Mhd.quadratic_scatter_eq_swapped_gather' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_scatter_eq_swapped_gather

/-- info: 'Mhd.quadratic_tensor_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_tensor_product

/-- info: 'Mhd.quadratic_swapped_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_swapped_pairing

end Mhd
