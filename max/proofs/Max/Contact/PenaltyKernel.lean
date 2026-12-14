import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact penalty decomposition certificates for a staggered conductor

A dual row on each patch gives a lower bound on the energy of every
decomposition. A split with separate base and penalty energy bounds gives a
uniform upper bound. Both tests use rational arithmetic.

The native example uses a periodic 3×3×3 grid, unit spacing in metres, density
1 kg/m³, step 1 s, zero viscosity, and induction (0, 0, 1) T. Face conductances
are κ, w_y, and 1 siemens in the three directions. Thus 1 ≤ w_y ≤ κ gives
face contrast κ at fixed minimum conductivity. The Hessian quadratic form is
in joules, with native velocity in m/s and potential in volts. The optional
nonnegative grad-div coefficient multiplies squared divergence in s⁻².
-/

namespace Max.PenaltyKernel

open scoped BigOperators Matrix

def normSq {F : Type*} [Fintype F] (v : F → ℚ) : ℚ := ∑ f, (v f) ^ 2

def pairing {F : Type*} [Fintype F] (a b : F → ℚ) : ℚ := ∑ f, a f * b f

theorem normSq_nonneg {F : Type*} [Fintype F] (v : F → ℚ) : 0 ≤ normSq v :=
  Finset.sum_nonneg (fun f _ => sq_nonneg (v f))

@[simp] theorem normSq_zero {F : Type*} [Fintype F] : normSq (0 : F → ℚ) = 0 := by
  simp [normSq]

def energy {X F : Type*} [Fintype F] (base : X → ℚ) (penalty : X → F → ℚ)
    (gamma : ℚ) (x : X) : ℚ :=
  base x + gamma * normSq (penalty x)

private theorem pairing_sq_le {F : Type*} [Fintype F] (d v : F → ℚ) :
    (pairing d v) ^ 2 ≤ normSq d * normSq v :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d v

/-- A common functional reconstructed from penalty rows on each patch must vanish
on every patch kernel. Its value on a fine kernel vector forces the displayed
decomposition cost. The inequality also covers a zero dual norm. -/
theorem dual_obstruction {X P F : Type*} [AddCommMonoid X] [Fintype P] [Fintype F]
    (base : X → ℚ) (penalty : X → F → ℚ) (dual : P → F → ℚ) (ell : X →+ ℚ)
    (x : X) (pieces : P → X) {gamma : ℚ} (hGamma : 0 ≤ gamma)
    (hCover : (∑ p, pieces p) = x) (hBase : ∀ p, 0 ≤ base (pieces p))
    (hDual : ∀ p, ell (pieces p) = pairing (dual p) (penalty (pieces p))) :
    gamma * (ell x) ^ 2 ≤ (∑ p, normSq (dual p)) * ∑ p, energy base penalty gamma (pieces p) := by
  have hPair : ell x = ∑ p, pairing (dual p) (penalty (pieces p)) := by
    rw [← hCover, map_sum]
    exact Finset.sum_congr rfl (fun p _ => hDual p)
  have hCauchy : (ell x) ^ 2 ≤
      (∑ p, normSq (dual p)) * ∑ p, normSq (penalty (pieces p)) := by
    rw [hPair]
    simpa only [pairing, normSq, Fintype.sum_prod_type] using
      (pairing_sq_le (fun pf : P × F => dual pf.1 pf.2)
        (fun pf : P × F => penalty (pieces pf.1) pf.2))
  have hEnergy : gamma * (∑ p, normSq (penalty (pieces p))) ≤
      ∑ p, energy base penalty gamma (pieces p) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p _ => le_add_of_nonneg_left (hBase p))
  have hNonneg : 0 ≤ ∑ p, normSq (dual p) :=
    Finset.sum_nonneg (fun p _ => normSq_nonneg (dual p))
  calc
    gamma * (ell x) ^ 2 ≤ gamma *
        ((∑ p, normSq (dual p)) * ∑ p, normSq (penalty (pieces p))) :=
      mul_le_mul_of_nonneg_left hCauchy hGamma
    _ = (∑ p, normSq (dual p)) * (gamma * ∑ p, normSq (penalty (pieces p))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hEnergy hNonneg

/-- Bounds on separate base and penalty energies give one constant for every
nonnegative strength of the penalty. The caller supplies the admissible split. -/
theorem stable_split {X P F : Type*} [AddCommMonoid X] [Fintype P] [Fintype F]
    (base : X → ℚ) (penalty : X → F → ℚ) (pieces : P → X) (x : X)
    {a b gamma : ℚ} (hGamma : 0 ≤ gamma) (hCover : (∑ p, pieces p) = x)
    (hBase : 0 ≤ base x) (hBaseSplit : (∑ p, base (pieces p)) ≤ a * base x)
    (hPenaltySplit : (∑ p, normSq (penalty (pieces p))) ≤ b * normSq (penalty x)) :
    (∑ p, pieces p) = x ∧
      (∑ p, energy base penalty gamma (pieces p)) ≤ max a b * energy base penalty gamma x := by
  refine ⟨hCover, ?_⟩
  have hMass : (∑ p, base (pieces p)) ≤ max a b * base x :=
    hBaseSplit.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hBase)
  have hPenalty : (∑ p, normSq (penalty (pieces p))) ≤ max a b * normSq (penalty x) :=
    hPenaltySplit.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (normSq_nonneg _))
  simp only [energy, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  exact add_le_add hMass (by
    simpa only [mul_left_comm gamma (max a b)] using mul_le_mul_of_nonneg_left hPenalty hGamma)

/-- Each output penalty row may be certified as a rational combination of the
original penalty rows. Their total squared norm gives an explicit bound. -/
theorem stable_split_of_rows {X P F : Type*} [AddCommMonoid X] [Fintype P] [Fintype F]
    (base : X → ℚ) (penalty : X → F → ℚ) (pieces : P → X) (x : X) (rows : P → F → F → ℚ)
    {a gamma : ℚ} (hGamma : 0 ≤ gamma) (hCover : (∑ p, pieces p) = x)
    (hBase : 0 ≤ base x) (hBaseSplit : (∑ p, base (pieces p)) ≤ a * base x)
    (hRows : ∀ p f, penalty (pieces p) f = pairing (rows p f) (penalty x)) :
    (∑ p, pieces p) = x ∧
      (∑ p, energy base penalty gamma (pieces p)) ≤
        max a (∑ p, ∑ f, normSq (rows p f)) * energy base penalty gamma x := by
  apply stable_split base penalty pieces x hGamma hCover hBase hBaseSplit
  simp only [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p _
  unfold normSq
  apply Finset.sum_le_sum
  intro f _
  rw [hRows]
  exact pairing_sq_le (rows p f) (penalty x)

section Ring

abbrev Layer := Fin 3
abbrev Slice := (Layer → ℚ) × (ℚ × ℚ)

private def layerValues {A : Type*} (a b c : A) (i : Layer) : A :=
  match i.val with
  | 0 => a
  | 1 => b
  | _ => c

/-- Positive periodic neighbour on one coordinate. -/
def nextLayer : Layer → Layer := layerValues 1 2 0

theorem nextLayer_eq_add_one (i : Layer) : nextLayer i = i + 1 := by
  fin_cases i <;> rfl

def slicePotential (z : Slice) : Layer → ℚ := layerValues 0 z.2.1 z.2.2

def sliceVoltage (z : Slice) (i : Layer) : ℚ :=
  slicePotential z i - slicePotential z (nextLayer i) + (z.1 i + z.1 (nextLayer i)) / 2

def sliceMass (z : Slice) : ℚ := normSq z.1

def sliceEnergy (kappa : ℚ) : Slice → ℚ := energy sliceMass sliceVoltage kappa

def sliceFunctional : Slice →+ ℚ where
  toFun z := z.2.1 - z.2.2
  map_zero' := by simp
  map_add' z w := by change z.2.1 + w.2.1 - (z.2.2 + w.2.2) = _; ring

def SliceOmit (i : Layer) (z : Slice) : Prop :=
  z.1 i = 0 ∧ slicePotential z i = 0

def cutRow : Layer → Layer → ℚ :=
  layerValues (layerValues (-1/2) (1/2) (-1/2)) (layerValues (1/2) (1/2) (-1/2))
    (layerValues (-1/2) (1/2) (1/2))

theorem cutRow_pairing {i : Layer} {z : Slice} (h : SliceOmit i z) :
    sliceFunctional z = pairing (cutRow i) (sliceVoltage z) := by
  rcases h with ⟨hu, hp⟩
  fin_cases i
  · change z.1 0 = 0 at hu
    norm_num [sliceFunctional, pairing, cutRow, sliceVoltage, slicePotential,
      Fin.sum_univ_three, nextLayer, layerValues, hu]
    ring
  · change z.1 1 = 0 at hu
    change z.2.1 = 0 at hp
    norm_num [sliceFunctional, pairing, cutRow, sliceVoltage, slicePotential,
      Fin.sum_univ_three, nextLayer, layerValues, hu, hp]
    ring
  · change z.1 2 = 0 at hu
    change z.2.2 = 0 at hp
    norm_num [sliceFunctional, pairing, cutRow, sliceVoltage, slicePotential,
      Fin.sum_univ_three, nextLayer, layerValues, hu, hp]
    ring

theorem cutRow_norm : (∑ i, normSq (cutRow i)) = (9 : ℚ) / 4 := by
  norm_num [normSq, cutRow, Fin.sum_univ_three, layerValues]

/-- The x-face mechanical-work transfer and potential drop are both
(1/2, −1, 1/2) V. The constitutive law adds the opposite motional voltage,
(−1/2, 1, −1/2) V, to the potential drop. -/
def cancellationMode : Slice := (layerValues (-2) 1 1, (-1/2, 1/2))

theorem cancellationMode_voltage : sliceVoltage cancellationMode = 0 := by
  funext i
  fin_cases i <;>
    norm_num [sliceVoltage, slicePotential, cancellationMode, nextLayer, layerValues]

theorem cancellationMode_mass : sliceMass cancellationMode = 6 := by
  norm_num [sliceMass, normSq, cancellationMode, Fin.sum_univ_three, layerValues]

theorem cancellationMode_functional : sliceFunctional cancellationMode = -1 := by
  norm_num [sliceFunctional, cancellationMode]

/-- The three overlapping slab spaces cover the coordinates but charge a split
of the fine cancellation mode at least 4κ/9 instead of its fine energy 6. -/
theorem slab_split_hostile {kappa : ℚ} (hk : 0 ≤ kappa)
    (pieces : Layer → Slice) (hCover : (∑ i, pieces i) = cancellationMode)
    (hPatch : ∀ i, SliceOmit i (pieces i)) :
    4 * kappa / 9 ≤ ∑ i, sliceEnergy kappa (pieces i) := by
  have h := dual_obstruction sliceMass sliceVoltage cutRow sliceFunctional cancellationMode
    pieces hk hCover (fun i => normSq_nonneg (pieces i).1) (fun i => cutRow_pairing (hPatch i))
  rw [cutRow_norm, cancellationMode_functional] at h
  unfold sliceEnergy
  linarith

def coarsePart (z : Slice) : Slice :=
  let a := -z.1 0 / 2
  (fun i => a * cancellationMode.1 i, (a * cancellationMode.2.1, a * cancellationMode.2.2))

def patchPart (z : Slice) : Slice := z - coarsePart z

theorem patchPart_support (z : Slice) : SliceOmit 0 (patchPart z) := by
  constructor
  · change z.1 0 - (-z.1 0 / 2 * (-2)) = 0
    ring
  · rfl

theorem coarsePart_voltage (z : Slice) : sliceVoltage (coarsePart z) = 0 := by
  funext i
  fin_cases i <;>
    norm_num [sliceVoltage, slicePotential, coarsePart, cancellationMode, nextLayer, layerValues] <;> ring

private theorem sliceVoltage_sub (z w : Slice) (i : Layer) :
    sliceVoltage (z - w) i = sliceVoltage z i - sliceVoltage w i := by
  fin_cases i <;>
    simp [sliceVoltage, slicePotential, nextLayer, layerValues] <;> ring

theorem patchPart_voltage (z : Slice) : sliceVoltage (patchPart z) = sliceVoltage z := by
  funext i
  simp [patchPart, sliceVoltage_sub, coarsePart_voltage]

private theorem repair_mass (z : Slice) :
    sliceMass (coarsePart z) + sliceMass (patchPart z) ≤ (5 / 2 : ℚ) * sliceMass z := by
  change (∑ i, (coarsePart z).1 i ^ 2) + (∑ i, (patchPart z).1 i ^ 2) ≤
    (5 / 2 : ℚ) * ∑ i, z.1 i ^ 2
  norm_num [Fin.sum_univ_three, patchPart, coarsePart, cancellationMode, layerValues]
  nlinarith [sq_nonneg (z.1 0 - 2 * z.1 1), sq_nonneg (z.1 0 - 2 * z.1 2),
    sq_nonneg (z.1 1), sq_nonneg (z.1 2)]

/-- Retaining just the coupled cancellation mode repairs the slab split on this
slice, with a uniform rational constant. The other two slab spaces can be unused. -/
theorem slab_split_repaired {kappa : ℚ} (hk : 0 ≤ kappa) (z : Slice) :
    coarsePart z + patchPart z = z ∧ SliceOmit 0 (patchPart z) ∧
    sliceEnergy kappa (coarsePart z) + sliceEnergy kappa (patchPart z) ≤
      (5 / 2 : ℚ) * sliceEnergy kappa z := by
  let pieces : Fin 2 → Slice := ![coarsePart z, patchPart z]
  have hCover : (∑ p, pieces p) = z := by
    simp [pieces, Fin.sum_univ_two, patchPart]
  have hBase : (∑ p, sliceMass (pieces p)) ≤ (5 / 2 : ℚ) * sliceMass z := by
    simpa [pieces, Fin.sum_univ_two, Matrix.cons_val] using repair_mass z
  have hPenalty : (∑ p, normSq (sliceVoltage (pieces p))) ≤ 1 * normSq (sliceVoltage z) := by
    simp [pieces, Fin.sum_univ_two, coarsePart_voltage, patchPart_voltage]
  have h := stable_split sliceMass sliceVoltage pieces z hk hCover (normSq_nonneg z.1) hBase hPenalty
  have hMax : max (5 / 2 : ℚ) 1 = 5 / 2 := max_eq_left (by norm_num)
  rw [hMax] at h
  refine ⟨?_, patchPart_support z, ?_⟩
  · simpa [pieces, Fin.sum_univ_two, Matrix.cons_val] using h.1
  · simpa [pieces, Fin.sum_univ_two, Matrix.cons_val, sliceEnergy] using h.2

end Ring

section Native

abbrev Axis := Fin 3
abbrev Transverse := Layer × Layer
abbrev Cell := Layer × Transverse
abbrev NativeVelocity := Axis → Cell → ℚ
abbrev NativeState := NativeVelocity × (Cell → ℚ)

def nextCell (a : Axis) (c : Cell) : Cell :=
  if a = 0 then (nextLayer c.1, c.2)
  else if a = 1 then (c.1, nextLayer c.2.1, c.2.2)
  else (c.1, c.2.1, nextLayer c.2.2)

def prevCell (a : Axis) (c : Cell) : Cell :=
  if a = 0 then (c.1 - 1, c.2)
  else if a = 1 then (c.1, c.2.1 - 1, c.2.2)
  else (c.1, c.2.1, c.2.2 - 1)

def cellVelocity (u : NativeVelocity) (a : Axis) (c : Cell) : ℚ :=
  (u a c + u a (prevCell a c)) / 2

def faceVelocity (u : NativeVelocity) (normal a : Axis) (c : Cell) : ℚ :=
  (cellVelocity u a c + cellVelocity u a (nextCell normal c)) / 2

/-- The signed forward transfer `T u` whose transpose gives Lorentz force.
The constitutive motional voltage is its negative. -/
def workTransferVoltage (u : NativeVelocity) (normal : Axis) (c : Cell) : ℚ :=
  if normal = 0 then -faceVelocity u 0 1 c
  else if normal = 1 then faceVelocity u 1 0 c
  else 0

/-- Tail-positive potential drop plus the constitutive motional voltage. -/
def nativeVoltage (z : NativeState) (a : Axis) (c : Cell) : ℚ :=
  z.2 c - z.2 (nextCell a c) - workTransferVoltage z.1 a c

def conductance (kappa wy : ℚ) (a : Axis) : ℚ :=
  if a = 0 then kappa else if a = 1 then wy else 1

theorem conductance_range {kappa wy : ℚ} (hlo : 1 ≤ wy) (hhi : wy ≤ kappa) :
    (∀ a, 1 ≤ conductance kappa wy a ∧ conductance kappa wy a ≤ kappa) ∧
      conductance kappa wy 2 = 1 ∧ conductance kappa wy 0 = kappa := by
  have hk := hlo.trans hhi
  refine ⟨?_, rfl, rfl⟩
  intro a
  fin_cases a <;> norm_num [conductance, hlo, hhi, hk]

def nativeCurrent (kappa wy : ℚ) (z : NativeState) (a : Axis) (c : Cell) : ℚ :=
  conductance kappa wy a * nativeVoltage z a c

def divergence (u : NativeVelocity) (c : Cell) : ℚ := ∑ a, (u a c - u a (prevCell a c))

def nativeBase (wy eta : ℚ) (z : NativeState) : ℚ :=
  (∑ a, normSq (z.1 a)) + wy * normSq (nativeVoltage z 1) +
    normSq (nativeVoltage z 2) + eta * normSq (divergence z.1)

def nativeEnergy (kappa wy eta : ℚ) : NativeState → ℚ :=
  energy (nativeBase wy eta) (fun z => nativeVoltage z 0) kappa

def pinColumn : Transverse := (0, 0)

def Gauged (z : NativeState) : Prop := z.2 (0, pinColumn) = 0

def SlabPatch (omitted : Layer) (z : NativeState) : Prop :=
  (∀ a t, z.1 a (omitted, t) = 0) ∧ (∀ t, z.2 (omitted, t) = 0)

private def slabCoordinatePart (z : NativeState) (i : Layer) : NativeState :=
  (fun a c => if (nextLayer i).val = c.1.val then z.1 a c else 0,
    fun c => if (nextLayer i).val = c.1.val then z.2 c else 0)

/-- The patches cover all gauged native coordinates, including every velocity mean. -/
theorem native_slab_coordinate_cover (z : NativeState) (hg : Gauged z) :
    ∃ pieces : Layer → NativeState, (∑ i, pieces i) = z ∧
      (∀ i, Gauged (pieces i)) ∧ (∀ i, SlabPatch i (pieces i)) := by
  have hp : z.2 (0, pinColumn) = 0 := hg
  refine ⟨slabCoordinatePart z, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_three]
    refine Prod.ext (funext (fun a => funext (fun c => ?_))) (funext (fun c => ?_))
    · rcases c with ⟨i, t⟩
      fin_cases i <;> norm_num [slabCoordinatePart, nextLayer, layerValues]
    · rcases c with ⟨i, t⟩
      fin_cases i <;> norm_num [slabCoordinatePart, nextLayer, layerValues]
  · intro i
    simp [Gauged, slabCoordinatePart, hp]
  · intro i
    have hi : (nextLayer i).val ≠ i.val := by fin_cases i <;> decide
    exact ⟨fun a t => by simp [slabCoordinatePart, hi], fun t => by simp [slabCoordinatePart, hi]⟩

/-- Repeat the transverse velocity and potential of each x layer across y and z. -/
private def liftTransverse (u phi : Layer → ℚ) : NativeState :=
  (fun a c => if a = 1 then u c.1 else 0, fun c => phi c.1)

def liftSlice (z : Slice) : NativeState := liftTransverse z.1 (slicePotential z)

theorem liftSlice_gauged (z : Slice) : Gauged (liftSlice z) := rfl

theorem liftSlice_patch {i : Layer} {z : Slice} (h : SliceOmit i z) :
    SlabPatch i (liftSlice z) := by
  exact ⟨fun a t => by simp [liftSlice, liftTransverse, h.1], fun _ => h.2⟩

private theorem liftTransverse_voltage (u phi : Layer → ℚ) (a : Axis) (c : Cell) :
    nativeVoltage (liftTransverse u phi) a c =
      if a = 0 then phi c.1 - phi (nextLayer c.1) + (u c.1 + u (nextLayer c.1)) / 2 else 0 := by
  fin_cases a <;>
    norm_num [nativeVoltage, workTransferVoltage, faceVelocity, cellVelocity, liftTransverse,
      nextCell, prevCell]

theorem liftSlice_voltage (z : Slice) (a : Axis) (c : Cell) :
    nativeVoltage (liftSlice z) a c = if a = 0 then sliceVoltage z c.1 else 0 :=
  liftTransverse_voltage _ _ a c

private theorem liftTransverse_divergence (u phi : Layer → ℚ) (c : Cell) :
    divergence (liftTransverse u phi).1 c = 0 := by
  norm_num [divergence, liftTransverse, prevCell, Fin.sum_univ_three]

theorem liftSlice_divergence (z : Slice) (c : Cell) : divergence (liftSlice z).1 c = 0 :=
  liftTransverse_divergence _ _ c

private theorem normSq_repeat (v : Layer → ℚ) :
    normSq (fun c : Cell => v c.1) = 9 * normSq v := by
  unfold normSq
  rw [Fintype.sum_prod_type]
  have h (i : Layer) : (∑ _ : Transverse, v i ^ 2) = 9 * v i ^ 2 := by
    norm_num [Fintype.card_prod, nsmul_eq_mul]
  simp_rw [h, Finset.mul_sum]

private theorem liftTransverse_energy (kappa wy eta : ℚ) (u phi : Layer → ℚ) :
    nativeEnergy kappa wy eta (liftTransverse u phi) =
      9 * normSq u + kappa * normSq (nativeVoltage (liftTransverse u phi) 0) := by
  have hVoltage1 : nativeVoltage (liftTransverse u phi) 1 = 0 := by
    funext c
    simp [liftTransverse_voltage]
  have hVoltage2 : nativeVoltage (liftTransverse u phi) 2 = 0 := by
    funext c
    simp [liftTransverse_voltage]
  have hDiv : divergence (liftTransverse u phi).1 = 0 := funext (liftTransverse_divergence u phi)
  simp only [nativeEnergy, energy, nativeBase, hVoltage1, hVoltage2, hDiv, normSq_zero,
    mul_zero, add_zero, Fin.sum_univ_three]
  change normSq (0 : Cell → ℚ) + normSq (fun c : Cell => u c.1) +
    normSq (0 : Cell → ℚ) + kappa * normSq (nativeVoltage (liftTransverse u phi) 0) = _
  rw [normSq_zero, zero_add, add_zero, normSq_repeat]

theorem liftSlice_energy (kappa wy eta : ℚ) (z : Slice) :
    nativeEnergy kappa wy eta (liftSlice z) = 9 * sliceEnergy kappa z := by
  have hVoltage0 : nativeVoltage (liftSlice z) 0 = fun c => sliceVoltage z c.1 := by
    funext c
    simp [liftSlice_voltage]
  have hEnergy := liftTransverse_energy kappa wy eta z.1 (slicePotential z)
  change nativeEnergy kappa wy eta (liftSlice z) =
    9 * normSq z.1 + kappa * normSq (nativeVoltage (liftSlice z) 0) at hEnergy
  rw [hEnergy, hVoltage0, normSq_repeat]
  unfold sliceEnergy energy sliceMass
  ring

def nativeMode : NativeState := liftSlice cancellationMode

theorem nativeMode_workTransfer (t : Transverse) :
    workTransferVoltage nativeMode.1 0 (0, t) = 1 / 2 ∧
      workTransferVoltage nativeMode.1 0 (1, t) = -1 ∧
      workTransferVoltage nativeMode.1 0 (2, t) = 1 / 2 := by
  norm_num [nativeMode, workTransferVoltage, faceVelocity, cellVelocity, liftSlice, liftTransverse,
    cancellationMode, nextCell, prevCell, nextLayer, layerValues]

theorem nativeMode_motionalVoltage (t : Transverse) :
    -workTransferVoltage nativeMode.1 0 (0, t) = -(1 / 2) ∧
      -workTransferVoltage nativeMode.1 0 (1, t) = 1 ∧
      -workTransferVoltage nativeMode.1 0 (2, t) = -(1 / 2) := by
  obtain ⟨h0, h1, h2⟩ := nativeMode_workTransfer t
  norm_num [h0, h1, h2]

theorem nativeMode_control (kappa wy eta : ℚ) :
    Gauged nativeMode ∧ (∀ a c, nativeCurrent kappa wy nativeMode a c = 0) ∧
      (∀ c, divergence nativeMode.1 c = 0) ∧ nativeEnergy kappa wy eta nativeMode = 54 := by
  refine ⟨liftSlice_gauged _, ?_, liftSlice_divergence _, ?_⟩
  · intro a c
    simp [nativeMode, nativeCurrent, liftSlice_voltage, cancellationMode_voltage]
  · rw [nativeMode, liftSlice_energy]
    norm_num [sliceEnergy, energy, cancellationMode_mass, cancellationMode_voltage]

private def assembledPinSlabVelocity : Layer → Layer → ℚ :=
  layerValues 0 (layerValues (-1) 0 1) (layerValues (-1) 1 0)

private def assembledPinSlabPotential : Layer → Layer → ℚ :=
  layerValues 0 (layerValues (1 / 2) 0 (1 / 2)) (layerValues (-(1 / 2)) (-(1 / 2)) 0)

/-- The slab index is the omitted x layer. The two nonzero pieces have opposite
potential values at the pin and cancel there upon assembly. -/
def assembledPinSlabPiece (i : Layer) : NativeState :=
  liftTransverse (assembledPinSlabVelocity i) (assembledPinSlabPotential i)

/-- Imposing the pin only on the assembled state admits this exact 36 J
decomposition at every conductance and grad-div coefficient. -/
theorem native_assembled_pin_only_split (kappa wy eta : ℚ) :
    (∑ i, assembledPinSlabPiece i) = nativeMode ∧
    Gauged (∑ i, assembledPinSlabPiece i) ∧
    (∀ i, SlabPatch i (assembledPinSlabPiece i) ∧
      (∀ a c, nativeCurrent kappa wy (assembledPinSlabPiece i) a c = 0) ∧
      (∀ c, divergence (assembledPinSlabPiece i).1 c = 0)) ∧
    assembledPinSlabPiece 0 = 0 ∧
    (assembledPinSlabPiece 1).2 (0, pinColumn) = 1 / 2 ∧
    (assembledPinSlabPiece 2).2 (0, pinColumn) = -(1 / 2) ∧
    (∑ i, nativeEnergy kappa wy eta (assembledPinSlabPiece i)) = 36 := by
  have hCover : (∑ i, assembledPinSlabPiece i) = nativeMode := by
    rw [Fin.sum_univ_three]
    refine Prod.ext (funext (fun a => funext (fun c => ?_))) (funext (fun c => ?_))
    · rcases c with ⟨i, t⟩
      fin_cases i <;> by_cases ha : a = 1 <;>
        norm_num [assembledPinSlabPiece, assembledPinSlabVelocity, liftTransverse,
          nativeMode, liftSlice, cancellationMode, layerValues, ha]
    · rcases c with ⟨i, t⟩
      fin_cases i <;>
        norm_num [assembledPinSlabPiece, assembledPinSlabPotential, liftTransverse,
          nativeMode, liftSlice, cancellationMode, slicePotential, layerValues]
  have hGauge : Gauged (∑ i, assembledPinSlabPiece i) := by
    rw [hCover]
    exact liftSlice_gauged cancellationMode
  have hVoltage (i a c) : nativeVoltage (assembledPinSlabPiece i) a c = 0 := by
    rw [assembledPinSlabPiece, liftTransverse_voltage]
    rcases c with ⟨j, t⟩
    fin_cases i <;> fin_cases j <;>
      norm_num [assembledPinSlabVelocity, assembledPinSlabPotential, nextLayer, layerValues]
  refine ⟨hCover, hGauge, ?_, ?_, rfl, rfl, ?_⟩
  · intro i
    refine ⟨?_, fun a c => by simp [nativeCurrent, hVoltage], liftTransverse_divergence _ _⟩
    constructor
    · intro a t
      fin_cases i <;> simp [assembledPinSlabPiece, assembledPinSlabVelocity, liftTransverse, layerValues]
    · intro t
      fin_cases i <;> simp [assembledPinSlabPiece, assembledPinSlabPotential, liftTransverse, layerValues]
  · refine Prod.ext (funext (fun a => funext (fun c => ?_))) (funext (fun c => ?_))
    · simp [assembledPinSlabPiece, assembledPinSlabVelocity, liftTransverse, layerValues]
    · rfl
  · have hEnergy (i : Layer) :
        nativeEnergy kappa wy eta (assembledPinSlabPiece i) = 9 * normSq (assembledPinSlabVelocity i) := by
      have hZero : nativeVoltage (assembledPinSlabPiece i) 0 = 0 := funext (hVoltage i 0)
      have h := liftTransverse_energy kappa wy eta (assembledPinSlabVelocity i) (assembledPinSlabPotential i)
      change nativeEnergy kappa wy eta (assembledPinSlabPiece i) =
        9 * normSq (assembledPinSlabVelocity i) + kappa * normSq (nativeVoltage (assembledPinSlabPiece i) 0) at h
      simpa only [hZero, normSq_zero, mul_zero, add_zero] using h
    simp_rw [hEnergy]
    norm_num [normSq, assembledPinSlabVelocity, Fin.sum_univ_three, layerValues]

def columnFunctional : NativeState →+ ℚ where
  toFun z := z.2 (1, pinColumn) - z.2 (2, pinColumn)
  map_zero' := by simp
  map_add' z w := by
    change z.2 (1, pinColumn) + w.2 (1, pinColumn) - (z.2 (2, pinColumn) + w.2 (2, pinColumn)) = _
    ring

def columnVoltage (z : NativeState) (i : Layer) : ℚ := nativeVoltage z 0 (i, pinColumn)

private def pinSlice (z : NativeState) : Slice :=
  (fun i => cellVelocity z.1 1 (i, pinColumn), (z.2 (1, pinColumn), z.2 (2, pinColumn)))

private theorem pinSlice_functional (z : NativeState) :
    sliceFunctional (pinSlice z) = columnFunctional z := rfl

private theorem pinSlice_voltage {z : NativeState} (hg : Gauged z) :
    sliceVoltage (pinSlice z) = columnVoltage z := by
  have hp : z.2 (0, pinColumn) = 0 := hg
  funext i
  fin_cases i <;>
    norm_num [sliceVoltage, pinSlice, slicePotential, columnVoltage, nativeVoltage, workTransferVoltage,
      faceVelocity, nextCell, nextLayer, layerValues, hp]
  rfl

private theorem pinSlice_patch {i : Layer} {z : NativeState} (h : SlabPatch i z) :
    SliceOmit i (pinSlice z) := by
  constructor
  · simp [pinSlice, cellVelocity, prevCell, h.1]
  · fin_cases i
    · rfl
    · exact h.2 pinColumn
    · exact h.2 pinColumn

private theorem column_norm_le (z : NativeState) :
    normSq (columnVoltage z) ≤ normSq (nativeVoltage z 0) := by
  unfold normSq
  rw [Fintype.sum_prod_type (fun c : Cell => nativeVoltage z 0 c ^ 2)]
  refine Finset.sum_le_sum (fun i _ => ?_)
  exact Finset.single_le_sum (f := fun t : Transverse => nativeVoltage z 0 (i, t) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ pinColumn)

private theorem column_energy_le {kappa wy eta : ℚ} (hk : 0 ≤ kappa) (hy : 0 ≤ wy)
    (he : 0 ≤ eta) (z : NativeState) :
    energy (fun _ => 0) columnVoltage kappa z ≤ nativeEnergy kappa wy eta z := by
  have hNonneg : 0 ≤ nativeBase wy eta z := by
    unfold nativeBase
    exact add_nonneg
      (add_nonneg (add_nonneg (Finset.sum_nonneg (fun a _ => normSq_nonneg (z.1 a)))
        (mul_nonneg hy (normSq_nonneg _))) (normSq_nonneg _))
      (mul_nonneg he (normSq_nonneg _))
  simpa only [energy, nativeEnergy, zero_add] using
    (mul_le_mul_of_nonneg_left (column_norm_le z) hk).trans (le_add_of_nonneg_left hNonneg)

private theorem slab_column_dual {i : Layer} {z : NativeState}
    (hg : Gauged z) (hs : SlabPatch i z) :
    columnFunctional z = pairing (cutRow i) (columnVoltage z) := by
  rw [← pinSlice_functional, ← pinSlice_voltage hg]
  exact cutRow_pairing (pinSlice_patch hs)

private theorem native_column_obstruction {P : Type*} [Fintype P]
    {kappa wy eta : ℚ} (hk : 0 ≤ kappa) (hy : 0 ≤ wy) (he : 0 ≤ eta)
    (pieces : P → NativeState) (dual : P → Layer → ℚ)
    (hCover : (∑ i, pieces i) = nativeMode)
    (hDual : ∀ i, columnFunctional (pieces i) = pairing (dual i) (columnVoltage (pieces i))) :
    kappa ≤ (∑ i, normSq (dual i)) * ∑ i, nativeEnergy kappa wy eta (pieces i) := by
  have h := dual_obstruction (fun _ => 0) columnVoltage dual columnFunctional nativeMode
    pieces hk hCover (fun _ => le_rfl) hDual
  have hEll : columnFunctional nativeMode = -1 := by
    change (-1 / 2 : ℚ) - 1 / 2 = -1
    norm_num
  norm_num [hEll] at h
  have hUpper : (∑ i, energy (fun _ => 0) columnVoltage kappa (pieces i)) ≤
      ∑ i, nativeEnergy kappa wy eta (pieces i) :=
    Finset.sum_le_sum (fun i _ => column_energy_le hk hy he (pieces i))
  exact h.trans (mul_le_mul_of_nonneg_left hUpper
    (Finset.sum_nonneg (fun i _ => normSq_nonneg (dual i))))

/-- The three slabs omit this coupled direction even when their members vary
arbitrarily in y and z. Every slab piece satisfies the same point pin.
Each dual row uses x-face voltages in that pin's column.
The bound holds with exact slab solves and extra nonnegative divergence energy. -/
theorem native_slab_split_hostile {kappa wy eta : ℚ} (hk : 0 ≤ kappa)
    (hy : 0 ≤ wy) (he : 0 ≤ eta) (pieces : Layer → NativeState)
    (hCover : (∑ i, pieces i) = nativeMode) (hGauge : ∀ i, Gauged (pieces i))
    (hPatch : ∀ i, SlabPatch i (pieces i)) :
    (2 * kappa / 243) * nativeEnergy kappa wy eta nativeMode ≤
      ∑ i, nativeEnergy kappa wy eta (pieces i) := by
  have h := native_column_obstruction hk hy he pieces cutRow hCover
    (fun i => slab_column_dual (hGauge i) (hPatch i))
  rw [cutRow_norm] at h
  rw [(nativeMode_control kappa wy eta).2.2.2]
  linarith

/-- Allowing an unrestricted potential-only coarse vector with individually gauged slabs leaves a
contrast-dependent lower bound. Its potential jump is already a penalized row. -/
theorem native_potential_coarse_hostile {kappa wy eta : ℚ} (hk : 0 ≤ kappa)
    (hy : 0 ≤ wy) (he : 0 ≤ eta) (pieces : Layer → NativeState) (coarse : NativeState)
    (hCover : coarse + (∑ i, pieces i) = nativeMode) (hCoarse : coarse.1 = 0)
    (hGauge : ∀ i, Gauged (pieces i)) (hPatch : ∀ i, SlabPatch i (pieces i)) :
    (2 * kappa / 351) * nativeEnergy kappa wy eta nativeMode ≤
      nativeEnergy kappa wy eta coarse + ∑ i, nativeEnergy kappa wy eta (pieces i) := by
  let extended : Option Layer → NativeState := fun i => i.elim coarse pieces
  let dual : Option Layer → Layer → ℚ := fun i => i.elim (layerValues 0 1 0) cutRow
  have hSum : (∑ i, extended i) = nativeMode := by
    simpa [Fintype.sum_option, extended] using hCover
  have hDual (i : Option Layer) :
      columnFunctional (extended i) = pairing (dual i) (columnVoltage (extended i)) := by
    cases i with
    | none =>
      norm_num [extended, dual, pairing, Fin.sum_univ_three, layerValues, columnVoltage,
        nativeVoltage, nextCell, nextLayer, workTransferVoltage, faceVelocity, cellVelocity, hCoarse,
        columnFunctional]
    | some p => exact slab_column_dual (hGauge p) (hPatch p)
  have hNorm : (∑ i, normSq (dual i)) = 13 / 4 := by
    rw [Fintype.sum_option]
    change normSq (layerValues 0 1 0) + (∑ i, normSq (cutRow i)) = _
    rw [cutRow_norm]
    norm_num [normSq, Fin.sum_univ_three, layerValues]
  have h := native_column_obstruction hk hy he extended dual hSum hDual
  rw [hNorm, Fintype.sum_option] at h
  change kappa ≤ (13 / 4 : ℚ) *
    (nativeEnergy kappa wy eta coarse + ∑ i, nativeEnergy kappa wy eta (pieces i)) at h
  rw [(nativeMode_control kappa wy eta).2.2.2]
  linarith

/-- Even when every slab is solved exactly, the family with unit y conductance
admits no contrast-independent stable-decomposition constant. -/
theorem native_slab_no_uniform_bound {eta bound : ℚ} (he : 0 ≤ eta) (hb : 0 ≤ bound) :
    ∃ kappa : ℚ, 1 ≤ kappa ∧ ∀ pieces : Layer → NativeState,
      (∑ i, pieces i) = nativeMode → (∀ i, Gauged (pieces i)) → (∀ i, SlabPatch i (pieces i)) →
      bound * nativeEnergy kappa 1 eta nativeMode < ∑ i, nativeEnergy kappa 1 eta (pieces i) := by
  let kappa : ℚ := 243 * (bound + 1)
  have hk : 1 ≤ kappa := by dsimp [kappa]; linarith
  refine ⟨kappa, hk, ?_⟩
  intro pieces hCover hGauge hPatch
  have h := native_slab_split_hostile (zero_le_one.trans hk) zero_le_one he
    pieces hCover hGauge hPatch
  apply lt_of_lt_of_le _ h
  have hEnergy := (nativeMode_control kappa 1 eta).2.2.2
  rw [hEnergy]
  dsimp [kappa]
  linarith

/-- At contrast one million the fine energy is 54 J and the unaugmented or
grad-div-augmented slab decomposition costs at least 4,000,000/9 J. -/
theorem native_million_contrast_cost {eta : ℚ} (he : 0 ≤ eta)
    (pieces : Layer → NativeState) (hCover : (∑ i, pieces i) = nativeMode)
    (hGauge : ∀ i, Gauged (pieces i)) (hPatch : ∀ i, SlabPatch i (pieces i)) :
    (4_000_000 : ℚ) / 9 ≤ ∑ i, nativeEnergy 1_000_000 1 eta (pieces i) := by
  have h := native_slab_split_hostile (kappa := 1_000_000) (wy := 1) (by norm_num)
    zero_le_one he pieces hCover hGauge hPatch
  rw [(nativeMode_control 1_000_000 1 eta).2.2.2] at h
  linarith

/-- The repaired split lifts with the same constant for every state in the
x-dependent transverse-velocity slice of the native problem. -/
theorem native_slice_split_repaired {kappa : ℚ} (hk : 0 ≤ kappa) (wy eta : ℚ) (z : Slice) :
    liftSlice (coarsePart z) + liftSlice (patchPart z) = liftSlice z ∧
    SlabPatch 0 (liftSlice (patchPart z)) ∧
    nativeEnergy kappa wy eta (liftSlice (coarsePart z)) +
        nativeEnergy kappa wy eta (liftSlice (patchPart z)) ≤
      (5 / 2 : ℚ) * nativeEnergy kappa wy eta (liftSlice z) := by
  obtain ⟨hSum, hPatch, hEnergy⟩ := slab_split_repaired hk z
  refine ⟨?_, liftSlice_patch hPatch, ?_⟩
  · have hAdd (x y : Slice) : liftSlice (x + y) = liftSlice x + liftSlice y := by
      refine Prod.ext (funext (fun a => funext (fun c => ?_))) (funext (fun c => ?_))
      · by_cases h : a = 1 <;> simp [liftSlice, liftTransverse, h]
      · rcases c with ⟨i, t⟩
        fin_cases i <;> simp [liftSlice, liftTransverse, slicePotential, layerValues]
    rw [← hAdd, hSum]
  · simp only [liftSlice_energy]
    linarith

end Native

end Max.PenaltyKernel

/-- info: 'Max.PenaltyKernel.dual_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PenaltyKernel.dual_obstruction

/-- info: 'Max.PenaltyKernel.stable_split_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PenaltyKernel.stable_split_of_rows

/-- info: 'Max.PenaltyKernel.native_slab_coordinate_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PenaltyKernel.native_slab_coordinate_cover

/-- info: 'Max.PenaltyKernel.nativeMode_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PenaltyKernel.nativeMode_control

/-- info: 'Max.PenaltyKernel.nativeMode_motionalVoltage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PenaltyKernel.nativeMode_motionalVoltage

/-- info: 'Max.PenaltyKernel.native_assembled_pin_only_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PenaltyKernel.native_assembled_pin_only_split

/-- info: 'Max.PenaltyKernel.native_potential_coarse_hostile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PenaltyKernel.native_potential_coarse_hostile

/-- info: 'Max.PenaltyKernel.native_slab_no_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PenaltyKernel.native_slab_no_uniform_bound

/-- info: 'Max.PenaltyKernel.native_million_contrast_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PenaltyKernel.native_million_contrast_cost

/-- info: 'Max.PenaltyKernel.native_slice_split_repaired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PenaltyKernel.native_slice_split_repaired
