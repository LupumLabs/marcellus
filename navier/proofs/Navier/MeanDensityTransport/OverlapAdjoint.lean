import Mathlib.Algebra.BigOperators.Fin
import Navier.PairedSecant.PairedHistory
import Navier.PairedSquareBudget.TransportedSquare

/-! Exact energy and variation of signed nodal rows pulled back through the registered overlaps. -/

namespace Navier.MeanDensityTransport.OverlapAdjoint

open Matrix
open Navier.PairedSecant.PairedHistory Navier.PairedSecant.Transport Navier.PairedSecant.Window
open Navier.PairedSquareBudget.TransportedSquare (rowVariance square)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

section Capacity

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The capacity is an auxiliary weight on nodal row mass. -/
def rowDensity (capacity w : α → ℝ) : α → ℝ := fun i => w i / capacity i

def weightedSquare (capacity z : α → ℝ) : ℝ := ∑ i, capacity i * (z i) ^ 2

def energy (capacity w : α → ℝ) : ℝ := ∑ i, (w i) ^ 2 / capacity i

theorem energy_eq_weightedSquare (capacity w : α → ℝ) (nonzero : ∀ i, capacity i ≠ 0) :
    energy capacity w = weightedSquare capacity (rowDensity capacity w) := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [rowDensity, div_pow]
  field_simp [nonzero i]

omit [Fintype β] in
theorem density_vecMul (A : Matrix α β ℝ) (B : Matrix β α ℝ)
    (c w : α → ℝ) (d : β → ℝ) (hc : ∀ i, c i ≠ 0) (hd : ∀ j, d j ≠ 0)
    (adjoint : ∀ i j, c i * A i j = d j * B j i) :
    rowDensity d (w ᵥ* A) = B *ᵥ rowDensity c w := by
  funext j
  change (∑ i, w i * A i j) / d j = ∑ i, B j i * (w i / c i)
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  calc
    w i * A i j * (d j)⁻¹ =
        (c i * A i j) * (w i * (c i)⁻¹) * (d j)⁻¹ := by field_simp [hc i]
    _ = _ := by rw [adjoint i j]; field_simp [hd j]

theorem capacity_dotProduct (A : Matrix α β ℝ) (B : Matrix β α ℝ)
    (c x : α → ℝ) (d y : β → ℝ) (adjoint : ∀ i j, c i * A i j = d j * B j i) :
    (∑ j, d j * (B *ᵥ x) j * y j) = ∑ i, c i * x i * (A *ᵥ y) i := by
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  calc
    d j * (B j i * x i) * y j = (d j * B j i) * x i * y j := by ring
    _ = _ := by rw [← adjoint i j]; ring

/-- In the projected matrix, the energy loss includes the row variance and the mass sent
to zero endpoints. The matrices can act between different finite index sets. -/
theorem capacity_energy_ledger (A : Matrix α β ℝ) (B : Matrix β α ℝ)
    (c w : α → ℝ) (d : β → ℝ) (hc : ∀ i, c i ≠ 0) (hd : ∀ j, d j ≠ 0)
    (adjoint : ∀ i j, c i * A i j = d j * B j i) :
    let z := rowDensity c w
    energy c w - energy d (w ᵥ* A) =
      (∑ j, d j * ((B *ᵥ square z) j - (B *ᵥ z) j ^ 2)) +
      ∑ i, c i * (1 - ∑ j, A i j) * (z i) ^ 2 := by
  dsimp only
  let z := rowDensity c w
  rw [energy_eq_weightedSquare c w hc, energy_eq_weightedSquare d (w ᵥ* A) hd,
    density_vecMul A B c w d hc hd adjoint]
  have balance : (∑ j, d j * (B *ᵥ square z) j) =
      ∑ i, c i * (z i) ^ 2 * (∑ j, A i j) := by
    simpa [square, Matrix.mulVec, dotProduct] using
      capacity_dotProduct A B c (square z) d 1 adjoint
  have deficit : (∑ i, c i * (1 - ∑ j, A i j) * (z i) ^ 2) =
      weightedSquare c z - ∑ i, c i * (z i) ^ 2 * (∑ j, A i j) := by
    unfold weightedSquare
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  change weightedSquare c z - weightedSquare d (B *ᵥ z) =
    (∑ j, d j * ((B *ᵥ square z) j - (B *ᵥ z) j ^ 2)) +
    ∑ i, c i * (1 - ∑ j, A i j) * (z i) ^ 2
  rw [deficit]
  simp only [weightedSquare, mul_sub, Finset.sum_sub_distrib, balance]
  ring

end Capacity

/-- A mesh with `n + 2` cells has `n + 1` interior nodes, indexed starting at zero. -/
abbrev Interior (n : ℕ) := Fin (n + 1)

variable {n : ℕ}

def interiorNode (i : Interior n) : Node (n + 2) := i.castSucc.succ

@[simp] theorem interiorNode_ne_zero (i : Interior n) : interiorNode i ≠ 0 := by
  intro eq
  have val := congrArg Fin.val eq
  change i.val + 1 = 0 at val
  omega

@[simp] theorem interiorNode_ne_last (i : Interior n) : interiorNode i ≠ Fin.last (n + 2) := by
  intro eq
  have val := congrArg Fin.val eq
  change i.val + 1 = n + 2 at val
  have hi := i.isLt
  omega

def restrict (z : Node (n + 2) → ℝ) : Interior n → ℝ := fun i => z (interiorNode i)

/-- Extend a projected nodal row density by zero at the pinned nodes. -/
def zeroExtend (z : Interior n → ℝ) : Node (n + 2) → ℝ := Fin.cons 0 (Fin.snoc z 0)

@[simp] theorem zeroExtend_zero (z : Interior n → ℝ) : zeroExtend z 0 = 0 := by
  simp [zeroExtend]

@[simp] theorem zeroExtend_last (z : Interior n → ℝ) :
    zeroExtend z (Fin.last (n + 2)) = 0 := by
  rw [← Fin.succ_last]
  simp [zeroExtend]

@[simp] theorem zeroExtend_interior (z : Interior n → ℝ) (i : Interior n) :
    zeroExtend z (interiorNode i) = z i := by
  simp [zeroExtend, interiorNode]

private theorem sum_nodes (f : Node (n + 2) → ℝ) :
    ∑ i, f i = f 0 + (∑ i : Interior n, f (interiorNode i)) + f (Fin.last (n + 2)) := by
  rw [Fin.sum_univ_succ f, Fin.sum_univ_castSucc (fun i => f i.succ)]
  simp only [interiorNode, Fin.succ_last, add_assoc]

/-- A backward row only pairs with interior nodes when the primal vector vanishes at the ends. -/
theorem restrict_pairing (w z : Node (n + 2) → ℝ) (left : z 0 = 0)
    (right : z (Fin.last (n + 2)) = 0) :
    w ⬝ᵥ z = restrict w ⬝ᵥ restrict z := by
  unfold dotProduct
  rw [sum_nodes]
  simp [restrict, left, right]

/-- Restrict both the target rows and the source columns to the interior nodes. -/
def project (M : Matrix (Node (n + 2)) (Node (n + 2)) ℝ) : Matrix (Interior n) (Interior n) ℝ :=
  fun i j => M (interiorNode i) (interiorNode j)

theorem project_mulVec (M : Matrix (Node (n + 2)) (Node (n + 2)) ℝ) (z : Interior n → ℝ) :
    project M *ᵥ z = restrict (M *ᵥ zeroExtend z) := by
  funext i
  change (∑ j, M (interiorNode i) (interiorNode j) * z j) =
    ∑ j, M (interiorNode i) j * zeroExtend z j
  rw [sum_nodes]
  simp

def EndpointRows (M : Matrix (Node (n + 2)) (Node (n + 2)) ℝ) : Prop :=
  ∀ j, M 0 j = (if j = 0 then 1 else 0) ∧
    M (Fin.last (n + 2)) j = (if j = Fin.last (n + 2) then 1 else 0)

/-- Mass already at either pinned node has no contribution to the projected backward row. -/
theorem restrict_vecMul (M : Matrix (Node (n + 2)) (Node (n + 2)) ℝ) (w : Node (n + 2) → ℝ)
    (ends : EndpointRows M) :
    restrict (w ᵥ* M) = restrict w ᵥ* project M := by
  funext j
  change (∑ i, w i * M i (interiorNode j)) =
    ∑ i, w (interiorNode i) * M (interiorNode i) (interiorNode j)
  rw [sum_nodes, (ends (interiorNode j)).1, (ends (interiorNode j)).2]
  simp

theorem remap_endpointRows (old new : Mesh) :
    EndpointRows (remapMatrix (cells := n + 2) old new) := by
  intro j
  cases old <;> cases new <;> constructor <;>
    simp (config := {autoUnfold := true}) only [remapMatrix, Fin.val_zero, Fin.val_last,
      Nat.lt_irrefl, false_and, and_false, dite_false]

theorem secant_endpointRows (mesh : Mesh) (nonlinearity s : ℝ) (rounded ideal : Node (n + 2) → ℝ) :
    EndpointRows (secantMatrix mesh.faces nonlinearity s rounded ideal) := by
  intro j
  constructor <;>
    simp [secantMatrix, Mesh.faces] <;> rfl

private def prev {cells : ℕ} (i : Node cells) : Node cells :=
  ⟨i.val - 1, by have := i.isLt; omega⟩

private def next {cells : ℕ} (i : Node cells) (hi : i.val < cells) : Node cells :=
  ⟨i.val + 1, by omega⟩

private def reverseLeft {cells : ℕ} (i : Node cells) : ℝ :=
  if i.val = 1 then 1 / 4 else 1 / 3

private theorem forward_row {cells : ℕ} (i j : Node cells) (hi : 0 < i.val ∧ i.val < cells) :
    remapMatrix .uniform .shifted i j =
      (if j = i then (2 / 3 : ℝ) else 0) + (if j = next i hi.2 then (1 / 3 : ℝ) else 0) := by
  let u := Mesh.uniform.coordinate (cells := cells)
  let x := Mesh.shifted.coordinate (cells := cells)
  have ratio : (x i - u i) / (u (next i hi.2) - u i) = 1 / 3 := by
    have hc : (cells : ℝ) ≠ 0 := by exact_mod_cast (show cells ≠ 0 by omega)
    simp [u, x, Mesh.coordinate, Mesh.tick, hi, next]
    field_simp [hc]
    ring
  simp (config := {autoUnfold := true}) only [remapMatrix, hi.1, hi.2, and_self, dite_true]
  change (if j = i then 1 - (x i - u i) / (u (next i hi.2) - u i) else 0) +
    (if j = next i hi.2 then (x i - u i) / (u (next i hi.2) - u i) else 0) = _
  rw [ratio]
  norm_num

private theorem reverse_row {cells : ℕ} (i j : Node cells) (hi : 0 < i.val ∧ i.val < cells) :
    remapMatrix .shifted .uniform i j =
      (if j = prev i then reverseLeft i else 0) + (if j = i then 1 - reverseLeft i else 0) := by
  let u := Mesh.uniform.coordinate (cells := cells)
  let x := Mesh.shifted.coordinate (cells := cells)
  have ratio : (u i - x (prev i)) / (x i - x (prev i)) = 1 - reverseLeft i := by
    have hc : (cells : ℝ) ≠ 0 := by exact_mod_cast (show cells ≠ 0 by omega)
    have one_le : 1 ≤ i.val := by omega
    by_cases first : i.val = 1
    · have count : 1 < cells := by omega
      simp [u, x, Mesh.coordinate, Mesh.tick, prev, reverseLeft, first, count]
      field_simp [hc]
      ring
    · have prev_inside : 0 < i.val - 1 ∧ i.val - 1 < cells := by omega
      simp [u, x, Mesh.coordinate, Mesh.tick, hi, prev, reverseLeft, first, prev_inside,
        Nat.cast_sub one_le]
      field_simp [hc]
      ring
  let cell : Fin cells := ⟨i.val - 1, by omega⟩
  have si : cell.succ = i := by
    apply Fin.ext
    change i.val - 1 + 1 = i.val
    omega
  simp (config := {autoUnfold := true}) only [remapMatrix, hi.1, hi.2, and_self, dite_true]
  change (if j = prev i then 1 - (u i - x (prev i)) / (x cell.succ - x (prev i)) else 0) +
    (if j = cell.succ then (u i - x (prev i)) / (x cell.succ - x (prev i)) else 0) = _
  rw [si, ratio]
  split_ifs <;> ring

def forward (n : ℕ) : Matrix (Interior n) (Interior n) ℝ :=
  project (remapMatrix .uniform .shifted)

def reverse (n : ℕ) : Matrix (Interior n) (Interior n) ℝ :=
  project (remapMatrix .shifted .uniform)

def capacity (mesh : Mesh) (i : Interior n) : ℝ :=
  if mesh = .uniform ∧ i = 0 then 8 / 9 else 1

theorem capacity_pos (mesh : Mesh) (i : Interior n) : 0 < capacity mesh i := by
  unfold capacity
  split <;> norm_num

private theorem inside (i : Interior n) :
    0 < (interiorNode i).val ∧ (interiorNode i).val < n + 2 := by
  have hi := i.isLt
  change 0 < i.val + 1 ∧ i.val + 1 < n + 2
  omega

def reverseWeight (i : Interior n) : ℝ := if i = 0 then 1 / 4 else 1 / 3

private theorem reverseLeft_interior (i : Interior n) : reverseLeft (interiorNode i) = reverseWeight i := by
  have first : (interiorNode i).val = 1 ↔ i = 0 := by
    constructor
    · intro eq
      apply Fin.ext
      change i.val = 0
      change i.val + 1 = 1 at eq
      omega
    · rintro rfl
      rfl
  simp only [reverseLeft, reverseWeight, first]

theorem forward_entry (i j : Interior n) : forward n i j =
    (if j = i then 2 / 3 else 0) + (if j.val = i.val + 1 then 1 / 3 else 0) := by
  unfold forward project
  rw [forward_row _ _ (inside i)]
  simp [Fin.ext_iff, interiorNode, next]

theorem reverse_entry (i j : Interior n) : reverse n i j =
    (if j.val + 1 = i.val then reverseWeight i else 0) + (if j = i then 1 - reverseWeight i else 0) := by
  unfold reverse project
  rw [reverse_row _ _ (inside i), reverseLeft_interior]
  simp [Fin.ext_iff, interiorNode, prev]

/-- Capacity transposition for the actual interior overlap restrictions. -/
theorem overlap_capacity (i j : Interior n) :
    capacity .shifted i * forward n i j = capacity .uniform j * reverse n j i := by
  rw [forward_entry, reverse_entry]
  have adj : j.val = i.val + 1 ↔ i.val + 1 = j.val := eq_comm
  simp only [← adj, capacity, reduceCtorEq, false_and, if_false, true_and, one_mul]
  by_cases same : i = j
  · subst j
    by_cases first : i = 0 <;> norm_num [reverseWeight, first]
  · by_cases next : j.val = i.val + 1
    · have nonfirst : j ≠ 0 := by
        intro eq
        subst j
        simp at next
      norm_num [reverseWeight, same, Ne.symm same, next, nonfirst]
    · simp [same, Ne.symm same, next]

theorem forward_density (w : Interior n → ℝ) :
    rowDensity (capacity .uniform) (w ᵥ* forward n) =
      reverse n *ᵥ rowDensity (capacity .shifted) w :=
  density_vecMul _ _ _ _ _ (fun i => (capacity_pos _ i).ne') (fun i => (capacity_pos _ i).ne')
    overlap_capacity

theorem reverse_density (w : Interior n → ℝ) :
    rowDensity (capacity .shifted) (w ᵥ* reverse n) =
      forward n *ᵥ rowDensity (capacity .uniform) w :=
  density_vecMul _ _ _ _ _ (fun i => (capacity_pos _ i).ne') (fun i => (capacity_pos _ i).ne')
    (fun i j => (overlap_capacity j i).symm)

private theorem forward_full_action (z : Node (n + 2) → ℝ) (i : Interior n) :
    (remapMatrix .uniform .shifted *ᵥ z) (interiorNode i) =
      (2 / 3) * z (interiorNode i) + (1 / 3) * z i.succ.succ := by
  change (∑ j, remapMatrix .uniform .shifted (interiorNode i) j * z j) = _
  have adjacent : next (interiorNode i) (inside i).2 = i.succ.succ := rfl
  simp_rw [forward_row _ _ (inside i), adjacent]
  simp [add_mul, Finset.sum_add_distrib, ite_mul]

private theorem reverse_full_action (z : Node (n + 2) → ℝ) (i : Interior n) :
    (remapMatrix .shifted .uniform *ᵥ z) (interiorNode i) =
      reverseWeight i * z i.castSucc.castSucc + (1 - reverseWeight i) * z (interiorNode i) := by
  change (∑ j, remapMatrix .shifted .uniform (interiorNode i) j * z j) = _
  have adjacent : prev (interiorNode i) = i.castSucc.castSucc := rfl
  simp_rw [reverse_row _ _ (inside i), adjacent, reverseLeft_interior]
  simp [add_mul, Finset.sum_add_distrib, ite_mul]

private theorem project_deficit (M : Matrix (Node (n + 2)) (Node (n + 2)) ℝ)
    (stochastic : RowStochastic M) (i : Interior n) :
    1 - (∑ j, project M i j) = M (interiorNode i) 0 + M (interiorNode i) (Fin.last (n + 2)) := by
  have rows := stochastic.2 (interiorNode i)
  rw [sum_nodes] at rows
  change 1 - (∑ j, M (interiorNode i) (interiorNode j)) = _
  linarith only [rows]

theorem forward_deficit (i : Interior n) :
    1 - (∑ j, forward n i j) = if i = Fin.last n then 1 / 3 else 0 := by
  rw [forward, project_deficit _ (remapMatrix_stochastic _ _),
    forward_row _ 0 (inside i), forward_row _ (Fin.last (n + 2)) (inside i)]
  have left : (0 : Node (n + 2)) ≠ next (interiorNode i) (inside i).2 := by
    intro eq
    have val := congrArg Fin.val eq
    change 0 = i.val + 1 + 1 at val
    omega
  have last : (Fin.last (n + 2) = next (interiorNode i) (inside i).2) ↔ i = Fin.last n := by
    constructor
    · intro eq
      have val := congrArg Fin.val eq
      change n + 2 = i.val + 1 + 1 at val
      apply Fin.ext
      change i.val = n
      omega
    · rintro rfl
      rfl
  simp [Ne.symm (interiorNode_ne_zero i), Ne.symm (interiorNode_ne_last i), left, last]

theorem reverse_deficit (i : Interior n) :
    1 - (∑ j, reverse n i j) = if i = 0 then 1 / 4 else 0 := by
  rw [reverse, project_deficit _ (remapMatrix_stochastic _ _),
    reverse_row _ 0 (inside i), reverse_row _ (Fin.last (n + 2)) (inside i), reverseLeft_interior]
  have left : ((0 : Node (n + 2)) = prev (interiorNode i)) ↔ i = 0 := by
    constructor
    · intro eq
      have val := congrArg Fin.val eq
      apply Fin.ext
      exact val.symm
    · rintro rfl
      rfl
  have right : Fin.last (n + 2) ≠ prev (interiorNode i) := by
    intro eq
    have val := congrArg Fin.val eq
    change n + 2 = i.val at val
    have hi := i.isLt
    omega
  simp only [left, right, Ne.symm (interiorNode_ne_zero i), Ne.symm (interiorNode_ne_last i),
    if_false, add_zero, reverseWeight]
  split_ifs <;> rfl

/-- The edge indexed by `i` joins full nodes `i` and `i + 1`. -/
def difference (z : Node (n + 2) → ℝ) (i : Fin (n + 2)) : ℝ := z i.succ - z i.castSucc

def edgeSquareSum (z : Interior n → ℝ) : ℝ := ∑ i, (difference (zeroExtend z) i) ^ 2

def interiorEdgeSquareSum (z : Interior n → ℝ) : ℝ :=
  ∑ i : Fin n, (difference (zeroExtend z) i.succ.castSucc) ^ 2

@[simp] theorem difference_zero (z : Interior n → ℝ) :
    difference (zeroExtend z) 0 = z 0 := by
  change zeroExtend z (interiorNode 0) - zeroExtend z 0 = _
  simp

@[simp] theorem difference_last (z : Interior n → ℝ) :
    difference (zeroExtend z) (Fin.last (n + 1)) = -z (Fin.last n) := by
  change zeroExtend z (Fin.last (n + 2)) - zeroExtend z (interiorNode (Fin.last n)) = _
  simp

private theorem zeroExtend_square (z : Interior n → ℝ) :
    zeroExtend (square z) = square (zeroExtend z) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [square]
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Fin.succ_last]
      simp [square]
    · change zeroExtend (square z) (interiorNode k) = square (zeroExtend z) (interiorNode k)
      simp [square]

theorem forward_variance (z : Interior n → ℝ) (i : Interior n) :
    rowVariance (forward n) z i = (2 / 9) * (difference (zeroExtend z) i.succ) ^ 2 := by
  change (project (remapMatrix .uniform .shifted) *ᵥ square z) i -
    (project (remapMatrix .uniform .shifted) *ᵥ z) i ^ 2 = _
  rw [project_mulVec, project_mulVec, zeroExtend_square]
  simp only [restrict, forward_full_action, square, difference, Fin.castSucc_succ]
  unfold interiorNode
  ring

theorem reverse_variance (z : Interior n → ℝ) (i : Interior n) :
    rowVariance (reverse n) z i =
      reverseWeight i * (1 - reverseWeight i) * (difference (zeroExtend z) i.castSucc) ^ 2 := by
  change (project (remapMatrix .shifted .uniform) *ᵥ square z) i -
    (project (remapMatrix .shifted .uniform) *ᵥ z) i ^ 2 = _
  rw [project_mulVec, project_mulVec, zeroExtend_square]
  simp only [restrict, reverse_full_action, square, difference]
  unfold interiorNode
  ring

theorem first_reverse_variance (z : Interior n → ℝ) :
    rowVariance (reverse n) z 0 = (3 / 16) * (z 0) ^ 2 := by
  rw [reverse_variance]
  change reverseWeight (0 : Interior n) * (1 - reverseWeight (0 : Interior n)) *
    (difference (zeroExtend z) 0) ^ 2 = _
  norm_num [reverseWeight]

private theorem forward_boundary_loss (z : Interior n → ℝ) :
    (∑ i, capacity .shifted i * (1 - ∑ j, forward n i j) * (z i) ^ 2) =
      (1 / 3) * (z (Fin.last n)) ^ 2 := by
  simp [forward_deficit, capacity, ite_mul]

private theorem reverse_boundary_loss (z : Interior n → ℝ) :
    (∑ i, capacity .uniform i * (1 - ∑ j, reverse n i j) * (z i) ^ 2) =
      (2 / 9) * (z 0) ^ 2 := by
  have term (i : Interior n) :
      capacity .uniform i * (1 - ∑ j, reverse n i j) * (z i) ^ 2 =
        if i = 0 then (2 / 9) * (z 0) ^ 2 else 0 := by
    rw [reverse_deficit]
    by_cases first : i = 0
    · subst i
      norm_num [capacity]
    · simp [first]
  simp_rw [term]
  simp

/-- A shifted row loses the first reverse variance, the interior differences, and the last
forward endpoint transition. -/
theorem forward_energy (w : Interior n → ℝ) :
    let z := rowDensity (capacity .shifted) w
    energy (capacity .shifted) w - energy (capacity .uniform) (w ᵥ* forward n) =
      (1 / 6) * (z 0) ^ 2 + (2 / 9) * interiorEdgeSquareSum z + (1 / 3) * (z (Fin.last n)) ^ 2 := by
  dsimp only
  let z := rowDensity (capacity .shifted) w
  rw [capacity_energy_ledger (forward n) (reverse n) _ _ _
    (fun i => (capacity_pos _ i).ne') (fun i => (capacity_pos _ i).ne') overlap_capacity]
  change (∑ j, capacity .uniform j * rowVariance (reverse n) z j) +
    (∑ i, capacity .shifted i * (1 - ∑ j, forward n i j) * (z i) ^ 2) = _
  rw [forward_boundary_loss, Fin.sum_univ_succ, first_reverse_variance]
  have regular (j : Fin n) :
      capacity .uniform j.succ * rowVariance (reverse n) z j.succ =
        (2 / 9) * (difference (zeroExtend z) j.succ.castSucc) ^ 2 := by
    rw [reverse_variance]
    norm_num [capacity, reverseWeight, Fin.succ_ne_zero, mul_assoc]
  simp_rw [regular]
  simp only [capacity, true_and, if_true, interiorEdgeSquareSum, Finset.mul_sum]
  ring

/-- A uniform row loses `2 / 9` times the square of every edge difference against zero endpoints. -/
theorem reverse_energy (w : Interior n → ℝ) :
    let z := rowDensity (capacity .uniform) w
    energy (capacity .uniform) w - energy (capacity .shifted) (w ᵥ* reverse n) =
      (2 / 9) * edgeSquareSum z := by
  dsimp only
  let z := rowDensity (capacity .uniform) w
  rw [capacity_energy_ledger (reverse n) (forward n) _ _ _
    (fun i => (capacity_pos _ i).ne') (fun i => (capacity_pos _ i).ne')
    (fun i j => (overlap_capacity j i).symm)]
  change (∑ j, capacity .shifted j * rowVariance (forward n) z j) +
    (∑ i, capacity .uniform i * (1 - ∑ j, reverse n i j) * (z i) ^ 2) =
    (2 / 9) * edgeSquareSum z
  rw [reverse_boundary_loss, edgeSquareSum,
    Fin.sum_univ_succ (fun j => (difference (zeroExtend z) j) ^ 2)]
  simp only [forward_variance, capacity, reduceCtorEq, false_and, if_false, one_mul,
    difference_zero, mul_add, Finset.mul_sum]
  ring

private theorem forward_project_action (z : Interior n → ℝ) (i : Interior n) :
    (forward n *ᵥ z) i = z i + (1 / 3) * difference (zeroExtend z) i.succ := by
  rw [forward, project_mulVec]
  simp only [restrict, forward_full_action, difference, Fin.castSucc_succ]
  change (2 / 3) * zeroExtend z (interiorNode i) + (1 / 3) * zeroExtend z i.succ.succ =
    z i + (1 / 3) * (zeroExtend z i.succ.succ - zeroExtend z (interiorNode i))
  rw [zeroExtend_interior]
  ring

private theorem reverse_project_action (z : Interior n → ℝ) (i : Interior n) :
    (reverse n *ᵥ z) i = z i + -(reverseWeight i * difference (zeroExtend z) i.castSucc) := by
  rw [reverse, project_mulVec]
  simp only [restrict, reverse_full_action, difference]
  change reverseWeight i * zeroExtend z i.castSucc.castSucc +
    (1 - reverseWeight i) * zeroExtend z (interiorNode i) =
    z i + -(reverseWeight i * (zeroExtend z (interiorNode i) - zeroExtend z i.castSucc.castSucc))
  rw [zeroExtend_interior]
  ring

private theorem edge_change (y z k : Interior n → ℝ) (changed : ∀ j, y j = z j + k j)
    (i : Fin (n + 2)) :
    difference (zeroExtend y) i =
      difference (zeroExtend z) i + Fin.snoc (α := fun _ => ℝ) k 0 i - Fin.cons (α := fun _ => ℝ) 0 k i := by
  have right (x : Interior n → ℝ) : zeroExtend x i.succ = Fin.snoc (α := fun _ => ℝ) x 0 i := by
    simp [zeroExtend]
  have left (x : Interior n → ℝ) : zeroExtend x i.castSucc = Fin.cons (α := fun _ => ℝ) 0 x i := by
    rw [zeroExtend, Fin.cons_snoc_eq_snoc_cons, Fin.snoc_castSucc]
  have combineRight : Fin.snoc (α := fun _ => ℝ) y 0 i = Fin.snoc (α := fun _ => ℝ) z 0 i + Fin.snoc (α := fun _ => ℝ) k 0 i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simpa using changed j
  have combineLeft : Fin.cons (α := fun _ => ℝ) 0 y i = Fin.cons (α := fun _ => ℝ) 0 z i + Fin.cons (α := fun _ => ℝ) 0 k i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using changed j
  simp only [difference, right, left, combineRight, combineLeft]
  ring

/-- The forward stencil moves one third of each interior right-edge difference leftward. -/
theorem forward_difference (z : Interior n → ℝ) (i : Fin (n + 2)) :
    difference (zeroExtend (forward n *ᵥ z)) i =
      Fin.cons (α := fun _ => ℝ) 1 (fun _ : Interior n => (2 / 3 : ℝ)) i * difference (zeroExtend z) i +
      Fin.snoc (α := fun _ => ℝ) (fun j : Interior n => (1 / 3 : ℝ) * difference (zeroExtend z) j.succ) 0 i := by
  rw [edge_change _ _ _ (forward_project_action z)]
  let d := difference (zeroExtend z)
  let k : Interior n → ℝ := fun j => (1 / 3) * d j.succ
  change d i + Fin.snoc (α := fun _ => ℝ) k 0 i - Fin.cons (α := fun _ => ℝ) 0 k i =
    Fin.cons (α := fun _ => ℝ) 1 (fun _ : Interior n => (2 / 3 : ℝ)) i * d i + Fin.snoc (α := fun _ => ℝ) k 0 i
  have stay : d i - Fin.cons (α := fun _ => ℝ) 0 k i = Fin.cons (α := fun _ => ℝ) 1 (fun _ : Interior n => (2 / 3 : ℝ)) i * d i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.cons_succ, k]
      ring
  linarith only [stay]

/-- The reverse stencil moves each left-edge difference rightward, using one quarter at
the first node and one third elsewhere. -/
theorem reverse_difference (z : Interior n → ℝ) (i : Fin (n + 2)) :
    difference (zeroExtend (reverse n *ᵥ z)) i =
      Fin.snoc (α := fun _ => ℝ) (fun j : Interior n => 1 - reverseWeight j) 1 i * difference (zeroExtend z) i +
      Fin.cons (α := fun _ => ℝ) 0 (fun j : Interior n => reverseWeight j * difference (zeroExtend z) j.castSucc) i := by
  rw [edge_change _ _ _ (reverse_project_action z)]
  let d := difference (zeroExtend z)
  let k : Interior n → ℝ := fun j => reverseWeight j * d j.castSucc
  change d i + Fin.snoc (α := fun _ => ℝ) (fun j => -k j) 0 i - Fin.cons (α := fun _ => ℝ) 0 (fun j => -k j) i =
    Fin.snoc (α := fun _ => ℝ) (fun j : Interior n => 1 - reverseWeight j) 1 i * d i + Fin.cons (α := fun _ => ℝ) 0 k i
  have stay : d i + Fin.snoc (α := fun _ => ℝ) (fun j => -k j) 0 i =
      Fin.snoc (α := fun _ => ℝ) (fun j : Interior n => 1 - reverseWeight j) 1 i * d i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.snoc_castSucc, k]
      ring
  have move : Fin.cons (α := fun _ => ℝ) 0 (fun j => -k j) i = -Fin.cons (α := fun _ => ℝ) 0 k i := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  linarith only [stay, move]

/-- Total variation after extending the projected row density by two zero endpoints. -/
def variation (z : Interior n → ℝ) : ℝ := ∑ i, |difference (zeroExtend z) i|

private theorem variation_le_split (d p q : Fin (n + 2) → ℝ) (action : ∀ i, d i = p i + q i) :
    (∑ i, |d i|) ≤ (∑ i, |p i|) + ∑ i, |q i| := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [action]; exact abs_add_le _ _

theorem forward_variation (z : Interior n → ℝ) :
    variation (forward n *ᵥ z) ≤ variation z := by
  unfold variation
  let d := difference (zeroExtend z)
  let p : Fin (n + 2) → ℝ := fun i => Fin.cons (α := fun _ => ℝ) 1 (fun _ : Interior n => (2 / 3 : ℝ)) i * d i
  let q : Fin (n + 2) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun j => (1 / 3) * d j.succ) 0
  refine (variation_le_split _ p q (forward_difference z)).trans_eq ?_
  change (∑ i, |p i|) + (∑ i, |q i|) = ∑ i, |d i|
  rw [Fin.sum_univ_succ (fun i => |p i|), Fin.sum_univ_castSucc (fun i => |q i|),
    Fin.sum_univ_succ (fun i => |d i|)]
  simp only [p, q, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last, one_mul, abs_zero,
    add_zero, abs_mul]
  have stay : |(2 / 3 : ℝ)| = 2 / 3 := abs_of_nonneg (by norm_num)
  have move : |(1 / 3 : ℝ)| = 1 / 3 := abs_of_nonneg (by norm_num)
  rw [stay, move, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem reverse_variation (z : Interior n → ℝ) :
    variation (reverse n *ᵥ z) ≤ variation z := by
  unfold variation
  let d := difference (zeroExtend z)
  let p : Fin (n + 2) → ℝ := fun i =>
    Fin.snoc (α := fun _ => ℝ) (fun j : Interior n => 1 - reverseWeight j) 1 i * d i
  let q : Fin (n + 2) → ℝ := Fin.cons (α := fun _ => ℝ) 0 (fun j => reverseWeight j * d j.castSucc)
  refine (variation_le_split _ p q (reverse_difference z)).trans_eq ?_
  change (∑ i, |p i|) + (∑ i, |q i|) = ∑ i, |d i|
  rw [Fin.sum_univ_castSucc (fun i => |p i|), Fin.sum_univ_succ (fun i => |q i|),
    Fin.sum_univ_castSucc (fun i => |d i|)]
  simp only [p, q, Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ, one_mul, abs_zero,
    zero_add, abs_mul]
  have stay (j : Interior n) : |1 - reverseWeight j| = 1 - reverseWeight j := by
    apply abs_of_nonneg
    unfold reverseWeight
    split <;> norm_num
  have move (j : Interior n) : |reverseWeight j| = reverseWeight j := by
    apply abs_of_nonneg
    unfold reverseWeight
    split <;> norm_num
  simp_rw [stay, move]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem forward_adjoint_variation (w : Interior n → ℝ) :
    variation (rowDensity (capacity .uniform) (w ᵥ* forward n)) ≤
      variation (rowDensity (capacity .shifted) w) := by
  rw [forward_density]
  exact reverse_variation _

theorem reverse_adjoint_variation (w : Interior n → ℝ) :
    variation (rowDensity (capacity .shifted) (w ᵥ* reverse n)) ≤
      variation (rowDensity (capacity .uniform) w) := by
  rw [reverse_density]
  exact forward_variation _

section Pair

variable {ι : Type*} [Fintype ι]

private theorem capacity_product (A B : Matrix ι ι ℝ) (c d : ι → ℝ)
    (adjoint : ∀ i j, c i * A i j = d j * B j i) (i j : ι) :
    c i * (A * B) i j = c j * (A * B) j i := by
  simp only [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_assoc, ← mul_assoc, adjoint i k, adjoint j k]
  ring

/-- The interior uniform-to-uniform pair. -/
def uniformPair (n : ℕ) : Matrix (Interior n) (Interior n) ℝ := reverse n * forward n

/-- The interior shifted-to-shifted pair. -/
def shiftedPair (n : ℕ) : Matrix (Interior n) (Interior n) ℝ := forward n * reverse n

theorem uniform_pair_capacity (i j : Interior n) :
    capacity .uniform i * uniformPair n i j = capacity .uniform j * uniformPair n j i :=
  capacity_product _ _ _ _ (fun i j => (overlap_capacity j i).symm) i j

theorem shifted_pair_capacity (i j : Interior n) :
    capacity .shifted i * shiftedPair n i j = capacity .shifted j * shiftedPair n j i :=
  capacity_product _ _ _ _ overlap_capacity i j

private theorem edgeSquareSum_split (z : Interior n → ℝ) :
    edgeSquareSum z = (z 0) ^ 2 + interiorEdgeSquareSum z + (z (Fin.last n)) ^ 2 := by
  rw [edgeSquareSum,
    Fin.sum_univ_succ (fun j => (difference (zeroExtend z) j) ^ 2),
    Fin.sum_univ_castSucc (fun j : Interior n => (difference (zeroExtend z) j.succ) ^ 2)]
  simp [interiorEdgeSquareSum, add_assoc]

private def shiftedLoss (z : Interior n → ℝ) : ℝ :=
  (1 / 6) * (z 0) ^ 2 + (2 / 9) * interiorEdgeSquareSum z + (1 / 3) * (z (Fin.last n)) ^ 2

/-- A lower bound on the second energy loss in the uniform pair, obtained edge by edge. -/
private theorem uniform_second_loss (z : Interior n → ℝ) :
    (2 / 81) * edgeSquareSum z ≤ shiftedLoss (forward n *ᵥ z) := by
  let y := forward n *ᵥ z
  let d := difference (zeroExtend z)
  let e := difference (zeroExtend y)
  have edge (i : Interior n) :
      (if i = 0 then (2 / 81 : ℝ) else 4 / 81) * (d i.castSucc) ^ 2 -
        (2 / 81) * (d i.succ) ^ 2 ≤
      (if i = 0 then (1 / 6 : ℝ) else 2 / 9) * (e i.castSucc) ^ 2 := by
    have avg :
        e i.castSucc = (if i = 0 then (1 : ℝ) else 2 / 3) * d i.castSucc + (1 / 3) * d i.succ := by
      change difference (zeroExtend y) i.castSucc = _
      rw [forward_difference, Fin.snoc_castSucc]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [d]
      · simp [d, Fin.castSucc_succ]
    rw [avg]
    by_cases first : i = 0
    · simp only [if_pos first, one_mul]
      nlinarith only [sq_nonneg (d i.castSucc + (2 / 3) * d i.succ),
        sq_nonneg (d i.castSucc), sq_nonneg (d i.succ)]
    · simp only [if_neg first]
      nlinarith only [sq_nonneg (d i.castSucc + d i.succ)]
  have summed := Finset.sum_le_sum (s := Finset.univ) fun i _ => edge i
  rw [Finset.sum_sub_distrib,
    Fin.sum_univ_succ
      (fun i : Interior n => (if i = 0 then (2 / 81 : ℝ) else 4 / 81) * (d i.castSucc) ^ 2),
    Fin.sum_univ_succ
      (fun i : Interior n => (if i = 0 then (1 / 6 : ℝ) else 2 / 9) * (e i.castSucc) ^ 2)] at summed
  simp only [Fin.succ_ne_zero, if_false, ← Finset.mul_sum] at summed
  have edgeTail : (∑ i : Interior n, (d i.succ) ^ 2) =
      interiorEdgeSquareSum z + (d (Fin.last (n + 1))) ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    simp [d, interiorEdgeSquareSum, Fin.castSucc_succ]
  have last : e (Fin.last (n + 1)) = (2 / 3) * d (Fin.last (n + 1)) := by
    change difference (zeroExtend y) (Fin.last (n + 1)) = _
    rw [forward_difference, ← Fin.succ_last]
    simp [d]
  have lastLoss : (4 / 81) * (d (Fin.last (n + 1))) ^ 2 ≤
      (1 / 3) * (e (Fin.last (n + 1))) ^ 2 := by
    rw [last]
    nlinarith only [sq_nonneg (d (Fin.last (n + 1)))]
  rw [edgeTail] at summed
  change (2 / 81) * (d 0) ^ 2 + (4 / 81) * interiorEdgeSquareSum z -
      (2 / 81) * (interiorEdgeSquareSum z + (d (Fin.last (n + 1))) ^ 2) ≤
    (1 / 6) * (e 0) ^ 2 + (2 / 9) * interiorEdgeSquareSum y at summed
  rw [edgeSquareSum_split, shiftedLoss]
  change (2 / 81) * ((z 0) ^ 2 + interiorEdgeSquareSum z + (z (Fin.last n)) ^ 2) ≤
    (1 / 6) * (y 0) ^ 2 + (2 / 9) * interiorEdgeSquareSum y + (1 / 3) * (y (Fin.last n)) ^ 2
  simp only [d, e, difference_zero, difference_last, neg_sq] at summed lastLoss
  linarith only [summed, lastLoss]

theorem uniform_pair_energy (w : Interior n → ℝ) :
    let z := rowDensity (capacity .uniform) w
    (20 / 81) * edgeSquareSum z ≤
      energy (capacity .uniform) w - energy (capacity .uniform) (w ᵥ* uniformPair n) := by
  dsimp only
  rw [uniformPair, ← Matrix.vecMul_vecMul]
  have first := reverse_energy w
  have second := forward_energy (w ᵥ* reverse n)
  dsimp only at first second
  change energy (capacity .shifted) (w ᵥ* reverse n) -
    energy (capacity .uniform) ((w ᵥ* reverse n) ᵥ* forward n) =
      shiftedLoss (rowDensity (capacity .shifted) (w ᵥ* reverse n)) at second
  rw [reverse_density] at second
  linarith only [first, second, uniform_second_loss (rowDensity (capacity .uniform) w)]

theorem shifted_pair_energy (w : Interior n → ℝ) :
    let z := rowDensity (capacity .shifted) w
    (5 / 27) * edgeSquareSum z ≤
      energy (capacity .shifted) w - energy (capacity .shifted) (w ᵥ* shiftedPair n) := by
  dsimp only
  let z := rowDensity (capacity .shifted) w
  let y := reverse n *ᵥ z
  rw [shiftedPair, ← Matrix.vecMul_vecMul, edgeSquareSum_split]
  have first := forward_energy w
  have second := reverse_energy (w ᵥ* forward n)
  dsimp only at first second
  rw [forward_density, edgeSquareSum_split] at second
  have firstEdge : y 0 = (3 / 4) * z 0 := by
    change (reverse n *ᵥ z) 0 = _
    rw [reverse_project_action]
    change z 0 + -(reverseWeight (0 : Interior n) * difference (zeroExtend z) 0) = _
    norm_num [reverseWeight]
    ring
  change energy (capacity .uniform) (w ᵥ* forward n) -
    energy (capacity .shifted) ((w ᵥ* forward n) ᵥ* reverse n) =
      (2 / 9) * ((y 0) ^ 2 + interiorEdgeSquareSum y + (y (Fin.last n)) ^ 2) at second
  rw [firstEdge] at second
  have nonneg (x : Interior n → ℝ) : 0 ≤ interiorEdgeSquareSum x :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (5 / 27) * ((z 0) ^ 2 + interiorEdgeSquareSum z + (z (Fin.last n)) ^ 2) ≤ _
  nlinarith only [first, second, nonneg z, nonneg y,
    sq_nonneg (z 0), sq_nonneg (z (Fin.last n)), sq_nonneg (y (Fin.last n))]

end Pair

end
end Navier.MeanDensityTransport.OverlapAdjoint
