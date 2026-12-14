import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact row closure on a feasible family, and signed defect transport in chronological order. -/

namespace Navier.Endpoint.JointGuard

section RowClosure

variable {State Record : Type*} [AddCommGroup State] [Module ℝ State]
  [AddCommGroup Record] [Module ℝ Record]

/-- The requested observation is constant on each feasible fiber of the retained observations. -/
def RowDeterminedOn (retained : State →ₗ[ℝ] Record) (row : State →ₗ[ℝ] ℝ)
    (feasible : Set State) : Prop :=
  ∀ ⦃x y⦄, x ∈ feasible → y ∈ feasible → retained x = retained y → row x = row y

theorem RowDeterminedOn.mono {retained : State →ₗ[ℝ] Record} {row : State →ₗ[ℝ] ℝ}
    {smaller larger : Set State} (determined : RowDeterminedOn retained row larger)
    (inside : smaller ⊆ larger) : RowDeterminedOn retained row smaller := by
  intro x y hx hy same
  exact determined (inside hx) (inside hy) same

/-- A feasible set admits an exact readout precisely on its attained records. -/
theorem row_determinedOn_iff_exists_readout (retained : State →ₗ[ℝ] Record)
    (row : State →ₗ[ℝ] ℝ) (feasible : Set State) :
    RowDeterminedOn retained row feasible ↔
      ∃ read : (retained '' feasible) → ℝ, ∀ x (hx : x ∈ feasible),
        row x = read ⟨retained x, ⟨x, hx, rfl⟩⟩ := by
  constructor
  · intro determined
    have preimage (z : (retained '' feasible)) : ∃ x, x ∈ feasible ∧ retained x = z := z.property
    refine ⟨fun z => row (Classical.choose (preimage z)), ?_⟩
    intro x hx
    let z : (retained '' feasible) := ⟨retained x, ⟨x, hx, rfl⟩⟩
    have picked := Classical.choose_spec (preimage z)
    exact determined hx picked.1 picked.2.symm
  · rintro ⟨read, agrees⟩ x y hx hy same
    rw [agrees x hx, agrees y hy]
    exact congrArg read (Subtype.ext same)

/-- The affine family `origin + tangent`. -/
def affineFamily (origin : State) (tangent : Submodule ℝ State) : Set State :=
  {x | x - origin ∈ tangent}

theorem affine_row_determined_iff (retained : State →ₗ[ℝ] Record) (row : State →ₗ[ℝ] ℝ)
    (origin : State) (tangent : Submodule ℝ State) :
    RowDeterminedOn retained row (affineFamily origin tangent) ↔
      ∀ v ∈ tangent, retained v = 0 → row v = 0 := by
  constructor
  · intro determined v hv hidden
    have base : origin ∈ affineFamily origin tangent := by
      change origin - origin ∈ tangent
      rw [sub_self]
      exact tangent.zero_mem
    have shifted : origin + v ∈ affineFamily origin tangent := by
      change origin + v - origin ∈ tangent
      simpa only [add_sub_cancel_left] using hv
    have same : row (origin + v) = row origin :=
      determined shifted base (by rw [map_add, hidden, add_zero])
    exact add_left_cancel (by simpa only [map_add, add_zero] using same)
  · intro vanishes x y hx hy same
    change x - origin ∈ tangent at hx
    change y - origin ∈ tangent at hy
    have difference : x - y ∈ tangent := by
      have identity : x - origin - (y - origin) = x - y := by abel
      simpa only [identity] using tangent.sub_mem hx hy
    have killed := vanishes (x - y) difference (by rw [map_sub, same, sub_self])
    exact sub_eq_zero.mp (by simpa only [map_sub] using killed)

/-- The linear readout on the image of the tangent space extends to the record space.
The base point determines the additive offset. -/
theorem affine_row_determined_iff_exists (retained : State →ₗ[ℝ] Record)
    (row : State →ₗ[ℝ] ℝ) (origin : State) (tangent : Submodule ℝ State) :
    RowDeterminedOn retained row (affineFamily origin tangent) ↔
      ∃ read : Record →ₗ[ℝ] ℝ, ∀ x ∈ affineFamily origin tangent,
        row x = read (retained x) + (row origin - read (retained origin)) := by
  constructor
  · intro determined
    have vanishes := (affine_row_determined_iff retained row origin tangent).mp determined
    let retainedTangent := retained.domRestrict tangent
    let rowTangent := row.domRestrict tangent
    have kernel : LinearMap.ker retainedTangent ≤ LinearMap.ker rowTangent := by
      intro v hv
      exact LinearMap.mem_ker.mpr (vanishes v v.property (LinearMap.mem_ker.mp hv))
    let onImage := ((LinearMap.ker retainedTangent).liftQ rowTangent kernel).comp
      retainedTangent.quotKerEquivRange.symm.toLinearMap
    obtain ⟨read, extension⟩ := onImage.exists_extend
    refine ⟨read, ?_⟩
    intro x hx
    let v : tangent := ⟨x - origin, hx⟩
    let observed : LinearMap.range retainedTangent :=
      ⟨retainedTangent v, LinearMap.mem_range_self _ _⟩
    have agrees := LinearMap.congr_fun extension observed
    change read (retained (x - origin)) = onImage observed at agrees
    have evaluated : onImage observed = row (x - origin) := by
      change (LinearMap.ker retainedTangent).liftQ rowTangent kernel
        (retainedTangent.quotKerEquivRange.symm ⟨retainedTangent v, _⟩) = rowTangent v
      rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
    simp only [evaluated, map_sub] at agrees
    calc
      row x = (row x - row origin) + row origin := by abel
      _ = (read (retained x) - read (retained origin)) + row origin := by rw [agrees]
      _ = _ := by abel
  · rintro ⟨read, agrees⟩ x y hx hy same
    rw [agrees x hx, agrees y hy, same]

/-- A scaled feasible difference in every hidden direction recovers affine-family necessity. -/
theorem row_determinedOn_iff_of_realized_directions (retained : State →ₗ[ℝ] Record)
    (row : State →ₗ[ℝ] ℝ) (origin : State) (tangent : Submodule ℝ State)
    (feasible : Set State) (inside : feasible ⊆ affineFamily origin tangent)
    (realized : ∀ v ∈ tangent, retained v = 0 → ∃ (x y : State) (scale : ℝ),
      x ∈ feasible ∧ y ∈ feasible ∧ scale ≠ 0 ∧ x - y = scale • v) :
    RowDeterminedOn retained row feasible ↔
      ∀ v ∈ tangent, retained v = 0 → row v = 0 := by
  constructor
  · intro determined v hv hidden
    obtain ⟨x, y, scale, hx, hy, nonzero, difference⟩ := realized v hv hidden
    have same : retained x = retained y := by
      apply sub_eq_zero.mp
      rw [← map_sub, difference, map_smul, hidden, smul_zero]
    have scaled : scale * row v = 0 := by
      simpa only [map_smul, smul_eq_mul, map_sub, determined hx hy same, sub_self] using
        (congrArg row difference).symm
    exact (mul_eq_zero.mp scaled).resolve_left nonzero
  · intro vanishes
    exact ((affine_row_determined_iff retained row origin tangent).mpr vanishes).mono inside

end RowClosure

section Chronology

variable {State : ℕ → Type*} [∀ j, AddCommGroup (State j)] [∀ j, Module ℝ (State j)]

/-- Each defect lives in the target state space of its transition and is paired with the row
immediately after that transition. -/
theorem chronological_defect_identity
    (transition : ∀ j, State j →ₗ[ℝ] State (j + 1))
    (error : ∀ j, State j) (defect : ∀ j, State (j + 1))
    (adjoint : ∀ j, State j →ₗ[ℝ] ℝ) {n : ℕ}
    (forward : ∀ j < n, error (j + 1) = transition j (error j) + defect j)
    (backward : ∀ j < n, adjoint j = (adjoint (j + 1)).comp (transition j)) :
    adjoint n (error n) = adjoint 0 (error 0) + ∑ j ∈ Finset.range n, adjoint (j + 1) (defect j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc,
      ← ih (fun j hj => forward j (Nat.lt_succ_of_lt hj))
        (fun j hj => backward j (Nat.lt_succ_of_lt hj)),
      forward n (Nat.lt_succ_self n), map_add, backward n (Nat.lt_succ_self n), LinearMap.comp_apply]

/-- Signed bounds on the pairings accumulate as signed bounds on the terminal error. -/
theorem chronological_defect_bounds
    (transition : ∀ j, State j →ₗ[ℝ] State (j + 1))
    (error : ∀ j, State j) (defect : ∀ j, State (j + 1))
    (adjoint : ∀ j, State j →ₗ[ℝ] ℝ) {n : ℕ}
    (forward : ∀ j < n, error (j + 1) = transition j (error j) + defect j)
    (backward : ∀ j < n, adjoint j = (adjoint (j + 1)).comp (transition j))
    {initialLower initialUpper : ℝ} {lower upper : ℕ → ℝ}
    (initialBound : initialLower ≤ adjoint 0 (error 0) ∧ adjoint 0 (error 0) ≤ initialUpper)
    (defectBound : ∀ j < n, lower j ≤ adjoint (j + 1) (defect j) ∧
      adjoint (j + 1) (defect j) ≤ upper j) :
    initialLower + ∑ j ∈ Finset.range n, lower j ≤ adjoint n (error n) ∧
      adjoint n (error n) ≤ initialUpper + ∑ j ∈ Finset.range n, upper j := by
  rw [chronological_defect_identity transition error defect adjoint forward backward]
  exact ⟨add_le_add initialBound.1 (Finset.sum_le_sum fun j hj => (defectBound j
    (Finset.mem_range.mp hj)).1), add_le_add initialBound.2 (Finset.sum_le_sum fun j hj =>
      (defectBound j (Finset.mem_range.mp hj)).2)⟩

end Chronology

section FourCellRemap

noncomputable section

/-- Average the first and third cells and the second and fourth cells of an equal-volume grid. -/
def fourCellMix : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![(x 0 + x 2) / 2, (x 1 + x 3) / 2, (x 0 + x 2) / 2, (x 1 + x 3) / 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp <;> ring

/-- Inventory and the two retained guard coordinates. -/
def fourCellRecord : (Fin 4 → ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun x := (∑ i, x i, x 0, x 1)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum]

def fourCellGap : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x 0 - x 1
  map_add' x y := by simp; ring
  map_smul' a x := by simp [mul_sub]

theorem fourCellMix_conserves_inventory (x : Fin 4 → ℝ) :
    ∑ i, fourCellMix x i = ∑ i, x i := by
  simp [fourCellMix, Fin.sum_univ_succ]
  ring

theorem fourCellMix_preserves_constants (c : ℝ) : fourCellMix (fun _ => c) = fun _ => c := by
  ext i
  fin_cases i <;> simp [fourCellMix]

theorem fourCellMix_nonnegative (x : Fin 4 → ℝ) (nonnegative : ∀ i, 0 ≤ x i) :
    ∀ i, 0 ≤ fourCellMix x i := by
  intro i
  fin_cases i <;> change 0 ≤ (_ + _) / (2 : ℝ) <;>
    exact div_nonneg (add_nonneg (nonnegative _) (nonnegative _)) (by norm_num)

theorem fourCellMix_positive (x : Fin 4 → ℝ) (positive : ∀ i, 0 < x i) :
    ∀ i, 0 < fourCellMix x i := by
  intro i
  fin_cases i <;> simp [fourCellMix] <;> exact add_pos (positive _) (positive _)

/-- A conservative remap separates two strictly positive states with the same retained record
and the same strictly positive incoming gap. -/
theorem fourCellMix_exposes_fiber :
    ∃ x y : Fin 4 → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      fourCellRecord x = fourCellRecord y ∧ fourCellGap x = 1 / 20 ∧ fourCellGap y = 1 / 20 ∧
      fourCellGap (fourCellMix x) = 11 / 40 ∧ fourCellGap (fourCellMix y) = -(9 / 40) := by
  refine ⟨![41 / 40, 39 / 40, 9 / 4, 7 / 4], ![41 / 40, 39 / 40, 7 / 4, 9 / 4], ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · norm_num [fourCellRecord, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]
  all_goals norm_num [fourCellGap, fourCellMix, Matrix.cons_val_two, Matrix.cons_val_three]

theorem fourCellMix_gap_not_determined :
    ¬ RowDeterminedOn fourCellRecord (fourCellGap.comp fourCellMix) {x | ∀ i, 0 < x i} := by
  intro determined
  obtain ⟨x, y, hx, hy, same, _, _, leftGap, rightGap⟩ := fourCellMix_exposes_fiber
  have equal := determined hx hy same
  change fourCellGap (fourCellMix x) = fourCellGap (fourCellMix y) at equal
  rw [leftGap, rightGap] at equal
  norm_num at equal

end
end FourCellRemap

end Navier.Endpoint.JointGuard
