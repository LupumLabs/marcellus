import Max.Contact.LocalResidualTarget
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Exact cancellation from a common record of original rows and complete stencils. -/

namespace Max.ExteriorTargetRecord

set_option autoImplicit false

open LinearMap (BilinForm)
open PassiveFeedback (IsMetric)

/-- The indices are stable record IDs. Each completion binds them to its original coordinates. -/
structure Record (K Row Column Target : Type*) where
  defect : Matrix Row Column K
  target : Matrix Target Column K
  factor : Matrix Target Row K

variable {K Row Column Target Residual State : Type*} [Field K]

def Record.check [Fintype Row] [Fintype Column] [Fintype Target] [DecidableEq K]
    (r : Record K Row Column Target) : Bool :=
  decide (r.factor * r.defect = r.target)

theorem Record.check_eq_true [Fintype Row] [Fintype Column] [Fintype Target] [DecidableEq K]
    (r : Record K Row Column Target) : r.check = true ↔ r.factor * r.defect = r.target :=
  decide_eq_true_iff

def Record.map {L : Type*} [Field L] (r : Record K Row Column Target) (f : K →+* L) :
    Record L Row Column Target :=
  ⟨r.defect.map f, r.target.map f, r.factor.map f⟩

theorem Record.check_map {L : Type*} [Field L] [Fintype Row] [Fintype Column] [Fintype Target]
    [DecidableEq K] [DecidableEq L] (r : Record K Row Column Target) (f : K →+* L)
    (checked : r.check = true) : (r.map f).check = true := by
  apply (Record.check_eq_true _).mpr
  simpa only [Record.map, Matrix.map_mul] using
    congrArg (fun m : Matrix Target Column K => m.map f) ((r.check_eq_true).mp checked)

/-- Pull back the single record factor along the registered original row IDs. -/
def Record.factorAt [Fintype Row] (r : Record K Row Column Target) (rows : Row ↪ Residual) :
    (Residual → K) →ₗ[K] (Target → K) :=
  r.factor.mulVecLin.comp (LinearMap.funLeft K K rows)

/-- Equal observations on the admitted IDs give the same prediction in either layout. -/
theorem Record.factorAt_congr [Fintype Row] {OtherResidual : Type*}
    (r : Record K Row Column Target) (rows : Row ↪ Residual) (otherRows : Row ↪ OtherResidual)
    (x : Residual → K) (y : OtherResidual → K) (same : ∀ i, x (rows i) = y (otherRows i)) :
    r.factorAt rows x = r.factorAt otherRows y := by
  change r.factor.mulVecLin (fun i => x (rows i)) = r.factor.mulVecLin (fun i => y (otherRows i))
  rw [funext same]

/-- Retain the supplied original coordinates in the existing residual space. -/
def projection [DecidableEq Residual] (kept : Finset Residual) :
    (Residual → K) →ₗ[K] (Residual → K) where
  toFun x i := if i ∈ kept then x i else 0
  map_add' x y := by
    funext i
    by_cases h : i ∈ kept <;> simp [h]
  map_smul' a x := by
    funext i
    by_cases h : i ∈ kept <;> simp [h]

variable [DecidableEq State]

/-- Coverage includes the structural zeros outside the registered original stencil. -/
structure Covers {Output : Type*} (coefficients : Matrix Output Column K)
    (columns : Column ↪ State) (actual : (State → K) →ₗ[K] (Output → K)) : Prop where
  onColumn : ∀ j, actual (Pi.single (columns j) 1) = coefficients.col j
  offColumn : ∀ j ∉ Set.range columns, actual (Pi.single j 1) = 0

theorem Covers.map_eq {Output : Type*} [Fintype Column] [Fintype State]
    {coefficients : Matrix Output Column K} {columns : Column ↪ State}
    {actual : (State → K) →ₗ[K] (Output → K)} (covered : Covers coefficients columns actual) :
    actual = coefficients.mulVecLin.comp (LinearMap.funLeft K K columns) := by
  classical
  apply (Pi.basisFun K State).ext
  intro j
  rw [Pi.basisFun_apply, LinearMap.comp_apply]
  by_cases registered : j ∈ Set.range columns
  · obtain ⟨c, rfl⟩ := registered
    have restriction : LinearMap.funLeft K K columns (Pi.single (columns c) 1) = Pi.single c 1 := by
      funext i
      by_cases same : i = c
      · subst i
        simp [LinearMap.funLeft]
      · have other : columns i ≠ columns c := columns.injective.ne same
        simp [LinearMap.funLeft, Ne.symm same, Ne.symm other]
    rw [restriction, covered.onColumn, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  · have restriction : LinearMap.funLeft K K columns (Pi.single j 1) = 0 := by
      funext c
      have other : j ≠ columns c := fun same => registered ⟨c, same.symm⟩
      simp [LinearMap.funLeft, other]
    rw [restriction, map_zero, covered.offColumn j registered]

/-- Verify decoded coefficients at the physical IDs supplied by model admission.
Admission also supplies `kept` under the physical ownership rule. For a common
factor, the admitted embeddings must give the record IDs the same physical meaning. -/
structure Binding (r : Record K Row Column Target) (rows : Row ↪ Residual) (columns : Column ↪ State)
    (kept : Finset Residual) (D : (State → K) →ₗ[K] (Residual → K))
    (T : (State → K) →ₗ[K] (Target → K)) : Prop where
  retained : ∀ i, rows i ∈ kept
  defect : Covers r.defect columns ((LinearMap.funLeft K K rows).comp D)
  target : Covers r.target columns T

variable [Fintype Row] {r : Record K Row Column Target} {rows : Row ↪ Residual}
  {columns : Column ↪ State} {kept : Finset Residual}
  {D : (State → K) →ₗ[K] (Residual → K)} {T : (State → K) →ₗ[K] (Target → K)}

theorem Binding.support [DecidableEq Residual] (binding : Binding r rows columns kept D T) :
    (r.factorAt rows).comp (projection kept) = r.factorAt rows := by
  have restricted : (LinearMap.funLeft K K rows).comp (projection kept) =
      LinearMap.funLeft K K rows := by
    ext x i
    change (if rows i ∈ kept then x (rows i) else 0) = x (rows i)
    rw [if_pos (binding.retained i)]
  rw [Record.factorAt, LinearMap.comp_assoc, restricted]

variable [Fintype Column] [Fintype Target] [Fintype State] [DecidableEq K]

theorem Binding.cancels (binding : Binding r rows columns kept D T) (checked : r.check = true) :
    (r.factorAt rows).comp D = T := by
  rw [Record.factorAt, LinearMap.comp_assoc, binding.defect.map_eq, ← LinearMap.comp_assoc,
    ← Matrix.mulVecLin_mul, (r.check_eq_true.mp checked), ← binding.target.map_eq]

/-- A successful replay certifies the record factor at the admitted physical IDs. -/
theorem Binding.hasTail [LinearOrder K] [DecidableEq Residual]
    (binding : Binding r rows columns kept D T)
    (checked : r.check = true) {B : BilinForm K (Residual → K)} {C : BilinForm K (Target → K)}
    (hB : IsMetric B) (hC : IsMetric C) :
    LocalResidualTarget.HasTail B C D T (projection kept) (r.factorAt rows) 0 := by
  refine ⟨hB, hC, binding.support, le_rfl, fun x => ?_⟩
  simp [LocalResidualTarget.remainder, binding.cancels checked]

theorem Binding.corrected_eq (binding : Binding r rows columns kept D T) (checked : r.check = true)
    {b : Residual → K} {y : State → K} (compatible : D y = b) (estimate : State → K)
    (direct : Target → K) :
    LocalResidualTarget.corrected D T (r.factorAt rows) b estimate direct = direct + T y := by
  have factor (x : State → K) : r.factorAt rows (D x) = T x :=
    LinearMap.congr_fun (binding.cancels checked) x
  simp only [LocalResidualTarget.corrected, map_sub, ← compatible, factor]
  abel

end Max.ExteriorTargetRecord

/-- info: 'Max.ExteriorTargetRecord.Binding.hasTail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetRecord.Binding.hasTail

/-- info: 'Max.ExteriorTargetRecord.Binding.corrected_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetRecord.Binding.corrected_eq
