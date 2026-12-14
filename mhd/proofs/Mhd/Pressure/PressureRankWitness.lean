import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mhd.Pressure.PressureCoarseImage

/-! # Rank lower witnesses for pressure deficit repair

An independent pressure frame with nonpositive defect forces an injective
correction on that frame at a strict endpoint. An inclusive endpoint requires
a strictly negative witness. -/

namespace Mhd.PressureRankWitness

open Matrix
open scoped MatrixOrder

variable {pressure witness : Type*} [Fintype pressure] [Fintype witness]

omit [Fintype pressure] in
private theorem rank_eq_width_of_injective (M : Matrix pressure witness ℝ)
    (h : Function.Injective M.mulVec) : M.rank = Fintype.card witness := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (show Function.Injective M.mulVecLin from h),
    Module.finrank_pi]

private theorem projected_energy (D : Matrix pressure pressure ℝ)
    (W : Matrix pressure witness ℝ) (x : witness → ℝ) :
    x ⬝ᵥ ((Wᵀ * D * W) *ᵥ x) = (W *ᵥ x) ⬝ᵥ (D *ᵥ (W *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem rank_le_of_trivial_restricted_kernel (R : Matrix pressure pressure ℝ)
    (W : Matrix pressure witness ℝ) (h : ∀ x, R *ᵥ (W *ᵥ x) = 0 → x = 0) :
    Fintype.card witness ≤ R.rank := by
  have injective : Function.Injective (R * W).mulVec := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply h
    rw [mulVec_mulVec, mulVec_sub, hxy, sub_self]
  rw [← rank_eq_width_of_injective (R * W) injective]
  exact rank_mul_le_left R W

/-- An exact nonpositive projected defect bounds the rank of any strictly
feasible correction. The witness may include exact ties. -/
theorem strict_rank_lower {D R : Matrix pressure pressure ℝ} (W : Matrix pressure witness ℝ)
    (independent : Function.Injective W.mulVec) (deficient : (-(Wᵀ * D * W)).PosSemidef)
    (feasible : (D + R).PosDef) : Fintype.card witness ≤ R.rank := by
  apply rank_le_of_trivial_restricted_kernel R W
  intro x hx
  by_contra nonzero
  have imageNonzero : W *ᵥ x ≠ 0 := by
    intro hz
    apply nonzero
    apply independent
    simpa only [mulVec_zero] using hz
  have lower := deficient.dotProduct_mulVec_nonneg x
  simp only [star_trivial, neg_mulVec, dotProduct_neg, projected_energy] at lower
  have upper := feasible.dotProduct_mulVec_pos imageNonzero
  simp only [star_trivial, add_mulVec, hx, add_zero] at upper
  linarith

/-- An inclusive endpoint counts a strictly negative projected witness. -/
theorem inclusive_rank_lower {D R : Matrix pressure pressure ℝ} (W : Matrix pressure witness ℝ)
    (deficient : (-(Wᵀ * D * W)).PosDef) (feasible : (D + R).PosSemidef) :
    Fintype.card witness ≤ R.rank := by
  apply rank_le_of_trivial_restricted_kernel R W
  intro x hx
  by_contra nonzero
  have lower := deficient.dotProduct_mulVec_pos nonzero
  simp only [star_trivial, neg_mulVec, dotProduct_neg, projected_energy] at lower
  have upper := feasible.dotProduct_mulVec_nonneg (W *ᵥ x)
  simp only [star_trivial, add_mulVec, hx, add_zero] at upper
  linarith

namespace HiddenMode

/-- There is an unseen unit vector after any list of fewer actions than the
pressure dimension. The list may have been chosen from baseline responses. -/
theorem exists_unit_orthogonal (q : witness → pressure → ℝ)
    (fewer : Fintype.card witness < Fintype.card pressure) :
    ∃ v : pressure → ℝ, v ⬝ᵥ v = 1 ∧ ∀ i, v ⬝ᵥ q i = 0 := by
  let Q : Matrix witness pressure ℝ := Matrix.of q
  have h : ¬ Function.Injective Q.mulVec := by
    intro injective
    exact (not_le_of_gt fewer)
      ((rank_eq_width_of_injective Q injective).ge.trans Q.rank_le_card_height)
  obtain ⟨x, y, hxy, distinct⟩ := Function.not_injective_iff.mp h
  let z := x - y
  have nonzero : z ≠ 0 := sub_ne_zero.mpr distinct
  have kernel : Q *ᵥ z = 0 := by rw [show z = x - y from rfl, mulVec_sub, hxy, sub_self]
  have positive : 0 < z ⬝ᵥ z := by simpa only [star_trivial] using
    (dotProduct_self_star_pos_iff.mpr nonzero)
  let s := Real.sqrt (z ⬝ᵥ z)
  have hs : 0 < s := Real.sqrt_pos_of_pos positive
  refine ⟨s⁻¹ • z, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have square : s * s = z ⬝ᵥ z := Real.mul_self_sqrt positive.le
    rw [← square]
    field_simp
  · intro i
    have row : q i ⬝ᵥ z = 0 := congrFun kernel i
    rw [smul_dotProduct, dotProduct_comm z, row, smul_zero]

variable [DecidableEq pressure]

/-- The local action for the hidden-mode family. The available cap is the
identity, and the endpoint multipliers are one and two. -/
noncomputable def localPressure : Matrix pressure pressure ℝ := (5 / 2 : ℝ) • 1

noncomputable def pressureAction (amplitude : ℝ) (v : pressure → ℝ) : Matrix pressure pressure ℝ :=
  (2 : ℝ) • 1 + amplitude • vecMulVec v v

omit [DecidableEq pressure] in
private theorem outer_posSemidef (v : pressure → ℝ) : (vecMulVec v v).PosSemidef := by
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star v

private theorem outer_le_identity {v : pressure → ℝ} (unit : v ⬝ᵥ v = 1) :
    vecMulVec v v ≤ 1 := by
  apply Matrix.le_iff.mpr
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_one.sub (outer_posSemidef v).isHermitian) ?_
  intro x
  have schwarz : (v ⬝ᵥ x) ^ 2 ≤ (v ⬝ᵥ v) * (x ⬝ᵥ x) := by
    simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v x
  rw [unit, one_mul, pow_two] at schwarz
  simp only [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, vecMulVec_mulVec,
    dotProduct_smul, op_smul_eq_smul, smul_eq_mul, dotProduct_comm x v]
  exact sub_nonneg.mpr schwarz

omit [Fintype pressure] in
private theorem defect_formula (amplitude : ℝ) (v : pressure → ℝ) :
    localPressure - pressureAction amplitude v = (1 / 2 : ℝ) • 1 - amplitude • vecMulVec v v := by
  unfold localPressure pressureAction
  module

/-- The full cap passes throughout the hidden-mode family at the same endpoints. -/
theorem full_cap_passes {amplitude : ℝ} {v : pressure → ℝ} (unit : v ⬝ᵥ v = 1)
    (nonnegative : 0 ≤ amplitude) (bounded : amplitude ≤ 1) :
    let P := pressureAction amplitude v
    P.PosDef ∧ 1 ≤ P ∧ (localPressure + 1 - P).PosDef ∧ localPressure + 1 ≤ (2 : ℝ) • P := by
  dsimp only
  let Q := vecMulVec v v
  have qPSD : Q.PosSemidef := outer_posSemidef v
  have onePD : (1 : Matrix pressure pressure ℝ).PosDef := .one
  have halfPD := onePD.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have correctionPSD := qPSD.smul nonnegative
  have capSlack : ((1 : Matrix pressure pressure ℝ) - amplitude • Q).PosSemidef := by
    have difference : (1 - Q).PosSemidef := Matrix.le_iff.mp (outer_le_identity unit)
    rw [show (1 - amplitude • Q) = amplitude • (1 - Q) + (1 - amplitude) • 1 by module]
    exact (difference.smul nonnegative).add (onePD.posSemidef.smul (sub_nonneg.mpr bounded))
  refine ⟨(onePD.smul (by norm_num : (0 : ℝ) < 2)).add_posSemidef correctionPSD,
    Matrix.le_iff.mpr ?_, ?_, Matrix.le_iff.mpr ?_⟩
  · rw [show pressureAction amplitude v - 1 = 1 + amplitude • Q by unfold pressureAction Q; module]
    exact onePD.posSemidef.add correctionPSD
  · rw [show localPressure + 1 - pressureAction amplitude v =
        (1 / 2 : ℝ) • 1 + (1 - amplitude • Q) by unfold localPressure pressureAction Q; module]
    exact halfPD.add_posSemidef capSlack
  · rw [show (2 : ℝ) • pressureAction amplitude v - (localPressure + 1) =
        (1 / 2 : ℝ) • 1 + (2 : ℝ) • (amplitude • Q) by unfold localPressure pressureAction Q; module]
    exact halfPD.posSemidef.add (correctionPSD.smul (by norm_num : (0 : ℝ) ≤ 2))

/-- All observed actions agree across the family when the queries miss `v`. -/
theorem action_on_orthogonal (amplitude : ℝ) {v q : pressure → ℝ} (orthogonal : v ⬝ᵥ q = 0) :
    pressureAction amplitude v *ᵥ q = (2 : ℝ) • q := by
  simp [pressureAction, add_mulVec, smul_mulVec, vecMulVec_mulVec, orthogonal]

/-- The unseen defect energy changes sign at the exact threshold `1 / 2`. -/
theorem defect_on_hidden {v : pressure → ℝ} (unit : v ⬝ᵥ v = 1) (amplitude : ℝ) :
    v ⬝ᵥ ((localPressure - pressureAction amplitude v) *ᵥ v) = 1 / 2 - amplitude := by
  rw [defect_formula]
  simp [sub_mulVec, smul_mulVec, vecMulVec_mulVec, unit, dotProduct_sub, dotProduct_smul]

omit [Fintype pressure] in
theorem strict_base {v : pressure → ℝ} : (localPressure - pressureAction 0 v).PosDef := by
  rw [defect_formula, zero_smul, sub_zero]
  exact PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)

theorem inclusive_tie {v : pressure → ℝ} (unit : v ⬝ᵥ v = 1) :
    (localPressure - pressureAction (1 / 2) v).PosSemidef := by
  rw [defect_formula, ← smul_sub]
  exact (Matrix.le_iff.mp (outer_le_identity unit)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- Every strictly feasible correction needs positive rank once the hidden
amplitude reaches the threshold. At amplitude one the original direction
repairs the defect with rank at most one under the available cap. -/
theorem strict_hidden_rank {v : pressure → ℝ} (unit : v ⬝ᵥ v = 1) {amplitude : ℝ}
    (threshold : 1 / 2 ≤ amplitude) {R : Matrix pressure pressure ℝ}
    (feasible : (localPressure - pressureAction amplitude v + R).PosDef) : 1 ≤ R.rank := by
  have nonzero : v ≠ 0 := by
    intro zero
    simp [zero] at unit
  have imageNonzero : R *ᵥ v ≠ 0 := by
    intro zero
    have positive := feasible.dotProduct_mulVec_pos nonzero
    simp only [star_trivial, add_mulVec, zero, add_zero, defect_on_hidden unit] at positive
    linarith
  let W : Matrix pressure Unit ℝ := Matrix.of fun i _ => v i
  have injective : Function.Injective (R * W).mulVec := by
    intro x y equal
    have action (z : Unit → ℝ) : (R * W) *ᵥ z = z () • (R *ᵥ v) := by
      rw [← mulVec_mulVec, show W *ᵥ z = z () • v by
        ext i
        simp [W, mulVec, dotProduct, mul_comm], mulVec_smul]
    have scaled : x () • (R *ᵥ v) = y () • (R *ᵥ v) := by simpa only [action] using equal
    funext i
    cases i
    exact (smul_left_injective ℝ imageNonzero) scaled
  have width := rank_mul_le_left R W
  simpa only [rank_eq_width_of_injective (R * W) injective, Fintype.card_unit] using width

theorem hidden_repair {v : pressure → ℝ} (unit : v ⬝ᵥ v = 1) :
    let R := vecMulVec v v
    0 ≤ R ∧ R ≤ 1 ∧ R.rank = 1 ∧ (localPressure - pressureAction 1 v + R).PosDef := by
  dsimp only
  have feasible : (localPressure - pressureAction 1 v + vecMulVec v v).PosDef := by
    rw [defect_formula, one_smul, sub_add_cancel]
    exact PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨(outer_posSemidef v).nonneg, outer_le_identity unit,
    le_antisymm (rank_vecMulVec_le v v) (strict_hidden_rank unit (by norm_num) feasible), feasible⟩

omit [DecidableEq pressure] in
/-- The rank-one repair is the Galerkin restriction of the identity cap,
with a single unit coarse column and the original identity energy. -/
theorem hidden_repair_realized {v : pressure → ℝ} (unit : v ⬝ᵥ v = 1) :
    ∃ W : Matrix pressure Unit ℝ, Wᵀ * W = 1 ∧
      PressureCoarseImage.correction W (Wᵀ * W) = vecMulVec v v := by
  let W : Matrix pressure Unit ℝ := Matrix.of fun i _ => v i
  have gram : Wᵀ * W = 1 := by
    ext i j
    cases i
    cases j
    simpa [W, Matrix.mul_apply, dotProduct] using unit
  refine ⟨W, gram, ?_⟩
  rw [PressureCoarseImage.correction, gram, inv_one, Matrix.mul_one]
  ext i j
  simp [W, Matrix.mul_apply, vecMulVec_apply]

/-- Baseline replies to fewer actions than the pressure dimension admit both
a rank-zero solution and a problem requiring a repair of positive rank. The
unit direction also supplies the common full-cap checks and the rank-one repair. -/
theorem actions_leave_rank_ambiguous (q : witness → pressure → ℝ)
    (fewer : Fintype.card witness < Fintype.card pressure) :
    ∃ v : pressure → ℝ, v ⬝ᵥ v = 1 ∧
      (∀ i amplitude, pressureAction amplitude v *ᵥ q i = (2 : ℝ) • q i) ∧
      (localPressure - pressureAction 0 v).PosDef ∧
      ∀ R : Matrix pressure pressure ℝ,
        (localPressure - pressureAction 1 v + R).PosDef → 1 ≤ R.rank := by
  obtain ⟨v, unit, orthogonal⟩ := exists_unit_orthogonal q fewer
  exact ⟨v, unit, fun i a => action_on_orthogonal a (orthogonal i), strict_base,
    fun _ feasible => strict_hidden_rank unit (by norm_num) feasible⟩

end HiddenMode

/-- info: 'Mhd.PressureRankWitness.strict_rank_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strict_rank_lower

/-- info: 'Mhd.PressureRankWitness.inclusive_rank_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inclusive_rank_lower

/-- info: 'Mhd.PressureRankWitness.HiddenMode.actions_leave_rank_ambiguous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HiddenMode.actions_leave_rank_ambiguous

end Mhd.PressureRankWitness
