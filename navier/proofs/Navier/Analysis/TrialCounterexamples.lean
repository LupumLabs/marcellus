import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Limits of a trial gap

Endpoint caps allow an analytic Gram family to develop a corner in its top
value between the samples. Separately, an upper form bound and a strict
trial gap give no uniform overlap floor for indefinite operators.
-/

namespace Navier.Analysis.TrialCounterexamples

open ContinuousLinearMap InnerProductSpace Filter Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def axis (i : Fin 2) : Plane := EuclideanSpace.single i 1

private theorem axis_unit (i : Fin 2) : ‖axis i‖ = 1 := by simp [axis]

private theorem coord (i : Fin 2) (x : Plane) : ⟪axis i, x⟫_ℝ = x i := by
  simp [axis, EuclideanSpace.inner_single_left]

private theorem norm_sq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private def P := rankOne ℝ (axis 1) (axis 1)

private def diag (a b : ℝ) := a • (1 : Plane →L[ℝ] Plane) + (b - a) • P

private theorem form (a b : ℝ) (x : Plane) :
    ⟪x, diag a b x⟫_ℝ = a * x 0 ^ 2 + b * x 1 ^ 2 := by
  change ⟪x, a • x + (b - a) • (⟪axis 1, x⟫_ℝ • axis 1)⟫_ℝ = _
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_sq, real_inner_comm (axis 1) x, coord]
  ring

private theorem gram (a b : ℝ) : (diag a b).adjoint * diag a b = diag (a ^ 2) (b ^ 2) := by
  have adj : (diag a b).adjoint = diag a b := by simp [diag, P]
  rw [adj]
  apply ContinuousLinearMap.ext
  intro x
  have idem : P (P x) = P x := by simp [P, axis_unit]
  simp only [mul_apply_eq_comp, diag, add_apply, smul_apply, one_apply_eq_self, map_add, map_smul, idem]
  module

private theorem least (a b : ℝ) :
    IsLeast {r : ℝ | ∀ x : Plane, ⟪x, diag a b x⟫_ℝ ≤ r * ‖x‖ ^ 2} (max a b) := by
  constructor
  · intro x
    rw [form, norm_sq, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  intro r hr
  have h (i : Fin 2) := hr (axis i)
  simp only [form, axis_unit, one_pow, mul_one] at h
  exact max_le (by simpa [axis] using h 0) (by simpa [axis] using h 1)

private def q (t : ℝ) := Real.sqrt 1.028 + 18 * (t - 0.265) * (0.295 - t)
private def slope (t : ℝ) := 36 * (0.28 - t)

private theorem dq (t : ℝ) : HasDerivAt q (slope t) t := by
  have D := hasDerivAt_id' t
  convert! ((((D.sub_const 0.265).const_mul 18).mul (D.const_sub 0.295)).const_add
    (Real.sqrt 1.028)) using 1
  unfold slope
  ring

private theorem ds (t : ℝ) : HasDerivAt slope (-36) t := by
  convert! (((hasDerivAt_id' t).const_sub 0.28).const_mul 36) using 1
  ring

private theorem q_sq (t : ℝ) : HasDerivAt (fun s => q s ^ 2) (2 * q t * slope t) t := by
  simpa using! (dq t).pow 2

private theorem estimates (t : ℝ) (ht : t ∈ Icc (0.235 : ℝ) 0.325) :
    |q t| ≤ 1.1 ∧ |slope t| ≤ 1.62 := by
  have a := Real.sqrt_nonneg 1.028
  have b : Real.sqrt 1.028 < 1.014 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  obtain ⟨lo, hi⟩ := ht
  rw [abs_le, abs_le, q, slope]
  constructor
  · constructor <;> nlinarith [sq_nonneg (t - 0.28),
      mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  constructor <;> linarith

private theorem deriv_bounds (t : ℝ) (ht : t ∈ Icc (0.235 : ℝ) 0.325) :
    let M (s : ℝ) := diag 1.028 (q s ^ 2)
    ‖deriv M t‖ ≤ 4.213 ∧ ‖deriv (deriv M) t‖ ≤ 233 ∧
    ‖deriv (deriv (deriv M)) t‖ ≤ 12900 := by
  intro M
  have d₁ : deriv M = fun s => (2 * q s * slope s) • P :=
    funext fun s => (((q_sq s).sub_const 1.028).smul_const P |>.const_add
      ((1.028 : ℝ) • (1 : Plane →L[ℝ] Plane))).deriv
  have d₂ : deriv (deriv M) = fun s => (2 * slope s ^ 2 - 72 * q s) • P := by
    rw [d₁]
    funext s
    have d := (((dq s).const_mul 2).mul (ds s)).smul_const P
    refine d.deriv.trans ?_
    congr 1
    ring
  have d₃ : deriv (deriv (deriv M)) = fun s => (-216 * slope s) • P := by
    rw [d₂]
    funext s
    have d := ((((ds s).pow 2).const_mul 2).sub ((dq s).const_mul 72)).smul_const P
    refine d.deriv.trans ?_
    congr 1
    norm_num; ring
  have pn : ‖P‖ = 1 := by simp [P, axis_unit]
  rw [d₃, d₂, d₁]
  simp only [norm_smul, pn, mul_one, Real.norm_eq_abs]
  obtain ⟨h, k⟩ := estimates t ht
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h (abs_nonneg _)) k
      (abs_nonneg _) (by positivity)).trans (by norm_num)
  · apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_sq, ← sq_abs]
    calc
      _ ≤ |(2 : ℝ)| * 1.62 ^ 2 + |(72 : ℝ)| * 1.1 := by gcongr
      _ ≤ _ := by norm_num
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left k (abs_nonneg _)).trans (by norm_num)

private theorem tie : q 0.265 ^ 2 = 1.028 := by
  simp [q, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1.028)]

private theorem corner :
    ¬ DifferentiableAt ℝ (fun s => max 1.028 (q s ^ 2)) 0.265 := by
  let μ (s : ℝ) := max 1.028 (q s ^ 2)
  have low : IsLocalMin μ 0.265 :=
    Eventually.of_forall fun s => by simp only [μ, tie, max_self]; exact le_max_left _ _
  have gap : IsLocalMin (fun s => μ s - q s ^ 2) 0.265 :=
    Eventually.of_forall fun s => by
      simp only [μ, tie, max_self, sub_self]
      exact sub_nonneg.mpr (le_max_right _ _)
  intro h
  have one := low.hasDerivAt_eq_zero h.hasDerivAt
  have two := gap.hasDerivAt_eq_zero (h.hasDerivAt.sub (q_sq _))
  have pos : 0 < q 0.265 := by simp [q]; norm_num
  have ds : 0 < slope 0.265 := by norm_num [slope]
  exact (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) pos) ds).ne' (by linarith only [one, two])

/-- The two endpoint samples and all three derivative ceilings hold.
The high trial is an exact eigenvector throughout. At 0.265 the whole
plane ties and the upper form edge fails to be differentiable. -/
theorem sampled_caps_crossing :
    ∃ (G M : ℝ → Plane →L[ℝ] Plane) (μ : ℝ → ℝ) (w : Plane),
      AnalyticOnNhd ℝ G univ ∧ AnalyticOnNhd ℝ M univ ∧
      (∀ t, M t = (G t).adjoint * G t) ∧ ‖w‖ = 1 ∧
      (∀ t, M t w = (1.028 : ℝ) • w) ∧
      (∀ t, IsLeast {r : ℝ | ∀ x : Plane, ⟪x, M t x⟫_ℝ ≤ r * ‖x‖ ^ 2} (μ t)) ∧
      (∀ t ∈ Icc (0.235 : ℝ) 0.325, ‖deriv M t‖ ≤ 4.213 ∧
        ‖deriv (deriv M) t‖ ≤ 233 ∧ ‖deriv (deriv (deriv M)) t‖ ≤ 12900) ∧
      (∀ t ∈ ({0.235, 0.325} : Set ℝ), ∀ x : Plane, ⟪w, x⟫_ℝ = 0 →
        ⟪x, M t x⟫_ℝ ≤ 0.966 * ‖x‖ ^ 2) ∧
      M 0.265 = (1.028 : ℝ) • (1 : Plane →L[ℝ] Plane) ∧
      1.028 < μ 0.28 ∧ ¬ DifferentiableAt ℝ μ 0.265 := by
  have analytic (t : ℝ) : AnalyticAt ℝ q t :=
    analyticAt_const.fun_add ((analyticAt_const.fun_mul
      (analyticAt_id.fun_sub analyticAt_const)).fun_mul (analyticAt_const.fun_sub analyticAt_id))
  have an (a : ℝ) (f : ℝ → ℝ) (hf : ∀ s, AnalyticAt ℝ f s) :
      AnalyticOnNhd ℝ (fun t => diag a (f t)) univ :=
    fun s _ => analyticAt_const.fun_add (((hf s).fun_sub analyticAt_const).fun_smul analyticAt_const)
  refine ⟨fun t => diag (Real.sqrt 1.028) (q t), fun t => diag 1.028 (q t ^ 2),
    fun t => max 1.028 (q t ^ 2), axis 0, an _ _ analytic, an _ _ (fun t => (analytic t).fun_pow 2),
    ?_, axis_unit _, ?_, fun t => least _ _, deriv_bounds, ?_, ?_, ?_, corner⟩
  · intro t
    rw [gram, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1.028)]
  · intro t
    simp [diag, P, axis, EuclideanSpace.inner_single_left]
  · intro t ht x hx
    have a := Real.sqrt_nonneg 1.028
    have b : Real.sqrt 1.028 < 1.014 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have est : |q t| ≤ 0.982 := by
      rcases ht with rfl | ht
      · rw [abs_le, q]; constructor <;> linarith
      rw [mem_singleton_iff.mp ht, abs_le, q]; constructor <;> linarith
    have le : q t ^ 2 ≤ 0.966 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) est 2).trans (by norm_num)
    rw [coord] at hx
    rw [form, norm_sq, hx, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, zero_add]
    exact mul_le_mul_of_nonneg_right le (sq_nonneg _)
  · simp [diag, tie]
  refine lt_max_of_lt_right ?_
  have h : Real.sqrt 1.028 < q 0.28 := by unfold q; linarith
  exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1.028)).symm.trans_lt
    (pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by decide : 2 ≠ 0))

/-- Even a fixed cap normal, exact complement value one and exact upper
edge two give no uniform positive overlap floor without a lower form bound.
The chosen high trial is the top vector itself. -/
theorem indefinite_small_overlap :
    ∃ w : Plane, ‖w‖ = 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (M : Plane →L[ℝ] Plane) (v : Plane), M.toLinearMap.IsSymmetric ∧
        (∀ x : Plane, ⟪w, x⟫_ℝ = 0 → ⟪x, M x⟫_ℝ = ‖x‖ ^ 2) ∧
        (∀ x : Plane, ⟪x, M x⟫_ℝ ≤ 2 * ‖x‖ ^ 2) ∧ ⟪w, M w⟫_ℝ < 0 ∧
        ‖v‖ = 1 ∧ M v = (2 : ℝ) • v ∧ 0 < ⟪w, v⟫_ℝ ∧ ⟪w, v⟫_ℝ < ε := by
  refine ⟨axis 0, axis_unit _, fun ε pos => ?_⟩
  let R := 2 + ε⁻¹
  let z := R • axis 0 - axis 1
  let y := axis 0 + R • axis 1
  let M := (2 : ℝ) • (1 : Plane →L[ℝ] Plane) - rankOne ℝ z z
  have quad (x : Plane) : ⟪x, M x⟫_ℝ = 2 * ‖x‖ ^ 2 - (R * x 0 - x 1) ^ 2 := by
    change ⟪x, (2 : ℝ) • x - ⟪z, x⟫_ℝ • z⟫_ℝ = _
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_smul_right, real_inner_comm z x, sq (R * x 0 - x 1)]
    simp only [z, inner_sub_left, real_inner_smul_left, coord]
  have zero : ⟪z, y⟫_ℝ = 0 := by
    simp [z, y, inner_sub_left, real_inner_smul_left, axis, EuclideanSpace.inner_single_left]
  have eig : M y = (2 : ℝ) • y := by simp [M, zero]
  have big : ε⁻¹ < ‖y‖ := by
    have le := real_inner_le_norm (axis 1) y
    rw [axis_unit, one_mul, coord] at le
    have eq : y 1 = R := by simp [y, axis]
    rw [eq] at le
    exact lt_of_lt_of_le (by unfold R; linarith) le
  have ny := (inv_pos.mpr pos).trans big
  have overlap : ⟪axis 0, ‖y‖⁻¹ • y⟫_ℝ = ‖y‖⁻¹ := by
    rw [real_inner_smul_right, coord]
    simp [y, axis]
  refine ⟨M, ‖y‖⁻¹ • y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (LinearMap.IsSymmetric.smul (c := (2 : ℝ)) rfl .id).sub
      (isSymmetric_rankOne_self z)
  · intro x hx
    rw [coord] at hx
    rw [quad, norm_sq, hx]
    ring
  · intro x
    rw [quad]
    exact sub_le_self _ (sq_nonneg _)
  · rw [quad, axis_unit]
    have h : 2 < R := lt_add_of_pos_right _ (inv_pos.mpr pos)
    simp [axis]
    nlinarith
  · rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ny).le, inv_mul_cancel₀ ny.ne']
  · rw [map_smul, eig, smul_comm]
  · rw [overlap]
    exact inv_pos.mpr ny
  rw [overlap]
  exact (inv_lt_comm₀ ny pos).mpr big

end
end Navier.Analysis.TrialCounterexamples

/-- info: 'Navier.Analysis.TrialCounterexamples.sampled_caps_crossing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.TrialCounterexamples.sampled_caps_crossing

/-- info: 'Navier.Analysis.TrialCounterexamples.indefinite_small_overlap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.TrialCounterexamples.indefinite_small_overlap
