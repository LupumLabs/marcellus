import Max.BackwardEuler.ImplicitEulerLossRelative
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination

/-! # Sharp time windows for two consecutive positive rates

Writing `x = exp (-t * a)`, the two flow multipliers for `diag(a, 2*a)` are
`x` and `x²`. The exact rule uses bases `1` and `(1 + 2*h*a)⁻¹`. On a window
with smallest base `c`, the polynomial `(1 - x) * (x - c)` gives an affine
inequality satisfied by the whole convex hull of its flow operators.
-/

namespace Max.BackwardEulerWindowControls

open Set Matrix LossRelative
open scoped Matrix NNReal

set_option autoImplicit false
noncomputable section

private abbrev Space := EuclideanSpace ℝ (Fin 2)

private def rates (a : ℝ) : Fin 2 → ℝ := ![a, 2 * a]

/-- The generator with consecutive rates `a` and `2*a`. -/
def consecutiveGenerator (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := diagonal (rates a)

private theorem rates_zero (a : ℝ) : rates a 0 = a := rfl
private theorem rates_one (a : ℝ) : rates a 1 = 2 * a := rfl

private theorem rates_pos {a : ℝ} (ha : 0 < a) (i : Fin 2) : 0 < rates a i := by
  fin_cases i
  · exact ha
  · change 0 < 2 * a
    positivity

theorem consecutiveGenerator_psd {a : ℝ} (ha : 0 < a) : (consecutiveGenerator a).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i => (rates_pos ha i).le

theorem consecutiveGenerator_rank {a : ℝ} (ha : 0 < a) : (consecutiveGenerator a).rank = 2 := by
  classical
  rw [consecutiveGenerator, Matrix.rank_diagonal]
  simpa using Fintype.card_congr (Equiv.subtypeUnivEquiv fun i => (rates_pos ha i).ne')

private def axis (i : Fin 2) : Space := EuclideanSpace.single i 1

private theorem eigen_axis (a : ℝ) (i : Fin 2) :
    (consecutiveGenerator a).toEuclideanLin (axis i) = rates a i • axis i := by
  apply WithLp.ofLp_injective 2
  change diagonal (rates a) *ᵥ (axis i).ofLp = rates a i • (axis i).ofLp
  funext j
  by_cases h : j = i
  · subst j
    simp [axis, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  · simp [axis, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, h]

private theorem exp_neg_mul_two (t a : ℝ) :
    Real.exp (-(t * (2 * a))) = Real.exp (-(t * a)) ^ 2 := by
  rw [show -(t * (2 * a)) = (2 : ℕ) * (-(t * a)) by push_cast; ring, Real.exp_nat_mul]

/-- The minimum window is attained by the identity and one positive-time flow
when `h > 0`. At `h = a = 1`, the bases are `1` and `1/3` with weights `1/4`
and `3/4`, respectively. -/
theorem implicitEuler_consecutive_eq_mix_exactFlow {a : ℝ} (ha : 0 < a) (h : ℝ≥0) :
    let θ := (1 + 2 * ((h : ℝ) * a)) / (2 * (1 + (h : ℝ) * a))
    ∃ t : ℝ≥0, (t : ℝ) = Real.log (1 + 2 * ((h : ℝ) * a)) / a ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
      implicitEuler (consecutiveGenerator a) h =
        (1 - θ) • exactFlow (consecutiveGenerator a) 0 + θ • exactFlow (consecutiveGenerator a) t := by
  let u := (h : ℝ) * a
  let θ := (1 + 2 * u) / (2 * (1 + u))
  have hu : 0 ≤ u := mul_nonneg h.coe_nonneg ha.le
  have hp : 0 < 1 + 2 * u := by positivity
  have hq : 0 < 1 + u := by positivity
  have θge : 0 ≤ θ := by dsimp [θ]; positivity
  have θle : θ ≤ 1 := (div_le_one (show 0 < 2 * (1 + u) by positivity)).2 (by linarith)
  let t : ℝ≥0 := ⟨Real.log (1 + 2 * u) / a,
    div_nonneg (Real.log_nonneg (by linarith)) ha.le⟩
  have hx : Real.exp (-((t : ℝ) * a)) = (1 + 2 * u)⁻¹ := by
    rw [show -((t : ℝ) * a) = -Real.log (1 + 2 * u) by
      change -(Real.log (1 + 2 * u) / a * a) = _
      rw [div_mul_cancel₀ _ ha.ne'], Real.exp_neg, Real.exp_log hp]
  have moment (i : Fin 2) :
      (1 + (h : ℝ) * rates a i)⁻¹ = (1 - θ) + θ * Real.exp (-((t : ℝ) * rates a i)) := by
    fin_cases i
    · change (1 + u)⁻¹ = (1 - θ) + θ * Real.exp (-((t : ℝ) * a))
      rw [hx]
      dsimp [θ]
      field_simp; ring
    · change (1 + (h : ℝ) * (2 * a))⁻¹ = (1 - θ) + θ * Real.exp (-((t : ℝ) * (2 * a)))
      rw [exp_neg_mul_two, hx, show (h : ℝ) * (2 * a) = 2 * u by dsimp [u]; ring]
      dsimp [θ]
      field_simp; ring
  refine ⟨t, rfl, θge, θle, ?_⟩
  apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext
  intro i
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change implicitEuler (consecutiveGenerator a) h (axis i) =
    ((1 - θ) • exactFlow (consecutiveGenerator a) 0 + θ • exactFlow (consecutiveGenerator a) t) (axis i)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, exactFlow_zero, Module.End.one_apply,
    implicitEuler_apply_of_eigen (consecutiveGenerator_psd ha) h (rates_pos ha i).le (eigen_axis a i),
    exactFlow_apply_of_eigen t (eigen_axis a i), smul_smul, ← add_smul]
  rw [moment i]

private def coordinate (i : Fin 2) : Module.End ℝ Space →ₗ[ℝ] ℝ where
  toFun F := (F (axis i)).ofLp i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coordinate_euler {a : ℝ} (ha : 0 < a) (h : ℝ≥0) (i : Fin 2) :
    coordinate i (implicitEuler (consecutiveGenerator a) h) = (1 + (h : ℝ) * rates a i)⁻¹ := by
  change (implicitEuler (consecutiveGenerator a) h (axis i)).ofLp i = _
  rw [implicitEuler_apply_of_eigen (consecutiveGenerator_psd ha) h (rates_pos ha i).le (eigen_axis a i)]
  simp [axis, smul_eq_mul]

private theorem coordinate_flow (a : ℝ) (t : ℝ≥0) (i : Fin 2) :
    coordinate i (exactFlow (consecutiveGenerator a) t) = Real.exp (-((t : ℝ) * rates a i)) := by
  change (exactFlow (consecutiveGenerator a) t (axis i)).ofLp i = _
  rw [exactFlow_apply_of_eigen t (eigen_axis a i)]
  simp [axis, smul_eq_mul]

private def windowFunctional (c : ℝ) : Module.End ℝ Space →ₗ[ℝ] ℝ :=
  (1 + c) • coordinate 0 - coordinate 1

private theorem flow_in_halfSpace {a : ℝ} (ha : 0 < a) {t T : ℝ≥0} (ht : t ≤ T) :
    let c := Real.exp (-((T : ℝ) * a))
    c ≤ windowFunctional c (exactFlow (consecutiveGenerator a) t) := by
  let c := Real.exp (-((T : ℝ) * a))
  let x := Real.exp (-((t : ℝ) * a))
  have hlower : c ≤ x := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ht ha.le))
  have hupper : x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg t.coe_nonneg ha.le))
  change c ≤ (1 + c) * coordinate 0 _ - coordinate 1 _
  rw [coordinate_flow, coordinate_flow, rates_zero, rates_one, exp_neg_mul_two]
  change c ≤ (1 + c) * x - x ^ 2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hupper) (sub_nonneg.mpr hlower)]

private theorem euler_in_halfSpace_iff {a : ℝ} (ha : 0 < a) {h : ℝ≥0} (hh : 0 < h) (c : ℝ) :
    c ≤ windowFunctional c (implicitEuler (consecutiveGenerator a) h) ↔
      c ≤ (1 + 2 * ((h : ℝ) * a))⁻¹ := by
  let u := (h : ℝ) * a
  have hu : 0 < u := mul_pos hh ha
  have hp : 0 < 1 + 2 * u := by positivity
  have hq : 0 < 1 + u := by positivity
  change c ≤ (1 + c) * coordinate 0 _ - coordinate 1 _ ↔ _
  rw [coordinate_euler ha, coordinate_euler ha, rates_zero, rates_one,
    show (h : ℝ) * (2 * a) = 2 * u by dsimp [u]; ring, ← sub_nonneg]
  have heq : (1 + c) * (1 + u)⁻¹ - (1 + 2 * u)⁻¹ - c =
      u / (1 + u) * ((1 + 2 * u)⁻¹ - c) := by
    field_simp; ring
  change 0 ≤ (1 + c) * (1 + u)⁻¹ - (1 + 2 * u)⁻¹ - c ↔ c ≤ (1 + 2 * u)⁻¹
  rw [heq, mul_nonneg_iff_of_pos_left (div_pos hu hq), sub_nonneg]

/-- For any nonnegative step duration, the window `[0,T]` supports a normalized
nonnegative finite mixture precisely when it reaches the stated minimum. -/
theorem implicitEuler_consecutive_mem_convexHull_iff {a : ℝ} (ha : 0 < a) (h T : ℝ≥0) :
    implicitEuler (consecutiveGenerator a) h ∈
      convexHull ℝ (exactFlow (consecutiveGenerator a) '' Iic T) ↔
        Real.log (1 + 2 * ((h : ℝ) * a)) / a ≤ (T : ℝ) := by
  constructor
  · intro hm
    rcases eq_or_lt_of_le (show 0 ≤ h from zero_le) with rfl | hh
    · simp
    let c := Real.exp (-((T : ℝ) * a))
    have hs : exactFlow (consecutiveGenerator a) '' Iic T ⊆ windowFunctional c ⁻¹' Ici c := by
      rintro _ ⟨t, ht, rfl⟩
      exact flow_in_halfSpace ha ht
    have hf := convexHull_min hs ((convex_Ici c).linear_preimage (windowFunctional c)) hm
    have hc := (euler_in_halfSpace_iff ha hh c).mp hf
    apply (div_le_iff₀ ha).2
    apply (Real.log_le_iff_le_exp (by positivity)).2
    rw [show Real.exp ((T : ℝ) * a) = c⁻¹ by simp [c, Real.exp_neg], ← inv_inv (1 + 2 * ((h : ℝ) * a))]
    exact inv_anti₀ (Real.exp_pos _) hc
  · intro hT
    obtain ⟨t, ht, θge, θle, hmix⟩ := implicitEuler_consecutive_eq_mix_exactFlow ha h
    have hmem (s : ℝ≥0) (hs : s ≤ T) : exactFlow (consecutiveGenerator a) s ∈
        convexHull ℝ (exactFlow (consecutiveGenerator a) '' Iic T) :=
      subset_convexHull ℝ _ (mem_image_of_mem _ hs)
    rw [hmix]
    exact (convex_convexHull ℝ _) (hmem 0 zero_le) (hmem t (ht.trans_le hT))
      (sub_nonneg.mpr θle) θge (sub_add_cancel 1 _)

/-- At unit duration the flow at `log 3` has base `1/3`. The time-zero atom
has base `1`. Both weights are rational. -/
theorem implicitEuler_diag_one_two_eq_mix_exactFlow :
    ∃ t : ℝ≥0, (t : ℝ) = Real.log 3 ∧ Real.exp (-(t : ℝ)) = 1 / 3 ∧
      implicitEuler (consecutiveGenerator 1) 1 =
        (1 / 4 : ℝ) • exactFlow (consecutiveGenerator 1) 0 +
          (3 / 4 : ℝ) • exactFlow (consecutiveGenerator 1) t := by
  obtain ⟨t, ht, _, _, hmix⟩ := implicitEuler_consecutive_eq_mix_exactFlow zero_lt_one 1
  norm_num at ht hmix
  exact ⟨t, ht, by rw [ht, Real.exp_neg, Real.exp_log (by norm_num), one_div],
    by simpa only [exactFlow_zero] using hmix⟩

/-- The sharp minimum for `diag(1,2)` at unit duration is `log 3`. -/
theorem implicitEuler_diag_one_two_mem_convexHull_iff (T : ℝ≥0) :
    implicitEuler (consecutiveGenerator 1) 1 ∈
      convexHull ℝ (exactFlow (consecutiveGenerator 1) '' Iic T) ↔ Real.log 3 ≤ (T : ℝ) := by
  simpa only [NNReal.coe_one, mul_one, one_mul, div_one, show (1 + 2 : ℝ) = 3 by norm_num] using
    implicitEuler_consecutive_mem_convexHull_iff zero_lt_one 1 T

/-- If `hL = diag(1,2)` and `h > 0`, the minimum physical window is `h * log 3`. -/
theorem implicitEuler_scaled_diag_one_two_mem_convexHull_iff {h : ℝ≥0} (hh : 0 < h) (T : ℝ≥0) :
    implicitEuler (consecutiveGenerator (h : ℝ)⁻¹) h ∈
      convexHull ℝ (exactFlow (consecutiveGenerator (h : ℝ)⁻¹) '' Iic T) ↔
        (h : ℝ) * Real.log 3 ≤ (T : ℝ) := by
  have hpos : 0 < (h : ℝ) := hh
  rw [implicitEuler_consecutive_mem_convexHull_iff (inv_pos.mpr hpos), mul_inv_cancel₀ hpos.ne']
  norm_num [div_eq_mul_inv, mul_comm]

/-- A window capped at one Euler duration can fail even for two positive rates. -/
theorem unit_window_obstruction :
    implicitEuler (consecutiveGenerator 1) 1 ∉
      convexHull ℝ (exactFlow (consecutiveGenerator 1) '' Iic 1) := by
  rw [implicitEuler_diag_one_two_mem_convexHull_iff]
  exact not_le.mpr ((Real.lt_log_iff_exp_lt (by norm_num)).2 Real.exp_one_lt_three)

/-- Every proposed uniform factor less than two fails for some two-rate generator
at unit duration. -/
theorem twice_step_window_sharp (C : ℝ≥0) (hC : C < 2) :
    ∃ a : ℝ, 0 < a ∧ implicitEuler (consecutiveGenerator a) 1 ∉
      convexHull ℝ (exactFlow (consecutiveGenerator a) '' Iic C) := by
  have hC' : (C : ℝ) < 2 := by exact_mod_cast hC
  let a := (2 - (C : ℝ)) / 4
  have ha : 0 < a := by dsimp [a]; linarith
  refine ⟨a, ha, ?_⟩
  rw [implicitEuler_consecutive_mem_convexHull_iff ha, not_le, NNReal.coe_one, one_mul]
  have hlt : (C : ℝ) < 2 / (1 + a) := by
    apply (lt_div_iff₀ (by positivity)).2
    have hmul := mul_le_mul_of_nonneg_right hC'.le ha.le
    dsimp [a] at hmul ⊢
    nlinarith only [hmul, hC']
  have hlog := Real.le_log_one_add_of_nonneg (x := 2 * a) (by positivity)
  refine hlt.trans_le ?_
  rw [le_div_iff₀ ha]
  calc
    2 / (1 + a) * a = 2 * (2 * a) / (2 * a + 2) := by field_simp; ring
    _ ≤ _ := hlog

end

/-- info: 'Max.BackwardEulerWindowControls.implicitEuler_consecutive_mem_convexHull_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms implicitEuler_consecutive_mem_convexHull_iff

/-- info: 'Max.BackwardEulerWindowControls.twice_step_window_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twice_step_window_sharp

end Max.BackwardEulerWindowControls
