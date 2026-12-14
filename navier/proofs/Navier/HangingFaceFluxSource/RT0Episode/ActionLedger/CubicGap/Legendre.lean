import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
The shifted Legendre polynomial of degree three is minus the third derivative of a
nonnegative Peano kernel `K` that vanishes to third order at both panel ends:
`K''' = -P₃((t-a)/l)`. Three integrations by parts therefore turn its moment against a
function into the moment of the third derivative against `K`, with no endpoint terms. A
lower bound on that derivative bounds the squared misfit of every quadratic on the panel.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CubicGap

noncomputable section

/-- The shifted Legendre polynomial `P₃` on `[0,1]`. -/
def legendre3 (u : ℝ) : ℝ := 20 * u ^ 3 - 30 * u ^ 2 + 12 * u - 1

/-- Peano kernel of the third moment on `[a, a+l]`. -/
def kernel (a l t : ℝ) : ℝ := (t - a) ^ 3 * (a + l - t) ^ 3 / (6 * l ^ 3)

/-- First derivative of `kernel`. -/
def kernel1 (a l t : ℝ) : ℝ :=
  (t - a) ^ 2 * (a + l - t) ^ 2 * ((a + l - t) - (t - a)) / (2 * l ^ 3)

/-- Second derivative of `kernel`. Its derivative is `-legendre3 ((t-a)/l)`. -/
def kernel2 (a l t : ℝ) : ℝ :=
  (t - a) * (a + l - t) * ((t - a) ^ 2 - 3 * ((t - a) * (a + l - t)) + (a + l - t) ^ 2) /
    l ^ 3

theorem continuous_legendre3 : Continuous legendre3 := by
  unfold legendre3
  fun_prop

theorem continuous_kernel (a l : ℝ) : Continuous (kernel a l) := by
  unfold kernel
  fun_prop

theorem continuous_kernel1 (a l : ℝ) : Continuous (kernel1 a l) := by
  unfold kernel1
  fun_prop

theorem continuous_kernel2 (a l : ℝ) : Continuous (kernel2 a l) := by
  unfold kernel2
  fun_prop

private theorem hasDerivAt_left (a t : ℝ) : HasDerivAt (fun t : ℝ => t - a) 1 t :=
  (hasDerivAt_id t).sub_const a

private theorem hasDerivAt_right (a l t : ℝ) : HasDerivAt (fun t : ℝ => a + l - t) (-1) t := by
  simpa using (hasDerivAt_id t).const_sub (a + l)

theorem hasDerivAt_kernel (a l t : ℝ) : HasDerivAt (kernel a l) (kernel1 a l t) t := by
  have h := (((hasDerivAt_left a t).fun_pow 3).fun_mul
    ((hasDerivAt_right a l t).fun_pow 3)).div_const (6 * l ^ 3)
  refine h.congr_deriv ?_
  unfold kernel1
  norm_num
  ring

theorem hasDerivAt_kernel1 (a l t : ℝ) : HasDerivAt (kernel1 a l) (kernel2 a l t) t := by
  have h := ((((hasDerivAt_left a t).fun_pow 2).fun_mul
    ((hasDerivAt_right a l t).fun_pow 2)).fun_mul
    ((hasDerivAt_right a l t).fun_sub (hasDerivAt_left a t))).div_const (2 * l ^ 3)
  refine h.congr_deriv ?_
  unfold kernel2
  norm_num
  ring

theorem hasDerivAt_kernel2 (a : ℝ) {l : ℝ} (hl : l ≠ 0) (t : ℝ) :
    HasDerivAt (kernel2 a l) (-legendre3 ((t - a) / l)) t := by
  have x := hasDerivAt_left a t
  have y := hasDerivAt_right a l t
  have h := ((x.fun_mul y).fun_mul
    (((x.fun_pow 2).fun_sub ((x.fun_mul y).const_mul 3)).fun_add (y.fun_pow 2))).div_const (l ^ 3)
  refine h.congr_deriv ?_
  unfold legendre3
  field_simp
  ring

theorem kernel_nonneg {a l t : ℝ} (hl : 0 < l) (ht : t ∈ Icc a (a + l)) : 0 ≤ kernel a l t := by
  have h₁ : 0 ≤ t - a := sub_nonneg.mpr ht.1
  have h₂ : 0 ≤ a + l - t := by linarith [ht.2]
  unfold kernel
  positivity

/-- The kernel integrates to `l⁴/840`; on `[0,1]` this is `∫ u³(1-u)³ = 1/140` over `6`. -/
theorem integral_kernel (a : ℝ) {l : ℝ} (hl : l ≠ 0) :
    (∫ t in a..a + l, kernel a l t) = l ^ 4 / 840 := by
  let F : ℝ → ℝ := fun t =>
    (l ^ 3 * (t - a) ^ 4 / 4 - 3 * l ^ 2 * (t - a) ^ 5 / 5 + l * (t - a) ^ 6 / 2 -
      (t - a) ^ 7 / 7) / (6 * l ^ 3)
  have hF (t : ℝ) : HasDerivAt F (kernel a l t) t := by
    have x := hasDerivAt_left a t
    have h₁ := ((x.fun_pow 4).const_mul (l ^ 3)).div_const 4
    have h₂ := ((x.fun_pow 5).const_mul (3 * l ^ 2)).div_const 5
    have h₃ := ((x.fun_pow 6).const_mul l).div_const 2
    have h := (((h₁.fun_sub h₂).fun_add h₃).fun_sub ((x.fun_pow 7).div_const 7)).div_const
      (6 * l ^ 3)
    refine h.congr_deriv ?_
    unfold kernel
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    ((continuous_kernel a l).intervalIntegrable _ _)]
  dsimp only [F]
  field_simp
  ring

/-- The beta integral behind the constant: `∫₀¹ u³(1-u)³ = 1/140`. -/
theorem integral_beta : (∫ u in (0 : ℝ)..1, u ^ 3 * (1 - u) ^ 3) = 1 / 140 := by
  have h := integral_kernel 0 one_ne_zero
  simp only [kernel, sub_zero, zero_add, one_pow, mul_one, intervalIntegral.integral_div] at h
  linarith

/-- Three integrations by parts. The kernel and its first two derivatives vanish at both
ends, so no endpoint values of `f`, `f1` or `f2` enter. -/
theorem legendre_moment_eq {f f1 f2 f3 : ℝ → ℝ} {a l : ℝ} (hl : 0 < l)
    (hf : ContinuousOn f (Icc a (a + l))) (hf1 : ContinuousOn f1 (Icc a (a + l)))
    (hf2 : ContinuousOn f2 (Icc a (a + l)))
    (d1 : ∀ t ∈ Ioo a (a + l), HasDerivAt f (f1 t) t)
    (d2 : ∀ t ∈ Ioo a (a + l), HasDerivAt f1 (f2 t) t)
    (d3 : ∀ t ∈ Ioo a (a + l), HasDerivAt f2 (f3 t) t)
    (hf3 : IntervalIntegrable f3 volume a (a + l)) :
    (∫ t in a..a + l, f t * legendre3 ((t - a) / l)) = ∫ t in a..a + l, f3 t * kernel a l t := by
  have hab : a ≤ a + l := by linarith
  have hI : uIcc a (a + l) = Icc a (a + l) := uIcc_of_le hab
  have hO : Ioo (min a (a + l)) (max a (a + l)) = Ioo a (a + l) := by
    rw [min_eq_left hab, max_eq_right hab]
  have p3 : Continuous fun t => -legendre3 ((t - a) / l) :=
    (continuous_legendre3.comp ((continuous_id.sub continuous_const).div_const l)).neg
  have ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := f) (v := kernel2 a l) (u' := f1) (v' := fun t => -legendre3 ((t - a) / l))
    (hI ▸ hf) (continuous_kernel2 a l).continuousOn (hO ▸ d1)
    (fun t _ => hasDerivAt_kernel2 a hl.ne' t) (hf1.intervalIntegrable_of_Icc hab)
    (p3.intervalIntegrable _ _)
  have ibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := f1) (v := kernel1 a l) (u' := f2) (v' := kernel2 a l)
    (hI ▸ hf1) (continuous_kernel1 a l).continuousOn (hO ▸ d2)
    (fun t _ => hasDerivAt_kernel1 a l t) (hf2.intervalIntegrable_of_Icc hab)
    ((continuous_kernel2 a l).intervalIntegrable _ _)
  have ibp3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := f2) (v := kernel a l) (u' := f3) (v' := kernel1 a l)
    (hI ▸ hf2) (continuous_kernel a l).continuousOn (hO ▸ d3)
    (fun t _ => hasDerivAt_kernel a l t) hf3
    ((continuous_kernel1 a l).intervalIntegrable _ _)
  simp only [kernel, kernel1, kernel2, sub_self, add_sub_cancel_left, zero_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_mul, mul_zero, zero_div, sub_zero,
    zero_sub] at ibp1 ibp2 ibp3
  simp only [mul_neg, intervalIntegral.integral_neg] at ibp1
  unfold kernel
  linarith

/-- **L1.** A third derivative at least `m` on the open panel gives the Legendre moment
lower bound `m l⁴ / 840`. The bound is attained by `m (t-a)³ / 6`. -/
theorem legendre_moment_lower {f f1 f2 f3 : ℝ → ℝ} {a l m : ℝ} (hl : 0 < l)
    (hf : ContinuousOn f (Icc a (a + l))) (hf1 : ContinuousOn f1 (Icc a (a + l)))
    (hf2 : ContinuousOn f2 (Icc a (a + l)))
    (d1 : ∀ t ∈ Ioo a (a + l), HasDerivAt f (f1 t) t)
    (d2 : ∀ t ∈ Ioo a (a + l), HasDerivAt f1 (f2 t) t)
    (d3 : ∀ t ∈ Ioo a (a + l), HasDerivAt f2 (f3 t) t)
    (hf3 : IntervalIntegrable f3 volume a (a + l)) (hm : ∀ t ∈ Ioo a (a + l), m ≤ f3 t) :
    m * l ^ 4 / 840 ≤ ∫ t in a..a + l, f t * legendre3 ((t - a) / l) := by
  have hab : a ≤ a + l := by linarith
  rw [legendre_moment_eq hl hf hf1 hf2 d1 d2 d3 hf3]
  calc
    _ = ∫ t in a..a + l, m * kernel a l t := by
      rw [intervalIntegral.integral_const_mul, integral_kernel a hl.ne']
      ring
    _ ≤ _ := intervalIntegral.integral_mono_on_of_le_Ioo hab
      (((continuous_kernel a l).intervalIntegrable _ _).const_mul m)
      (hf3.mul_continuousOn (continuous_kernel a l).continuousOn)
      (fun t ht => mul_le_mul_of_nonneg_right (hm t ht) (kernel_nonneg hl (Ioo_subset_Icc_self ht)))

/-- Equality in L1 for the cubic with constant third derivative. -/
theorem legendre_moment_cubic (a : ℝ) {l : ℝ} (hl : 0 < l) (m : ℝ) :
    (∫ t in a..a + l, m * (t - a) ^ 3 / 6 * legendre3 ((t - a) / l)) = m * l ^ 4 / 840 := by
  have x (t : ℝ) := hasDerivAt_left a t
  rw [legendre_moment_eq (f1 := fun t => m * (t - a) ^ 2 / 2) (f2 := fun t => m * (t - a))
    (f3 := fun _ => m) hl (by fun_prop) (by fun_prop) (by fun_prop)
    (fun t _ => (((x t).fun_pow 3).const_mul m).div_const 6 |>.congr_deriv (by norm_num; ring))
    (fun t _ => (((x t).fun_pow 2).const_mul m).div_const 2 |>.congr_deriv (by norm_num; ring))
    (fun t _ => ((x t).const_mul m).congr_deriv (by ring)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_kernel a hl.ne']
  ring

private theorem hasDerivAt_unit (a l t : ℝ) : HasDerivAt (fun t : ℝ => (t - a) / l) (1 / l) t :=
  (hasDerivAt_left a t).div_const l

theorem integral_legendre_sq (a : ℝ) {l : ℝ} (hl : 0 < l) :
    (∫ t in a..a + l, legendre3 ((t - a) / l) ^ 2) = l / 7 := by
  have u (t : ℝ) := hasDerivAt_unit a l t
  have hl' := hl.ne'
  have e : (∫ t in a..a + l, legendre3 ((t - a) / l) ^ 2) =
      ∫ t in a..a + l, legendre3 ((t - a) / l) * legendre3 ((t - a) / l) :=
    intervalIntegral.integral_congr fun t _ => sq _
  rw [e, legendre_moment_eq (f := fun t => legendre3 ((t - a) / l))
    (f1 := fun t => (60 * ((t - a) / l) ^ 2 - 60 * ((t - a) / l) + 12) / l)
    (f2 := fun t => (120 * ((t - a) / l) - 60) / l ^ 2) (f3 := fun _ => 120 / l ^ 3) hl
    ((continuous_legendre3.comp ((continuous_id.sub continuous_const).div_const l)).continuousOn)
    (by fun_prop) (by fun_prop)
    (fun t _ => ((((u t).fun_pow 3).const_mul 20).fun_sub (((u t).fun_pow 2).const_mul 30)
      |>.fun_add ((u t).const_mul 12) |>.sub_const 1).congr_deriv
        (by norm_num; field_simp; ring))
    (fun t _ => ((((u t).fun_pow 2).const_mul 60).fun_sub ((u t).const_mul 60)
      |>.add_const 12 |>.div_const l).congr_deriv (by norm_num; field_simp; ring))
    (fun t _ => (((u t).const_mul 120).sub_const 60 |>.div_const (l ^ 2)).congr_deriv
      (by field_simp)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_kernel a hl']
  field_simp
  ring

/-- A polynomial of degree at most two is orthogonal to the scaled `P₃` on every panel. -/
theorem integral_mul_legendre_eq_zero (a : ℝ) {l : ℝ} (hl : 0 < l) {r : Polynomial ℝ}
    (hr : r.natDegree ≤ 2) :
    (∫ t in a..a + l, r.eval t * legendre3 ((t - a) / l)) = 0 := by
  have r3 : (Polynomial.derivative (Polynomial.derivative (Polynomial.derivative r))) = 0 :=
    Polynomial.iterate_derivative_eq_zero (x := 3) (by omega)
  rw [legendre_moment_eq (f3 := fun _ => 0) hl r.continuous.continuousOn
    (Polynomial.continuous _).continuousOn (Polynomial.continuous _).continuousOn
    (fun t _ => r.hasDerivAt t) (fun t _ => (Polynomial.derivative r).hasDerivAt t)
    (fun t _ => by simpa [r3] using (Polynomial.derivative (Polynomial.derivative r)).hasDerivAt t)
    intervalIntegrable_const]
  simp

/-- **L2.** Every quadratic misses a function with third derivative at least `m ≥ 0` by
`m² l⁷ / 100800` in squared `L²` norm on a panel of length `l`. -/
theorem quadratic_misfit_lower {f f1 f2 f3 : ℝ → ℝ} {a l m : ℝ} (hl : 0 < l) (hm0 : 0 ≤ m)
    (hf : ContinuousOn f (Icc a (a + l))) (hf1 : ContinuousOn f1 (Icc a (a + l)))
    (hf2 : ContinuousOn f2 (Icc a (a + l)))
    (d1 : ∀ t ∈ Ioo a (a + l), HasDerivAt f (f1 t) t)
    (d2 : ∀ t ∈ Ioo a (a + l), HasDerivAt f1 (f2 t) t)
    (d3 : ∀ t ∈ Ioo a (a + l), HasDerivAt f2 (f3 t) t)
    (hf3 : IntervalIntegrable f3 volume a (a + l)) (hm : ∀ t ∈ Ioo a (a + l), m ≤ f3 t)
    {r : Polynomial ℝ} (hr : r.natDegree ≤ 2) :
    m ^ 2 * l ^ 7 / 100800 ≤ ∫ t in a..a + l, (r.eval t - f t) ^ 2 := by
  have hab : a ≤ a + l := by linarith
  have r3 : (Polynomial.derivative (Polynomial.derivative (Polynomial.derivative r))) = 0 :=
    Polynomial.iterate_derivative_eq_zero (x := 3) (by omega)
  have hP : Continuous fun t => legendre3 ((t - a) / l) :=
    continuous_legendre3.comp ((continuous_id.sub continuous_const).div_const l)
  have hx : ContinuousOn (fun t => f t - r.eval t) (Icc a (a + l)) :=
    hf.sub r.continuous.continuousOn
  have moment := legendre_moment_lower (f := fun t => f t - r.eval t)
    (f1 := fun t => f1 t - (Polynomial.derivative r).eval t)
    (f2 := fun t => f2 t - (Polynomial.derivative (Polynomial.derivative r)).eval t)
    hl hx (hf1.sub (Polynomial.continuous _).continuousOn)
    (hf2.sub (Polynomial.continuous _).continuousOn)
    (fun t ht => (d1 t ht).fun_sub (r.hasDerivAt t))
    (fun t ht => (d2 t ht).fun_sub ((Polynomial.derivative r).hasDerivAt t))
    (fun t ht => by
      simpa [r3] using (d3 t ht).fun_sub
        ((Polynomial.derivative (Polynomial.derivative r)).hasDerivAt t))
    hf3 hm
  set c := m * l ^ 3 / 120 with hc
  have hint₁ : IntervalIntegrable (fun t => (f t - r.eval t) * legendre3 ((t - a) / l))
      volume a (a + l) := (hx.mul hP.continuousOn).intervalIntegrable_of_Icc hab
  have hint₂ : IntervalIntegrable (fun t => legendre3 ((t - a) / l) ^ 2) volume a (a + l) :=
    (hP.pow 2).intervalIntegrable _ _
  have hint₃ : IntervalIntegrable (fun t => (r.eval t - f t) ^ 2) volume a (a + l) :=
    ((r.continuous.continuousOn.sub hf).pow 2).intervalIntegrable_of_Icc hab
  have lower := intervalIntegral.integral_mono_on hab ((hint₁.const_mul (2 * c)).sub
    (hint₂.const_mul (c ^ 2))) hint₃ (fun t _ => by
      nlinarith [sq_nonneg (f t - r.eval t - c * legendre3 ((t - a) / l))])
  rw [intervalIntegral.integral_sub (hint₁.const_mul _) (hint₂.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_legendre_sq a hl] at lower
  have scaled := mul_le_mul_of_nonneg_left moment (by positivity : 0 ≤ 2 * c)
  calc
    _ = 2 * c * (m * l ^ 4 / 840) - c ^ 2 * (l / 7) := by rw [hc]; ring
    _ ≤ _ := by linarith

/-- Orthogonality on the unit interval. -/
theorem integral_mul_legendre3 {r : Polynomial ℝ} (hr : r.natDegree ≤ 2) :
    (∫ u in (0 : ℝ)..1, r.eval u * legendre3 u) = 0 := by
  simpa using integral_mul_legendre_eq_zero 0 one_pos hr

theorem integral_legendre3_sq : (∫ u in (0 : ℝ)..1, legendre3 u ^ 2) = 1 / 7 := by
  simpa using integral_legendre_sq 0 one_pos

/-- Rodrigues' formula: `P₃ = (1/6) d³/du³ (u³ (u-1)³)`. -/
theorem legendre3_rodrigues (u : ℝ) :
    legendre3 u = iteratedDeriv 3 (fun u : ℝ => u ^ 3 * (u - 1) ^ 3) u / 6 := by
  have x (v : ℝ) := hasDerivAt_id' v
  have y (v : ℝ) := (hasDerivAt_id' v).sub_const 1
  have k₁ : deriv (fun u : ℝ => u ^ 3 * (u - 1) ^ 3) =
      fun u => 3 * u ^ 2 * (u - 1) ^ 3 + 3 * u ^ 3 * (u - 1) ^ 2 := by
    funext v
    exact (((x v).fun_pow 3).fun_mul ((y v).fun_pow 3)).deriv.trans (by norm_num; ring)
  have k₂ : deriv (fun u : ℝ => 3 * u ^ 2 * (u - 1) ^ 3 + 3 * u ^ 3 * (u - 1) ^ 2) =
      fun u => 6 * u * (u - 1) ^ 3 + 18 * u ^ 2 * (u - 1) ^ 2 + 6 * u ^ 3 * (u - 1) := by
    funext v
    exact (((((x v).fun_pow 2).const_mul 3).fun_mul ((y v).fun_pow 3)).fun_add
      ((((x v).fun_pow 3).const_mul 3).fun_mul ((y v).fun_pow 2))).deriv.trans
        (by norm_num; ring)
  have k₃ : deriv (fun u : ℝ => 6 * u * (u - 1) ^ 3 + 18 * u ^ 2 * (u - 1) ^ 2 +
      6 * u ^ 3 * (u - 1)) = fun u => 6 * legendre3 u := by
    funext v
    exact (((((x v).const_mul 6).fun_mul ((y v).fun_pow 3)).fun_add
      ((((x v).fun_pow 2).const_mul 18).fun_mul ((y v).fun_pow 2))).fun_add
      ((((x v).fun_pow 3).const_mul 6).fun_mul (y v))).deriv.trans
        (by unfold legendre3; norm_num; ring)
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, k₁, k₂, k₃]
  ring

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CubicGap
