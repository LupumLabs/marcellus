import Max.Hypotheses.Electrostatics.KernelCircleBasic
import Max.Hypotheses.Electrostatics.KernelLatitudeShape
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Differentiation of circular moments

All moments include the Poisson numerator. On a compact neighborhood of each
interior height the derivative is jointly continuous, so it has a uniform
integrable majorant over the circle.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Circle

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped Interval

variable {r c t : ℝ}

/-- The denominator before taking the square root. -/
def radicand (r c t φ : ℝ) := 1+r^2-2*r*dot c t φ

/-- Pointwise kernel with denominator exponent `n/2`. -/
def ray (n : ℕ) (r c t φ : ℝ) := (1-r^2) / (Real.sqrt (radicand r c t φ))^n

/-- Angular moment with the same numerator and normalization as the profile. -/
def moment (n : ℕ) (r c t : ℝ) := average (ray n r c t)

/-- Companion of exponent one half. -/
def J := moment 1

/-- Companion of exponent five halves. -/
def K := moment 5

theorem radicand_pos (hr : 0 < r) (hr' : r < 1)
    (hc : c ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (-1:ℝ) 1) (φ : ℝ) :
    0 < radicand r c t φ :=
  denom_pos hr hr' (dot_mem hc ht φ).2

theorem ray_pos (n : ℕ) (hr : 0 < r) (hr' : r < 1)
    (hc : c ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (-1:ℝ) 1) (φ : ℝ) :
    0 < ray n r c t φ :=
  div_pos (by nlinarith) (pow_pos (Real.sqrt_pos.2 (radicand_pos hr hr' hc ht φ)) n)

theorem ray_step (n : ℕ) (hr : 0 < r) (hr' : r < 1)
    (hc : c ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (-1:ℝ) 1) (φ : ℝ) :
    ray n r c t φ = radicand r c t φ * ray (n+2) r c t φ := by
  have hd := radicand_pos hr hr' hc ht φ
  unfold ray
  rw [pow_add, Real.sq_sqrt hd.le]
  have hs := Real.sqrt_pos.2 hd
  field_simp

theorem ray_cont (n : ℕ) (hr : 0 < r) (hr' : r < 1)
    (hc : c ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (-1:ℝ) 1) :
    Continuous (ray n r c t) := by
  unfold ray
  refine continuous_const.div ?_ fun φ =>
    pow_ne_zero _ (Real.sqrt_pos.2 (radicand_pos hr hr' hc ht φ)).ne'
  unfold radicand dot
  fun_prop

theorem moment_cont (n : ℕ) (hr : 0 < r) (hr' : r < 1) (hc : c ∈ Icc (-1:ℝ) 1) :
    ContinuousOn (moment n r c) (Icc (-1) 1) := by
  have h : Continuous (Function.uncurry
      (fun x : Icc (-1:ℝ) 1 => ray n r c x)) := by
    unfold Function.uncurry ray
    refine continuous_const.div ?_ fun p =>
      pow_ne_zero _ (Real.sqrt_pos.2 (radicand_pos hr hr' hc p.1.2 p.2)).ne'
    unfold radicand dot
    fun_prop
  exact continuousOn_iff_continuous_restrict.2
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) h 0 (2*Real.pi)).div_const _)

theorem profile_cont (hr : 0 < r) (hr' : r < 1) (hc : c ∈ Icc (-1:ℝ) 1) :
    ContinuousOn (profile r c) (Icc (-1) 1) := moment_cont 3 hr hr' hc

theorem interior_pos (ht : t ∈ Ioo (-1:ℝ) 1) : 0 < 1-t^2 := by
  nlinarith [ht.1, ht.2]

theorem deriv_ray_aux {d : ℝ → ℝ} {d' x : ℝ} (n : ℕ) (r : ℝ)
    (hd : HasDerivAt d d' x) (hp : 0 < d x) :
    HasDerivAt (fun y => (1-r^2) / (Real.sqrt (d y))^(n+1))
      (-((n:ℝ)+1) * d' / 2 * ((1-r^2) / (Real.sqrt (d x))^(n+1+2))) x := by
  have hs := Real.sqrt_pos.2 hp
  apply ((hasDerivAt_const x (1-r^2)).fun_div
    ((hd.sqrt hp.ne').fun_pow (n+1)) (pow_ne_zero _ hs.ne')).congr_deriv
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_add, pow_one]
  have hsn := pow_pos hs n
  field_simp
  ring

private theorem deriv_radicand (r c φ : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun x => radicand r c x φ)
      (((1+r^2)*t-2*r*c - t*radicand r c t φ) / (1-t^2)) t := by
  have hw := interior_pos ht
  have hs := Real.sqrt_pos.2 hw
  have hid := hasDerivAt_id' t
  have h := (((hid.fun_pow 2).const_sub 1).sqrt hw.ne').const_mul (Real.sqrt (1-c^2))
  apply ((((hid.const_mul c).fun_add (h.mul_const (Real.cos φ))).const_mul
    (2*r)).const_sub (1+r^2)).congr_deriv
  unfold radicand dot
  norm_num
  field_simp
  linear_combination -2*r*Real.sqrt (1-c^2)*Real.cos φ*t*Real.sq_sqrt hw.le

/-- The height derivative, expressed linearly in consecutive moments. -/
def slope (n : ℕ) (r c t φ : ℝ) :=
  ((n:ℝ)*t*ray n r c t φ - (n:ℝ)*((1+r^2)*t-2*r*c)*ray (n+2) r c t φ) /
    (2*(1-t^2))

private theorem deriv_ray (n : ℕ) (hr : 0 < r) (hr' : r < 1)
    (hc : c ∈ Icc (-1:ℝ) 1) (ht : t ∈ Ioo (-1:ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun x => ray (n+1) r c x φ) (slope (n+1) r c t φ) t := by
  have ht' := Ioo_subset_Icc_self ht
  apply (deriv_ray_aux n r (deriv_radicand r c φ ht)
    (radicand_pos hr hr' hc ht' φ)).congr_deriv
  unfold slope
  rw [ray_step (n+1) hr hr' hc ht' φ]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  unfold ray
  ring

theorem slope_cont (n : ℕ) (hr : 0 < r) (hr' : r < 1)
    (hc : c ∈ Icc (-1:ℝ) 1) (ht : t ∈ Ioo (-1:ℝ) 1) :
    Continuous (slope n r c t) := by
  have h := fun m => ray_cont m hr hr' hc (Ioo_subset_Icc_self ht)
  exact ((continuous_const.mul (h n)).sub (continuous_const.mul (h (n+2)))).div_const _

private theorem slope_joint (n : ℕ) (hr : 0 < r) (hr' : r < 1)
    (hc : c ∈ Icc (-1:ℝ) 1) :
    ContinuousOn (Function.uncurry (slope n r c)) (Ioo (-1:ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  have h (m : ℕ) : ContinuousOn (Function.uncurry (ray m r c))
      (Ioo (-1:ℝ) 1 ×ˢ (univ : Set ℝ)) := by
    unfold Function.uncurry ray
    refine continuousOn_const.div ?_ fun p hp =>
      pow_ne_zero _ (Real.sqrt_pos.2 (radicand_pos hr hr' hc (Ioo_subset_Icc_self hp.1) p.2)).ne'
    unfold radicand dot
    fun_prop
  refine ContinuousOn.div (ContinuousOn.sub (ContinuousOn.mul ?_ (h n))
    (ContinuousOn.mul ?_ (h (n+2)))) ?_ ?_
  · fun_prop
  · fun_prop
  · fun_prop
  · exact fun _ hp => (mul_pos (by norm_num) (interior_pos hp.1)).ne'

theorem hasDerivAt_average (n : ℕ) (hr : 0 < r) (hr' : r < 1)
    (hc : c ∈ Icc (-1:ℝ) 1) (ht : t ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (moment (n+1) r c) (average (slope (n+1) r c t)) t := by
  obtain ⟨S, hS, hSt, hs⟩ := exists_compact_subset isOpen_Ioo ht
  have hcomp := hS.prod (isCompact_uIcc (a := (0:ℝ)) (b := 2*Real.pi))
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn ((slope_joint (n+1) hr hr' hc).mono
      (prod_mono hs (subset_univ _)))
  have h := ray_cont (n+1) hr hr' hc (Ioo_subset_Icc_self ht)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := ray (n+1) r c) (F' := slope (n+1) r c) (bound := fun _ => M)
    (a := 0) (b := 2*Real.pi) (μ := volume) (mem_interior_iff_mem_nhds.mp hSt)
    ?_ (h.intervalIntegrable _ _) (slope_cont _ hr hr' hc ht).aestronglyMeasurable
    ?_ intervalIntegrable_const ?_).2.div_const _
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx
    exact (ray_cont _ hr hr' hc hx).aestronglyMeasurable
  · exact ae_of_all _ fun φ hφ x hx => hM (x,φ) ⟨hx, uIoc_subset_uIcc hφ⟩
  · exact ae_of_all _ fun φ _ x hx => deriv_ray n hr hr' hc (hs hx) φ

theorem deriv_moment (n : ℕ) (hr : 0 < r) (hr' : r < 1)
    (hc : c ∈ Icc (-1:ℝ) 1) (ht : t ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (moment (n+1) r c) ((((n:ℝ)+1)*t*moment (n+1) r c t -
      ((n:ℝ)+1)*((1+r^2)*t-2*r*c)*moment (n+1+2) r c t) / (2*(1-t^2))) t := by
  apply (hasDerivAt_average n hr hr' hc ht).congr_deriv
  have h := fun m => ray_cont m hr hr' hc (Ioo_subset_Icc_self ht)
  unfold moment average slope
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · push_cast
    ring
  · exact (continuous_const.mul (h (n+1))).intervalIntegrable _ _
  · exact (continuous_const.mul (h (n+1+2))).intervalIntegrable _ _

end

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Circle
