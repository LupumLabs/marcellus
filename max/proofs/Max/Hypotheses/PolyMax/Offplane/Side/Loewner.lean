import Max.Hypotheses.PolyMax.Offplane.Side.Kernel
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.LinearCombination

/-! # Positivity of the divided differences

Represent the divided difference of a fractional power as an integral of rank-one
kernels. This gives positivity for repeated as well as distinct nodes. The same
representation pairs a square of differences with a nonnegative graph form, even
when individual edge weights can be negative.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Side

open MeasureTheory Set Real Filter Topology

set_option autoImplicit false

/-- The integrand t ^ p / ((t + x) (t + y)) whose integral over t > 0 gives the divided
difference of the power p at x and y. -/
noncomputable def dividedIntegrand (p x y t : ℝ) : ℝ :=
  t ^ p * ((t + x)⁻¹ * (t + y)⁻¹)

/-- The constant of the integral representation of the power p: the integral over t > 0 of
`rpowIntegrand₀₁ p t 1`. -/
noncomputable def powerConst (p : ℝ) : ℝ :=
  ∫ t in Ioi 0, rpowIntegrand₀₁ p t 1

/-- The divided difference of the power p at x and y as an integral: the integral over
t > 0 of `dividedIntegrand p x y t`, divided by `powerConst p`. -/
noncomputable def divided (p x y : ℝ) : ℝ :=
  (powerConst p)⁻¹ * ∫ t in Ioi 0, dividedIntegrand p x y t

variable {p : ℝ}

/-- For 0 < p < 1 the constant `powerConst p` is positive. -/
theorem powerConst_pos (hp : p ∈ Ioo (0 : ℝ) 1) : 0 < powerConst p :=
  integral_rpowIntegrand₀₁_one_pos hp

/-- For x, y ≥ 0 and t > 0 the integrand `dividedIntegrand p x y t` is nonnegative. -/
theorem dividedIntegrand_nonneg {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    0 ≤ dividedIntegrand p x y t := by
  unfold dividedIntegrand
  have h0 := Real.rpow_nonneg ht.le p
  have h1 : 0 ≤ (t + x)⁻¹ := inv_nonneg.mpr (by linarith)
  have h2 : 0 ≤ (t + y)⁻¹ := inv_nonneg.mpr (by linarith)
  exact mul_nonneg h0 (mul_nonneg h1 h2)

/-- For x, y ≥ 0 and t > 0 the difference of `rpowIntegrand₀₁ p t` at x and y is x - y times
`dividedIntegrand p x y t`. -/
theorem rpowIntegrand_sub {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    rpowIntegrand₀₁ p t x - rpowIntegrand₀₁ p t y = (x - y) * dividedIntegrand p x y t := by
  have h1 : t + x ≠ 0 := (by linarith : (0 : ℝ) < t + x).ne'
  have h2 : t + y ≠ 0 := (by linarith : (0 : ℝ) < t + y).ne'
  have h3 : t ≠ 0 := ht.ne'
  unfold rpowIntegrand₀₁ dividedIntegrand
  have e : t⁻¹ - (t + x)⁻¹ - (t⁻¹ - (t + y)⁻¹) = (x - y) * ((t + x)⁻¹ * (t + y)⁻¹) := by
    field_simp
    ring
  linear_combination t ^ p * e

/-- For 0 < p < 1, x ≥ 0 and y > 0 the integrand `dividedIntegrand p x y` is integrable over
t > 0. -/
theorem integrableOn_dividedIntegrand (hp : p ∈ Ioo (0 : ℝ) 1) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 < y) : IntegrableOn (dividedIntegrand p x y) (Ioi 0) := by
  have hdom : IntegrableOn (fun t => y⁻¹ * rpowIntegrand₀₁ p t y) (Ioi 0) :=
    (integrableOn_rpowIntegrand₀₁_Ioi hp hy.le).const_mul y⁻¹
  refine Integrable.mono' hdom ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    unfold dividedIntegrand
    refine ContinuousOn.mul (Real.continuous_rpow_const hp.1.le).continuousOn ?_
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.inv₀ (by fun_prop)
        fun t ht => (by linarith [mem_Ioi.mp ht] : (0 : ℝ) < t + x).ne'
    · exact ContinuousOn.inv₀ (by fun_prop)
        fun t ht => (by linarith [mem_Ioi.mp ht] : (0 : ℝ) < t + y).ne'
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht' : 0 < t := ht
    rw [Real.norm_of_nonneg (dividedIntegrand_nonneg hx hy.le ht')]
    have h2 : t + y ≠ 0 := (by linarith : (0 : ℝ) < t + y).ne'
    have h3 : t ≠ 0 := ht'.ne'
    have h4 : y ≠ 0 := hy.ne'
    have e0 : y⁻¹ * (t⁻¹ - (t + y)⁻¹) = t⁻¹ * (t + y)⁻¹ := by
      field_simp
      ring
    have e : y⁻¹ * rpowIntegrand₀₁ p t y = t ^ p * (t⁻¹ * (t + y)⁻¹) := by
      unfold rpowIntegrand₀₁
      linear_combination t ^ p * e0
    rw [e]
    unfold dividedIntegrand
    have hpow := Real.rpow_nonneg ht'.le p
    have h5 : (t + x)⁻¹ ≤ t⁻¹ := inv_anti₀ ht' (by linarith)
    have h6 : 0 ≤ (t + y)⁻¹ := inv_nonneg.mpr (by linarith)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 h6) hpow

/-- For 0 < p < 1 and positive x, y, `divided p x y` times x - y is x ^ p - y ^ p. -/
theorem divided_mul_sub (hp : p ∈ Ioo (0 : ℝ) 1) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    divided p x y * (x - y) = x ^ p - y ^ p := by
  have ix := integrableOn_rpowIntegrand₀₁_Ioi hp hx.le
  have iy := integrableOn_rpowIntegrand₀₁_Ioi hp hy.le
  have hsub : (∫ t in Ioi 0, rpowIntegrand₀₁ p t x) - ∫ t in Ioi 0, rpowIntegrand₀₁ p t y
      = (x - y) * ∫ t in Ioi 0, dividedIntegrand p x y t := by
    calc (∫ t in Ioi 0, rpowIntegrand₀₁ p t x) - ∫ t in Ioi 0, rpowIntegrand₀₁ p t y
        = ∫ t in Ioi 0, (rpowIntegrand₀₁ p t x - rpowIntegrand₀₁ p t y) := (integral_sub ix iy).symm
      _ = ∫ t in Ioi 0, (x - y) * dividedIntegrand p x y t :=
          setIntegral_congr_fun measurableSet_Ioi fun t ht => rpowIntegrand_sub hx.le hy.le ht
      _ = (x - y) * ∫ t in Ioi 0, dividedIntegrand p x y t := integral_const_mul _ _
  have ex := rpow_eq_const_mul_integral hp hx.le
  have ey := rpow_eq_const_mul_integral hp hy.le
  rw [ex, ey, ← mul_sub, hsub]
  unfold divided powerConst
  ring

/-- For 0 < p < 1 the kernel `divided p` is positive semidefinite on every finite family of
positive nodes x i. -/
theorem divided_psd (hp : p ∈ Ioo (0 : ℝ) 1) {ι : Type*} [Fintype ι] (x v : ι → ℝ)
    (hx : ∀ i, 0 < x i) : 0 ≤ ∑ i, ∑ j, v i * v j * divided p (x i) (x j) := by
  have hc := (powerConst_pos hp).le
  have hint : ∀ i j,
      IntegrableOn (fun t => v i * v j * dividedIntegrand p (x i) (x j) t) (Ioi 0) :=
    fun i j => (integrableOn_dividedIntegrand hp (hx i).le (hx j)).const_mul _
  have e : ∑ i, ∑ j, v i * v j * divided p (x i) (x j)
      = (powerConst p)⁻¹ * ∫ t in Ioi 0, ∑ i, ∑ j,
          v i * v j * dividedIntegrand p (x i) (x j) t := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    unfold divided
    ring
  rw [e]
  refine mul_nonneg (inv_nonneg.mpr hc) (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_)
  have ht' : 0 < t := ht
  have sq' : ∑ i, ∑ j, v i * v j * dividedIntegrand p (x i) (x j) t
      = t ^ p * (∑ i, v i * (t + x i)⁻¹) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold dividedIntegrand
    ring
  rw [sq']
  exact mul_nonneg (Real.rpow_nonneg ht'.le p) (sq_nonneg _)

/-- For 0 < p < 1 the kernel `divided p` decreases in each variable on the positive reals:
for positive x' ≤ x and y' ≤ y, `divided p x y ≤ divided p x' y'`. -/
theorem divided_le_divided (hp : p ∈ Ioo (0 : ℝ) 1) {x y x' y' : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hx' : 0 < x') (hy' : 0 < y') (h1 : x' ≤ x) (h2 : y' ≤ y) :
    divided p x y ≤ divided p x' y' := by
  unfold divided
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (powerConst_pos hp).le)
  refine setIntegral_mono_on (integrableOn_dividedIntegrand hp hx.le hy)
    (integrableOn_dividedIntegrand hp hx'.le hy') measurableSet_Ioi fun t ht => ?_
  have ht' : 0 < t := ht
  unfold dividedIntegrand
  have hpow := Real.rpow_nonneg ht'.le p
  have a1 : (t + x)⁻¹ ≤ (t + x')⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have a2 : (t + y)⁻¹ ≤ (t + y')⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have b1 : 0 ≤ (t + y)⁻¹ := inv_nonneg.mpr (by linarith)
  have b2 : 0 ≤ (t + x')⁻¹ := inv_nonneg.mpr (by linarith)
  exact mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 b1 b2) hpow

/-- For 0 < p < 1 and x > 0, on the diagonal `divided p x x` is the derivative p x ^ (p - 1)
of the power p. -/
theorem divided_self (hp : p ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : 0 < x) :
    divided p x x = p * x ^ (p - 1) := by
  have hd : HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ (p - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto hd.tendsto_slope_zero_left ?_
    refine Filter.eventually_of_mem (Ioo_mem_nhdsLT (neg_lt_zero.mpr hx)) fun h hh => ?_
    show divided p x x ≤ h⁻¹ • ((x + h) ^ p - x ^ p)
    have h1 : 0 < x + h := by linarith [hh.1]
    have h2 : h ≠ 0 := hh.2.ne
    have key := divided_mul_sub hp h1 hx
    have e : x + h - x = h := by ring
    rw [e] at key
    have hle : divided p x x ≤ divided p (x + h) x :=
      divided_le_divided hp hx hx h1 hx (by linarith [hh.2]) le_rfl
    rw [smul_eq_mul, ← key, mul_comm _ h, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    exact hle
  · refine le_of_tendsto hd.tendsto_slope_zero_right ?_
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun h hh => ?_
    show h⁻¹ • ((x + h) ^ p - x ^ p) ≤ divided p x x
    have hpos : 0 < h := hh
    have h1 : 0 < x + h := by linarith
    have h2 : h ≠ 0 := hpos.ne'
    have key := divided_mul_sub hp hx h1
    have key' : divided p x (x + h) * h = (x + h) ^ p - x ^ p := by linear_combination -key
    have hle : divided p x (x + h) ≤ divided p x x :=
      divided_le_divided hp hx h1 hx hx le_rfl (by linarith)
    rw [smul_eq_mul, ← key', mul_comm _ h, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    exact hle

/-- For t > 0 and a natural number m, the power m / 5 of t⁵ is t ^ m. -/
theorem rpow_fifth {t : ℝ} (ht : 0 < t) (m : ℕ) : (t ^ 5) ^ ((m : ℝ) / 5) = t ^ m := by
  have e : ((5 : ℕ) : ℝ) * ((m : ℝ) / 5) = (m : ℝ) := by push_cast; ring
  rw [← Real.rpow_natCast t 5, ← Real.rpow_mul ht.le, e, Real.rpow_natCast]

/-- For t > 0 and a natural number m, the power m / 5 - 1 of t⁵ is t ^ m / t⁵. -/
theorem rpow_fifth_sub_one {t : ℝ} (ht : 0 < t) (m : ℕ) :
    (t ^ 5) ^ ((m : ℝ) / 5 - 1) = t ^ m / t ^ 5 := by
  rw [Real.rpow_sub_one (by positivity), rpow_fifth ht]

/-- For 0 < p < 1 and positive t, s, let N be a real with N (t - s) = (t⁵) ^ p - (s⁵) ^ p
and, if t = s, N = p (t⁵) ^ (p - 1) hom4 t t. Then `divided p` at t⁵ and s⁵ is
N / hom4 t s. -/
theorem divided_eq_div (hp : p ∈ Ioo (0 : ℝ) 1) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (N : ℝ)
    (hN : N * (t - s) = (t ^ 5) ^ p - (s ^ 5) ^ p)
    (hdiag : t = s → N = p * (t ^ 5) ^ (p - 1) * hom4 t t) :
    divided p (t ^ 5) (s ^ 5) = N / hom4 t s := by
  have hS := (hom4_pos ht hs).ne'
  rw [eq_div_iff hS]
  by_cases hts : t = s
  · have hd := hdiag hts
    subst hts
    rw [divided_self hp (by positivity), hd]
  · have key := divided_mul_sub hp (x := t ^ 5) (y := s ^ 5) (by positivity) (by positivity)
    have h1 : t - s ≠ 0 := sub_ne_zero.mpr hts
    rw [← hN, ← hom4_mul_sub, ← mul_assoc] at key
    exact mul_right_cancel₀ h1 key

/-- For positive t and s, `divided (4/5)` at t⁵ and s⁵ is hom3 / hom4. -/
theorem divided_four {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    divided (((4 : ℕ) : ℝ) / 5) (t ^ 5) (s ^ 5) = hom3 t s / hom4 t s :=
  divided_eq_div (by constructor <;> norm_num) ht hs (hom3 t s)
    (by rw [rpow_fifth ht, rpow_fifth hs]; unfold hom3; ring)
    (fun h => by
      have hi := ht.ne'
      rw [← h, rpow_fifth_sub_one ht]; unfold hom4 hom3; push_cast; field_simp; ring)

/-- For positive t and s, `divided (1/5)` at t⁵ and s⁵ is 1 / hom4. -/
theorem divided_one {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    divided (((1 : ℕ) : ℝ) / 5) (t ^ 5) (s ^ 5) = 1 / hom4 t s :=
  divided_eq_div (by constructor <;> norm_num) ht hs 1
    (by rw [rpow_fifth ht, rpow_fifth hs]; ring)
    (fun h => by
      have hi := ht.ne'
      rw [rpow_fifth_sub_one ht]; unfold hom4; push_cast; field_simp; ring)

/-- On positive nodes t i the four kernels 1 / hom4, (t + s) / hom4, hom2 / hom4 and
hom3 / hom4 are positive semidefinite. -/
theorem loewner {ι : Type*} [Fintype ι] (t : ι → ℝ) (ht : ∀ i, 0 < t i) : Loewner t where
  one := fun v => by
    have hp : ((1 : ℕ) : ℝ) / 5 ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hpsd := divided_psd hp (fun i => t i ^ 5) v (fun i => pow_pos (ht i) 5)
    have e : ∀ i j, divided (((1 : ℕ) : ℝ) / 5) (t i ^ 5) (t j ^ 5) = 1 / hom4 (t i) (t j) :=
      fun i j => divided_eq_div hp (ht i) (ht j) 1
        (by rw [rpow_fifth (ht i), rpow_fifth (ht j)]; ring)
        (fun h => by
          have hi := (ht i).ne'
          rw [rpow_fifth_sub_one (ht i)]; unfold hom4; push_cast; field_simp; ring)
    simpa only [e] using hpsd
  two := fun v => by
    have hp : ((2 : ℕ) : ℝ) / 5 ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hpsd := divided_psd hp (fun i => t i ^ 5) v (fun i => pow_pos (ht i) 5)
    have e : ∀ i j, divided (((2 : ℕ) : ℝ) / 5) (t i ^ 5) (t j ^ 5)
        = (t i + t j) / hom4 (t i) (t j) :=
      fun i j => divided_eq_div hp (ht i) (ht j) (t i + t j)
        (by rw [rpow_fifth (ht i), rpow_fifth (ht j)]; ring)
        (fun h => by
          have hi := (ht i).ne'
          rw [← h, rpow_fifth_sub_one (ht i)]; unfold hom4; push_cast; field_simp; ring)
    simpa only [e] using hpsd
  three := fun v => by
    have hp : ((3 : ℕ) : ℝ) / 5 ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hpsd := divided_psd hp (fun i => t i ^ 5) v (fun i => pow_pos (ht i) 5)
    have e : ∀ i j, divided (((3 : ℕ) : ℝ) / 5) (t i ^ 5) (t j ^ 5)
        = hom2 (t i) (t j) / hom4 (t i) (t j) :=
      fun i j => divided_eq_div hp (ht i) (ht j) (hom2 (t i) (t j))
        (by rw [rpow_fifth (ht i), rpow_fifth (ht j)]; unfold hom2; ring)
        (fun h => by
          have hi := (ht i).ne'
          rw [← h, rpow_fifth_sub_one (ht i)]; unfold hom4 hom2; push_cast; field_simp; ring)
    simpa only [e] using hpsd
  four := fun v => by
    have hp : ((4 : ℕ) : ℝ) / 5 ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hpsd := divided_psd hp (fun i => t i ^ 5) v (fun i => pow_pos (ht i) 5)
    have e : ∀ i j, divided (((4 : ℕ) : ℝ) / 5) (t i ^ 5) (t j ^ 5)
        = hom3 (t i) (t j) / hom4 (t i) (t j) :=
      fun i j => divided_eq_div hp (ht i) (ht j) (hom3 (t i) (t j))
        (by rw [rpow_fifth (ht i), rpow_fifth (ht j)]; unfold hom3; ring)
        (fun h => by
          have hi := (ht i).ne'
          rw [← h, rpow_fifth_sub_one (ht i)]; unfold hom4 hom3; push_cast; field_simp; ring)
    simpa only [e] using hpsd

/-- The master inequality. For positive nodes t i, real weights c i of any sign and τ ≥ 0:
τ⁵ times the form of hom3 / hom4 in c, minus τ⁴ times the squared sum of c, plus the form of
t⁴ t⁴ / hom4 in c, is nonnegative. -/
theorem master {ι : Type*} [Fintype ι] (t c : ι → ℝ) (τ : ℝ) (ht : ∀ i, 0 < t i)
    (hτ : 0 ≤ τ) :
    0 ≤ τ ^ 5 * (∑ i, ∑ j, c i * c j * (hom3 (t i) (t j) / hom4 (t i) (t j))) -
        τ ^ 4 * (∑ i, c i) ^ 2 +
        ∑ i, ∑ j, c i * c j * (t i ^ 4 * t j ^ 4 / hom4 (t i) (t j)) :=
  master_nonneg t c τ ht hτ (loewner t ht)

/-- For 0 < p < 1, positive nodes x i, multipliers m i and weights W whose graph form
∑ W i j (d i - d j)² is nonnegative for every d: the sum over i, j of
W i j (m i² divided(x i, x i) + m j² divided(x j, x j) - 2 m i m j divided(x i, x j)) is
nonnegative. -/
theorem divided_pairing (hp : p ∈ Ioo (0 : ℝ) 1) {ι : Type*} [Fintype ι] (x m : ι → ℝ)
    (hx : ∀ i, 0 < x i) (W : ι → ι → ℝ)
    (hQ : ∀ d : ι → ℝ, 0 ≤ ∑ i, ∑ j, W i j * (d i - d j) ^ 2) :
    0 ≤ ∑ i, ∑ j, (W i j * m i ^ 2 * divided p (x i) (x i) +
      W i j * m j ^ 2 * divided p (x j) (x j) +
        -2 * W i j * m i * m j * divided p (x i) (x j)) := by
  have hc := (powerConst_pos hp).le
  have hI : ∀ i j, Integrable (dividedIntegrand p (x i) (x j)) (volume.restrict (Ioi 0)) :=
    fun i j => integrableOn_dividedIntegrand hp (hx i).le (hx j)
  have h1 : ∀ i j, Integrable (fun t => W i j * m i ^ 2 * dividedIntegrand p (x i) (x i) t)
      (volume.restrict (Ioi 0)) := fun i j => (hI i i).const_mul _
  have h2 : ∀ i j, Integrable (fun t => W i j * m j ^ 2 * dividedIntegrand p (x j) (x j) t)
      (volume.restrict (Ioi 0)) := fun i j => (hI j j).const_mul _
  have h3 : ∀ i j, Integrable (fun t => -2 * W i j * m i * m j * dividedIntegrand p (x i) (x j) t)
      (volume.restrict (Ioi 0)) := fun i j => (hI i j).const_mul _
  have h12 : ∀ i j, Integrable (fun t => W i j * m i ^ 2 * dividedIntegrand p (x i) (x i) t
      + W i j * m j ^ 2 * dividedIntegrand p (x j) (x j) t) (volume.restrict (Ioi 0)) :=
    fun i j => (h1 i j).add (h2 i j)
  have h123 : ∀ i j, Integrable (fun t => W i j * m i ^ 2 * dividedIntegrand p (x i) (x i) t
      + W i j * m j ^ 2 * dividedIntegrand p (x j) (x j) t
      + -2 * W i j * m i * m j * dividedIntegrand p (x i) (x j) t) (volume.restrict (Ioi 0)) :=
    fun i j => (h12 i j).add (h3 i j)
  have e : ∑ i, ∑ j, (W i j * m i ^ 2 * divided p (x i) (x i)
        + W i j * m j ^ 2 * divided p (x j) (x j) + -2 * W i j * m i * m j * divided p (x i) (x j))
      = (powerConst p)⁻¹ * ∫ t in Ioi 0, ∑ i, ∑ j,
          (W i j * m i ^ 2 * dividedIntegrand p (x i) (x i) t
          + W i j * m j ^ 2 * dividedIntegrand p (x j) (x j) t
          + -2 * W i j * m i * m j * dividedIntegrand p (x i) (x j) t) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h123 i j,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => h123 i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_add (h12 i j) (h3 i j), integral_add (h1 i j) (h2 i j),
      integral_const_mul, integral_const_mul, integral_const_mul]
    unfold divided
    ring
  rw [e]
  refine mul_nonneg (inv_nonneg.mpr hc) (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_)
  have ht' : 0 < t := ht
  have sq' : ∑ i, ∑ j, (W i j * m i ^ 2 * dividedIntegrand p (x i) (x i) t
        + W i j * m j ^ 2 * dividedIntegrand p (x j) (x j) t
        + -2 * W i j * m i * m j * dividedIntegrand p (x i) (x j) t)
      = t ^ p * ∑ i, ∑ j, W i j * (m i * (t + x i)⁻¹ - m j * (t + x j)⁻¹) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold dividedIntegrand
    ring
  rw [sq']
  exact mul_nonneg (Real.rpow_nonneg ht'.le p) (hQ fun i => m i * (t + x i)⁻¹)

end Max.Hypotheses.PolyMax.Offplane.Side
