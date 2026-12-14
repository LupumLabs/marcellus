import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Navier.HangingFaceFlux.RepairContract.DyadicProjection.Interval
import Navier.HangingFaceFlux.RepairContract.PolynomialCauchy

/-! # Slicing the harmonic power against a single parent RT polynomial -/

noncomputable section

namespace Navier.HangingFaceFlux.RepairContract.DyadicProjection

open Polynomial
open scoped Polynomial.Bivariate
open PolynomialCauchy

/-- The horizontal slice of the real part of `(x+iy)^n`, with its monic
leading term removed. -/
private def lowerSlice (n : ℕ) (y : ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range n, ((n.choose i : ℝ) * ((Complex.I * y) ^ (n-i)).re) • X ^ i

private theorem lowerSlice_mem (n : ℕ) (y : ℝ) : lowerSlice n y ∈ degreeLT ℝ n := by
  apply (degreeLT ℝ n).sum_mem
  intro i hi
  exact (degreeLT ℝ n).smul_mem _ (mem_degreeLT.mpr (by simpa using Finset.mem_range.mp hi))

private theorem harmonic_power_eval (n : ℕ) (x y : ℝ) :
    (((x : ℂ) + Complex.I * y) ^ n).re = x ^ n + (lowerSlice n y).eval x := by
  rw [add_pow, Complex.re_sum, Finset.sum_range_succ]
  simp only [lowerSlice, eval_finsetSum, eval_smul, smul_eq_mul, eval_pow, eval_X]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
    ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [← Complex.ofReal_natCast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero]
  ring

/-- Every horizontal slice of the second component of an order-`k` parent
flux has degree at most `k`. -/
theorem rt_transverse_slice_mem {k : ℕ} {s : Flux} (hs : s.IsRT k) (y : ℝ) :
    s.y.eval (C y) ∈ degreeLT ℝ (k+1) := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  apply (degreeLT ℝ (k+1)).sum_mem
  intro j _
  rw [← C_pow, mul_comm, ← smul_eq_C_mul]
  apply (degreeLT ℝ (k+1)).smul_mem
  apply mem_degreeLT.mpr
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  exact hs.2 i j (Or.inl (by exact_mod_cast hi))

/-- The transverse harmonic flux component on the unit square.  This is
`-(n+1) Re((x+iy)^n)`, in the physical coordinate system. -/
def harmonicY (n : ℕ) (x y : ℝ) : ℝ :=
  -(n+1 : ℝ) * (((x : ℂ) + Complex.I * y) ^ n).re

private theorem translated_slice_mem {k : ℕ} {s : Flux} (hs : s.IsRT k) (y ox oy : ℝ) :
    (s.y.eval (C (y-oy))).comp (X - C ox) ∈ degreeLT ℝ (k+1) := by
  have hdeg : (X - C ox : ℝ[X]).degree = 1 := degree_X_sub_C ox
  rw [mem_degreeLT, degree_comp (by rw [hdeg]; decide), hdeg, mul_one]
  exact mem_degreeLT.mp (rt_transverse_slice_mem hs (y-oy))

/-- A slice of the actual harmonic flux has the scalar parent lower bound,
for every admissible parent RT polynomial and every choice of coordinate origin. -/
theorem harmonic_rt_slice_lower_bound (k : ℕ) (s : Flux) (hs : s.IsRT k) (y ox oy : ℝ) :
    ((k+1 : ℕ) + 1 : ℝ)^2 * powerError (k+1) 0 1 (projection (k+1) 0 1) ≤
      ∫ x in (0 : ℝ)..1, (harmonicY (k+1) x y - s.y.evalEval (x-ox) (y-oy))^2 := by
  let n := k + 1
  let c : ℝ := n + 1
  let t := (s.y.eval (C (y-oy))).comp (X - C ox)
  let p := (-c⁻¹) • t - lowerSlice n y
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hp : p ∈ degreeLT ℝ n := (degreeLT ℝ n).sub_mem
    ((degreeLT ℝ n).smul_mem _ (translated_slice_mem hs y ox oy)) (lowerSlice_mem n y)
  have hmin := projection_minimizes n 0 (h := 1) (by norm_num) p hp
  rw [zero_add] at hmin
  apply (mul_le_mul_of_nonneg_left hmin (sq_nonneg c)).trans_eq
  change c^2 * (∫ x in (0 : ℝ)..1, (X ^ n - p).eval x * (X ^ n - p).eval x) = _
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  have he : harmonicY n x y - s.y.evalEval (x-ox) (y-oy) = -c * (X^n-p).eval x := by
    simp only [harmonicY, harmonic_power_eval, p, t, eval_sub, eval_pow, eval_X, eval_smul,
      smul_eq_mul, eval_comp, eval_C, Polynomial.evalEval]
    change -c * _ - _ = -c * _
    field_simp
    ring
  change _ = (harmonicY n x y - s.y.evalEval (x-ox) (y-oy)) ^ 2
  rw [he]
  ring

private theorem continuous_evalEval (p : ℝ[X][Y]) :
    Continuous (fun z : ℝ × ℝ => p.evalEval z.2 z.1) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [evalEval_add]
    exact ha.fun_add hb
  | monomial i a =>
    simp only [Polynomial.evalEval, eval_monomial, eval_mul, eval_pow, eval_C]
    exact (a.continuous.comp continuous_snd).mul (continuous_fst.pow i)

/-- The horizontal-slice lower bound integrated over the physical unit square.
For the centered coordinates of `PolynomialCauchy.scalarEval`, take both offsets equal to `1/2`. -/
theorem harmonic_rt_square_lower_bound (k : ℕ) (s : Flux) (hs : s.IsRT k) (ox oy : ℝ) :
    ((k+1 : ℕ) + 1 : ℝ)^2 * powerError (k+1) 0 1 (projection (k+1) 0 1) ≤
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        (harmonicY (k+1) x y - s.y.evalEval (x-ox) (y-oy))^2 := by
  let f := fun (y x : ℝ) => (harmonicY (k+1) x y - s.y.evalEval (x-ox) (y-oy))^2
  have cont : Continuous f.uncurry := by
    have hscont := (continuous_evalEval s.y).comp
      ((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const) :
        Continuous (fun z : ℝ × ℝ => (z.1-oy, z.2-ox)))
    apply Continuous.pow _ 2
    apply Continuous.sub _ hscont
    dsimp [harmonicY]
    fun_prop
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) cont 0 1
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1)
    (continuous_const.intervalIntegrable ..) (hi.intervalIntegrable ..)
    (fun y _ => harmonic_rt_slice_lower_bound k s hs y ox oy)
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using h

/-- The common potential for the transverse component is an everywhere
harmonic polynomial. -/
theorem harmonic_power_potential (n : ℕ) (z : ℂ) :
    InnerProductSpace.HarmonicAt (fun w : ℂ => (w ^ (n+1)).im) z :=
  (show AnalyticAt ℂ (fun w : ℂ => w ^ (n+1)) z by fun_prop).harmonicAt_im

theorem harmonicY_neg_partial (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => (((x : ℂ) + Complex.I * t) ^ (n+1)).im)
      (-harmonicY n x y) y := by
  have hs := ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I).const_add (x : ℂ)
  have hp := hs.fun_pow (n+1)
  have hh := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hp
  simp only [harmonicY, neg_mul, neg_neg]
  simpa [Function.comp_def, Complex.mul_im, Complex.add_re] using hh

/-- Transverse component of the child projection. The mixed terms retain their
physical polynomial coefficients, while the pure power is projected on the
horizontal interval of width `h`. -/
def transversePiece (n : ℕ) (a h : ℝ) : ℝ[X][Y] :=
  -(n+1 : ℝ) • (C (projection n a h) +
    ∑ i ∈ Finset.range n, monomial (n-i)
      (monomial i ((n.choose i : ℝ) * (Complex.I ^ (n-i)).re)))

/-- The constructed component has exactly the allowed RT transverse degree
bounds on each of the two strips (and hence on each of their square halves). -/
theorem transversePiece_degrees (k : ℕ) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    separateDegreeLE (transversePiece (k+1) a h) k (k+1) := by
  intro i j hij
  simp only [transversePiece, coeff_smul, coeff_add, finsetSum_coeff, coeff_C]
  have hc : ((if j = 0 then projection (k+1) a h else (0 : ℝ[X])).coeff i) = 0 := by
    split_ifs with hj
    · rcases hij with hi | hj'
      · exact (degree_lt_iff_coeff_zero ..).mp (mem_degreeLT.mp (projection_mem (k+1) a hh)) i hi
      · omega
    · simp
  rw [hc, zero_add]
  have hm (t : ℕ) (ht : t ∈ Finset.range (k+1)) :
      ((monomial (k+1-t) (monomial t (((k+1).choose t : ℝ) * (Complex.I ^ (k+1-t)).re))).coeff j).coeff i = 0 := by
    have ht' := Finset.mem_range.mp ht
    by_cases hj : k+1-t = j
    · have hne : t ≠ i := by rcases hij with hi | hi <;> omega
      simp [coeff_monomial, hj, hne]
    · simp [coeff_monomial, hj]
  simp [Finset.sum_eq_zero hm]

private theorem eval_transversePiece (n : ℕ) (a h x y : ℝ) :
    (transversePiece n a h).evalEval x y =
      -(n+1 : ℝ) * ((projection n a h).eval x + (lowerSlice n y).eval x) := by
  simp only [transversePiece, evalEval_smul, smul_eq_mul, evalEval_add, evalEval_C,
    evalEval_finsetSum, lowerSlice, eval_finsetSum, eval_smul, eval_pow, eval_X]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  simp only [Polynomial.evalEval, eval_monomial, eval_mul, eval_pow, eval_C, mul_pow,
    ← Complex.ofReal_pow, Complex.re_mul_ofReal]
  ring

/-- For positive `h`, the physical squared error in the transverse harmonic flux
on a strip of width `h` and height one. The interval integral is oriented. -/
def stripError (n : ℕ) (a h : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, ∫ x in a..a+h,
    (harmonicY n x y - (transversePiece n a h).evalEval x y)^2

theorem stripError_eq (n : ℕ) (a h : ℝ) :
    stripError n a h = (n+1 : ℝ)^2 * powerError n a (a+h) (projection n a h) := by
  have he (x y : ℝ) : (harmonicY n x y - (transversePiece n a h).evalEval x y)^2 =
      (n+1 : ℝ)^2 * ((X^n - projection n a h).eval x * (X^n - projection n a h).eval x) := by
    simp only [harmonicY, harmonic_power_eval, eval_transversePiece, eval_sub, eval_pow, eval_X]
    ring
  simp only [stripError, he, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    sub_zero, one_smul]
  rfl

/-- A common harmonic target has exponential transverse error amplification.
The strip trials satisfy the component degree bounds. A coarsening witness
also needs a vector realization with common complete normal data. -/
theorem harmonic_rt_parent_split_ratio (k : ℕ) (s : Flux) (hs : s.IsRT k) (ox oy : ℝ) :
    4 ^ (k+1) * (stripError (k+1) 0 (1/2) + stripError (k+1) (1/2) (1/2)) ≤
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        (harmonicY (k+1) x y - s.y.evalEval (x-ox) (y-oy))^2 := by
  apply le_trans (le_of_eq ?_) (harmonic_rt_square_lower_bound k s hs ox oy)
  rw [stripError_eq, stripError_eq, zero_add, show (1/2 : ℝ) + 1/2 = 1 by norm_num,
    dyadic_projection_ratio, splitError]
  ring

end Navier.HangingFaceFlux.RepairContract.DyadicProjection
