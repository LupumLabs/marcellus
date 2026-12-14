import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic

/-! # Physical polynomial projection on a dyadically split interval

The physical pairing uses Lebesgue measure in the original coordinate.  The
monic residual is constructed by solving the positive definite moment system
on the space of polynomials of degree strictly less than the target degree.
-/

noncomputable section

namespace Navier.HangingFaceFlux.RepairContract.DyadicProjection

open Polynomial MeasureTheory

private theorem integrable_pair (p q : ℝ[X]) (a b : ℝ) :
    IntervalIntegrable (fun x => p.eval x * q.eval x) volume a b :=
  (p.continuous.mul q.continuous).intervalIntegrable ..

/-- Physical polynomial mass pairing on an oriented interval. -/
def pairing (a b : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q => ∫ x in a..b, p.eval x * q.eval x)
    (fun p q r => by simp only [eval_add, add_mul]
                     exact intervalIntegral.integral_add (integrable_pair ..) (integrable_pair ..))
    (fun c p q => by simp only [eval_smul, smul_eq_mul, mul_assoc, intervalIntegral.integral_const_mul])
    (fun p q r => by simp only [eval_add, mul_add]
                     exact intervalIntegral.integral_add (integrable_pair ..) (integrable_pair ..))
    (fun c p q => by simp only [eval_smul, smul_eq_mul, mul_left_comm _ c, intervalIntegral.integral_const_mul])

theorem pairing_self_pos {a b : ℝ} (hab : a < b) {p : ℝ[X]} (hp : p ≠ 0) :
    0 < pairing a b p p := by
  apply intervalIntegral.integral_pos hab (p.continuous.mul p.continuous).continuousOn
    (fun x _ => mul_self_nonneg _)
  by_contra! h
  apply hp
  apply eq_of_infinite_eval_eq
  apply (Set.Icc_infinite hab).mono
  intro x hx
  simp only [Set.mem_setOf_eq, eval_zero]
  have hh : p.eval x * p.eval x ≤ 0 := h x hx
  nlinarith [sq_nonneg (p.eval x)]

private def momentMap (n : ℕ) (a b : ℝ) :
    degreeLT ℝ n →ₗ[ℝ] Module.Dual ℝ (degreeLT ℝ n) :=
  (pairing a b).domRestrict₁₂ (degreeLT ℝ n) (degreeLT ℝ n)

private theorem momentMap_surjective (n : ℕ) {a b : ℝ} (hab : a < b) :
    Function.Surjective (momentMap n a b) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  by_contra hn
  have hpos := pairing_self_pos hab (p := (p : ℝ[X])) (by simpa using hn)
  have heq := DFunLike.congr_fun hp p
  change pairing a b p p = 0 at heq
  linarith

/-- The exact projection of the pure power has a monic, nonzero orthogonal residual. -/
theorem exists_unit_projection (n : ℕ) :
    ∃ p ∈ degreeLT ℝ n, (X ^ n - p).Monic ∧ (X ^ n - p).natDegree = n ∧
      ∀ q ∈ degreeLT ℝ n, pairing 0 1 (X ^ n - p) q = 0 := by
  let target := (pairing 0 1 (X ^ n)).domRestrict (degreeLT ℝ n)
  obtain ⟨p, hp⟩ := momentMap_surjective n (a := 0) (b := 1) (by norm_num) target
  have hneg : -(p : ℝ[X]) ∈ degreeLT ℝ n := (degreeLT ℝ n).neg_mem p.property
  have hd := mem_degreeLT.mp hneg
  refine ⟨p, p.property, ?_, ?_, ?_⟩
  · simpa [sub_eq_add_neg] using monic_X_pow_add hd
  · rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    simpa using hd
  · intro q hq
    have hh := DFunLike.congr_fun hp (⟨q, hq⟩ : degreeLT ℝ n)
    change pairing 0 1 p q = pairing 0 1 (X ^ n) q at hh
    simp [map_sub, hh]

/-- The monic unit-interval residual for the pure power of degree `n`. -/
def unitResidual (n : ℕ) : ℝ[X] := X ^ n - (exists_unit_projection n).choose

theorem unitResidual_spec (n : ℕ) :
    (unitResidual n).Monic ∧ (unitResidual n).natDegree = n ∧
      ∀ q ∈ degreeLT ℝ n, pairing 0 1 (unitResidual n) q = 0 :=
  (exists_unit_projection n).choose_spec.2

/-- Translate and scale the unit residual to a monic physical residual on
`[a, a+h]`.  The multiplier preserves the leading coefficient. -/
def residual (n : ℕ) (a h : ℝ) : ℝ[X] :=
  C (h ^ n) * (unitResidual n).comp (C h⁻¹ * X + C (-a * h⁻¹))

theorem residual_degree_monic (n : ℕ) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    (residual n a h).degree = n ∧ (residual n a h).Monic := by
  have hinv := inv_ne_zero hh.ne'
  have hu := unitResidual_spec n
  have hd : (unitResidual n).degree = n := by
    rw [degree_eq_natDegree hu.1.ne_zero, hu.2.1]
  have hlin : 0 < (C h⁻¹ * X + C (-a * h⁻¹) : ℝ[X]).degree := by
    rw [degree_linear hinv]
    decide
  constructor
  · rw [residual, degree_C_mul (pow_ne_zero _ hh.ne'), degree_comp hlin,
      degree_linear hinv, mul_one, hd]
  · rw [Monic.def, residual, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_comp (by rw [natDegree_linear hinv]; decide),
      hu.1.leadingCoeff, hu.2.1, leadingCoeff_linear hinv, one_mul, ← mul_pow,
      mul_inv_cancel₀ hh.ne', one_pow]

/-- The physical projection itself, expressed in the physical coordinate. -/
def projection (n : ℕ) (a h : ℝ) : ℝ[X] := X ^ n - residual n a h

theorem projection_mem (n : ℕ) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    projection n a h ∈ degreeLT ℝ n := by
  obtain ⟨hd, hm⟩ := residual_degree_monic n a hh
  apply mem_degreeLT.mpr
  have he : ((X : ℝ[X]) ^ n).degree = (residual n a h).degree := by simp [hd]
  simpa only [projection, degree_X_pow] using degree_sub_lt he (pow_ne_zero _ X_ne_zero)
    (by rw [leadingCoeff_X_pow, hm.leadingCoeff])

private theorem residual_pullback (n : ℕ) (a : ℝ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (residual n a h).eval (a + h * x) = h ^ n * (unitResidual n).eval x := by
  simp only [residual, eval_mul, eval_C, eval_comp, eval_add, eval_X]
  congr 2
  field_simp
  ring

private theorem change_variables (f : ℝ → ℝ) (a h : ℝ) :
    (∫ x in a..a+h, f x) = h * ∫ t in (0 : ℝ)..1, f (a + h * t) := by
  simpa only [smul_eq_mul, mul_zero, add_zero, mul_one] using
    (intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) f h a).symm

theorem residual_orthogonal (n : ℕ) (a : ℝ) {h : ℝ} (hh : 0 < h)
    (q : ℝ[X]) (hq : q ∈ degreeLT ℝ n) :
    pairing a (a+h) (residual n a h) q = 0 := by
  let pull : ℝ[X] := C h * X + C a
  have hlin : 0 < pull.degree := by
    dsimp [pull]
    rw [degree_linear hh.ne']
    decide
  have hlow : q.comp pull ∈ degreeLT ℝ n := by
    rw [mem_degreeLT, degree_comp hlin]
    simpa [pull, degree_linear hh.ne'] using mem_degreeLT.mp hq
  have orth := (unitResidual_spec n).2.2 _ hlow
  change (∫ x in a..a+h, (residual n a h).eval x * q.eval x) = 0
  rw [change_variables]
  simp only [residual_pullback _ _ hh, mul_assoc, intervalIntegral.integral_const_mul]
  have he : (∫ x in (0 : ℝ)..1, (unitResidual n).eval x * q.eval (a + h*x)) = 0 := by
    change (∫ x in (0 : ℝ)..1, (unitResidual n).eval x * (q.comp pull).eval x) = 0 at orth
    simpa only [pull, eval_comp, eval_add, eval_mul, eval_C, eval_X, add_comm a] using orth
  rw [he, mul_zero, mul_zero]

/-- The squared physical norm on a cell of width `h` scales by `h^(2*n+1)`. -/
theorem residual_mass (n : ℕ) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    pairing a (a+h) (residual n a h) (residual n a h) =
      h ^ (2*n+1) * pairing 0 1 (unitResidual n) (unitResidual n) := by
  change (∫ x in a..a+h, (residual n a h).eval x * (residual n a h).eval x) = _
  rw [change_variables]
  simp only [residual_pullback _ _ hh]
  have he (x : ℝ) : h ^ n * (unitResidual n).eval x * (h ^ n * (unitResidual n).eval x) =
    (h ^ n)^2 * ((unitResidual n).eval x * (unitResidual n).eval x) := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  change h * ((h ^ n) ^ 2 * pairing 0 1 (unitResidual n) (unitResidual n)) = _
  rw [pow_succ h (2*n), mul_comm 2 n, pow_mul]
  ring

/-- The constant test gives zero mean on every positive-width cell. -/
theorem residual_mean_zero {n : ℕ} (hn : 0 < n) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ x in a..a+h, (residual n a h).eval x) = 0 := by
  have hone : (1 : ℝ[X]) ∈ degreeLT ℝ n := mem_degreeLT.mpr (by simpa using hn)
  have hz := residual_orthogonal n a hh 1 hone
  change (∫ x in a..a+h, (residual n a h).eval x * (1 : ℝ[X]).eval x) = 0 at hz
  simpa using hz

/-- The physical squared error against `x^n` for `a ≤ b`. The integral is oriented. -/
def powerError (n : ℕ) (a b : ℝ) (s : ℝ[X]) : ℝ :=
  pairing a b (X ^ n - s) (X ^ n - s)

theorem powerError_projection (n : ℕ) (a h : ℝ) :
    powerError n a (a+h) (projection n a h) =
      pairing a (a+h) (residual n a h) (residual n a h) := by
  simp [powerError, projection]

private theorem pairing_comm (a b : ℝ) (p q : ℝ[X]) : pairing a b p q = pairing a b q p := by
  change (∫ x in a..b, p.eval x * q.eval x) = ∫ x in a..b, q.eval x * p.eval x
  simp_rw [mul_comm]

/-- Exact Pythagorean identity against every admissible polynomial on the cell. -/
theorem powerError_decompose (n : ℕ) (a : ℝ) {h : ℝ} (hh : 0 < h)
    (s : ℝ[X]) (hs : s ∈ degreeLT ℝ n) :
    powerError n a (a+h) s =
      powerError n a (a+h) (projection n a h) +
      pairing a (a+h) (projection n a h - s) (projection n a h - s) := by
  have ho := residual_orthogonal n a hh _ ((degreeLT ℝ n).sub_mem (projection_mem n a hh) hs)
  have ho' := (pairing_comm a (a+h) _ _).trans ho
  have he : X ^ n - s = residual n a h + (projection n a h - s) := by
    unfold projection
    abel
  rw [powerError_projection, powerError, he]
  simp only [map_add, LinearMap.add_apply, ho, ho', zero_add, add_zero]

theorem projection_minimizes (n : ℕ) (a : ℝ) {h : ℝ} (hh : 0 < h)
    (s : ℝ[X]) (hs : s ∈ degreeLT ℝ n) :
    powerError n a (a+h) (projection n a h) ≤ powerError n a (a+h) s := by
  rw [powerError_decompose n a hh s hs]
  apply le_add_of_nonneg_right
  apply intervalIntegral.integral_nonneg_of_forall (by linarith)
  exact fun _ => mul_self_nonneg _

/-- Sum of the two attained squared errors on the physical halves of the unit interval. -/
def splitError (n : ℕ) : ℝ :=
  powerError n 0 (1/2) (projection n 0 (1/2)) +
    powerError n (1/2) 1 (projection n (1/2) (1/2))

theorem splitError_pos (n : ℕ) : 0 < splitError n := by
  have cell (a : ℝ) : 0 < powerError n a (a+1/2) (projection n a (1/2)) := by
    rw [powerError_projection, residual_mass n a (by norm_num)]
    exact mul_pos (by positivity) (pairing_self_pos (by norm_num) (unitResidual_spec n).1.ne_zero)
  have right := cell (1/2)
  rw [show (1/2 : ℝ) + 1/2 = 1 by norm_num] at right
  exact add_pos (by simpa only [zero_add] using cell 0) right

/-- The attained old squared error is exactly `4^n` times the attained split error. -/
theorem dyadic_projection_ratio (n : ℕ) :
    powerError n 0 1 (projection n 0 1) = 4 ^ n * splitError n := by
  have cell (a h : ℝ) (hh : 0 < h) :=
    (powerError_projection n a h).trans (residual_mass n a hh)
  have unit := cell 0 1 (by norm_num)
  have left := cell 0 (1/2) (by norm_num)
  have right := cell (1/2) (1/2) (by norm_num)
  norm_num at unit left right
  rw [unit, splitError, left, right, pow_succ (1/2 : ℝ) (2*n), pow_mul]
  norm_num
  have he : (4 : ℝ)^n * (1/4 : ℝ)^n = 1 := by rw [← mul_pow]; norm_num
  linear_combination -(pairing 0 1 (unitResidual n) (unitResidual n)) * he

/-- Squared change incurred by replacing the two fresh projections with one old polynomial. -/
def changeMass (n : ℕ) (s : ℝ[X]) : ℝ :=
  pairing 0 (1/2) (projection n 0 (1/2) - s) (projection n 0 (1/2) - s) +
    pairing (1/2) 1 (projection n (1/2) (1/2) - s) (projection n (1/2) (1/2) - s)

theorem unit_error_eq_split_add_change (n : ℕ) (s : ℝ[X]) (hs : s ∈ degreeLT ℝ n) :
    powerError n 0 1 s = splitError n + changeMass n s := by
  have intg (a b : ℝ) := integrable_pair (X ^ n - s) (X ^ n - s) a b
  have join : powerError n 0 (1/2) s + powerError n (1/2) 1 s = powerError n 0 1 s :=
    intervalIntegral.integral_add_adjacent_intervals (intg 0 (1/2)) (intg (1/2) 1)
  have left := powerError_decompose n 0 (h := 1/2) (by norm_num) s hs
  have right := powerError_decompose n (1/2) (h := 1/2) (by norm_num) s hs
  rw [zero_add] at left
  rw [show (1/2 : ℝ) + 1/2 = 1 by norm_num] at right
  unfold splitError changeMass
  linarith

/-- The physical change from the fresh projection to every old degree-`< n`
candidate costs at least `4^n - 1` times the positive squared fresh error. -/
theorem dyadic_change_lower_bound (n : ℕ) (s : ℝ[X]) (hs : s ∈ degreeLT ℝ n) :
    (4 ^ n - 1) * splitError n ≤ changeMass n s := by
  have hmin := projection_minimizes n 0 (h := 1) (by norm_num) s hs
  rw [zero_add, dyadic_projection_ratio, unit_error_eq_split_add_change n s hs] at hmin
  linarith

/-- No degree-independent multiplier bounds the squared coarsening change, even
when the old selector is free to choose any polynomial of the allowed degree. -/
theorem unbounded_dyadic_change (C : ℝ) :
    ∃ n : ℕ, 0 < n ∧ ∀ s ∈ degreeLT ℝ n, C * splitError n < changeMass n s := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max C 0 + 2) (by norm_num : (1 : ℝ) < 4)
  refine ⟨k, ?_, fun s hs => ?_⟩
  · by_contra! hz
    have : k = 0 := Nat.eq_zero_of_le_zero hz
    simp [this] at hk
    linarith [le_max_right C 0]
  · refine (mul_lt_mul_of_pos_right ?_ (splitError_pos k)).trans_le (dyadic_change_lower_bound k s hs)
    linarith [le_max_left C 0]

private theorem exists_antiderivative {n : ℕ} {p : ℝ[X]} (hp : p ∈ degreeLT ℝ n) :
    ∃ g ∈ degreeLE ℝ n, derivative g = p := by
  rw [degreeLT_eq_span_X_pow] at hp
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    have hin : i + 1 ≤ n := Finset.mem_range.mp hi
    refine ⟨C ((i + 1 : ℝ)⁻¹) * X ^ (i+1), mem_degreeLE.mpr
      ((degree_C_mul_X_pow_le ..).trans (WithBot.coe_le_coe.mpr hin)), ?_⟩
    rw [derivative_C_mul, derivative_X_pow, Nat.add_one_sub_one, Nat.cast_succ,
      ← mul_assoc, ← C_mul, inv_mul_cancel₀ (by positivity), C_1, one_mul]
  | zero => exact ⟨0, (degreeLE ℝ n).zero_mem, map_zero _⟩
  | add p q _ _ ihp ihq =>
    obtain ⟨u, hu, rfl⟩ := ihp
    obtain ⟨v, hv, rfl⟩ := ihq
    exact ⟨u + v, (degreeLE ℝ n).add_mem hu hv, map_add ..⟩
  | smul c p _ ih =>
    obtain ⟨u, hu, rfl⟩ := ih
    exact ⟨c • u, (degreeLE ℝ n).smul_mem c hu, derivative_smul c u⟩

/-- Integrating the projected derivative gives a physical polynomial of degree
at most `n` that interpolates `x^(n+1)` at both ends of the cell. -/
theorem exists_endpoint_exact_primitive {n : ℕ} (hn : 0 < n) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ F ∈ degreeLE ℝ n, derivative F = (n + 1 : ℝ) • projection n a h ∧
      F.eval a = a ^ (n+1) ∧ F.eval (a+h) = (a+h) ^ (n+1) := by
  obtain ⟨g, hg, hg'⟩ := exists_antiderivative (projection_mem n a hh)
  let c : ℝ := n + 1
  let F : ℝ[X] := C (a^(n+1) - c * g.eval a) + c • g
  have hF : F ∈ degreeLE ℝ n := (degreeLE ℝ n).add_mem
    (mem_degreeLE.mpr (degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le n))))
    ((degreeLE ℝ n).smul_mem c hg)
  have hder : derivative F = c • projection n a h := by
    simp only [F, map_add, derivative_C, zero_add, derivative_smul, hg']
  have hleft : F.eval a = a^(n+1) := by simp [F, eval_smul, smul_eq_mul]
  refine ⟨F, hF, hder, hleft, ?_⟩
  let e : ℝ[X] := X ^ (n+1) - F
  have he : derivative e = c • residual n a h := by
    simp only [e, derivative_sub, derivative_X_pow, Nat.add_one_sub_one, Nat.cast_succ, hder]
    rw [← smul_eq_C_mul]
    change c • X ^ n - c • (X ^ n - residual n a h) = _
    rw [← smul_sub, sub_sub_cancel]
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := a+h) (fun x _ => e.hasDerivAt x) (e.derivative.continuous.intervalIntegrable ..)
  simp only [he, eval_smul, smul_eq_mul, intervalIntegral.integral_const_mul,
    residual_mean_zero hn a hh, mul_zero, e, eval_sub, eval_pow, eval_X, hleft, sub_self, sub_zero] at ftc
  linarith

/-- The square-root version of the obstruction, in physical `L²` norms. -/
theorem dyadic_change_norm_lower_bound (n : ℕ) (s : ℝ[X]) (hs : s ∈ degreeLT ℝ n) :
    Real.sqrt (4 ^ n - 1) * Real.sqrt (splitError n) ≤ Real.sqrt (changeMass n s) := by
  have h : (0 : ℝ) ≤ 4^n - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  rw [← Real.sqrt_mul h]
  exact Real.sqrt_le_sqrt (dyadic_change_lower_bound n s hs)

end Navier.HangingFaceFlux.RepairContract.DyadicProjection
