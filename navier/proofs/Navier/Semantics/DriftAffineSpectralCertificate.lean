import Mathlib.Analysis.Calculus.Taylor
import Navier.Semantics.FreeSurfacePhaseTaylor

/-! A finite polynomial certificate for the affine drift-moment bound.

The argument of the polynomial is the principal-mode exponential. Four
survival modes give an alternating lower bound, and the weighted Gram sum
uses the first four modes with a separate allowance for the diagonal tail.
The analytic links to the mixed heat kernel are outside this finite check. -/

namespace Navier.Semantics.DriftAffineSpectralCertificate

open Finset Set

set_option autoImplicit false

/-- The archived tangent intercept enlarged by `2 / 10^6` for the four-mode proof. -/
def intercept : ℚ := 115817705300 / 10 ^ 12
def slope : ℚ := 462522886962 / 10 ^ 12
def piUpper : ℚ := 3141592654 / 10 ^ 9
def tailMargin : ℚ := 1 / 5000000

theorem intercept_pos : 0 < (intercept : ℝ) := by norm_num [intercept]
theorem slope_pos : 0 < (slope : ℝ) := by norm_num [slope]

theorem pi_upper : Real.pi < (piUpper : ℝ) := by
  exact (FreeSurfacePhaseTaylor.pi_q48_bounds.2.trans
    (by norm_num [FreeSurfacePhaseTaylor.scale, piUpper]))

def triangular (n : ℕ) : ℕ := n * (n + 1) / 2

/-- The weighted cosine Gram coefficient at a proposed value of pi. -/
noncomputable def gramCoeff (p : ℝ) (m n : ℕ) : ℝ :=
  if m = n then 1 / 4 - 1 / (p ^ 2 * (2 * (n : ℝ) + 1) ^ 2)
  else if (m + n) % 2 = 1 then -1 / (p ^ 2 * ((m : ℝ) - n) ^ 2)
  else -1 / (p ^ 2 * ((m : ℝ) + n + 1) ^ 2)

/-- The complete Gram rectangle including both orders of each off-diagonal term. -/
noncomputable def gramRect (p : ℝ) (count : ℕ) (z : ℝ) : ℝ :=
  ∑ m ∈ range count, ∑ n ∈ range count, gramCoeff p m n * z ^ (triangular m + triangular n)

/-- Four-term survival lower polynomial, with a downward prefactor. -/
noncomputable def survivalLower (w : ℝ) : ℝ :=
  (4 / (piUpper : ℝ)) * w * (1 - w ^ 8 / 3 + (w ^ 8) ^ 3 / 5 - (w ^ 8) ^ 6 / 7)

theorem survivalLower_nonneg {w : ℝ} (nonneg : 0 ≤ w) (upper : w ≤ 9 / 10) :
    0 ≤ survivalLower w := by
  have w8 : w ^ 8 ≤ 1 := by
    simpa using pow_le_pow_left₀ nonneg (upper.trans (by norm_num : (9 : ℝ) / 10 ≤ 1)) 8
  have w48 : (w ^ 8) ^ 6 ≤ 1 := by
    simpa using pow_le_pow_left₀ (pow_nonneg nonneg 8) w8 6
  have series : 0 ≤ 1 - w ^ 8 / 3 + (w ^ 8) ^ 3 / 5 - (w ^ 8) ^ 6 / 7 := by
    linarith [pow_nonneg (pow_nonneg nonneg 8) 3]
  unfold survivalLower
  exact mul_nonneg (mul_nonneg (by norm_num [piUpper]) nonneg) series

/-- The expanded coefficients, indexed by exponent. `polynomial_identity` checks the expansion. -/
private def coefficients : List (ℕ × ℚ) :=
  [(0, 1341354086095764809 / 100000000000000000000),
   (1, 267841697083350641493 / 1963495408750000000000),
   (2, -38230713566377425665139 / 154212568807293183062500),
   (9, -89280565694450213831 / 1963495408750000000000),
   (10, 44672714919694747534213 / 77106284403646591531250),
   (18, -1271931264024722890165139 / 1387913119265638647562500),
   (25, 267841697083350641493 / 9817477043750000000000),
   (26, 793836697168241816576249 / 3469782798164096618906250),
   (34, 294672714919694747534213 / 385531422018232957656250),
   (49, -267841697083350641493 / 13744467861250000000000),
   (50, -237769773849721161436216207 / 242884795871486763323437500),
   (58, 35327285080305252465787 / 539743990825526140718750),
   (74, 2134018144759084242602639 / 2698719954127630703593750),
   (98, -7440434016316450212665139 / 7556415871557365970062500)]

private def differentiate (terms : List (ℕ × ℚ)) : List (ℕ × ℚ) :=
  terms.map fun (n, a) => (n - 1, a * n)

private def evalRat (terms : List (ℕ × ℚ)) (x : ℚ) : ℚ :=
  (terms.map fun (n, a) => a * x ^ n).sum

private noncomputable def evalReal : List (ℕ × ℚ) → ℝ → ℝ
  | [], _ => 0
  | (n, a) :: terms, x => (a : ℝ) * x ^ n + evalReal terms x

private theorem evalReal_nil : evalReal [] = (fun _ => 0) := by ext x; rfl

private theorem evalReal_cons (n : ℕ) (a : ℚ) (terms : List (ℕ × ℚ)) :
    evalReal ((n, a) :: terms) = fun x => (a : ℝ) * x ^ n + evalReal terms x := by ext x; rfl

private theorem evalReal_cast (terms : List (ℕ × ℚ)) (x : ℚ) :
    evalReal terms (x : ℝ) = (evalRat terms x : ℝ) := by
  induction terms with
  | nil => simp [evalReal, evalRat]
  | cons term terms ih =>
    obtain ⟨n, a⟩ := term
    simp only [evalReal, evalRat, List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul,
      Rat.cast_pow] at ih ⊢
    rw [ih]

private theorem evalReal_derivative (terms : List (ℕ × ℚ)) (x : ℝ) :
    HasDerivAt (evalReal terms) (evalReal (differentiate terms) x) x := by
  induction terms with
  | nil => simpa [evalReal_nil, differentiate] using hasDerivAt_const x (0 : ℝ)
  | cons term terms ih =>
    obtain ⟨n, a⟩ := term
    simpa [evalReal_cons, differentiate, Rat.cast_mul, mul_assoc] using
      (((hasDerivAt_pow n x).const_mul (a : ℝ)).fun_add ih)

private theorem evalReal_contDiff (terms : List (ℕ × ℚ)) : ContDiff ℝ 2 (evalReal terms) := by
  induction terms with
  | nil => simpa [evalReal_nil] using (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => (0 : ℝ)))
  | cons term terms ih =>
    obtain ⟨n, a⟩ := term
    rw [evalReal_cons]
    have smooth : ContDiff ℝ 2 (fun x : ℝ => (a : ℝ) * x ^ n) := by fun_prop
    exact smooth.add ih

private def magnitudes (terms : List (ℕ × ℚ)) : List (ℕ × ℚ) :=
  terms.map fun (n, a) => (n, |a|)

private theorem evalReal_abs_le (terms : List (ℕ × ℚ)) {x u : ℝ} (hx : 0 ≤ x) (hu : x ≤ u) :
    |evalReal terms x| ≤ evalReal (magnitudes terms) u := by
  induction terms with
  | nil => simp [evalReal, magnitudes]
  | cons term terms ih =>
    obtain ⟨n, a⟩ := term
    simp only [evalReal, magnitudes, List.map_cons, Rat.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx n)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hu n) (abs_nonneg _)

private theorem polynomial_identity (w : ℝ) :
    evalReal coefficients w = ((intercept : ℝ) + (slope : ℝ) * survivalLower w) ^ 2 -
      4 * w ^ 2 * gramRect (piUpper : ℝ) 4 (w ^ 8) - (tailMargin : ℝ) := by
  norm_num [evalReal, coefficients, intercept, slope, survivalLower, piUpper, tailMargin,
    gramRect, gramCoeff, triangular, Finset.sum_range_succ]
  ring

private def midpoint (l u : ℚ) : ℚ := (l + u) / 2
private def radius (l u : ℚ) : ℚ := (u - l) / 2

/-- The bound for the second derivative uses absolute coefficients on the entire box. -/
private def boxLower (l u : ℚ) : ℚ :=
  evalRat coefficients (midpoint l u) - radius l u *
    |evalRat (differentiate coefficients) (midpoint l u)| - (radius l u) ^ 2 / 2 *
    evalRat (magnitudes (differentiate (differentiate coefficients))) u

private theorem boxLower_sound {l u : ℚ} (nonneg : 0 ≤ l) (ordered : l < u)
    {w : ℝ} (inside : w ∈ Icc (l : ℝ) (u : ℝ)) : (boxLower l u : ℝ) ≤ evalReal coefficients w := by
  let f := evalReal coefficients
  let f' := evalReal (differentiate coefficients)
  let f'' := evalReal (differentiate (differentiate coefficients))
  let m : ℝ := (midpoint l u : ℝ)
  let r : ℝ := (radius l u : ℝ)
  let C := evalReal (magnitudes (differentiate (differentiate coefficients))) (u : ℝ)
  have midEq : m = ((l : ℝ) + (u : ℝ)) / 2 := by simp [m, midpoint]
  have radEq : r = ((u : ℝ) - (l : ℝ)) / 2 := by simp [r, radius]
  have midInside : m ∈ Icc (l : ℝ) (u : ℝ) := by
    have lu : (l : ℝ) < u := by exact_mod_cast ordered
    exact ⟨by rw [midEq]; linarith, by rw [midEq]; linarith⟩
  have delta : |w - m| ≤ r := by
    rw [abs_le, radEq, midEq]
    exact ⟨by linarith [inside.1], by linarith [inside.2]⟩
  have radNonneg := (abs_nonneg (w - m)).trans delta
  have leftNonneg : (0 : ℝ) ≤ l := by exact_mod_cast nonneg
  have bound (y : ℝ) (hy : y ∈ Icc (l : ℝ) (u : ℝ)) : |f'' y| ≤ C :=
    evalReal_abs_le _ (leftNonneg.trans hy.1) hy.2
  have Cnonneg : 0 ≤ C := (abs_nonneg _).trans (bound m midInside)
  have main : f m - r * |f' m| - r ^ 2 / 2 * C ≤ f w := by
    by_cases same : m = w
    · rw [← same]
      nlinarith only [mul_nonneg radNonneg (abs_nonneg (f' m)),
        mul_nonneg (div_nonneg (sq_nonneg r) (by norm_num : (0 : ℝ) ≤ 2)) Cnonneg]
    have smooth : ContDiff ℝ 2 f := evalReal_contDiff _
    obtain ⟨v, hv, remainder⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (n := 1) same smooth.contDiffOn
    have unique : UniqueDiffOn ℝ (uIcc m w) := uniqueDiffOn_Icc (by
      rcases lt_or_gt_of_ne same with h | h
      · simpa [min_eq_left h.le, max_eq_right h.le] using h
      · simpa [min_eq_right h.le, max_eq_left h.le] using h)
    have first : iteratedDerivWithin 1 f (uIcc m w) m = f' m := by
      rw [iteratedDerivWithin_one]
      exact (evalReal_derivative _ _).hasDerivWithinAt.derivWithin (unique _ left_mem_uIcc)
    have second : iteratedDeriv 2 f v = f'' v := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
      have eq : deriv f = f' := funext fun x => (evalReal_derivative _ x).deriv
      rw [eq]
      exact (evalReal_derivative _ v).deriv
    have vin : v ∈ Icc (l : ℝ) (u : ℝ) :=
      uIcc_subset_Icc midInside inside (uIoo_subset_uIcc_self hv)
    have error : |f w - (f m + (w - m) * f' m)| ≤ r ^ 2 / 2 * C := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, first] at remainder
      norm_num [smul_eq_mul, second] at remainder
      rw [remainder, abs_div, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have leSq := pow_le_pow_left₀ (abs_nonneg (w - m)) delta 2
      calc
        _ ≤ C * r ^ 2 / 2 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul (bound v vin) leSq (sq_nonneg _) Cnonneg) (by norm_num)
        _ = _ := by ring
    have linear : -(r * |f' m|) ≤ (w - m) * f' m := by
      have h := mul_le_mul_of_nonneg_right delta (abs_nonneg (f' m))
      rw [← abs_mul] at h
      exact (abs_le.mp h).1
    linarith [(abs_le.mp error).1]
  simpa only [boxLower, Rat.cast_sub, Rat.cast_mul, Rat.cast_abs, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat, ← evalReal_cast, f, f', m, r, C] using main

private def endpoints : List ℚ :=
  [9/20, 9/16, 99/160, 27/40, 441/640, 45/64, 909/1280, 459/640, 369/512,
   3699/5120, 7407/10240, 927/1280, 1485/2048, 3717/5120, 7443/10240, 1863/2560,
   747/1024, 117/160, 1881/2560, 189/256, 477/640, 243/320, 99/128, 63/80,
   261/320, 27/32, 279/320, 9/10]

/-- Recursion shares each endpoint with the next interval and checks the final endpoint. -/
private def checkCover (l : ℚ) : List ℚ → Bool
  | [] => decide (l = 9 / 10 ∧ 0 < evalRat coefficients l)
  | u :: rest => decide (0 ≤ l ∧ l < u ∧ 0 < boxLower l u) && checkCover u rest

private theorem cover_checked : checkCover 0 endpoints = true := by decide +kernel

private theorem cover_sound (us : List ℚ) {l : ℚ} (checked : checkCover l us = true)
    {w : ℝ} (hlo : (l : ℝ) ≤ w) (hhi : w ≤ 9 / 10) : 0 < evalReal coefficients w := by
  induction us generalizing l with
  | nil =>
    obtain ⟨ends, positive⟩ : l = 9 / 10 ∧ 0 < evalRat coefficients l :=
      of_decide_eq_true checked
    have wEq : w = (l : ℝ) := le_antisymm (by simpa [ends] using hhi) hlo
    subst w
    rw [evalReal_cast]
    exact_mod_cast positive
  | cons u us ih =>
    have parts : decide (0 ≤ l ∧ l < u ∧ 0 < boxLower l u) = true ∧ checkCover u us = true :=
      Bool.and_eq_true_iff.mp checked
    obtain ⟨nonneg, ordered, positive⟩ : 0 ≤ l ∧ l < u ∧ 0 < boxLower l u :=
      of_decide_eq_true parts.1
    by_cases hw : w ≤ (u : ℝ)
    · have lower : (0 : ℝ) < (boxLower l u : ℝ) := by exact_mod_cast positive
      exact lower.trans_le (boxLower_sound nonneg ordered ⟨hlo, hw⟩)
    · exact ih parts.2 (le_of_not_ge hw)

/-- The finite Gram rectangle plus its rational tail allowance lies below the squared line. -/
theorem affine_square_ge {w : ℝ} (nonneg : 0 ≤ w) (upper : w ≤ 9 / 10) :
    4 * w ^ 2 * gramRect (piUpper : ℝ) 4 (w ^ 8) + (tailMargin : ℝ) ≤
      ((intercept : ℝ) + (slope : ℝ) * survivalLower w) ^ 2 := by
  have positive := cover_sound endpoints cover_checked (by simpa using nonneg) upper
  rw [polynomial_identity] at positive
  linarith only [positive]

end Navier.Semantics.DriftAffineSpectralCertificate

/-- info: 'Navier.Semantics.DriftAffineSpectralCertificate.affine_square_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineSpectralCertificate.affine_square_ge
