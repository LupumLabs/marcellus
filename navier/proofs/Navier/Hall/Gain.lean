import Navier.Analysis.HallNecessity441

/-!
# A polynomial witness with no constant-term constraint

Use the basis 1 − Tₖ(1 − 2h). At h = sin² θ its value is 2 sin²(kθ).
The zero at the origin and the degree bound then follow term by term.
Positive and negative sums are evaluated separately with natural numbers.
-/

namespace Navier.Analysis.Hall

open Polynomial Real Necessity

set_option autoImplicit false

/-- Frequency and unsigned magnitude in units of 2⁻⁶⁰. -/
abbrev Harmonics := List (ℕ × ℕ)

structure Gain where
  positive : Harmonics
  negative : Harmonics

namespace Gain

/-- Squared sines repeat every 600 samples and reflect about sample 300. -/
def index (j : ℕ) : ℕ := min (j % 600) (600 - j % 600)

theorem index_le (j : ℕ) : index j ≤ 300 := by unfold index; omega

theorem sample_sq (j : ℕ) : sample (index j) ^ 2 = sample j ^ 2 := by
  let r := j % 600
  have hr : r < 600 := Nat.mod_lt _ (by decide)
  have angle : (j : ℝ) * π / 600 = r * π / 600 + (j / 600 : ℕ) * π := by
    have h : (r : ℝ) + 600 * (j / 600 : ℕ) = j := by exact_mod_cast Nat.mod_add_div j 600
    linear_combination -(π / 600) * h
  unfold sample
  rw [angle, sin_add_nat_mul_pi, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq,
    one_pow, one_mul]
  change sin (↑(min r (600 - r)) * π / 600) ^ 2 = _
  rcases le_total r (600 - r) with a | b
  · rw [min_eq_left a]
  rw [min_eq_right b, Nat.cast_sub hr.le, Nat.cast_ofNat,
    show (600 - (r : ℝ)) * π / 600 = π - r * π / 600 by ring, sin_pi_sub]

private noncomputable def basis (k : ℕ) : ℝ[X] :=
  1 - (Chebyshev.T ℝ k).comp (1 - C 2 * X)

private theorem degree_basis (k : ℕ) : (basis k).natDegree ≤ k := by
  have dx : (1 - C (2 : ℝ) * X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_comp_le.trans ?_
  rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  simpa only [mul_one] using Nat.mul_le_mul_left k dx

private theorem eval_basis (k j : ℕ) :
    (basis k).eval (sample j ^ 2) = 2 * sample (index (k * j)) ^ 2 := by
  rw [sample_sq, basis, eval_sub, eval_one, eval_comp, eval_sub, eval_one, eval_mul, eval_C,
    eval_X, sample, ← cos_two_mul_eq_one_sub, Chebyshev.T_real_cos, Int.cast_natCast,
    sample, Nat.cast_mul, show (k : ℝ) * (2 * (j * π / 600)) = 2 * (k * j * π / 600) by ring,
    cos_two_mul_eq_one_sub]
  ring

private noncomputable def series : Harmonics → ℝ[X]
  | [] => 0
  | (k, w) :: ts => C (w : ℝ) * basis k + series ts

noncomputable def polynomial (p : Gain) : ℝ[X] :=
  C ((2 : ℝ) ^ 60)⁻¹ * (series p.positive - series p.negative)

def fits (p : Gain) (n : ℕ) : Bool :=
  p.positive.all (fun t => t.1 ≤ n) && p.negative.all (fun t => t.1 ≤ n)

private theorem series_degree {n : ℕ} (ts : Harmonics) (ok : ts.all (fun t => t.1 ≤ n)) :
    (series ts).natDegree ≤ n := by
  induction ts with
  | nil => simp [series]
  | cons t ts ih =>
    obtain ⟨k, w⟩ := t
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [series]
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
      ((degree_basis k).trans ok.1)) (ih ok.2))

theorem degree {p : Gain} {n : ℕ} (ok : p.fits n) : p.polynomial.natDegree ≤ n := by
  obtain ⟨a, b⟩ := Bool.and_eq_true _ _ |>.mp ok
  exact (natDegree_C_mul_le _ _).trans
    ((natDegree_sub_le _ _).trans (max_le (series_degree _ a) (series_degree _ b)))

theorem origin (p : Gain) : p.polynomial.eval 0 = 0 := by
  have h (ts : Harmonics) : (series ts).eval 0 = 0 := by
    induction ts with
    | nil => simp [series]
    | cons t ts ih => simp [series, basis, eval_comp, Chebyshev.T_eval_one, ih]
  simp [polynomial, h]

/-- Exact numerator of the unscaled positive sum at dyadic sample bounds. -/
def total (f : ℕ → ℕ) (j : ℕ) : Harmonics → ℕ
  | [] => 0
  | (k, w) :: ts => 2 * w * f (index (k * j)) ^ 2 + total f j ts

private theorem series_bounds {lo hi : ℕ → ℕ}
    (box : ∀ i, i ≤ 300 → (lo i : ℝ) / 2 ^ 80 ≤ sample i ∧ sample i ≤ (hi i : ℝ) / 2 ^ 80)
    (ts : Harmonics) (j : ℕ) :
    (total lo j ts : ℝ) ≤ 2 ^ 160 * (series ts).eval (sample j ^ 2) ∧
    2 ^ 160 * (series ts).eval (sample j ^ 2) ≤ (total hi j ts : ℝ) := by
  induction ts with
  | nil => simp [series, total]
  | cons t ts ih =>
    obtain ⟨k, w⟩ := t
    obtain ⟨l, h⟩ := box (index (k * j)) (index_le _)
    have a := pow_le_pow_left₀ (by positivity) l 2
    have b := pow_le_pow_left₀ ((by positivity : (0 : ℝ) ≤ (lo _ : ℝ) / 2 ^ 80).trans l) h 2
    simp only [series, eval_add, eval_mul, eval_C, eval_basis, total, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_pow]
    constructor
    · linarith only [ih.1, mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) w)]
    · linarith only [ih.2, mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) w)]

/-- Delaying division until after summation avoids one rounding error per term.
The lower difference must be nonnegative before natural subtraction. -/
structure Bounds where
  posLo : ℕ
  negHi : ℕ
  posHi : ℕ
  negLo : ℕ

def bounds (p : Gain) (lo hi : ℕ → ℕ) (j : ℕ) : Bounds :=
  ⟨total lo j p.positive, total hi j p.negative, total hi j p.positive, total lo j p.negative⟩

def Bounds.valid (b : Bounds) := decide (b.negHi ≤ b.posLo)
def Bounds.lower (b : Bounds) := (b.posLo - b.negHi) / 2 ^ 160
def Bounds.upper (b : Bounds) := (b.posHi - b.negLo) / 2 ^ 160 + 1

private theorem rounded (b : Bounds) {x : ℝ} (ok : b.valid)
    (low : (b.posLo : ℝ) - b.negHi ≤ 2 ^ 160 * (2 ^ 60 * x))
    (high : 2 ^ 160 * (2 ^ 60 * x) ≤ (b.posHi : ℝ) - b.negLo) :
    (b.lower : ℝ) / 2 ^ 60 ≤ x ∧ x ≤ (b.upper : ℝ) / 2 ^ 60 := by
  have le : b.negHi ≤ b.posLo := of_decide_eq_true ok
  have pos : (b.negLo : ℝ) ≤ b.posHi := by linarith only [low, high, (Nat.cast_le (α := ℝ)).mpr le]
  have l : (b.lower : ℝ) * 2 ^ 160 ≤ ((b.posLo - b.negHi : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (b.posLo - b.negHi) (2^160)
  have u : ((b.posHi - b.negLo : ℕ) : ℝ) < 2 ^ 160 * (b.upper : ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ (b.posHi - b.negLo) (by decide : 0 < 2^160)
  rw [Nat.cast_sub le] at l
  rw [Nat.cast_sub (Nat.cast_le.mp pos)] at u
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> linarith only [l, u, low, high]

theorem enclose {lo hi : ℕ → ℕ}
    (box : ∀ i, i ≤ 300 → (lo i : ℝ) / 2 ^ 80 ≤ sample i ∧ sample i ≤ (hi i : ℝ) / 2 ^ 80)
    (p : Gain) (j : ℕ) (ok : (p.bounds lo hi j).valid) :
    ((p.bounds lo hi j).lower : ℝ) / 2 ^ 60 ≤ p.polynomial.eval (sample j ^ 2) ∧
    p.polynomial.eval (sample j ^ 2) ≤ ((p.bounds lo hi j).upper : ℝ) / 2 ^ 60 := by
  have a := series_bounds box p.positive j
  have b := series_bounds box p.negative j
  apply rounded _ ok
  all_goals simp only [bounds, polynomial, eval_mul, eval_C, eval_sub, ← mul_assoc,
    mul_inv_cancel₀ (by norm_num : (2 : ℝ) ^ 60 ≠ 0), one_mul]
  all_goals linarith only [a.1, a.2, b.1, b.2]

end Gain
end Navier.Analysis.Hall

/-- info: 'Navier.Analysis.Hall.Gain.index_le' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Gain.index_le

/-- info: 'Navier.Analysis.Hall.Gain.sample_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Gain.sample_sq

/-- info: 'Navier.Analysis.Hall.Gain.degree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Gain.degree

/-- info: 'Navier.Analysis.Hall.Gain.origin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Gain.origin

/-- info: 'Navier.Analysis.Hall.Gain.enclose' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Gain.enclose
