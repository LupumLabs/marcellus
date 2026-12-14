import Navier.Analysis.HallModal
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Weak Hall cycle obstructions

The signed-rule weight follows from the normalized real mode in (7.1).
The eight-site example compares a degree-two scalar gain with all normalized
radius-two symbols. The symmetry and Fourier reductions are external.
-/

namespace Navier.Analysis.Hall

set_option autoImplicit false
noncomputable section

variable {l s c u z f g : ℝ}

def correction (s : ℝ) : ℝ := 2 / 5 * s + 9 / 10 * s ^ 2

def weight (s : ℝ) : ℝ := (1 + (max (1 - correction s) 0) ^ 2) / (s ^ 2) ^ 2

theorem linear_nonneg (h : Nonneg (residual l s c u z f)) :
    Nonneg (linearPart l s c u z f) := by
  intro x v y w
  exact le_trans (h x v y w) (sub_le_self _ (by positivity))

/-- Bound the velocity coupling via the (2,3) cross term.
Testing the linear part on e₂ - e₃ and adding the other two diagonal
entries uses the full trace budget. -/
private theorem coupling_bound (hs : 0 < s) (hg : g = 2 * l * u * s ^ 2)
    (h : Nonneg (linearPart l s c u z f)) :
    g - correction s ≤ 2 * l * z * s ^ 2 := by
  have cross : 4 * l * (s * (u - z) - s ^ 2 * c) ≤ 4 / 5 := by
    unfold Nonneg linearPart pairing at h
    linarith only [h 0 1 (-1) 0, h 1 0 0 0, h 0 0 0 1]
  have diag : 4 * l * s * c ≤ 9 / 5 := by
    unfold Nonneg linearPart pairing at h
    linarith only [h 1 0 0 0, h 0 0 1 0, h 0 0 0 1]
  unfold correction
  linarith only [hg, mul_le_mul_of_nonneg_left cross hs.le,
    mul_le_mul_of_nonneg_left diag (sq_nonneg s)]

/-- The first inequality in (7.8) retains both gain-dependent terms. -/
theorem weak_gain_bounds (hl : 0 < l) (hs : 0 < s) (hg : g = 2 * l * u * s ^ 2)
    (h : Nonneg (residual l s c u z f)) :
    1 ≤ g ∧ g ≤ 7 / 5 ∧
    15 / (32 * l ^ 2 * (s ^ 2) ^ 2) *
      (g ^ 2 + (max (g - correction s) 0) ^ 2) ≤ g - 1 := by
  have lin := linear_nonneg h
  have trace : 15 / 4 * (u ^ 2 + z ^ 2) ≤ 2 * (g - 1) := by
    unfold Nonneg residual linearPart pairing at h
    linarith only [hg, h 1 0 0 0, h 0 1 0 0]
  refine ⟨by linarith only [trace, sq_nonneg u, sq_nonneg z], ?_, ?_⟩
  · unfold Nonneg linearPart pairing at lin
    linarith only [hg, lin 0 0 1 0, lin 0 0 0 1]
  have lower := coupling_bound hs hg lin
  have cap : max (g - correction s) 0 ≤ |2 * l * z * s ^ 2| :=
    max_le (lower.trans (le_abs_self _)) (abs_nonneg _)
  have sq := pow_le_pow_left₀ (le_max_right _ _) cap 2
  rw [sq_abs] at sq
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have htrace := mul_le_mul_of_nonneg_left trace
    (show 0 ≤ l ^ 2 * (s ^ 2) ^ 2 by positivity)
  rw [← show (2 * l * u * s ^ 2) ^ 2 = g ^ 2 by rw [hg]]
  linarith only [sq, htrace]

/-- Gain range and frequency-only weight for the signed-rule transfer. -/
theorem weak_bounds (hl : 0 < l) (hs : 0 < s) (hg : g = 2 * l * u * s ^ 2)
    (h : Nonneg (residual l s c u z f)) :
    1 ≤ g ∧ g ≤ 7 / 5 ∧ 15 / (32 * l ^ 2) * weight s ≤ g - 1 := by
  obtain ⟨lo, hi, gain⟩ := weak_gain_bounds hl hs hg h
  refine ⟨lo, hi, le_trans ?_ gain⟩
  unfold weight
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (one_le_pow₀ lo)
      (pow_le_pow_left₀ (le_max_right _ _)
        (max_le_max (sub_le_sub lo le_rfl) le_rfl) 2)) (by norm_num))
    (by positivity)

section EightSites

open Polynomial

def m4Q : ℝ[X] := X * (X + C 1) * C (1 / 2)

def m4P (l h : ℝ) : ℝ := 3 / 5 * (3 - 2 * h) / l

def m4S : ℝ := Real.sqrt (1 / 2)

theorem m4_scalar :
    m4Q.natDegree = 2 ∧ m4Q.eval 1 = 1 ∧ m4Q.eval 0 = 0 ∧ m4Q.eval (-1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [m4Q, natDegree_mul_C (by norm_num), natDegree_X_mul (X_add_C_ne_zero _),
      natDegree_X_add_C]
  all_goals norm_num [m4Q]

theorem m4_division (hl : 0 < l) (h : ℝ) :
    6 / 5 * (1 - m4Q.eval (1 - 2 * h)) = 2 * l * m4P l h * h := by
  simp only [m4Q, m4P, eval_mul, eval_add, eval_C, eval_X]
  field_simp
  ring

private theorem m4S_sq : m4S ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)

/-- Sharp common rate for the two trial samples obtained by division. -/
theorem m4_trial_iff (hl : 0 < l) :
    Positive (trial l m4S (m4P l (1 / 2))) ∧ Positive (trial l 1 (m4P l 1)) ↔
    9 * Real.sqrt 6 / 4 < l := by
  have hs : 0 < m4S := by unfold m4S; positivity
  have hu : m4S ≤ 1 := by nlinarith [m4S_sq]
  have g₁ : 6 / 5 = 2 * l * m4P l (1 / 2) * m4S ^ 2 := by
    rw [m4S_sq, ← m4_division hl]
    norm_num [m4Q]
  have g₂ : 6 / 5 = 2 * l * m4P l 1 * (1 : ℝ) ^ 2 := by
    rw [one_pow, ← m4_division hl]
    norm_num [m4Q]
  rw [trial_positive_iff hl hs hu g₁, trial_positive_iff hl one_pos le_rfl g₂, m4S_sq]
  norm_num [cost]
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  have hp := Real.sqrt_nonneg 6
  constructor
  · rintro ⟨h, _⟩
    by_contra! hn
    nlinarith [pow_le_pow_left₀ hl.le hn 2]
  intro h
  have hsq := pow_lt_pow_left₀ h (by positivity) (by decide : (2 : ℕ) ≠ 0)
  constructor <;> nlinarith

/-- Positive trace certificate. At radius two the odd couplings are c s
and f s. The two even couplings are allowed independent values per node. -/
theorem m4_trace (l c f u₀ z₀ u₁ z₁ : ℝ) :
    2 * residual l m4S (c * m4S) u₀ z₀ (f * m4S) 0 1 0 0 +
      residual l 1 c u₁ z₁ f 0 0 0 1 + residual l 1 c u₁ z₁ f 1 0 0 0 +
      residual l 1 c u₁ z₁ f 0 0 1 0 ≤ -1 / 5 := by
  unfold residual linearPart pairing
  linarith only [congrArg (fun r : ℝ => l * c * r) m4S_sq,
    sq_nonneg z₀, sq_nonneg u₁, sq_nonneg f]

def M4WeakRadiusTwo (l : ℝ) : Prop :=
  ∃ c f u₀ z₀ u₁ z₁, Nonneg (residual l m4S (c * m4S) u₀ z₀ (f * m4S)) ∧
    Nonneg (residual l 1 c u₁ z₁ f)

theorem m4_no_weak (l : ℝ) : ¬ M4WeakRadiusTwo l := by
  rintro ⟨c, f, u₀, z₀, u₁, z₁, h₀, h₁⟩
  linarith only [m4_trace l c f u₀ z₀ u₁ z₁, h₀ 0 1 0 0,
    h₁ 0 0 0 1, h₁ 1 0 0 0, h₁ 0 0 1 0]

end EightSites

end
end Navier.Analysis.Hall

/-- info: 'Navier.Analysis.Hall.linear_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.linear_nonneg

/-- info: 'Navier.Analysis.Hall.weak_gain_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.weak_gain_bounds

/-- info: 'Navier.Analysis.Hall.weak_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.weak_bounds

/-- info: 'Navier.Analysis.Hall.m4_scalar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.m4_scalar

/-- info: 'Navier.Analysis.Hall.m4_division' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.m4_division

/-- info: 'Navier.Analysis.Hall.m4_trial_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.m4_trial_iff

/-- info: 'Navier.Analysis.Hall.m4_trace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.m4_trace

/-- info: 'Navier.Analysis.Hall.m4_no_weak' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.m4_no_weak
