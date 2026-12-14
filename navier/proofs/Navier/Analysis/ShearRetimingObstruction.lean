import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
#. Two obstructions to weaker timing certificates

These are scalar models of the moving maximum, with `h = t - T` and
`e = ε²`. Fix any target `d > 0` in the variable `e`. Each residual is
jointly real analytic even at zero amplitude. Its estimate holds at every
amplitude and every offset. The adverse maximum is exhibited at `e = d`.
These examples test implications between estimates, independently of the PDE.
-/

namespace Navier.Shear.Nonlinear.Retiming

open Set

set_option autoImplicit false
noncomputable section

/-- Translating a quadratic by `-e` gives a slope of `-e` at the anchor. -/
def model (e h : ℝ) := -(h + e)^2 / 2

/-- A residual with uniformly small values. -/
def tilt (d e h : ℝ) := 2 * e^2 * (h^2 + 2*d*h - d^2) / (h^2 + d^2)

/-- A residual with uniformly small slopes as well as small values. -/
def split (d e h : ℝ) := 2 * e^2 * d^2 * (h + e)^2 / ((h + e)^2 + d^4)

attribute [local fun_prop] analyticAt_fst analyticAt_snd

variable {d : ℝ}

/-- Uniform value accuracy of order `e²` allows a unique peak on the
opposite side, despite joint analyticity and even dependence on ε. -/
theorem value_reversal (hd : 0 < d) :
    (∀ z : ℝ × ℝ, AnalyticAt ℝ (fun w : ℝ × ℝ => tilt d w.1 w.2) z) ∧
    (∀ e h, |tilt d e h| ≤ 4 * e^2) ∧
    (∀ h, h ≠ -d → model d h < model d (-d)) ∧
    (∀ h, h ≠ d → model d h + tilt d d h < model d d + tilt d d d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    unfold tilt
    fun_prop (disch := positivity)
  · intro e h
    rw [tilt, abs_div, abs_of_pos (by positivity : 0 < h^2 + d^2),
      div_le_iff₀ (by positivity : 0 < h^2 + d^2), abs_le]
    constructor <;> linarith only [sq_nonneg (e * (h - d)), sq_nonneg (e * (h + d)),
      sq_nonneg (e * h), sq_nonneg (e * d)]
  · intro h ne
    have pos := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
    unfold model
    linarith only [pos]
  · intro h ne
    have eq (x : ℝ) : model d x + tilt d d x =
        -((x-d)^2 * ((x+2*d)^2 + d^2)) / (2 * (x^2 + d^2)) := by
      unfold model tilt
      field_simp
      ring
    rw [eq, eq, sub_self]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, neg_zero,
      zero_div]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos
      (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (by positivity))) (by positivity)

private theorem split_deriv (hd : 0 < d) (e h : ℝ) :
    HasDerivAt (split d e) (4 * e^2 * d^6 * (h+e) / ((h+e)^2 + d^4)^2) h := by
  have q := ((hasDerivAt_id' h).add_const e).pow 2
  refine ((q.const_mul (2 * e^2 * d^2)).div (q.add_const (d^4))
    (by change (h+e)^2 + d^4 ≠ 0; positivity)).congr_deriv ?_
  simp only [Pi.pow_apply]
  ring

private theorem split_bound (hd : 0 < d) (e h : ℝ) :
    |deriv (split d e) h| ≤ 2 * e^2 := by
  rw [(split_deriv hd e h).deriv, abs_div, abs_of_pos (by positivity : 0 < ((h+e)^2 + d^4)^2),
    div_le_iff₀ (by positivity : 0 < ((h+e)^2 + d^4)^2), abs_le]
  constructor <;> linarith only [sq_nonneg (e * d^2 * (h+e+d^2)),
    sq_nonneg (e * d^2 * (h+e-d^2)), sq_nonneg (e * d^2 * (h+e)),
    sq_nonneg (e * (h+e)^2)]

/-- Even a global `2e²` Lipschitz bound on a jointly analytic residual
permits two distinct maxima at any prescribed positive target. -/
theorem lipschitz_ties (hd : 0 < d) :
    (∀ z : ℝ × ℝ, AnalyticAt ℝ (fun w : ℝ × ℝ => split d w.1 w.2) z) ∧
    (∀ e h, |split d e h| ≤ 2 * d^2 * e^2) ∧
    (∀ e h, |deriv (split d e) h| ≤ 2 * e^2) ∧
    (∀ e x y, |split d e x - split d e y| ≤ 2 * e^2 * |x - y|) ∧
    -d - d^2 < -d + d^2 ∧
    (∀ h, model d h + split d d h ≤ d^4 / 2) ∧
    (∀ h, model d h + split d d h = d^4 / 2 ↔ h = -d - d^2 ∨ h = -d + d^2) := by
  have gap (h : ℝ) : d^4 / 2 - (model d h + split d d h) =
      ((h+d)^2 - d^4)^2 / (2 * ((h+d)^2 + d^4)) := by
    unfold model split
    field_simp
    ring
  refine ⟨?_, ?_, split_bound hd, ?_, by linarith [sq_pos_of_pos hd], ?_, ?_⟩
  · intro z
    unfold split
    fun_prop (disch := positivity)
  · intro e h
    unfold split
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity : 0 < (h + e)^2 + d^4)]
    linarith only [sq_nonneg (e * d^3)]
  · have aux (e x y : ℝ) (lt : x < y) :
        |split d e y - split d e x| ≤ 2 * e^2 * |y - x| := by
      obtain ⟨z, _, eq⟩ := exists_deriv_eq_slope (split d e) lt
        (fun t _ => (split_deriv hd e t).continuousAt.continuousWithinAt)
        (fun t _ => (split_deriv hd e t).differentiableAt.differentiableWithinAt)
      rw [← div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr lt.ne')), ← abs_div, ← eq]
      exact split_bound hd e z
    intro e x y
    rcases lt_trichotomy x y with lt | rfl | gt
    · rw [abs_sub_comm, abs_sub_comm x]
      exact aux e x y lt
    · simp
    · exact aux e y x gt
  · intro h
    rw [← sub_nonneg, gap]
    positivity
  · intro h
    rw [eq_comm, ← sub_eq_zero, gap, div_eq_zero_iff,
      or_iff_left (by positivity : 2 * ((h+d)^2 + d^4) ≠ 0),
      sq_eq_zero_iff, show (h+d)^2 - d^4 = (h - (-d - d^2)) * (h - (-d + d^2)) by ring,
      mul_eq_zero, sub_eq_zero, sub_eq_zero]

end
end Navier.Shear.Nonlinear.Retiming

/-- info: 'Navier.Shear.Nonlinear.Retiming.value_reversal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Retiming.value_reversal

/-- info: 'Navier.Shear.Nonlinear.Retiming.lipschitz_ties' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Retiming.lipschitz_ties
