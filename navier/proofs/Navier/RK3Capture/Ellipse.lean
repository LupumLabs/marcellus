import Navier.RK3Capture.Quadrature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! An exact certificate for the half ellipse in the frozen-mode step
limit. Work with the squared imaginary coordinate throughout. -/

namespace Navier.RK3Capture

open NavierRK3Capture rk3

set_option autoImplicit false
noncomputable section

def reach : ℝ := 25127 / 10000

/-- `36 (1 - |P(-x + i y)|²)` with `v = y²`. -/
def margin (x v : ℝ) : ℝ :=
  36 - (6 - 6*x + 3*x^2 - x^3 + 3*(x - 1)*v)^2 - v * (6 - 6*x + 3*x^2 - v)^2

private def cap (t : ℝ) : ℝ := 3 * (1 - t ^ 2)

private def linearLoss (x : ℝ) : ℝ := 3 * x ^ 2 * ((x - 2) ^ 2 + 2)

private def lower (x u : ℝ) : ℝ :=
  margin x 0 - linearLoss x * u - (x ^ 3 / 4) * u ^ 2

/-- At fixed `x` the negative part of the quadratic coefficient is
at most `x³/4`. Replacing `v` by its cap then lowers the margin. -/
private theorem lower_le (x v u : ℝ) (hx : 0 ≤ x) (range : x ≤ reach)
    (hv : 0 ≤ v) (hu : v ≤ u) (top : u ≤ 3) :
    lower x u ≤ margin x v := by
  have quadratic : 0 ≤ x ^ 2 - 12*x + 24 := by
    unfold reach at range
    nlinarith [mul_nonneg (sub_nonneg.mpr range)
      (show 0 ≤ 12 - 25127/10000 - x by linarith)]
  have eq : margin x v - lower x u =
      linearLoss x * (u - v) + x^3/4 * ((u - v)*(u + v)) +
        x/4 * (x^2 - 12*x + 24) * v^2 + (3 - v) * v^2 := by
    unfold lower margin linearLoss
    ring
  apply sub_nonneg.mp
  rw [eq]
  have du := sub_nonneg.mpr hu
  have dv := sub_nonneg.mpr (hu.trans top)
  have pos := hv.trans hu
  unfold linearLoss
  positivity

/-- Degree-eight Bernstein expansion on [0, 1], with binomial factors
absorbed into the coefficients and decimal denominators cleared. -/
private def certificate (t : ℝ) : ℝ :=
  180914400000000000000000000 * t * (1-t)^7 +
  470879477460000000000000000 * t^2 * (1-t)^6 +
  322983991896560250000000000 * t^3 * (1-t)^5 +
   28799940697467327000000000 * t^4 * (1-t)^4 +
   72191078209394417664420000 * t^5 * (1-t)^3 +
  116707437799703507234295311 * t^6 * (1-t)^2 +
   40302751410680069475330622 * t^7 * (1-t) +
        5365559463902905455311 * t^8

private theorem lower_nonneg (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    0 ≤ lower (reach * t) (cap t) := by
  have expansion : lower (reach * t) (cap t) = certificate t / 10 ^ 24 := by
    unfold lower reach cap margin linearLoss certificate
    ring
  rw [expansion]
  have := sub_nonneg.mpr hi
  unfold certificate
  positivity

def Inside (x y : ℝ) : Prop := 0 ≤ x ∧ (x / reach) ^ 2 + y ^ 2 / 3 ≤ 1

theorem margin_nonneg (x y : ℝ) (h : Inside x y) : 0 ≤ margin x (y ^ 2) := by
  obtain ⟨hx, arc⟩ := h
  have axis : 0 < reach := by unfold reach; norm_num
  have lo : 0 ≤ x / reach := div_nonneg hx axis.le
  have hi : x / reach ≤ 1 := by nlinarith [sq_nonneg y]
  have lowerBound := lower_nonneg (x / reach) lo hi
  rw [mul_div_cancel₀ _ axis.ne'] at lowerBound
  refine lowerBound.trans (lower_le x (y ^ 2) _ hx ((div_le_iff₀ axis).mp hi |>.trans ?_)
    (sq_nonneg _) ?_ ?_)
  · rw [one_mul]
  · unfold cap
    linarith
  · unfold cap
    linarith [sq_nonneg (x / reach)]


abbrev Mode := ℝ × ℝ

/-- One of the captured stage formulas specialized to the linear mode
whose scaled eigenvalue is `-x + i y`. The time span is folded into x,y. -/
def modeStage (s : Stage) (x y : ℝ) (z w : Mode) : Mode :=
  (advance s z.1 w.1 1 (-x * w.1 - y * w.2),
   advance s z.2 w.2 1 (y * w.1 - x * w.2))

def response (x y : ℝ) (z : Mode) : Mode :=
  let one := modeStage .First x y z z
  let two := modeStage .Second x y z one
  modeStage .Third x y z two

private def realPart (x y : ℝ) : ℝ := (6 - 6*x + 3*x^2 - x^3 + 3*(x - 1)*y^2) / 6
private def imagPart (x y : ℝ) : ℝ := y * (6 - 6*x + 3*x^2 - y^2) / 6

theorem polynomial (x y : ℝ) (z : Mode) :
    response x y z =
      (realPart x y * z.1 - imagPart x y * z.2, imagPart x y * z.1 + realPart x y * z.2) := by
  simp only [response, modeStage, advance, realPart, imagPart]
  ext <;> ring

def normSq (z : Mode) : ℝ := z.1 ^ 2 + z.2 ^ 2

theorem energy_margin (x y : ℝ) (z : Mode) :
    36 * (normSq z - normSq (response x y z)) = normSq z * margin x (y ^ 2) := by
  rw [polynomial]
  simp only [normSq, margin, realPart, imagPart]
  ring

/-- Every point in the closed half ellipse, including both axes and
the curved boundary, is stable for the exact frozen RK3 mode. -/
theorem contracts (x y : ℝ) (z : Mode) (h : Inside x y) :
    normSq (response x y z) ≤ normSq z := by
  have norm : 0 ≤ normSq z := by unfold normSq; positivity
  have safe := mul_nonneg norm (margin_nonneg x y h)
  rw [← energy_margin] at safe
  linarith

end
/-- info: 'Navier.RK3Capture.margin_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms margin_nonneg

/-- info: 'Navier.RK3Capture.contracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contracts

end Navier.RK3Capture
