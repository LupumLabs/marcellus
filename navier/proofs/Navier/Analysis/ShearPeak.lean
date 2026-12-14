import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The exact peak of the shear response

In the coordinate `x = exp (-t)`, the squared gain is a polynomial. A rational
sign change identifies a critical point. An exact expansion about that point
bounds the loss everywhere on the closed unit interval, including infinite
time at `x = 0`. This avoids a unimodality assumption, which fails here.
-/

namespace Navier.Shear

open Set

set_option autoImplicit false
noncomputable section

/-- Squared dual norm of the response row for the input weights `1, 1, 5`. -/
def gainSq (x : ℝ) : ℝ :=
  (x ^ 2) ^ 2 + (6 * (x - x ^ 2)) ^ 2 + (2 * (x ^ 2 - x ^ 5)) ^ 2 / 5

/-- The derivative of the gain polynomial is `4 * x * critical x / 5`. -/
private def critical (x : ℝ) : ℝ :=
  10 * x ^ 8 - 14 * x ^ 5 + 189 * x ^ 2 - 270 * x + 90

private theorem root :
    ∃ m ∈ Ioo (0.52293663821004 : ℝ) 0.52293663821005, critical m = 0 := by
  refine intermediate_value_Ioo' (f := critical) (by norm_num)
    (by unfold critical; fun_prop) ?_
  constructor <;> norm_num [critical]

/-- The second divided difference of the seventh power with repeated node `m`. -/
private def seventh (x m : ℝ) : ℝ :=
  x ^ 5 + 2 * x ^ 4 * m + 3 * x ^ 3 * m ^ 2 + 4 * x ^ 2 * m ^ 3 +
    5 * x * m ^ 4 + 6 * m ^ 5

/-- In the tenth power's divided difference, the terms beyond the first
three powers of `x` are absorbed by the negative seventh-power coefficient. -/
private def remainder (x m : ℝ) : ℝ :=
  36 - 72 * (x + 2 * m) + 189 / 5 * (x ^ 2 + 2 * x * m + 3 * m ^ 2) +
    4 / 5 * ((x ^ 3 - 2) * seventh x m + m ^ 6 * (7 * x ^ 2 + 8 * x * m + 9 * m ^ 2))

private theorem expansion (x m : ℝ) :
    gainSq x = gainSq m + 4 * m * critical m / 5 * (x - m) +
      remainder x m * (x - m) ^ 2 := by
  unfold gainSq critical remainder seventh
  ring

private theorem remainder_le {x m : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hm : m ∈ Icc (0.522 : ℝ) 0.523) : remainder x m ≤ -2 := by
  obtain ⟨x₀, x₁⟩ := hx
  obtain ⟨ml, mu⟩ := hm
  have m₀ : 0 ≤ m := by linarith
  have m₁ : m ≤ 1 := by linarith
  have neg : (x ^ 3 - 2) * seventh x m ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (by unfold seventh; positivity)
    have h : x ^ 3 ≤ 1 ^ 3 := by gcongr
    linarith
  have tail : m ^ 6 * (7 * x ^ 2 + 8 * x * m + 9 * m ^ 2) ≤
      (0.523 : ℝ) ^ 6 * (7 * 1 ^ 2 + 8 * 1 * 1 + 9 * 1 ^ 2) := by gcongr
  have quad : x ^ 2 + 2 * x * m + 3 * m ^ 2 ≤ x + 2 * x * 0.523 + 3 * 0.523 ^ 2 := by
    gcongr
    nlinarith
  unfold remainder
  linarith only [ml, x₁, quad, neg, tail]

private theorem tangent {x m : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hm : m ∈ Icc (0.522 : ℝ) 0.523) :
    gainSq x + 2 * (x - m) ^ 2 ≤ gainSq m + 4 * m * critical m / 5 * (x - m) := by
  rw [expansion x m]
  linarith only [mul_le_mul_of_nonneg_right (remainder_le hx hm) (sq_nonneg (x - m))]

/-- One rational point bounds the height from below. Its tangent, with
the quadratic loss discarded, gives the matching upper bound. -/
private theorem height {m : ℝ} (hm : m ∈ Ioo (0.52293663821004 : ℝ) 0.52293663821005)
    (win : ∀ x ∈ Icc (0 : ℝ) 1, gainSq x + 2 * (x - m) ^ 2 ≤ gainSq m) :
    gainSq m ∈ Ioo (2.359260612923 : ℝ) 2.359260612924 := by
  let l : ℝ := 0.52293663821004
  obtain ⟨ml, mu⟩ := hm
  have low : 2.359260612923 < gainSq l := by norm_num [gainSq, l]
  have high : gainSq l < 2.3592606129235 := by norm_num [gainSq, l]
  constructor
  · exact low.trans_le ((le_add_of_nonneg_right (by positivity)).trans (win l (by norm_num [l])))
  have slope : 4 * l * critical l / 5 ≤ 1 := by norm_num [critical, l]
  have ht := tangent (x := m) (m := l) ⟨by linarith, by linarith⟩ (by norm_num [l])
  have prod := mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr ml.le)
  unfold l at *
  linarith only [ht, high, prod, mu, sq_nonneg (m - 0.52293663821004)]

/-- A certified global maximum with a quadratic loss, in the coordinate
`x = exp (-t)`. In particular, even near-maximizers must lie near `m`. -/
theorem peak :
    ∃ m : ℝ, m ∈ Ioo 0.52293663821004 0.52293663821005 ∧
      gainSq m ∈ Ioo 2.359260612923 2.359260612924 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, gainSq x + 2 * (x - m) ^ 2 ≤ gainSq m := by
  obtain ⟨m, hm, hz⟩ := root
  have win : ∀ x ∈ Icc (0 : ℝ) 1, gainSq x + 2 * (x - m) ^ 2 ≤ gainSq m := by
    intro x hx
    have mid : m ∈ Icc (0.522 : ℝ) 0.523 :=
      ⟨by linarith [hm.1], by linarith [hm.2]⟩
    simpa only [hz, mul_zero, zero_div, zero_mul, add_zero] using tangent hx mid
  exact ⟨m, hm, height hm win, win⟩

theorem unique_peak :
    ∃! m : ℝ, m ∈ Icc (0 : ℝ) 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1, gainSq x ≤ gainSq m := by
  obtain ⟨m, hm, _, win⟩ := peak
  have mem : m ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hm.1], by linarith [hm.2]⟩
  refine ⟨m, ⟨mem, fun x hx => ?_⟩, ?_⟩
  · linarith only [win x hx, sq_nonneg (x - m)]
  rintro x ⟨hx, hmax⟩
  by_contra ne
  linarith only [win x hx, hmax m mem, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]

/-- The initial value strictly exceeds a later value, which is in turn
strictly below a still later value. The response is not unimodal. -/
theorem initial_dip :
    gainSq (19 / 20) < gainSq 1 ∧ gainSq 1 < gainSq (1 / 2) := by
  norm_num [gainSq]

/-- Even after optimizing over all times, the first two modes miss more
than `0.04295` of squared gain compared with a single three-mode sample.
The quartic is bounded by its tangent at `0.515` minus a quadratic loss. -/
theorem two_mode_gap {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (x ^ 2) ^ 2 + (6 * (x - x ^ 2)) ^ 2 + 0.04295 < gainSq 0.523 := by
  have q : 37 * x ^ 2 - 33.89 * x - 8.720025 ≤ -2 := by
    nlinarith [hx.1, hx.2]
  have loss := mul_le_mul_of_nonneg_right q (sq_nonneg (x - 0.515))
  have sample : 2.35926 < gainSq 0.523 := by norm_num [gainSq]
  apply lt_trans _ sample
  linarith only [loss, sq_nonneg (x - 0.515 - 0.0068495 / 4)]

end

end Navier.Shear

/-- info: 'Navier.Shear.peak' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.peak

/-- info: 'Navier.Shear.unique_peak' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.unique_peak

/-- info: 'Navier.Shear.initial_dip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.initial_dip

/-- info: 'Navier.Shear.two_mode_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.two_mode_gap
