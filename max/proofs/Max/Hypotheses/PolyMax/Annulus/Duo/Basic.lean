import Max.Hypotheses.PolyMax.Annulus.Duo.Wide

/-! # Geometry with two strong sources

The second charge is at most the power gap of `Dominant` below the first.
Strictly inside the gap the first one does not dominate it. At the end of
the gap `Dominant` may hold as well. The common field of the two has one
zero for each relative sign, both on the axis. The weak sites keep away
from the two zeros.
-/

namespace Max.Hypotheses.PolyMax.Annulus

open Finset Sheet

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

/-- A common bound on the geometry and the number of sites. The second charge
is at most half the first and within the gap of `Dominant`. Every other charge
is smaller than the first by the square of that gap. The lower bound on the
second charge only keeps both zeros off its site at the scale of the gap. -/
structure Duo (p : Fin n → Space) (q : Fin n → ℝ) (a b : Fin n) (M : ℝ) : Prop where
  large : 4 ≤ M
  size : (n : ℝ) ≤ M
  sep : ∀ i j, i ≠ j → 4 ≤ M * dist (p i) (p j)
  diam : ∀ i j, dist (p i) (p j) ≤ M
  distinct : a ≠ b
  active : q b ≠ 0
  upper : 2 * |q b| ≤ |q a|
  lower : |q a| ≤ M^24 * |q b|
  weak : ∀ i, i ≠ a → i ≠ b → M^48 * |q i| ≤ |q a|
  clear : ∀ i, i ≠ a → i ≠ b → ∀ s, 1/M ≤ dist (p i) (Duo.zero p q a b s)

namespace Duo

variable {p : Fin n → Space} {q : Fin n → ℝ} {a b : Fin n} {M : ℝ}

variable (h : Duo p q a b M)

include h

/-- The factor of two and the conditions on the zeros are dropped. -/
theorem wide : Wide p q a b M :=
  ⟨h.large, h.size, h.sep, h.diam, h.distinct, h.active,
    by linarith only [h.upper, abs_nonneg (q b)], h.lower, h.weak⟩

theorem pos : 0 < M := h.wide.pos

theorem two_le : 2 ≤ n := h.wide.two_le

theorem leading : q a ≠ 0 := h.wide.leading

theorem top (j : Fin n) : |q j| ≤ |q a| := h.wide.top j

/-- A numerical factor costs a few powers of the bound. -/
theorem pow_gain {j k m : ℕ} (e : m = j + k) {c : ℝ} (hc : c ≤ 4^k) :
    c / M^m ≤ 1 / M^j :=
  h.wide.pow_gain e hc

theorem inv_pow_le {k : ℕ} {c : ℝ} (pc : 0 < c) (hc : c ≤ 4^k) : 1 / M^k ≤ 1 / c :=
  h.wide.inv_pow_le pc hc

theorem injective : Function.Injective p := h.wide.injective

/-- All hypotheses see the strengths through their absolute values. -/
theorem sign (u : Signs n) : Duo p (charges q u) a b M := by
  refine ⟨h.large, h.size, h.sep, h.diam, h.distinct, mul_ne_zero (polarity_ne _) h.active,
    ?_, ?_, fun i ia ib => ?_, fun i ia ib s => ?_⟩
  · simpa only [abs_charges] using h.upper
  · simpa only [abs_charges] using h.lower
  · simpa only [abs_charges] using h.weak i ia ib
  · simpa only [zero_charges] using h.clear i ia ib s

theorem ratio_lower : 7/5 ≤ ratio (q a) (q b) := ratio_ge h.active h.upper

theorem ratio_upper : ratio (q a) (q b) ≤ M^12 := h.wide.ratio_upper

private theorem denominator (s : Bool) : 2/5 ≤ ratio (q a) (q b) + polarity s := by
  have := (abs_le.mp (abs_polarity s).le).1
  linarith only [h.ratio_lower, this]

/-- The zero is a definite fraction of the way from the stronger site. -/
theorem fraction (s : Bool) :
    7/12 ≤ ratio (q a) (q b) / (ratio (q a) (q b) + polarity s) := by
  have le : polarity s ≤ 1 := (abs_le.mp (abs_polarity s).le).2
  rw [le_div_iff₀ (by linarith only [h.denominator s])]
  linarith only [h.ratio_lower, le]

/-- The zero stays at the scale of the separation from the stronger site. -/
theorem zero_left (s : Bool) : 2/M ≤ dist (zero p q a b s) (p a) := by
  have hm := h.pos
  have frac := h.fraction s
  have gap : 4/M ≤ ‖p b - p a‖ := by
    rw [← dist_eq_norm, div_le_iff₀' hm]
    exact h.sep b a h.distinct.symm
  rw [dist_eq_norm, zero_sub_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by linarith only [frac])]
  calc
    _ = 6/7 * (7/12 * (4/M)) := by ring
    _ ≤ 7/12 * (4/M) := by
      have : 0 ≤ 7/12 * (4/M) := by positivity
      linarith only [this]
    _ ≤ _ := by gcongr

/-- The weaker site can be closer by the full ratio of the two strengths. -/
theorem zero_right (s : Bool) : 1/M^13 ≤ dist (zero p q a b s) (p b) :=
  h.wide.zero_right s (by linarith only [h.denominator s])

/-- No site is closer to either zero than the weaker strong site can be. -/
theorem zero_off (s : Bool) (j : Fin n) : 1/M^13 ≤ dist (zero p q a b s) (p j) := by
  have step : 1/M^13 ≤ 1/M := by
    have g := h.pow_gain (j := 1) (k := 12) (m := 13) rfl (c := 1) (by norm_num)
    rwa [pow_one] at g
  by_cases ja : j = a
  · subst ja
    have hm := h.pos
    refine step.trans (le_trans ?_ (h.zero_left s))
    gcongr
    norm_num
  by_cases jb : j = b
  · subst jb
    exact h.zero_right s
  rw [dist_comm]
  exact step.trans (h.clear j ja jb s)

end Duo

end
end Max.Hypotheses.PolyMax.Annulus
