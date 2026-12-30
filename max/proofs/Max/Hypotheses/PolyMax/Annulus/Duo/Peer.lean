import Max.Hypotheses.PolyMax.Annulus.Duo.Basic

/-! # Two strong sources at one relative sign

For like signs the zero lies between the two sites for every ratio of the
strengths, including one. For opposite signs it lies beyond the weaker
site, at a distance that grows without bound as the ratio tends to one.
A factor of 1 + 1/M between the strengths keeps it within reach. Only the
zero of the given sign is constrained.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Duo

open Finset Sheet

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

/-- The wide class at the relative sign s. For opposite signs the first
charge is larger by the factor 1 + 1/M. The weak sites keep away from the
zero of that sign. Nothing is assumed about the other zero. -/
structure Peer (p : Fin n → Space) (q : Fin n → ℝ) (a b : Fin n) (M : ℝ) (s : Bool) : Prop
    extends Wide p q a b M where
  apart : s = false → (1 + 1/M) * |q b| ≤ |q a|
  clear : ∀ i, i ≠ a → i ≠ b → 1/M ≤ dist (p i) (zero p q a b s)

variable {p : Fin n → Space} {q : Fin n → ℝ} {a b : Fin n} {M : ℝ} {s : Bool}

namespace Peer

variable (h : Peer p q a b M s)

include h

/-- All hypotheses see the strengths through their absolute values. -/
theorem sign (u : Signs n) : Peer p (charges q u) a b M s := by
  refine ⟨h.toWide.sign u, fun e => ?_, fun i ia ib => ?_⟩
  · simpa only [abs_charges] using h.apart e
  · simpa only [zero_charges] using h.clear i ia ib

/-- The distance ratio at the zero keeps a margin from the relative sign. -/
theorem margin : 1/(3*M) ≤ ratio (q a) (q b) + polarity s := by
  have hm := h.pos
  have one := h.ratio_lower
  have t₀ : 0 < 1/(3*M) := by positivity
  have t₁ : 1/(3*M) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h.large]
  cases s
  · have pb := abs_pos.mpr h.active
    have sq : (1 + 1/(3*M))^2 = 1 + 1/M - 1/(3*M) * (1 - 1/(3*M)) := by
      field_simp
      ring
    have drop : 0 ≤ 1/(3*M) * (1 - 1/(3*M)) := mul_nonneg t₀.le (sub_nonneg.mpr t₁)
    have root : 1 + 1/(3*M) ≤ ratio (q a) (q b) := by
      rw [ratio, Real.le_sqrt' (by positivity), le_div_iff₀ pb]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ pb.le) (h.apart rfl)
      linarith only [sq, drop]
    rw [show polarity false = -1 by norm_num [polarity]]
    linarith only [root]
  · rw [show polarity true = 1 by norm_num [polarity]]
    linarith only [one, t₁]

theorem den_pos : 0 < ratio (q a) (q b) + polarity s := by
  have hm := h.pos
  exact lt_of_lt_of_le (by positivity) h.margin

/-- The zero is at least halfway from the stronger site. -/
theorem fraction : 1/2 ≤ ratio (q a) (q b) / (ratio (q a) (q b) + polarity s) := by
  have le : polarity s ≤ 1 := (abs_le.mp (abs_polarity s).le).2
  rw [le_div_iff₀ h.den_pos]
  linarith only [h.ratio_lower, le]

/-- The zero is at most 1 + 3M separations from the stronger site. -/
theorem stretch : ratio (q a) (q b) / (ratio (q a) (q b) + polarity s) ≤ 1 + 3 * M := by
  have hm := h.pos
  have ge : -1 ≤ polarity s := (abs_le.mp (abs_polarity s).le).1
  have m := h.margin
  rw [div_le_iff₀ (by positivity)] at m
  rw [div_le_iff₀ h.den_pos]
  linarith only [m, ge]

/-- The zero stays at the scale of the separation from the stronger site. -/
theorem zero_left : 2/M ≤ dist (zero p q a b s) (p a) := by
  have hm := h.pos
  have frac := h.fraction
  have gap : 4/M ≤ ‖p b - p a‖ := by
    rw [← dist_eq_norm, div_le_iff₀' hm]
    exact h.sep b a h.distinct.symm
  rw [dist_eq_norm, zero_sub_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by linarith only [frac])]
  calc
    _ = 1/2 * (4/M) := by ring
    _ ≤ _ := by gcongr

/-- The zero stays within a square of the bound from the stronger site. -/
theorem zero_reach : dist (zero p q a b s) (p a) ≤ 13/4 * M^2 := by
  have hm := h.pos
  have frac := h.fraction
  have gap : ‖p b - p a‖ ≤ M := by
    rw [← dist_eq_norm]
    exact h.diam b a
  rw [dist_eq_norm, zero_sub_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by linarith only [frac])]
  calc
    _ ≤ (1 + 3 * M) * M := mul_le_mul h.stretch gap (norm_nonneg _) (by positivity)
    _ ≤ _ := by nlinarith [h.large]

/-- The weaker site can be closer by the full ratio of the two strengths. -/
theorem zero_right : 1/M^13 ≤ dist (zero p q a b s) (p b) :=
  h.toWide.zero_right s h.den_pos

/-- No site is closer to the zero than the weaker strong site can be. -/
theorem zero_off (j : Fin n) : 1/M^13 ≤ dist (zero p q a b s) (p j) := by
  have step : 1/M^13 ≤ 1/M := by
    have g := h.pow_gain (j := 1) (k := 12) (m := 13) rfl (c := 1) (by norm_num)
    rwa [pow_one] at g
  by_cases ja : j = a
  · subst ja
    have hm := h.pos
    refine step.trans (le_trans ?_ h.zero_left)
    gcongr
    norm_num
  by_cases jb : j = b
  · subst jb
    exact h.zero_right
  rw [dist_comm]
  exact step.trans (h.clear j ja jb)

end Peer

/-- Like signs need no margin between the strengths, only clearance from
the zero between the two sites. -/
theorem Wide.alike (h : Wide p q a b M) (same : 0 < q a * q b)
    (clear : ∀ i, i ≠ a → i ≠ b → 1/M ≤ dist (p i) (zero p q a b true)) :
    Peer p q a b M (like (q a) (q b)) := by
  rw [show like (q a) (q b) = true from decide_eq_true same]
  exact ⟨h, fun e => Bool.noConfusion e, clear⟩

/-- Opposite signs need the factor 1 + 1/M between the strengths and
clearance from the zero beyond the weaker site. -/
theorem Wide.unlike (h : Wide p q a b M) (differ : q a * q b < 0)
    (apart : (1 + 1/M) * |q b| ≤ |q a|)
    (clear : ∀ i, i ≠ a → i ≠ b → 1/M ≤ dist (p i) (zero p q a b false)) :
    Peer p q a b M (like (q a) (q b)) := by
  rw [show like (q a) (q b) = false from decide_eq_false (not_lt.mpr differ.le)]
  exact ⟨h, fun _ => apart, clear⟩

/-- Both relative signs at once: the first charge is larger by the factor
1 + 1/M and the weak sites keep away from both zeros. -/
theorem Wide.peer (h : Wide p q a b M) (apart : (1 + 1/M) * |q b| ≤ |q a|)
    (clear : ∀ i, i ≠ a → i ≠ b → ∀ s, 1/M ≤ dist (p i) (zero p q a b s)) (s : Bool) :
    Peer p q a b M s :=
  ⟨h, fun _ => apart, fun i ia ib => clear i ia ib s⟩

/-- A second charge of at most half the first is in the wide class at both
relative signs. -/
theorem peer (h : Duo p q a b M) (s : Bool) : Peer p q a b M s := by
  refine h.wide.peer ?_ h.clear s
  have hm := h.pos
  have one : 1/M ≤ 1 := by
    rw [div_le_iff₀ hm]
    linarith only [h.large]
  have grow := mul_le_mul_of_nonneg_right one (abs_nonneg (q b))
  linarith only [grow, h.upper]

end
end Max.Hypotheses.PolyMax.Annulus.Duo
