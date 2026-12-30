import Max.Hypotheses.PolyMax.Annulus.Duo.Balance

/-! # Two strong sources up to equal strengths

The hypotheses on two strong sources that do not see the zeros of their
common field. The second charge may be as strong as the first. Conditions
on a zero are added one relative sign at a time.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Duo

open Finset Sheet

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

/-- The zero of the field of the two strong sources alone. For like signs it
lies between the sites, and otherwise beyond the weaker one. Equal strengths
of opposite signs have no zero, and the value is then the first site. -/
def zero (p : Fin n → Space) (q : Fin n → ℝ) (a b : Fin n) (s : Bool) : Space :=
  p a + (ratio (q a) (q b) / (ratio (q a) (q b) + polarity s)) • (p b - p a)

/-- A common bound on the geometry and the number of sites. The second charge
is at most the first and within the gap of `Dominant`. Every other charge
is smaller than the first by the square of that gap. -/
structure Wide (p : Fin n → Space) (q : Fin n → ℝ) (a b : Fin n) (M : ℝ) : Prop where
  large : 4 ≤ M
  size : (n : ℝ) ≤ M
  sep : ∀ i j, i ≠ j → 4 ≤ M * dist (p i) (p j)
  diam : ∀ i j, dist (p i) (p j) ≤ M
  distinct : a ≠ b
  active : q b ≠ 0
  upper : |q b| ≤ |q a|
  lower : |q a| ≤ M^24 * |q b|
  weak : ∀ i, i ≠ a → i ≠ b → M^48 * |q i| ≤ |q a|

variable {p : Fin n → Space} {q : Fin n → ℝ} {a b : Fin n} {M : ℝ}

theorem abs_charges (q : Fin n → ℝ) (u : Signs n) (i : Fin n) : |charges q u i| = |q i| := by
  rw [charges, abs_mul, abs_polarity, one_mul]

theorem zero_charges (p : Fin n → Space) (q : Fin n → ℝ) (a b : Fin n) (u : Signs n)
    (s : Bool) : zero p (charges q u) a b s = zero p q a b s := by
  simp only [zero, ratio, abs_charges]

theorem zero_sub_left (s : Bool) : zero p q a b s - p a =
    (ratio (q a) (q b) / (ratio (q a) (q b) + polarity s)) • (p b - p a) := by
  rw [zero, add_sub_cancel_left]

namespace Wide

variable (h : Wide p q a b M)

include h

theorem pos : 0 < M := by linarith [h.large]

theorem two_le : 2 ≤ n := by
  have c := card_le_univ ({a, b} : Finset (Fin n))
  rwa [card_pair h.distinct, Fintype.card_fin] at c

theorem leading : q a ≠ 0 :=
  abs_pos.mp ((abs_pos.mpr h.active).trans_le h.upper)

theorem top (j : Fin n) : |q j| ≤ |q a| := by
  by_cases ja : j = a
  · exact ja ▸ le_rfl
  by_cases jb : j = b
  · exact jb ▸ h.upper
  exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by linarith [h.large] : 1 ≤ M)
    (n := 48))).trans (h.weak j ja jb)

/-- A numerical factor costs a few powers of the bound. -/
theorem pow_gain {j k m : ℕ} (e : m = j + k) {c : ℝ} (hc : c ≤ 4^k) :
    c / M^m ≤ 1 / M^j := by
  have hm := h.pos
  rw [e, pow_add, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hc.trans (pow_le_pow_left₀ (by norm_num) h.large k))
    (by positivity)

theorem inv_pow_le {k : ℕ} {c : ℝ} (pc : 0 < c) (hc : c ≤ 4^k) : 1 / M^k ≤ 1 / c := by
  have hm := h.pos
  rw [div_le_div_iff₀ (by positivity) pc, one_mul, one_mul]
  exact hc.trans (pow_le_pow_left₀ (by norm_num) h.large k)

theorem injective : Function.Injective p := by
  intro i j eq
  by_contra ne
  have s := h.sep i j ne
  rw [eq, dist_self, mul_zero] at s
  norm_num at s

/-- All hypotheses see the strengths through their absolute values. -/
theorem sign (u : Signs n) : Wide p (charges q u) a b M := by
  refine ⟨h.large, h.size, h.sep, h.diam, h.distinct, mul_ne_zero (polarity_ne _) h.active,
    ?_, ?_, fun i ia ib => ?_⟩
  · simpa only [abs_charges] using h.upper
  · simpa only [abs_charges] using h.lower
  · simpa only [abs_charges] using h.weak i ia ib

theorem ratio_lower : 1 ≤ ratio (q a) (q b) := ratio_one h.active h.upper

theorem ratio_upper : ratio (q a) (q b) ≤ M^12 := by
  have pb := abs_pos.mpr h.active
  have hm := h.pos
  rw [ratio, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ pb]
  exact h.lower.trans_eq (by ring)

/-- Where a zero exists, the weaker site can be closer to it by the full
ratio of the two strengths. -/
theorem zero_right (s : Bool) (den : 0 < ratio (q a) (q b) + polarity s) :
    1/M^13 ≤ dist (zero p q a b s) (p b) := by
  have hm := h.pos
  have le : polarity s ≤ 1 := (abs_le.mp (abs_polarity s).le).2
  have eq : zero p q a b s - p b =
      (-polarity s / (ratio (q a) (q b) + polarity s)) • (p b - p a) := by
    rw [zero]
    match_scalars <;> field_simp <;> ring
  rw [dist_eq_norm, eq, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_polarity,
    abs_of_pos den, ← dist_eq_norm, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) den,
    one_mul]
  have gap := h.sep b a h.distinct.symm
  have big : 1 ≤ M^12 := one_le_pow₀ (by linarith only [h.large])
  calc
    _ ≤ M^12 + 1 := by linarith only [h.ratio_upper, le]
    _ ≤ M^12 * 4 := by linarith only [big]
    _ ≤ M^12 * (M * dist (p b) (p a)) := by gcongr
    _ = _ := by ring

end Wide

end
end Max.Hypotheses.PolyMax.Annulus.Duo
