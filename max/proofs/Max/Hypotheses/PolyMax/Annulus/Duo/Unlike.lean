import Max.Hypotheses.PolyMax.Annulus.Duo.Slim

/-! # Opposite strong signs at every ratio of the strengths

Three regimes cover every ratio of at least one between the two strong
strengths. Up to the factor 1 + 1/M^9 the zero of the pair is far outside
the sites, and the total charge decides whether an equilibrium lies outside
the weak balls. From 1 + 1/M^9 to 1 + 1/M the excess of the distance ratio
is slim. From 1 + 1/M on the margin of `Peer` applies. In the last two
regimes the total charge is nonzero and one equilibrium lies near the zero
of the pair. The regimes overlap with the exponents 24 and 48 of the wide
class unchanged.
-/

namespace Max.Hypotheses.PolyMax.Annulus

open Electrostatics Finset Metric

set_option autoImplicit false

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a b : Fin n} {M : ℝ} {x : Space}

namespace Duo

namespace Wide

variable (h : Wide p q a b M)

include h

/-- Opposite strong signs with the first charge larger by the factor
1 + 1/M^9 in absolute value. The total charge has the sign of the first. -/
theorem charged (differ : q a * q b < 0) (apart : (1 + 1/M^9) * |q b| ≤ |q a|) :
    0 < (∑ j, q j) * q a := by
  have hm := h.pos
  have qa := abs_pos.mpr h.leading
  have qb := abs_pos.mpr h.active
  have mb : b ∈ univ.erase a := mem_erase.mpr ⟨h.distinct.symm, mem_univ b⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ j ∈ (univ.erase a).erase b, q j := ⟨_, rfl⟩
  have total : ∑ j, q j = q a + W + q b := by
    rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ mb, ← hW]
    ring
  have small : |W| ≤ |q a| * (1/M^47) := by
    rw [hW]
    exact h.weak_total.trans_eq (by ring)
  have g₁ := mul_le_mul_of_nonneg_right h.lower (by positivity : (0:ℝ) ≤ 1/M^47)
  rw [show M^24 * |q b| * (1/M^47) = 1/M^23 * |q b| by field_simp] at g₁
  have g₂ := mul_le_mul_of_nonneg_right
    (h.pow_gain (j := 9) (k := 14) (m := 23) rfl (c := 4) (by norm_num)) qb.le
  rw [show (4:ℝ) / M^23 * |q b| = 4 * (1/M^23 * |q b|) by ring] at g₂
  have pos : 0 < 1/M^9 * |q b| := by positivity
  have gap : 0 < |q a| - |q b| - |W| := by linarith only [small, g₁, g₂, apart, pos]
  have aa : |q a| * |q a| = q a * q a := abs_mul_abs_self (q a)
  have ab : |q a| * |q b| = -(q a * q b) := by rw [← abs_mul, abs_of_neg differ]
  have wa : -(|W| * |q a|) ≤ W * q a := by
    rw [← abs_mul]
    exact neg_abs_le _
  rw [total]
  linarith only [mul_pos qa gap, aa, ab, wa]

/-- Clearance from the zero for opposite signs, asked only when that zero is
within twice the bound of the first strong site, holds without the
condition. -/
theorem clear_of_near
    (clear : ∀ i, i ≠ a → i ≠ b → dist (zero p q a b false) (p a) ≤ 2 * M →
      1/M ≤ dist (p i) (zero p q a b false)) (i : Fin n) (ia : i ≠ a) (ib : i ≠ b) :
    1/M ≤ dist (p i) (zero p q a b false) := by
  have hm := h.pos
  rcases le_or_gt (dist (zero p q a b false) (p a)) (2 * M) with near | far
  · exact clear i ia ib near
  · have t := dist_triangle (zero p q a b false) (p i) (p a)
    rw [dist_comm (zero p q a b false) (p i)] at t
    have one : 1/M ≤ M := by
      rw [div_le_iff₀ hm]
      nlinarith [h.large]
    linarith only [t, far, h.diam i a, one]

/-- Opposite strong signs with the first charge larger by a factor between
1 + 1/M^9 and 1 + 1/M are in the slim class. -/
theorem slim (differ : q a * q b < 0) (apart : (1 + 1/M^9) * |q b| ≤ |q a|)
    (close : |q a| ≤ (1 + 1/M) * |q b|)
    (clear : ∀ i, i ≠ a → i ≠ b → 1/M ≤ dist (p i) (zero p q a b false)) :
    Slim p q a b M := by
  have hm := h.pos
  have one : 1/M ≤ 1 := by
    rw [div_le_iff₀ hm]
    linarith only [h.large]
  have grow := mul_le_mul_of_nonneg_right one (abs_nonneg (q b))
  exact ⟨h, differ, apart, by linarith only [close, grow, abs_nonneg (q b)], clear⟩

end Wide

end Duo

/-- Opposite signs of the two strong charges, the second at most the first
in absolute value. If the zero of the pair is within twice the bound of the
first strong site, the weak sites keep 1/M away from it. At equal strengths
there is no zero, `Duo.zero` is the first site, and this follows from the
separation. The number of equilibria is the number of active weak labels,
plus one unless all charges sum to zero. -/
theorem unlike_total (h : Duo.Wide p q a b M) (differ : q a * q b < 0)
    (clear : ∀ i, i ≠ a → i ≠ b → dist (Duo.zero p q a b false) (p a) ≤ 2 * M →
      1/M ≤ dist (p i) (Duo.zero p q a b false)) :
    {x | Equilibrium p q x}.encard =
      ((((univ.erase a).erase b).filter fun i => q i ≠ 0).card : ℕ∞) +
        if ∑ j, q j = 0 then 0 else 1 := by
  rcases le_or_gt (|q a|) ((1 + 1/M^9) * |q b|) with flat | steep
  · exact flat_count h differ flat
  have charged : ∑ j, q j ≠ 0 := left_ne_zero_of_mul (h.charged differ steep.le).ne'
  rw [if_neg charged]
  rcases le_or_gt ((1 + 1/M) * |q b|) (|q a|) with apart | close
  · exact unlike_count h differ apart (h.clear_of_near clear)
  · exact slim_count (h.slim differ steep.le close.le (h.clear_of_near clear))

/-- Under the same hypotheses every equilibrium is regular. -/
theorem unlike_regular (h : Duo.Wide p q a b M) (differ : q a * q b < 0)
    (clear : ∀ i, i ≠ a → i ≠ b → dist (Duo.zero p q a b false) (p a) ≤ 2 * M →
      1/M ≤ dist (p i) (Duo.zero p q a b false))
    (hx : Equilibrium p q x) : Nondegenerate p q x := by
  rcases le_or_gt (|q a|) ((1 + 1/M^9) * |q b|) with flat | steep
  · exact flat_regular h differ flat hx
  rcases le_or_gt ((1 + 1/M) * |q b|) (|q a|) with apart | close
  · exact peer_regular (h.unlike differ apart (h.clear_of_near clear)) hx
  · exact slim_regular (h.slim differ steep.le close.le (h.clear_of_near clear)) hx

end Max.Hypotheses.PolyMax.Annulus
