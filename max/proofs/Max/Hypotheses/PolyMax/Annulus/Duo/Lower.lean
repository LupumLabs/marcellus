import Max.Hypotheses.PolyMax.Annulus.Duo.Basic
import Max.Hypotheses.PolyMax.Annulus.Duo.Margin

/-! # A lower bound for the field of two strong sources

The bound is relative to the field of the stronger source alone, which
decays at the same rate as the total. It therefore holds up to infinity,
with the distance to the zero for the relative sign as the only loss.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Duo

open Conditioned.WeakSite Sheet

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a b : Fin n} {ε μ : ℝ} {x : Space}

/-- In position form, with a margin μ a nearly balanced point lies near the
zero for the relative sign in units of its distance to the stronger site. -/
theorem Poised.near_zero (bal : Poised (q a) (q b) (x - p a) (x - p b) ε)
    (strong : |q b| ≤ |q a|) (pos : 0 < μ) (fine : 40 * ε ≤ μ)
    (margin : μ ≤ ratio (q a) (q b) + polarity (like (q a) (q b))) :
    dist x (zero p q a b (like (q a) (q b))) ≤ 7/2 * (ε / μ) * dist x (p a) := by
  have e₁ : x - zero p q a b (like (q a) (q b)) = (x - p a) -
      (ratio (q a) (q b) / (ratio (q a) (q b) + polarity (like (q a) (q b)))) •
        ((x - p a) - (x - p b)) := by
    rw [zero]
    module
  rw [dist_eq_norm, e₁, dist_eq_norm]
  exact bal.near strong pos fine margin

/-- In position form, a nearly balanced point lies near the zero for the relative sign. -/
theorem near_zero (bal : Balanced (q a) (q b) (x - p a) (x - p b) ε) :
    dist x (zero p q a b (like (q a) (q b))) ≤ 32 * ε * dist (p a) (p b) := by
  have e₁ : x - zero p q a b (like (q a) (q b)) = (x - p a) -
      (ratio (q a) (q b) / (ratio (q a) (q b) + polarity (like (q a) (q b)))) •
        ((x - p a) - (x - p b)) := by
    rw [zero]
    module
  have e₂ : (x - p a) - (x - p b) = p b - p a := by abel
  rw [dist_eq_norm, e₁, dist_comm, dist_eq_norm, ← e₂]
  exact bal.near

/-- Away from the zero for the relative sign the two fields cannot cancel
to a small fraction of the stronger one. No other site is involved. -/
theorem strong_lower (two : 2 * |q b| ≤ |q a|) (hb : q b ≠ 0) (xa : x ≠ p a) (xb : x ≠ p b)
    (he : 0 ≤ ε) (small : ε ≤ 1/100)
    (far : 32 * ε * dist (p a) (p b) < dist x (zero p q a b (like (q a) (q b)))) :
    ε * (|q a| / ‖x - p a‖^2) < ‖source (q a) (x - p a) + source (q b) (x - p b)‖ := by
  by_contra neg
  exact far.not_ge (near_zero
    ⟨two, hb, sub_ne_zero.mpr xa, sub_ne_zero.mpr xb, he, small, not_lt.mp neg⟩)

end
end Max.Hypotheses.PolyMax.Annulus.Duo
