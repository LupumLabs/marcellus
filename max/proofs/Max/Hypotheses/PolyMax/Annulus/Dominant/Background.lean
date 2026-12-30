import Max.Hypotheses.PolyMax.Annulus.Dominant.Basic

/-! # A local criterion for a weak site in a nonvanishing background -/

namespace Max.Hypotheses.PolyMax.Annulus

open Metric Conditioned.WeakSite

set_option autoImplicit false
noncomputable section

namespace Dominant

/-- The derivative scale and the ball radius are separate. The background
may arise from many strong charges whose fields partially cancel. -/
structure Background {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ) (o i : Fin n)
    (M r : ℝ) : Prop where
  large : 4 ≤ M
  size : (n:ℝ) ≤ M
  active : q o ≠ 0
  leading : ∀ j, |q j| ≤ |q o|
  weak : M^24 * |q i| ≤ |q o|
  reach : 1/M ≤ r
  separated : ∀ {x}, x ∈ closedBall (p i) r → ∀ j, j ≠ i → 1/M < dist x (p j)
  target_lower : ∀ {x}, x ∈ closedBall (p i) r → |q o| / M^4 ≤ ‖target p q i x‖

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {o i : Fin n} {M r : ℝ}

theorem Background.pos (h : Background p q o i M r) : 0 < M := by linarith [h.large]

theorem background (h : Dominant p q o M) (hi : i ≠ o) :
    Background p q o i M (1/M) :=
  ⟨h.large,h.size,h.active,h.leading,h.weak i hi,le_rfl,fun hx => h.separated hx,
    fun hx => h.target_lower hi hx⟩

end Dominant

end
end Max.Hypotheses.PolyMax.Annulus
