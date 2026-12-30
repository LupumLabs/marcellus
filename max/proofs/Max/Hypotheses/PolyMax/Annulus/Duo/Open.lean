import Max.Hypotheses.PolyMax.Annulus.Duo.Basic

/-! # Strict bounds on the strengths persist nearby

The two zeros move continuously while the second strength stays active
and below the first. With strict inequalities the class then contains
a neighborhood of the strengths. With equality allowed it need not.
The geometry is kept fixed.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Duo

open Filter Topology Sheet

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a b : Fin n} {M : ℝ}

theorem continuousAt_zero (p : Fin n → Space) (active : q b ≠ 0) (upper : 2 * |q b| ≤ |q a|)
    (s : Bool) : ContinuousAt (fun w : Fin n → ℝ => zero p w a b s) q := by
  have den : ratio (q a) (q b) + polarity s ≠ 0 := by
    have lo := (abs_le.mp (abs_polarity s).le).1
    linarith only [ratio_ge active upper, lo]
  have r : ContinuousAt (fun w : Fin n → ℝ => ratio (w a) (w b)) q :=
    Real.continuous_sqrt.continuousAt.comp
      (((continuous_apply a).abs.continuousAt).div ((continuous_apply b).abs.continuousAt)
        (abs_ne_zero.mpr active))
  exact continuousAt_const.add
    ((r.div (r.add continuousAt_const) den).smul continuousAt_const)

/-- Strict bounds on the strengths persist in a neighborhood. -/
theorem eventually (large : 4 ≤ M) (size : (n : ℝ) ≤ M)
    (sep : ∀ i j, i ≠ j → 4 ≤ M * dist (p i) (p j)) (diam : ∀ i j, dist (p i) (p j) ≤ M)
    (distinct : a ≠ b) (active : q b ≠ 0) (upper : 2 * |q b| < |q a|)
    (lower : |q a| < M^24 * |q b|) (weak : ∀ i, i ≠ a → i ≠ b → M^48 * |q i| < |q a|)
    (clear : ∀ i, i ≠ a → i ≠ b → ∀ s, 1/M < dist (p i) (zero p q a b s)) :
    ∀ᶠ w in 𝓝 q, Duo p w a b M := by
  have abs (i : Fin n) : ContinuousAt (fun w : Fin n → ℝ => |w i|) q :=
    (continuous_apply i).abs.continuousAt
  have e₁ : ∀ᶠ w in 𝓝 q, w b ≠ 0 := (continuous_apply b).continuousAt.eventually_ne active
  have e₂ : ∀ᶠ w in 𝓝 q, 2 * |w b| < |w a| :=
    (continuousAt_const.mul (abs b)).eventually_lt (abs a) upper
  have e₃ : ∀ᶠ w in 𝓝 q, |w a| < M^24 * |w b| :=
    (abs a).eventually_lt (continuousAt_const.mul (abs b)) lower
  have e₄ : ∀ᶠ w in 𝓝 q, ∀ i, i ≠ a → i ≠ b → M^48 * |w i| < |w a| :=
    eventually_all.mpr fun i => eventually_imp_distrib_left.mpr fun ia =>
      eventually_imp_distrib_left.mpr fun ib =>
        (continuousAt_const.mul (abs i)).eventually_lt (abs a) (weak i ia ib)
  have e₅ : ∀ᶠ w in 𝓝 q, ∀ i, i ≠ a → i ≠ b → ∀ s, 1/M < dist (p i) (zero p w a b s) :=
    eventually_all.mpr fun i => eventually_imp_distrib_left.mpr fun ia =>
      eventually_imp_distrib_left.mpr fun ib => eventually_all.mpr fun s =>
        continuousAt_const.eventually_lt
          (continuousAt_const.dist (continuousAt_zero p active upper.le s)) (clear i ia ib s)
  filter_upwards [e₁, e₂, e₃, e₄, e₅] with w h₁ h₂ h₃ h₄ h₅
  exact ⟨large, size, sep, diam, distinct, h₁, h₂.le, h₃.le, fun i ia ib => (h₄ i ia ib).le,
    fun i ia ib s => (h₅ i ia ib s).le⟩

end
end Max.Hypotheses.PolyMax.Annulus.Duo
