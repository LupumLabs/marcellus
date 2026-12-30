import Max.Hypotheses.PolyMax.Scratch.SignSpread.TracePhysical
import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldOrdinary
import Max.Hypotheses.PolyMax.Curve
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # An accumulating polar contact forces a stationary demanded charge

A curve in space and a charge increment may meet the zero set on a
sequence. Only differentiability at the contact is needed. The derivative
of the increment vanishes even when the spatial velocity vanishes.
An ordinary fold is isolated in its fixed-charge spatial fiber.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcContact

open Electrostatics Challenge Folds Prepared Filter Topology Set

set_option autoImplicit false
noncomputable section


open FoldParameter FoldHeight FoldDetRate TracePhysical

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x v : Space} {u t : ℝ}

theorem isolated (crit : Critical (line p q i u) x v) (fold : Fold (line p q i) u x v) :
    ∀ᶠ y in 𝓝 x, force (line p q i) (u,y) = 0 → y = x := by
  let k := radial p i x v * cubic p (line p q i u).2 x v
  have nz : k ≠ 0 := mul_ne_zero (transverse crit fold) (FoldOrdinary.nonzero crit fold)
  have sign : -k * radial p i x v * cubic p (line p q i u).2 x v < 0 := by
    rw [mul_assoc,neg_mul,← sq]
    exact neg_neg_of_pos (sq_pos_of_ne_zero nz)
  have off : ∀ j, x ≠ p j := by simpa only [line,Generic.sites] using crit.root.1
  have m : ∀ᶠ R in 𝓝[>] (0:ℝ), 0 < R := self_mem_nhdsWithin
  obtain ⟨R,pos,e,c⟩ :=
    (m.and ((TracePhysical.near off q i).and (count crit fold sign))).exists
  have one : (TraceChart.fiber (force (line p q i)) u R x).encard = 1 := by
    rw [← e u]
    simpa using (c.self_of_nhds).2
  obtain ⟨z,h⟩ := encard_eq_one.mp one
  have sub : (TraceChart.fiber (force (line p q i)) u R x).Subsingleton :=
    h.symm ▸ subsingleton_singleton
  filter_upwards [Metric.ball_mem_nhds x pos] with y hy zero
  exact sub ⟨hy,zero⟩ ⟨Metric.mem_ball_self pos,crit.root.2⟩

theorem stationary {F : X → Space} {A : X →L[ℝ] ℝ} {γ : ℝ → X} {H : ℝ → ℝ}
    {w : ℝ → Space} (c : Chart F (H t,w t) v A γ)
    (dh : DifferentiableAt ℝ H t) (dw : DifferentiableAt ℝ w t)
    (many : ∃ᶠ y in 𝓝[≠] t, F (H y,w y) = 0) : deriv H t = 0 := by
  let z (y : ℝ) : X := (H y,w y)
  let a := A ∘ z
  let L := ContinuousLinearMap.fst ℝ ℝ Space
  have d := dh.hasDerivAt.prodMk dw.hasDerivAt
  have r : HasDerivAt a (A (deriv H t,deriv w t)) t := A.hasFDerivAt.comp_hasDerivAt t d
  have g : HasDerivAt (L ∘ γ) 0 (a t) := L.hasFDerivAt.comp_hasDerivAt _ c.speed
  have j := (g.comp t r).sub dh.hasDerivAt
  have close : ∀ᶠ y in 𝓝 t, F (z y) = 0 → γ (a y) = z y :=
    d.continuousAt.eventually c.back
  have zero : ∃ᶠ y in 𝓝[≠] t, ((L ∘ γ) ∘ a - H) y = 0 := by
    refine (many.and_eventually (close.filter_mono nhdsWithin_le_nhds)).mono ?_
    intro y e
    change L (γ (a y)) - H y = 0
    rw [e.2 e.1]
    exact sub_self _
  have h := deriv_zero_of_frequently_const zero
  simpa only [j.deriv,zero_mul,zero_sub,neg_eq_zero] using h

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcContact
