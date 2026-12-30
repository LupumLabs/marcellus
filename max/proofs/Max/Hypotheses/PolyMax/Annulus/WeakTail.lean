import Max.Hypotheses.PolyMax.Annulus.WeakTail.Upper
import Max.Hypotheses.PolyMax.Annulus.WeakTail.Lower
import Max.Hypotheses.PolyMax.Annulus.Probe.Finite

/-! # An additive count for a core with a very weak tail

The number of active tail sites gives the main term with coefficient one.
The marked scale and gap imply that all but a bounded number of weak-site
balls have a nonvanishing background. Each active site in that class
creates one regular root. Only the remaining balls and the exterior
require a complex degree estimate. The additive error and the exponent
in the gap still grow exponentially in the core size.
-/

namespace Max.Hypotheses.PolyMax.Annulus.WeakTail

open Finset Electrostatics WeakCore ComplexDegree
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {o : Fin n} {M : ℝ}
  {T : Finset (Fin n)}

/-- Arbitrary signs and inactive tail sites are allowed. The lower estimate
counts only regular roots. The upper estimate includes every equilibrium. -/
theorem count (scale : Scale p o M) (gap : Gap q o T (base (2*M))) :
    ((active q T).card - degree (T.card+10) : ℕ) ≤ {x | Nondegenerate p q x}.encard ∧
    {x | Equilibrium p q x}.encard ≤ ((active q T).card + error T.card : ℕ) := by
  have le : M ≤ 2*M := by linarith [scale.pos]
  have large : Scale p o (2*M) :=
    ⟨scale.large.trans le,scale.size.trans le,fun i => (scale.sites i).trans le,scale.mark.mono le⟩
  rw [Probe.all_isolated scale gap.active gap.peak]
  exact ⟨lower large gap,upper scale gap⟩

theorem active_card (T : Finset (Fin n)) (nz : ∀ i, q i ≠ 0) :
    (active q T).card = n-T.card := by simp [active,nz,card_compl]

end
end Max.Hypotheses.PolyMax.Annulus.WeakTail
