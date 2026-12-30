import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakThreshold
import Max.Hypotheses.PolyMax.Cascade.GainMaximum

/-! # Separating a strict record from an actual maximizer

All equilibria fail the prescribed threshold at all depths. The
same arrays admit a smaller threshold excluding all these failures.
The independent six-root insertion theorem gives a shortfall of at
least four roots relative to the true maximum at the new size.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakGap

open Electrostatics Challenge Record SignSpread Set RayShiftWeak RayShiftWeakThreshold
open RayRationalFrame Resolution.SplitScale
open Conditioned (slope)
set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {a : Fin (n+1) → Space} {r : Fin (n+1) → ℝ} {ε δ τ : ℝ}
  {j : Fin n}

theorem missing (hn : 3 ≤ n) (size : (equilibria r a).encard = ↑(maxCount n + 1)) :
    (isolatedLocus a r).ncard + 4 ≤ maxCount (n+1) ∧ ¬DeleteStart.Full a r := by
  have sub : isolatedLocus a r ⊆ equilibria r a := fun _ h => mem_iff.mpr h.1
  have le := ncard_le_ncard sub (finite_of_encard_eq_coe size)
  rw [show (equilibria r a).ncard = (equilibria r a).encard.toNat from rfl,size,
    ENat.toNat_coe] at le
  have bound := Cascade.GainMaximum.five hn
  unfold DeleteStart.Full
  omega

theorem exact (hn : 3 ≤ n) (j : Fin n) (L : ℕ) (he : 0 < ε) (low : 0 < τ) :
    ∃ δ > (0:ℝ), ∃ (a : Fin (n+1) → Space) (r : Fin (n+1) → ℝ),
      Weak (maxCount n) L δ τ (ε/250) j a r ∧
      ¬DeleteStart.Full a r ∧ (isolatedLocus a r).ncard + 4 ≤ maxCount (n+1) ∧
      (∀ x, Equilibrium a r x → All a r ε x ∧
        ∀ d f, Fits a f x → JointWeak.Dim a r ε d f x) ∧
      (∃ b, JointWeakFloor.Floor a r b) ∧ (∀ b, JointWeakFloor.Floor a r b → 2*b < ε) := by
  obtain ⟨δ,hδ,a,r,w⟩ := record hn j L (by positivity : 0 < ε/250) low
  have no := missing hn (count w).1
  have all (x) (hx : Equilibrium a r x) := every he (w.weak x hx)
  refine ⟨δ,hδ,a,r,w,no.2,no.1,fun x hx =>
    ⟨all x hx,fun d _ h => dim (all x hx) hx d h⟩,
    JointWeakFloor.exists_floor w.data.inj w.data.active w.net,?_⟩
  obtain ⟨v,full⟩ := w.inventory
  exact fun _ h => smaller (all (v 0) (full.roots 0).1) (full.roots 0).1 h

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakGap
