import Max.Hypotheses.PolyMax.Resolution.Lift
import Max.Hypotheses.PolyMax.Witness.Physical

/-! # One positive polynomial lift per physical equilibrium

The square system used in the resolution estimates has exactly one lift over
each physical root, including singular roots. This reuses the inverse-distance
decoder, without any simplicity assumption. No count of the other sheets is
used and no uniform bound on the number of physical roots is asserted.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.PhysicalSheet

open Electrostatics Resolution.Lift

set_option autoImplicit false
noncomputable section


variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {w : Vec n}

def Positive (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (w : Vec n) : Prop :=
  (∀ j, w (.inl j) = x j) ∧ (∀ i, 0 < w (.inr i)) ∧ realSystem p q w = 0

theorem graph_eq (p : Fin n → Space) (x : Space) :
    graph p x = Lift.encode p x := by
  funext k
  rcases k with j | i
  · rfl
  change ‖x - p i‖⁻¹ = (dist x (p i))⁻¹
  rw [dist_eq_norm]

theorem iff : Positive p q x w ↔ Equilibrium p q x ∧ w = graph p x := by
  rw [graph_eq]
  constructor
  · rintro ⟨first,pos,h⟩
    have e : Lift.point w = x := PiLp.ext first
    simpa only [e] using (Witness.decode_root (p := p) (q := q) pos h)
  rintro ⟨root,rfl⟩
  exact ⟨fun _ => rfl,Witness.encode_pos root.1,Witness.encode_root root⟩

theorem unique : (∃! w, Positive p q x w) ↔ Equilibrium p q x := by
  constructor
  · rintro ⟨w,h,_⟩
    exact (iff.mp h).1
  exact fun h => ⟨graph p x,iff.mpr ⟨h,rfl⟩,fun _ a => (iff.mp a).2⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.PhysicalSheet
