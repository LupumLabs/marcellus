import Navier.StaggeredCapture.Buoyancy

/-! Transport with an independently prescribed signed source in every cell.
The source acts on the scalar, not directly on the momentum equation. -/

namespace Navier.StaggeredCapture
open Finset
set_option autoImplicit false
noncomputable section

namespace Walls

variable {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C} (w : Walls m)
  (sides : A → Side × Side) (k : ℝ) (u : A → C → ℝ) (c q : C → ℝ)

/-- Real rate of `sourced_transport`. Flux walls already enter the
diffusion links as inward rates, independently of diffusivity. -/
def sourced (i : C) : ℝ := w.scalarRate sides k u c i + q i

theorem sourced_mass :
    ∑ i, w.sourced sides k u c q i =
      m.linkSum (w.scalarLinks sides) k c Link.mass + ∑ i, q i := by
  simp only [sourced, sum_add_distrib, scalar_mass]

theorem sourced_pairing (v : C → ℝ) :
    pairing v (w.sourced sides k u c q) =
      pairing v (w.scalarRate sides k u c) + pairing v q := by
  simp only [pairing, sourced, mul_add, sum_add_distrib]

/-- With projection error the divergence correction has no fixed sign. -/
theorem sourced_defect :
    pairing c (w.sourced sides k u c q) =
      m.linkSum (w.scalarLinks sides) k c Link.power + pairing c q -
        m.linkSum (w.scalarLinks sides) k c Link.loss -
        (∑ i, c i * c i * m.divergence u i) / 2 := by
  rw [sourced_pairing, scalar_defect]
  ring

theorem sourced_dissipates (hk : 0 ≤ k) (sol : m.Solenoidal u) :
    pairing c (w.sourced sides k u c q) - pairing c q -
      m.linkSum (w.scalarLinks sides) k c Link.power ≤ 0 := by
  rw [sourced_pairing, add_sub_cancel_right, sub_nonpos]
  exact w.scalar_dissipates sides k hk u sol c

/-- For a conservative buoyancy, the scalar moment has an additional
source term even when no heat enters through the walls. -/
theorem sourced_exchange [DecidableEq A] (ends : Ends A) (nu : ℝ)
    (closed : w.Closed u) (sol : m.Solenoidal u) (p z : C → ℝ)
    (b : A → ℝ) (slope : w.Slope z b) (other : A → C → ℝ) :
    let forcing := fun a i => m.buoyancy b c (fun _ => 0) a i + other a i
    work u (w.momentum ends nu u p forcing) - pairing z (w.sourced sides k u c q) =
      w.wallPower ends nu u - w.dissipation ends nu u + work u other -
        pairing z (m.diffusion (w.scalarLinks sides) k c) - pairing z q := by
  dsimp only
  rw [sourced_pairing, ← sub_sub, w.coupled_balance ends sides nu k u closed sol p c z b slope other]

end Walls

/-- info: 'Navier.StaggeredCapture.Walls.sourced_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Walls.sourced_mass

/-- info: 'Navier.StaggeredCapture.Walls.sourced_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Walls.sourced_defect

/-- info: 'Navier.StaggeredCapture.Walls.sourced_dissipates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Walls.sourced_dissipates

/-- info: 'Navier.StaggeredCapture.Walls.sourced_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Walls.sourced_exchange

end
end Navier.StaggeredCapture
