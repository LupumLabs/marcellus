import Navier.StaggeredCapture.DivergenceRow
import Navier.StaggeredCapture.Links

/-! The unsourced wall injection runs on the exact interval selected by the Rust kernel. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open DivergenceRow (plus)

namespace FluxRow

variable {T : Type} [Inhabited T] (copy : core.marker.Copy T) (add : T → T → T)
  (out : Slice T) (rate : T)

theorem window (span : RowUpdate.Iter) (ordered : span.start.val ≤ span.end.val)
    (fits : span.end.val ≤ out.val.length) :
    stencil.add_flux copy (plus add) out span rate ⦃ y =>
      y.val.length = out.val.length ∧ ∀ i < out.val.length,
        y.val[i]! = if span.start.val ≤ i ∧ i < span.end.val then add out.val[i]! rate
          else out.val[i]! ⦄ := by
  unfold stencil.add_flux stencil.add_flux_loop
  refine RowUpdate.window _ (fun _ x => add x rate) out span ordered fits ?_ ?_
  · intro it next row call _ inside
    obtain ⟨_, write, rfl⟩ := spec_imp_exists
      (Slice.update_spec row it.start (add row.val[it.start.val]! rate) inside)
    simp! only [stencil.add_flux_loop.body, call, bind_tc_ok, RowUpdate.read row _ inside,
      plus, write]
  · intro it next row call
    simp! only [stencil.add_flux_loop.body, call, bind_tc_ok]

def applyPlane (fixed : Option Usize) (plane : Usize) : Result (Slice T) := do
  let span ← stencil.at_wall fixed out.len plane
  stencil.add_flux copy (plus add) out span rate

/-- Fixed coordinate on the outer axes, lane index on the last.
A cell away from the selected wall undergoes no floating addition. -/
theorem map (fixed : Option Usize) (plane : Usize)
    (fits : fixed = none → plane.val < out.val.length) :
    applyPlane copy add out rate fixed plane ⦃ y =>
      y.val.length = out.val.length ∧ ∀ i < out.val.length,
        y.val[i]! = if (fixed.map UScalar.val).getD i = plane.val then add out.val[i]! rate
          else out.val[i]! ⦄ := by
  obtain ⟨span, pick, order, room, hit⟩ := spec_imp_exists (at_wall_spec fixed out.len plane fits)
  obtain ⟨y, run, len, value⟩ := spec_imp_exists (window copy add out rate span order room)
  simp only [applyPlane, pick, bind_tc_ok, run, spec_ok]
  exact ⟨len, fun i hi => by simpa only [hit i hi] using value i hi⟩

end FluxRow

/-- info: 'Navier.StaggeredCapture.FluxRow.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FluxRow.map

end
end Navier.StaggeredCapture
