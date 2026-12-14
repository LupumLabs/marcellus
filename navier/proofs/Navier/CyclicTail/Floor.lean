import Navier.CyclicTail.Energy
import Navier.CyclicTail.Far
import Navier.CyclicTail.Near
import Navier.CyclicTail.Projection
import Navier.CyclicTail.Reflection

/-!
# Strong coercivity of the cyclic amplitude-six tail

Coordinates need only be isometric on the space being certified. In particular,
they may include longitudinal components, on which the extension is the identity.
-/

namespace Navier.CyclicTail

open scoped InnerProductSpace

set_option autoImplicit false

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]

/-- Strong coordinates, with the core removed or extended by the identity. -/
structure Realization (H : T →L[ℝ] T) where
  coord : Wave → T →L[ℝ] Vec
  parseval : ∀ y, HasSum (fun k => ‖coord k y‖ ^ 2) (‖y‖ ^ 2)
  action : ∀ y k, coord k (H y) = coord k y +
    ∑ j, ∑ s, block k j s (coord (neighbor k j s) y)

private theorem bounds {budget : ℕ} (h : Near budget) (half : 5000 ≤ budget) (k : Wave) :
    ∃ f : Fin 3 → Bool → ℝ, (∀ j s, EdgeBound k j s (f j s)) ∧
      ∑ j, ∑ s, f j s ≤ budget / 10000 := by
  by_cases hk : Small k
  · exact row_bounds k budget (h _ _ _ (hk 0) (hk 1) (hk 2))
  · refine ⟨fun _ _ => 1 / 12, fun j s => ⟨by norm_num, fun u v hu hv =>
      far_edge k j s u v hu hv hk⟩, ?_⟩
    have hb : (5000 : ℝ) ≤ budget := by exact_mod_cast half
    norm_num
    linarith

private noncomputable def projected (k : Wave) (j : Fin 3) (s : Bool) (u v : Vec) : ℝ :=
  edge k j s (project k u) (project (neighbor k j s) v)

namespace Realization

variable {H : T →L[ℝ] T} (R : Realization H)

include R

theorem floor_of_near {budget : ℕ} (h : Near budget) (half : 5000 ≤ budget) :
    ∀ y, (1 - (budget : ℝ) / 10000) * ‖y‖ ^ 2 ≤ ⟪H y, y⟫_ℝ := by
  choose cap hc hs using bounds h half
  refine coercive_of_rows H R.coord projected cap (fun _ _ => True)
    R.parseval (fun _ _ => trivial) ?_ ?_ ?_ (fun k j s => (hc k j s).1) hs
  · intro y k
    rw [R.action, inner_add_left, real_inner_self_eq_norm_sq]
    simp only [sum_inner, block_inner, projected]
  · intro k j s u v _ _
    refine (directed k j s _ _ (project_transverse k u) (project_transverse _ v)).trans ?_
    gcongr <;> exact norm_project_le _ _
  · intro k j s u v _ _
    simp only [projected, neighbor_reverse]
    have hcap := (hc k j s).1
    refine ((hc k j s).2 _ _ (project_transverse k u) (project_transverse _ v)).trans ?_
    gcongr <;> exact norm_project_le _ _

/-- Closed numerical proof, independent of the Rust execution. -/
theorem floor : ∀ y, (4902 / 10000 : ℝ) * ‖y‖ ^ 2 ≤ ⟪H y, y⟫_ℝ := by
  convert R.floor_of_near near (by decide) using 1
  norm_num

end Realization

end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.Realization.floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Realization.floor
