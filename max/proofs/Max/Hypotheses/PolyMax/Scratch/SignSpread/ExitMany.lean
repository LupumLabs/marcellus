import Max.Hypotheses.PolyMax.Scratch.SignSpread.Exit

/-! # Compare finitely many incoming branches at a common time

Take the earliest of finitely many encounters with a window whose wall
is never met. The other components are already inside the same window
then. Distinct initial points give distinct points at that one time.
No individual component is required to extend to the limiting event.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ExitMany

open Set Topology Function Exit

set_option autoImplicit false
noncomputable section


variable {X : Type*} [TopologicalSpace X] [T2Space X] {f : X → unitInterval}
  {V : Set unitInterval} {g : X → ℝ} {R : ℝ} {x v : X}

theorem at_time (map : IsLocalHomeomorph f) (iv : OrdConnected V) (cg : Continuous g)
    (wall : ∀ z, f z ∈ V → g z ≠ R) (zero : f x = 0)
    (hit : v ∈ connectedComponent x) (inside : f v ∈ V) (small : g v < R)
    {t : unitInterval} (ht : t ∈ V) (le : t ≤ f v) :
    ∃ z ∈ connectedComponent x, f z = t ∧ g z < R := by
  have lo : f x ≤ t := by rw [zero]; exact unitInterval.nonneg _
  obtain ⟨z,hz,eq⟩ := isPreconnected_connectedComponent.intermediate_value
    mem_connectedComponent hit map.continuous.continuousOn
    (show t ∈ Icc (f x) (f v) from ⟨lo,le⟩)
  refine ⟨z,hz,eq,?_⟩
  by_contra! big
  obtain ⟨a,ha,e⟩ := (band map x iv).intermediate_value
    ⟨hit,inside⟩ ⟨hz,show f z ∈ V by rwa [eq]⟩ cg.continuousOn
    (show R ∈ Icc (g v) (g z) from ⟨small.le,big⟩)
  exact wall a ha.2 e

theorem compare {ι : Type*} [Fintype ι] [Nonempty ι]
    (map : IsLocalHomeomorph f) (iv : OrdConnected V) (cg : Continuous g)
    (wall : ∀ z, f z ∈ V → g z ≠ R) {a : ι → X} (inj : Injective a)
    (init : ∀ i, f (a i) = 0) (hit : ∀ i, Reaches f V g R (a i)) :
    ∃ t ∈ V, ∃ z : ι → X, Injective z ∧ ∀ i, f (z i) = t ∧ g (z i) < R := by
  classical
  unfold Reaches at hit
  choose v hv inside small using hit
  obtain ⟨j,_,low⟩ := Finset.exists_min_image Finset.univ (fun i => f (v i))
    Finset.univ_nonempty
  choose z join eq sz using fun i => at_time map iv cg wall (init i)
    (hv i) (inside i) (small i) (inside j) (low i (Finset.mem_univ _))
  refine ⟨_,inside j,z,?_,fun i => ⟨eq i,sz i⟩⟩
  intro i k same
  have both : z i ∈ connectedComponent (a k) := same.symm ▸ join k
  have pair := (connectedComponent_eq (join i)).trans (connectedComponent_eq both).symm
  exact inj (Sheet.injective map (a i) mem_connectedComponent (pair.symm ▸ mem_connectedComponent)
    ((init i).trans (init k).symm))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ExitMany
