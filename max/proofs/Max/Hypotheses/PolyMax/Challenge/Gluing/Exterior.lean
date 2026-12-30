import Max.Hypotheses.PolyMax.Challenge.Gluing.Scales
import Max.Hypotheses.PolyMax.NeutralStability.Infinity

/-! # Uniform outer radii during a cluster substitution -/

namespace Max.Hypotheses.PolyMax.Challenge.Gluing

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin (n+1) → Space} {q : Fin (n+1) → ℝ}
  {b : Fin m → Space} {r : Fin m → ℝ} {t : ℝ} {x y : Space}

theorem dipole_zero (p : Fin (n+1) → Space) (b : Fin m → Space) (mass : ∑ i, r i = q 0) :
    ∑ i, charge q r i • place p b 0 i = ∑ i, q i • p i := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_succ (fun i => q i • p i)]
  simp only [charge, place, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    zoom_zero, ← Finset.sum_smul, mass, rest, add_comm]

private theorem neutral_radius {ι : Type*} [Fintype ι] {u : ℝ → ι → Space}
    {w : ι → ℝ} (hc : ∀ i, ContinuousAt (fun t => u t i) 0)
    (mass : ∑ i, w i = 0) (dip : ∑ i, w i • u 0 i ≠ 0) :
    ∃ R : ℝ, ∀ᶠ t in 𝓝 0, ∀ x, Equilibrium (u t) w x → ‖x‖ ≤ R := by
  let e := (Fintype.equivFin ι).symm
  have mass' : ∑ i, (w ∘ e) i = 0 := (e.sum_comp w).trans mass
  have dip' : ∑ i, (w ∘ e) i • (u 0 ∘ e) i ≠ 0 :=
    (e.sum_comp (fun i => w i • u 0 i)).symm ▸ dip
  obtain ⟨R,_,good⟩ := neutral_exclusion mass' dip'
  have hu : ContinuousAt (fun t => u t ∘ e) 0 := continuousAt_pi.mpr fun i => hc (e i)
  refine ⟨R,?_⟩
  filter_upwards [hu.eventually good] with t ht
  intro x hx
  exact ht x ⟨fun i => hx.1 (e i),
    (e.sum_comp (fun i => weight (u t) w x i • (x - u t i))).trans hx.2⟩

/-- The collapsed configuration need not have distinct sites here.
The assumptions on the exterior field involve only the outer data. -/
theorem outer_radius [NeZero m] (b : Fin m → Space) (mass : ∑ i, r i = q 0)
    (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0) :
    ∃ R : ℝ, ∀ᶠ t in 𝓝 0, ∀ x, Equilibrium (place p b t) (charge q r) x → ‖x‖ ≤ R := by
  have hc (i) := (place_smooth p b i).continuous.continuousAt (x := 0)
  by_cases nz : ∑ i, q i ≠ 0
  · have net : ∑ i, charge q r i ≠ 0 := by rw [charge_total mass]; exact nz
    obtain ⟨R,_,bound⟩ := exterior_exclusion (place p b 0) net
    have joint : ContinuousAt (fun t => (place p b t,charge q r)) 0 :=
      (continuousAt_pi.mpr hc).prodMk continuousAt_const
    exact ⟨R,joint.eventually bound⟩
  exact neutral_radius (u := place p b) hc
    ((charge_total mass).trans (not_not.mp nz)) (by
      rw [dipole_zero p b mass]
      exact far.resolve_left nz)

end
end Max.Hypotheses.PolyMax.Challenge.Gluing
