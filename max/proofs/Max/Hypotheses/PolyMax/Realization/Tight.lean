import Max.Hypotheses.PolyMax.Realization.Examples
import Max.Hypotheses.PolyMax.Realization.Tight.Geometry
import Max.Hypotheses.PolyMax.Realization.Tight.Profiles

/-! # Two clusters on four fewer sites

The two circles share both poles. The prescribed product also saves
one node on each circle. The physical sites now depend on the pair of
centers, and need not be confined to small arcs.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics Inversion Filter Topology

set_option autoImplicit false
noncomputable section

variable {D N : ℕ}

private theorem coord_bound (x : Space) : x 1 ≤ ‖x‖ :=
  (le_abs_self _).trans (by simpa using PiLp.norm_apply_le x 1)

/-- The two neighborhoods may be chosen after fixing the rational
sites. Both clusters and global regularity hold for the same strengths. -/
theorem tight_example (hd : 3 ≤ D) (size : 4*D ≤ N+4) (a : ℚ)
    (ha : 0 < (a : ℝ)) (h1 : (a : ℝ) < 1) :
    ∃ p : Fin N → Space, RationalSites p ∧ (∀ i, p i 0 = 0 ∨ p i 2 = 0) ∧
      ∀ U V : Set Space, U ∈ 𝓝 ((a : ℝ) • e) → V ∈ 𝓝 ((a : ℝ)⁻¹ • e) →
        ∃ q : Fin N → ℝ, RegularWeights p q ∧ ((∃ i, 0 < q i) ∧ ∃ i, q i < 0) ∧
          Cluster p q D U ∧ Cluster p q D V ∧
          2 * clusterSize D ≤ {x | Equilibrium p q x}.ncard := by
  letI : NeZero N := ⟨by omega⟩
  obtain ⟨p, sites, flat, rules⟩ := Tight.support hd size a ha h1
  refine ⟨p, sites, flat, ?_⟩
  intro U V hu hv
  let A := interior U ∩ {x : Space | ‖x‖ < 1}
  let B := interior V ∩ {x : Space | 1 < x 1}
  have oa : IsOpen A := isOpen_interior.inter (isOpen_lt continuous_norm continuous_const)
  have ob : IsOpen B := isOpen_interior.inter
    (isOpen_lt continuous_const (PiLp.continuous_apply _ _ _))
  have ca : (a : ℝ) • e ∈ A :=
    ⟨mem_interior_iff_mem_nhds.mpr hu, (norm_axis ha).trans_lt h1⟩
  have cb : (a : ℝ)⁻¹ • e ∈ B := by
    refine ⟨mem_interior_iff_mem_nhds.mpr hv, ?_⟩
    change 1 < ((a : ℝ)⁻¹ • e) 1
    simpa [e] using (one_lt_inv₀ ha).mpr h1
  have sep : Disjoint A B := Set.disjoint_left.mpr fun x h k =>
    (lt_of_le_of_lt (coord_bound x) h.2).not_gt k.2
  obtain ⟨_, hA, hB⟩ := fixed_pair ha h1 sites.unit
    (Tight.family ((J_injective ha h1).comp sites.inj) (fun i => J_unit ha h1 (sites.unit i)) rules)
    (oa.mem_nhds ca) (ob.mem_nhds cb)
  obtain ⟨q, reg, left, right⟩ := (sites.signed_near hA hB oa ob).exists
  refine ⟨q, reg, ?_, left.mono (fun _ h => interior_subset h.1),
    right.mono (fun _ h => interior_subset h.1), left.pair_count right sep reg.finite⟩
  obtain ⟨x, _, loc, _⟩ := right
  obtain ⟨above, root⟩ := loc ⟨0, clusterSize_pos hd⟩
  refine both_signs_of_separation reg.nonzero root.1
    (-(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toLinearMap) (fun i => ?_)
  exact neg_lt_neg ((coord_bound (p i)).trans_lt ((sites.unit i).trans_lt above.2))

end
end Max.Hypotheses.PolyMax.Realization
