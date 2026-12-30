import Max.Hypotheses.PolyMax.SphereGeneric.Density
import Max.Hypotheses.PolyMax.Parametric
import Max.Hypotheses.PolyMax.Exterior
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Rational regularization by moving four sites on the sphere

Keep the strengths fixed, with arbitrary nonzero real values, and fix
every site outside the chosen active set. Noncoplanarity and distinct
heights give full rank in the parameters. Sard's theorem gives regular
equilibria. A nonzero dipole handles the neutral case, so in either case
the full count is finite and stable during the final rational rounding.
-/

namespace Max.Hypotheses.PolyMax.SphereGeneric

open Electrostatics Filter Topology MeasureTheory
set_option autoImplicit false

variable {N : ℕ} {s : Finset (Fin N)} {p t : Fin N → Space} {q : Fin N → ℝ}

/-- Almost every radial parameter in general position gives regular
equilibria. The observation point may lie on the unit sphere. -/
theorem ae_regular (p : Fin N → Space) (size : 4 ≤ s.card) (hq : ∀ i ∈ s, q i ≠ 0) :
    ∀ᵐ t : Fin N → Space, (∀ i ∈ s, t i ≠ 0) → Function.Injective (moved s p t) →
      ¬Coplanar ℝ (moved s p t '' (s : Set (Fin N))) → DistinctHeights s (moved s p t) →
      ∀ x, Equilibrium (moved s p t) q x → Nondegenerate (moved s p t) q x := by
  let F (z : (Fin N → Space) × Space) := field (moved s p z.1) q z.2
  let U := {z : (Fin N → Space) × Space |
    (∀ i ∈ s, z.1 i ≠ 0) ∧ (∀ i, z.2 ≠ moved s p z.1 i) ∧
    Function.Injective (moved s p z.1) ∧ (¬Coplanar ℝ (moved s p z.1 '' (s : Set (Fin N)))) ∧
    DistinctHeights s (moved s p z.1)}
  have ae := Parametric.ae_regular (volume : Measure (Fin N → Space)) (F := F) (U := U)
    (fun _ h => smooth h.1 h.2.1 q)
    (fun _ h _ => surjective_four h.1 h.2.1 hq h.2.2.1 size h.2.2.2.1 h.2.2.2.2)
  filter_upwards [ae] with r reg nz inj span height x root
  exact ⟨root,reg x ⟨nz,root.1,inj,span,height⟩ root.2⟩

private theorem moment_near (dip : (∑ i, q i • p i) ≠ 0) :
    ∀ᶠ u in 𝓝 p, (∑ i, q i • u i) ≠ 0 := by
  have ct : Continuous (fun u : Fin N → Space => ∑ i, q i • u i) :=
    continuous_finsetSum _ fun i _ => continuous_const.smul (continuous_apply _)
  exact ct.continuousAt.eventually_ne dip

private theorem regular_near (size : 4 ≤ s.card) (unit : ∀ i ∈ s, ‖p i‖ = 1)
    (inj : Function.Injective p) (hq : ∀ i ∈ s, q i ≠ 0) :
    ∃ᶠ u in 𝓝 p, (∀ i ∉ s, u i = p i) ∧ (∀ i ∈ s, ‖u i‖ = 1) ∧
      Function.Injective u ∧ (∑ i, q i • u i) ≠ 0 ∧
      ∀ x, Equilibrium u q x → Nondegenerate u q x := by
  have hs := Finset.card_pos.mp (show 0 < s.card by omega)
  rw [← frequently_frequently_nhds]
  refine ((rational_near size unit).and_eventually (injective_near inj)).mono ?_
  rintro r ⟨⟨fix,ur,span,_⟩,ir⟩
  have nr : ∀ i ∈ s, r i ≠ 0 := fun i hi => norm_ne_zero_iff.mp (by simp [ur i hi])
  have base : moved s p r = r := by
    funext i
    by_cases hi : i ∈ s
    · rw [moved, if_pos hi, NormedSpace.normalize_eq_self_of_norm_eq_one (ur i hi)]
    rw [moved, if_neg hi, fix i hi]
  have lim : Tendsto (moved s p) (𝓝 r) (𝓝 r) := by
    simpa only [base] using (moved_smooth p nr).continuousAt.tendsto
  apply lim.frequently
  have near : ∀ᶠ t in 𝓝 r, (∀ i ∈ s, t i ≠ 0) ∧ Function.Injective (moved s p t) ∧
      ¬Coplanar ℝ (moved s p t '' (s : Set (Fin N))) :=
    (nonzero_near nr).and (lim.eventually ((injective_near ir).and (span_near hs span)))
  rw [← frequently_frequently_nhds]
  refine ((dipole_near p hs hq nr).and_eventually near.eventually_nhds).mono ?_
  rintro t ⟨dip,nt⟩
  obtain ⟨nz,it,_⟩ := nt.self_of_nhds
  rw [← frequently_frequently_nhds]
  have good := nt.and ((moved_smooth p nz).continuousAt.eventually (moment_near dip))
  refine ((heights_near nz it).and_eventually good.eventually_nhds).mono ?_
  rintro v ⟨height,nv⟩
  have dense := mem_closure_iff_frequently.mp (Measure.dense_of_ae (ae_regular p size hq) v)
  have ct := (moved_smooth p nv.self_of_nhds.1.1).continuousAt
  refine (dense.and_eventually (nv.and (ct.eventually (heights_open height)))).mono ?_
  rintro u ⟨reg,⟨⟨nu,iu,su⟩,du⟩,hu⟩
  exact ⟨fun i hi => if_neg hi,moved_unit p nu,iu,du,reg nu iu su hu⟩

private theorem stability [Nonempty (Fin N)] (inj : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (dip : (∑ i, q i • p i) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    ∀ᶠ u in 𝓝 p, {x | Equilibrium u q x}.Finite ∧
      ∀ x, Equilibrium u q x → Nondegenerate u q x := by
  have bound : ∃ R : ℝ, ∀ᶠ u in 𝓝 p, ∀ x, Equilibrium u q x → ‖x‖ ≤ R := by
    by_cases mass : ∑ i, q i = 0
    · obtain ⟨R,_,b⟩ := neutral_exclusion mass dip
      exact ⟨R,b⟩
    obtain ⟨R,_,b⟩ := exterior_exclusion p mass
    have lim : Tendsto (fun u => (u,q)) (𝓝 p) (𝓝 (p,q)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact ⟨R,lim.eventually b⟩
  obtain ⟨_,b⟩ := bound
  exact (site_stability_of_bound inj hq b reg).2.mono fun _ h => ⟨h.1,h.2.2⟩

/-- Move any four or more unit sites by arbitrarily little, leaving the
other sites and all nonzero strengths fixed. The active sites can be made
rational, noncoplanar and globally regular, even at zero total charge. -/
theorem frequently_regular_sites (size : 4 ≤ s.card) (unit : ∀ i ∈ s, ‖p i‖ = 1)
    (inj : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    ∃ᶠ u : Fin N → Space in 𝓝 p, (∀ i ∉ s, u i = p i) ∧ (∀ i ∈ s, ‖u i‖ = 1) ∧
      (¬Coplanar ℝ (u '' (s : Set (Fin N)))) ∧
      (∃ v : Fin N → Fin 3 → ℚ, ∀ i ∈ s, ∀ j, (v i j : ℝ) = u i j) ∧
      Function.Injective u ∧ (∑ i, q i • u i) ≠ 0 ∧ {x | Equilibrium u q x}.Finite ∧
      ∀ x, Equilibrium u q x → Nondegenerate u q x := by
  have hs := Finset.card_pos.mp (show 0 < s.card by omega)
  haveI : Nonempty (Fin N) := ⟨hs.choose⟩
  rw [← frequently_frequently_nhds]
  refine (regular_near size unit inj (fun i _ => hq i)).mono ?_
  rintro r ⟨fix,ur,ir,dip,reg⟩
  refine ((rational_near size ur).and_eventually ((injective_near ir).and
    ((moment_near dip).and (stability ir hq dip reg)))).mono ?_
  rintro u ⟨⟨same,uu,span,rat⟩,iu,du,fin,good⟩
  exact ⟨fun i hi => (same i hi).trans (fix i hi),uu,span,rat,iu,du,fin,good⟩

/-- When every site is on the unit sphere, all coordinates can be made
rational simultaneously while keeping the strengths unchanged. -/
theorem frequently_regular_unit (size : 4 ≤ N) (unit : ∀ i, ‖p i‖ = 1)
    (inj : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    ∃ᶠ u : Fin N → Space in 𝓝 p, Function.Injective u ∧ (∀ i, ‖u i‖ = 1) ∧
      (¬Coplanar ℝ (Set.range u)) ∧
      (∃ v : Fin N → Fin 3 → ℚ, ∀ i j, (v i j : ℝ) = u i j) ∧
      (∑ i, q i • u i) ≠ 0 ∧ {x | Equilibrium u q x}.Finite ∧
      ∀ x, Equilibrium u q x → Nondegenerate u q x := by
  have card : 4 ≤ (Finset.univ : Finset (Fin N)).card := by simpa using size
  refine (frequently_regular_sites card (fun i _ => unit i) inj hq).mono ?_
  rintro u ⟨_,uu,span,⟨v,rat⟩,iu,good⟩
  exact ⟨iu,fun i => uu i (Finset.mem_univ _),by simpa using span,
    ⟨v,fun i => rat i (Finset.mem_univ _)⟩,good⟩

end Max.Hypotheses.PolyMax.SphereGeneric
