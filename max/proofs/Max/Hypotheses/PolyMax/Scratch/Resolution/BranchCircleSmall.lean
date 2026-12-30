import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleGeneric
import Max.Hypotheses.PolyMax.Challenge.Planar.Branch

/-! # Uniform off-span counts for four and five source labels

Each bound counts every nondegenerate equilibrium outside the actual
affine span, simultaneously. No condition on the sites or charges is
needed. In particular the bounds apply to repeated labels, zero
charges and arbitrary collinear triples. Counting all off-span roots
is then immediate for an array whose off-span equilibria are regular.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSmall

open Electrostatics AffineSubspace Set Filter Topology BranchCircleGeneric

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {S : Set Space}

theorem charged (q : Fin n → ℝ) :
    ∃ᶠ r in 𝓝 q, ∀ i, r i ≠ 0 := by
  let r (t : ℝ) (i : Fin n) := if q i = 0 then t else q i
  have ct : Continuous r := by
    apply continuous_pi
    intro i
    by_cases zero : q i = 0
    · simp only [r,if_pos zero]
      exact continuous_id
    simp only [r,if_neg zero]
    exact continuous_const
  have eq : r 0 = q := by funext i; by_cases hz : q i = 0 <;> simp [r,hz]
  have tend : Tendsto r (𝓝[≠] (0 : ℝ)) (𝓝 q) :=
    eq ▸ (ct.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tend.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht i
  by_cases zero : q i = 0
  · simpa only [r,if_pos zero] using (show t ≠ 0 from ht)
  simpa only [r,if_neg zero] using zero

theorem transfer [NeZero n] {m : ℕ∞}
    (h : ∀ (z : Fin n → Space) (r : Fin n → ℝ), (∀ i, r i ≠ 0) →
      (∀ i j k, Good z i j k) → (Challenge.outside r z ∩ isolatedLocus z r).encard ≤ m)
    (sub : S ⊆ Challenge.outside q p) (good : ∀ x ∈ S, Nondegenerate p q x) :
    S.encard ≤ m := by
  rw [Challenge.outside_eq] at sub
  rcases eq_empty_or_nonempty S with empty|⟨x,hx⟩
  · simp [empty]
  have nc : ¬Collinear ℝ (range p) := by
    intro line
    have r := good x hx
    exact (sub hx).2 (Axial.isolated_on_span line
      ⟨r.1,r.isolated.mono fun _ h eq => h eq.2⟩)
  let A := affineSpan ℝ (range p)
  have sites (i) : p i ∈ A := mem_affineSpan ℝ (mem_range_self i)
  letI : Nonempty A := ⟨p 0,sites 0⟩
  obtain ⟨U,u,V,v,ret⟩ := mem_nhds_prod_iff.mp (Challenge.Planar.retain good A)
  obtain ⟨z,uz,zA,triples⟩ := frequently_iff.mp (full nc sites) u
  obtain ⟨r,vr,nz⟩ := frequently_iff.mp (charged q) v
  obtain ⟨y,inj,at_y⟩ := ret (a := (z,r)) ⟨uz,vr⟩ zA
  have span : affineSpan ℝ (range z) ≤ A := affineSpan_le.mpr (range_subset_iff.mpr zA)
  apply inj.encard_range.trans
  refine le_trans (encard_mono ?_) (h z r nz triples)
  rintro _ ⟨a,rfl⟩
  obtain ⟨reg,mem⟩ := at_y a
  rw [Challenge.outside_eq]
  exact ⟨⟨reg.1,fun inside => (sub a.property).2 (mem.mp (span inside))⟩,
    reg.1,reg.isolated.mono fun _ h eq => h eq.2⟩

theorem four {p : Fin 4 → Space} {q : Fin 4 → ℝ} (sub : S ⊆ Challenge.outside q p)
    (good : ∀ x ∈ S, Nondegenerate p q x) : S.encard ≤ 2 :=
  transfer (fun _ _ nz _ => BranchCircleOutside.four nz) sub good

theorem five {p : Fin 5 → Space} {q : Fin 5 → ℝ} (sub : S ⊆ Challenge.outside q p)
    (good : ∀ x ∈ S, Nondegenerate p q x) : S.encard ≤ 8 :=
  transfer (fun _ _ nz three => BranchCircleOutside.five nz three) sub good

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSmall
