import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar.Limit

/-! # Compactness for two dipoles away from cancellation -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Set

variable {V : Submodule ℝ Space} {e v w X : V}

def locus (e v w : V) : Set V :=
  {X | X ≠ 0 ∧ X-e ≠ 0 ∧ tidal v X = tidal w (X-e)}

private theorem scaled {r : ℝ} (hr : 0 < r) (e v w X : V) :
    r • X ∈ locus (r • e) v w ↔ X ∈ locus e v w := by
  simp only [locus,mem_setOf_eq,← smul_sub,smul_ne_zero_iff,ne_eq,hr.ne',not_false_eq_true,
    true_and,Submodule.coe_smul_of_tower]
  rw [tidal_scale hr,tidal_scale hr,smul_right_inj (by positivity)]

private def radius (X : V) := 1 - ‖X‖

private theorem regular (nw : w ≠ v)
    (h : X ∈ locus (radius X • e) v w) : radius X ≠ 0 := by
  intro eq
  have match' := h.2.2
  rw [eq,zero_smul,Submodule.coe_zero,sub_zero] at match'
  apply nw
  exact Subtype.ext (Primary.tidal_injective (Submodule.coe_eq_zero.not.mpr h.1) match'.symm)

private theorem closed {K : Set V} (ck : IsClosed K) (avoid : K ⊆ ({0,v} : Set V)ᶜ)
    (ne : e ≠ 0) (nv : v ≠ 0) :
    IsClosed {z : V × V | z.1 ∈ K ∧ z.2 ∈ locus (radius z.2 • e) v z.1} := by
  refine isClosed_iff_frequently.mpr ?_
  intro z fr
  have mem := ck.mem_of_frequently_of_tendsto (fr.mono fun _ h => h.1) continuousAt_fst
  have nw := show z.1 ≠ 0 from fun h => avoid mem (by simp [h])
  have L := limit (a := z) (u := fun _ => (v : Space)) (t := fun a => (a.1 : Space))
    (f := fun a => (a.2 : Space)) (g := fun a => ((a.2 - radius a.2 • e : V) : Space))
    continuousAt_const (by fun_prop) (by fun_prop) (by unfold radius; fun_prop)
    (Submodule.coe_eq_zero.not.mpr nv) (Submodule.coe_eq_zero.not.mpr nw) (by
      simp only [Submodule.coe_eq_zero]
      intro h
      simp [radius,h,ne])
    (fr.mono fun _ h => ⟨Submodule.coe_eq_zero.not.mpr h.2.1,
      Submodule.coe_eq_zero.not.mpr h.2.2.1,h.2.2.2⟩)
  exact ⟨mem,Submodule.coe_eq_zero.not.mp L.1,Submodule.coe_eq_zero.not.mp L.2.1,L.2.2⟩

theorem compact (ne : e ≠ 0) (nv : v ≠ 0) (nw : w ∈ ({0,v} : Set V)ᶜ) :
    ∃ L : Set V, IsCompact L ∧ (∀ X ∈ L, X ≠ 0 ∧ X-e ≠ 0) ∧
      ∀ᶠ u in 𝓝 w, locus e v u ⊆ interior L := by
  obtain ⟨K,ck,wk,avoid⟩ := exists_compact_subset ((Set.finite_singleton v).insert 0).isClosed.isOpen_compl nw
  let G := {z : V × V | z.1 ∈ K ∧ z.2 ∈ locus (radius z.2 • e) v z.1}
  let D := (K ×ˢ Metric.closedBall (0:V) 1) ∩ G
  let back (z : V × V) := (radius z.2)⁻¹ • z.2
  have cd : IsCompact D :=
    (ck.prod (isCompact_closedBall _ _)).inter_right (closed ck.isClosed avoid ne nv)
  have r (z : V × V) (hz : z ∈ D) : 0 < radius z.2 := by
    have diff : z.1 ≠ v := fun eq => avoid hz.2.1 (by simp [eq])
    exact lt_of_le_of_ne (sub_nonneg.mpr (by simpa using hz.1.2))
      (regular diff hz.2.2).symm
  have cb : IsCompact (back '' D) := cd.image_of_continuousOn fun z hz =>
    (show ContinuousAt (fun u : V × V => radius u.2) z by unfold radius; fun_prop).inv₀
      (r z hz).ne' |>.smul continuousAt_snd |>.continuousWithinAt
  have sub : back '' D ⊆ ({0,e} : Set V)ᶜ := by
    rintro _ ⟨z,hz,rfl⟩
    have mem : back z ∈ locus e v z.1 := by
      rw [← scaled (r z hz)]
      unfold back
      rw [smul_inv_smul₀ (r z hz).ne']
      exact hz.2.2
    simp [mem.1,sub_ne_zero.mp mem.2.1]
  obtain ⟨L,cl,inside,outside⟩ := exists_compact_between cb
    ((Set.finite_singleton e).insert 0).isClosed.isOpen_compl sub
  refine ⟨L,cl,fun X hx => ?_,?_⟩
  · simpa [sub_ne_zero] using outside hx
  filter_upwards [mem_interior_iff_mem_nhds.mp wk] with u hu
  intro X hx
  let k := (1 + ‖X‖)⁻¹
  have hk : 0 < k := by unfold k; positivity
  have eq : radius (k • X) = k := by
    rw [radius,norm_smul,Real.norm_of_nonneg hk.le]
    unfold k
    field_simp
    ring
  refine inside ⟨(u,k • X),⟨⟨hu,?_⟩,hu,?_⟩,?_⟩
  · simpa using (sub_nonneg.mp (show 0 ≤ 1 - ‖k • X‖ from hk.le.trans eq.symm.le))
  · change k • X ∈ locus (radius (k • X) • e) v u
    rw [eq,scaled hk]
    exact hx
  · change (radius (k • X))⁻¹ • (k • X) = X
    rw [eq,inv_smul_smul₀ hk.ne']

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar
