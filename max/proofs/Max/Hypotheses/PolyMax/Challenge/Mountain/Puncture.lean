import Max.Hypotheses.PolyMax.Challenge.Mountain.Count
import Max.Hypotheses.PolyMax.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Normed.Module.Connected

/-! # Punctured neighborhoods in compactified space -/

namespace Max.Hypotheses.PolyMax.Challenge.Mountain

open Set Filter Topology Metric

set_option autoImplicit false
noncomputable section

abbrev Sphere := OnePoint Space

theorem punctured_finite (x : Space) :
    𝓝[≠] (x : Sphere) = map (fun y : Space => (y : Sphere)) (𝓝[≠] x) := by
  rw [OnePoint.nhdsWithin_coe]
  congr 2
  ext
  simp

theorem punctured_infty :
    𝓝[≠] (OnePoint.infty : Sphere) = map (fun y : Space => (y : Sphere)) (cocompact Space) := by
  rw [OnePoint.nhdsNE_infty_eq,coclosedCompact_eq_cocompact]

private theorem shell (x : Space) {I : Set ℝ} (h : IsConnected I) (pos : ∀ r ∈ I, 0 < r) :
    IsConnected {y | dist y x ∈ I} := by
  have dim : 1 < Module.rank ℝ Space :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [Space])
  let g (u : ℝ × Space) := x + u.1 • u.2
  have ct : Continuous g := continuous_const.add (continuous_fst.smul continuous_snd)
  have eq : g '' (I ×ˢ sphere (0 : Space) 1) = {y | dist y x ∈ I} := by
    ext y
    constructor
    · rintro ⟨⟨r,u⟩,⟨hr,hu⟩,rfl⟩
      have one : ‖u‖ = 1 := by simpa [mem_sphere] using hu
      simpa [g,dist_eq_norm,norm_smul,one,abs_of_pos (pos r hr)] using hr
    intro hy
    have ne := (pos _ hy).ne'
    refine ⟨⟨dist y x,(dist y x)⁻¹ • (y-x)⟩,⟨hy,?_⟩,?_⟩
    · rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
        abs_of_pos (pos _ hy),← dist_eq_norm,inv_mul_cancel₀ ne]
    · simp [g,smul_inv_smul₀ ne]
  rw [← eq]
  exact (h.prod (isConnected_sphere dim 0 zero_le_one)).image g ct.continuousOn

private theorem basis (x : Sphere) {U : Set Sphere} (h : U ∈ 𝓝[≠] x) :
    ∃ V ∈ 𝓝[≠] x, IsConnected V ∧ V ⊆ U := by
  let g : Space → Sphere := (↑)
  have ct : Continuous g := OnePoint.continuous_coe
  induction x using OnePoint.rec with
  | infty =>
    rw [punctured_infty,mem_map] at h
    obtain ⟨r,hr⟩ := (mem_cocompact_iff_closedBall_compl_subset (0:Space)).mp h
    let R := max r 0
    let V := (closedBall (0:Space) R)ᶜ
    have sub : V ⊆ g ⁻¹' U := (compl_subset_compl.mpr (closedBall_subset_closedBall
      (le_max_left _ _))).trans hr
    have con : IsConnected V := by
      have c := shell 0 (isConnected_Ioi (a := R)) (fun _ hy => (le_max_right r 0).trans_lt hy)
      simpa [V,compl_setOf,closedBall] using c
    refine ⟨g '' V,?_,con.image g ct.continuousOn,image_subset_iff.mpr sub⟩
    rw [punctured_infty,mem_map,mem_cocompact_iff_closedBall_compl_subset (0:Space)]
    exact ⟨R,subset_preimage_image _ _⟩
  | coe p =>
    rw [punctured_finite,mem_map,mem_nhdsWithin_iff] at h
    obtain ⟨r,hr,sub⟩ := h
    let V := ball p r ∩ {p}ᶜ
    have con : IsConnected V := by
      have eq : V = {y | dist y p ∈ Ioo 0 r} := by
        ext y
        simp [V,mem_ball,dist_pos,and_comm]
      rw [eq]
      exact shell _ (isConnected_Ioo hr) fun _ hy => hy.1
    refine ⟨g '' V,?_,con.image g ct.continuousOn,image_subset_iff.mpr sub⟩
    rw [punctured_finite,mem_map,mem_nhdsWithin_iff]
    exact ⟨r,hr,subset_preimage_image _ _⟩

private theorem often {x : Sphere} {U : Set Sphere} (h : U ∈ 𝓝[≠] x) :
    ∃ᶠ y in 𝓝 x, y ∈ U := by
  intro miss
  obtain ⟨V,_,con,sub⟩ := basis x (inter_mem h (mem_nhdsWithin_of_mem_nhds miss))
  obtain ⟨y,hy⟩ := con.nonempty
  exact (sub hy).2 (sub hy).1

theorem locally_connected : LocallyConnectedSpace Sphere := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U hU
  obtain ⟨V,hV,con,sub⟩ := basis x (mem_nhdsWithin_of_mem_nhds hU)
  refine ⟨insert x V,insert_mem_nhds_iff.mpr hV,?_,insert_subset (mem_of_mem_nhds hU) sub⟩
  exact con.isPreconnected.subset_closure (subset_insert _ _)
    (insert_subset (mem_closure_iff_frequently.mpr (often hV)) subset_closure)

theorem minimum {x : Sphere} {f : Sphere → ℝ} (h : ∀ᶠ y in 𝓝[≠] x, f x < f y) :
    Pieces f x 1 ∧ ∃ᶠ y in 𝓝 x, f x < f y := by
  obtain ⟨V,hV,con,sub⟩ := basis x (U := {y | f x < f y}) h
  obtain ⟨p,hp⟩ := con.nonempty
  refine ⟨⟨{p},by simp,?_⟩,often (U := {y | f x < f y}) h⟩
  filter_upwards [insert_mem_nhds_iff.mpr hV] with y hy gt
  have mem : y ∈ V := hy.resolve_left fun eq => gt.ne (congrArg f eq.symm)
  exact ⟨p,Finset.mem_singleton_self _,con.isPreconnected.subset_connectedComponentIn
    (F := {z ∈ univ | f x < f z}) hp (fun z hz => ⟨mem_univ _,sub hz⟩) mem⟩

end
end Max.Hypotheses.PolyMax.Challenge.Mountain
