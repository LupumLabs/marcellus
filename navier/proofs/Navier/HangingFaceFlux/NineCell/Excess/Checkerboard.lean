import Navier.HangingFaceFlux.NineCell.DualGapPairing

/-! The checkerboard octree is ring balanced, and each hanging face has a full chart. The exact
rational mass pairs `checkerCurl` to zero with every frozen chart variation and every homogeneous
strong variation supported in the nine cells of a chart or in a single level-one cube. At target
zero the global energy improves by `4/3`, while the greatest local improvement is zero for each
of these patches. -/

namespace Navier.HangingFaceFlux.NineCell.Octree.Excess

open Cube

/-- The checkerboard uses only levels one and two. -/
theorem checkerMesh_ringBalanced : RingBalanced 2 checkerMesh := by
  have levels : ∀ K ∈ checkerMesh, 1 ≤ K.l ∧ K.l ≤ 2 := by decide +kernel
  intro K hK M hM _
  exact (levels M hM).2.trans (Nat.succ_le_succ (levels K hK).1)

/-- On this mesh, the hanging faces are exactly the faces admitting a full chart. -/
theorem checkerMesh_hanging_iff_chart :
    ∀ K ∈ checkerMesh, ∀ t e, Hanging 2 checkerMesh K t e ↔ Chart checkerMesh K t e := by
  decide +kernel

/-- Homogeneous strong fields on the checkerboard. -/
def CheckerHomogeneous (v : Flux) : Prop :=
  Strong 2 checkerMesh v ∧ Sourceless checkerMesh v ∧ BoundaryZero 2 checkerMesh v

/-- A homogeneous strong variation supported on the indicated checkerboard leaves. -/
def CheckerPatchVariation (patch : List Cube) (v : Flux) : Prop :=
  CheckerHomogeneous v ∧ ∀ K ∈ checkerMesh, K ∉ patch → ∀ f, v K f = 0

theorem checkerCurl_homogeneous : CheckerHomogeneous checkerCurl := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hstrong, hsource, hboundary, _, _⟩ :=
    chartwise_optimal_not_global
  exact ⟨hstrong, hsource, hboundary⟩

private theorem checker_zero_homogeneous : CheckerHomogeneous 0 := by
  refine ⟨fun _ _ _ _ _ _ _ => rfl, ?_, fun _ _ _ _ _ => rfl⟩
  intro K _
  simp

private theorem checker_zero_patch (patch : List Cube) : CheckerPatchVariation patch 0 :=
  ⟨checker_zero_homogeneous, fun _ _ _ _ => rfl⟩

private theorem checkerRefined_levelOne : ∀ B ∈ checkerRefined, B ∈ uniform 1 := by decide +kernel

private theorem checkerRefined_children :
    ∀ B ∈ checkerRefined, ∀ K ∈ B.children, K ∈ checkerMesh := by
  decide +kernel

private theorem checkerUnrefined_children :
    ∀ B ∈ uniform 1, B ∉ checkerRefined → ∀ K ∈ B.children, K ∉ checkerMesh := by
  decide +kernel

private theorem checkerRefined_internal_ties :
    ∀ B ∈ checkerRefined, ∀ K ∈ B.children, ∀ t, bitOf B K t = 0 →
      step K t ∈ checkerMesh ∧ OnFace 2 K t 1 (step K t) := by
  decide +kernel

/-- Faces between cubes within the same level-one cube are its internal child faces. -/
private theorem levelOne_onFace_inside :
    ∀ B ∈ uniform 1, ∀ K ∈ B :: B.children, ∀ M ∈ B :: B.children,
      ∀ t e, OnFace 2 K t e M → Inside B K (faceIx t e) := by
  decide +kernel

private theorem checkerChart_coarse_onFace :
    ∀ p ∈ charts checkerMesh, ∀ M ∈ chartCells p, ∀ t e,
      OnFace 2 p.1 t e M → t = p.2.1 ∧ e = p.2.2 := by
  decide +kernel

private theorem checker_cross_eq_zero_of_innerRows {B : Cube} (hB : B ∈ checkerRefined)
    {v : Flux} (hinside : ∀ K ∈ checkerMesh, ∀ f, ¬ Inside B K f → v K f = 0)
    (hrows : ∀ r ∈ innerRows B, ORow.eval r v = 0) : cross checkerMesh checkerCurl v = 0 := by
  have hc := certOK B hB
  refine cross_eq_zero_of_row checkerMesh chartwise_optimal_not_global.2.1 checkerCurl v
    (fun K f => K ∉ checkerMesh ∨ Inside B K f) (combo (cert B))
    (fun x hx => checkerRefined_children B hB x.1 (hc.1 x hx)) ?_ ?_ ?_
  · intro K hK f hs
    have hi := hs.resolve_left (not_not_intro hK)
    exact hc.2 K hi.1 f hi
  · intro K f hs
    obtain ⟨hK, hi⟩ := not_or.mp hs
    exact hinside K (not_not.mp hK) f hi
  · exact eval_combo _ v fun c hc => hrows c.2 (List.of_mem_zip hc).2

/-- The curl is mass-orthogonal to every frozen variation of every chart. -/
theorem checker_chart_cross_eq_zero {p : Cube × Fin 3 × Fin 2} (hp : p ∈ charts checkerMesh)
    {B : Cube} (hB : p.1.across p.2.1 p.2.2 = some B) {v : Flux} (hv : Competitor p B v) :
    cross checkerMesh checkerCurl v = 0 := by
  obtain ⟨B', hB', hacross⟩ := charts_across p hp
  have heq : B' = B := Option.some.inj (hacross.symm.trans hB)
  subst B'
  exact checker_cross_eq_zero_of_innerRows hB' (fun K _ => competitor_inside hB hv K)
    (fun r hr => hv.2 r (innerRows_sub p B r hr))

private theorem checker_innerRows_zero {B : Cube} (hB : B ∈ checkerRefined)
    {v : Flux} (hv : CheckerHomogeneous v) : ∀ r ∈ innerRows B, ORow.eval r v = 0 := by
  intro r hr
  simp only [innerRows, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at hr
  rcases hr with ⟨K, hK, t, ⟨_, hbit⟩, rfl⟩ | ⟨K, hK, rfl⟩
  · have hk := checkerRefined_children B hB K hK
    obtain ⟨hM, hadj⟩ := checkerRefined_internal_ties B hB K hK t (of_decide_eq_true hbit)
    have heq := hv.1 K hk (step K t) hM t 1 hadj
    change v K (faceIx t 1) = v (step K t) (faceIx t 0) at heq
    simp [ORow.eval, tieRow, heq]
  · have hnet := hv.2.1 K (checkerRefined_children B hB K hK)
    rw [Fin.sum_univ_three] at hnet
    change v K 1 - v K 0 + (v K 3 - v K 2) + (v K 5 - v K 4) = 0 at hnet
    simp [ORow.eval, netRow]
    linarith

private theorem checker_patch_boundary_zero {patch : List Cube} {v : Flux}
    (hv : CheckerPatchVariation patch v) {K : Cube} (hK : K ∈ checkerMesh) {t : Fin 3} {e : Fin 2}
    (houtside : ∀ M ∈ patch, ¬ OnFace 2 K t e M) : v K (faceIx t e) = 0 := by
  by_cases hneighbor : ∃ M ∈ checkerMesh, OnFace 2 K t e M
  · obtain ⟨M, hM, hadj⟩ := hneighbor
    rw [hv.1.1 K hK M hM t e hadj]
    exact hv.2 M hM (fun hm => houtside M hm hadj) _
  · exact hv.1.2.2 K hK t e fun M hM hadj => hneighbor ⟨M, hM, hadj⟩

private theorem checker_levelOneVariation_inside {B : Cube} (hB : B ∈ uniform 1)
    {v : Flux} (hv : CheckerPatchVariation (B :: B.children) v) :
    ∀ K ∈ checkerMesh, ∀ f, ¬ Inside B K f → v K f = 0 := by
  intro K hK f hinside
  by_cases hKB : K ∈ B :: B.children
  · rw [← DualGap.faceIx_axis_bit f] at hinside ⊢
    exact checker_patch_boundary_zero hv hK fun M hMB hadj =>
      hinside (levelOne_onFace_inside B hB K hKB M hMB _ _ hadj)
  · exact hv.2 K hK hKB f

/-- Every homogeneous strong variation supported in a level-one cube is orthogonal to the curl.
On a refined cube its internal ties and zero sources give the existing row certificate. On a
coarse cube every face variation vanishes. -/
theorem checker_levelOne_cross_eq_zero {B : Cube} (hB : B ∈ uniform 1) {v : Flux}
    (hv : CheckerPatchVariation (B :: B.children) v) : cross checkerMesh checkerCurl v = 0 := by
  have hinside := checker_levelOneVariation_inside hB hv
  by_cases hr : B ∈ checkerRefined
  · exact checker_cross_eq_zero_of_innerRows hr hinside (checker_innerRows_zero hr hv.1)
  · have hzero : ∀ K ∈ checkerMesh, (∑ f, massCoeff checkerCurl K f * v K f) = 0 := by
      intro K hK
      apply Finset.sum_eq_zero
      intro f _
      rw [hinside K hK f (fun h => checkerUnrefined_children B hB hr K h.1 hK), mul_zero]
    rw [cross, List.map_congr_left hzero]
    simp

private theorem checker_chart_coarse_zero {p : Cube × Fin 3 × Fin 2} (hp : p ∈ charts checkerMesh)
    {v : Flux} (hv : CheckerPatchVariation (chartCells p) v) : ∀ f, v p.1 f = 0 := by
  obtain ⟨B, _, hB⟩ := charts_across p hp
  have hK := chartCells_subset hp p.1 (by rw [chartCells, hB]; exact List.mem_cons_self)
  let f₀ := faceIx p.2.1 p.2.2
  have hfrozen : ∀ f, f ≠ f₀ → v p.1 f = 0 := by
    intro f hf
    rw [← DualGap.faceIx_axis_bit f]
    apply checker_patch_boundary_zero hv hK
    intro M hM hadj
    obtain ⟨ht, he⟩ := checkerChart_coarse_onFace p hp M hM _ _ hadj
    exact hf (by rw [← DualGap.faceIx_axis_bit f, ht, he])
  have hnet : DualGap.net v p.1 = 0 := hv.1.2.1 p.1 hK
  have hrate : DualGap.rate v p.1 = 0 := by simp [DualGap.rate, hnet]
  have hproduct : DualGap.sgn f₀ * side p.1 ^ 2 * v p.1 f₀ = 0 := by
    rw [← hrate, DualGap.rate_eq_sum, Finset.sum_eq_single f₀]
    · intro f _ hf
      rw [hfrozen f hf, mul_zero]
    · simp
  have hsign : ∀ f : Fin 6, DualGap.sgn f ≠ 0 := by decide
  have hscale : side p.1 ^ 2 ≠ 0 := by unfold side; positivity
  have hf₀ := (mul_eq_zero.mp hproduct).resolve_left (mul_ne_zero (hsign f₀) hscale)
  intro f
  rcases eq_or_ne f f₀ with rfl | hf
  · exact hf₀
  · exact hfrozen f hf

/-- The full homogeneous strong space supported on a chart is orthogonal to the curl. Only one
coarse face can change within the chart, and its zero source fixes that face too. -/
theorem checker_chart_patch_cross_eq_zero {p : Cube × Fin 3 × Fin 2} (hp : p ∈ charts checkerMesh)
    {v : Flux} (hv : CheckerPatchVariation (chartCells p) v) :
    cross checkerMesh checkerCurl v = 0 := by
  obtain ⟨B, hr, hB⟩ := charts_across p hp
  refine checker_levelOne_cross_eq_zero (checkerRefined_levelOne B hr) ⟨hv.1, ?_⟩
  intro K hK hKB f
  rcases eq_or_ne K p.1 with rfl | hK₀
  · exact checker_chart_coarse_zero hp hv f
  · apply hv.2 K hK ?_ f
    rw [chartCells, hB]
    intro hm
    exact hKB (List.mem_cons_of_mem B ((List.mem_cons.mp hm).resolve_left hK₀))

private theorem energy_sub_zero_eq_swap (L : List Cube) (u v : Flux) :
    energy L (u - v) 0 = energy L v u := by
  unfold energy
  congr 1
  apply List.map_congr_left
  intro K _
  congr 1
  unfold cellSq
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Pi.zero_apply, Pi.sub_apply, sub_zero]
  ring

private theorem checker_energy_zero : energy checkerMesh 0 0 = 0 := by
  simp [energy, cellSq]

/-- The homogeneous global minimum at target zero is attained by the zero field. -/
theorem checker_global_minimum :
    IsLeast {r : ℚ | ∃ v : Flux, CheckerHomogeneous v ∧ r = energy checkerMesh v 0} 0 := by
  refine ⟨⟨0, checker_zero_homogeneous, checker_energy_zero.symm⟩, ?_⟩
  rintro r ⟨v, _, rfl⟩
  exact energy_nonneg _ _ _

/-- The energy drop from the existing `checkerCurl` to the global minimizer. -/
theorem checker_global_excess : energy checkerMesh checkerCurl 0 - energy checkerMesh 0 0 = 4 / 3 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, henergy⟩ := chartwise_optimal_not_global
  rw [checker_energy_zero, sub_zero]
  simpa using (energy_sub_zero_eq_swap checkerMesh checkerCurl 0).trans henergy

/-- Energy improvement at target zero upon subtracting a variation from `checkerCurl`. -/
def checkerGain (v : Flux) : ℚ :=
  energy checkerMesh checkerCurl 0 - energy checkerMesh (checkerCurl - v) 0

/-- A mass-orthogonal variation increases the mismatch by its own squared energy. -/
theorem checker_gain_eq_neg_energy {v : Flux} (hv : cross checkerMesh checkerCurl v = 0) :
    checkerGain v = -energy checkerMesh v 0 := by
  have hzero : ((fun _ _ => 0) : Flux) = 0 := by
    funext K f
    simp
  have hswap : energy checkerMesh 0 checkerCurl = energy checkerMesh checkerCurl 0 := by
    simpa using (energy_sub_zero_eq_swap checkerMesh checkerCurl 0).symm
  unfold checkerGain
  rw [energy_sub_zero_eq_swap, energy_eq_cross checkerMesh checkerCurl v, hv, mul_zero, sub_zero,
    hzero, hswap]
  ring

private theorem checker_best_gain_zero {P : Flux → Prop} (hzero : P 0)
    (hcross : ∀ v, P v → cross checkerMesh checkerCurl v = 0) :
    IsGreatest {r : ℚ | ∃ v : Flux, P v ∧ r = checkerGain v} 0 := by
  refine ⟨⟨0, hzero, by simp [checkerGain]⟩, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  rw [checker_gain_eq_neg_energy (hcross v hv)]
  exact neg_nonpos.mpr (energy_nonneg checkerMesh v 0)

/-- Every frozen chart has greatest energy improvement zero, attained by the zero variation. -/
theorem checker_frozen_chart_gain {p : Cube × Fin 3 × Fin 2} (hp : p ∈ charts checkerMesh)
    {B : Cube} (hB : p.1.across p.2.1 p.2.2 = some B) :
    IsGreatest {r : ℚ | ∃ v : Flux, Competitor p B v ∧ r = checkerGain v} 0 := by
  refine checker_best_gain_zero ⟨fun _ _ _ => rfl, ?_⟩ fun _ => checker_chart_cross_eq_zero hp hB
  intro r _
  simp [ORow.eval]

/-- The greatest gain is zero among all homogeneous strong variations supported on a chart. -/
theorem checker_chart_patch_gain {p : Cube × Fin 3 × Fin 2} (hp : p ∈ charts checkerMesh) :
    IsGreatest {r : ℚ | ∃ v : Flux,
      CheckerPatchVariation (chartCells p) v ∧ r = checkerGain v} 0 :=
  checker_best_gain_zero (checker_zero_patch _) fun _ => checker_chart_patch_cross_eq_zero hp

/-- Any patch contained in a level-one cube has greatest energy improvement zero. -/
theorem checker_levelOne_patch_gain {B : Cube} (hB : B ∈ uniform 1) {patch : List Cube}
    (hsub : ∀ K ∈ patch, K ∈ B :: B.children) :
    IsGreatest {r : ℚ | ∃ v : Flux, CheckerPatchVariation patch v ∧ r = checkerGain v} 0 :=
  checker_best_gain_zero (checker_zero_patch _) fun _ hv =>
    checker_levelOne_cross_eq_zero hB ⟨hv.1, fun K hK hB' =>
      hv.2 K hK (fun hp => hB' (hsub K hp))⟩

private theorem checker_no_excess_bound_of_zero_gains {ι : Type*} (patches : List ι)
    (weight : ι → ℝ) (gain : ι → ℚ) (C : ℝ) (hzero : ∀ p ∈ patches, gain p = 0) :
    ¬ ((energy checkerMesh checkerCurl 0 - energy checkerMesh 0 0 : ℚ) : ℝ) ≤
      C * (patches.map fun p => weight p * (gain p : ℝ)).sum := by
  have hg : ∀ p ∈ patches, weight p * (gain p : ℝ) = 0 := by
    intro p hp
    simp [hzero p hp]
  rw [checker_global_excess, List.map_congr_left hg]
  norm_num

/-- The frozen chart gains, with arbitrary real weights, admit no finite excess constant. -/
theorem checker_frozen_charts_no_excess_bound (weight : Cube × Fin 3 × Fin 2 → ℝ)
    (gain : Cube × Fin 3 × Fin 2 → ℚ) (C : ℝ)
    (hgain : ∀ p ∈ charts checkerMesh, ∀ B, p.1.across p.2.1 p.2.2 = some B →
      IsGreatest {r : ℚ | ∃ v : Flux, Competitor p B v ∧ r = checkerGain v} (gain p)) :
    ¬ ((energy checkerMesh checkerCurl 0 - energy checkerMesh 0 0 : ℚ) : ℝ) ≤
      C * ((charts checkerMesh).map fun p => weight p * (gain p : ℝ)).sum := by
  apply checker_no_excess_bound_of_zero_gains
  intro p hp
  obtain ⟨B, _, hB⟩ := charts_across p hp
  exact (hgain p hp B hB).unique (checker_frozen_chart_gain hp hB)

/-- Even the full supported chart spaces admit no finite excess constant for any weights. -/
theorem checker_chart_patches_no_excess_bound (weight : Cube × Fin 3 × Fin 2 → ℝ)
    (gain : Cube × Fin 3 × Fin 2 → ℚ) (C : ℝ)
    (hgain : ∀ p ∈ charts checkerMesh,
      IsGreatest {r : ℚ | ∃ v : Flux,
        CheckerPatchVariation (chartCells p) v ∧ r = checkerGain v} (gain p)) :
    ¬ ((energy checkerMesh checkerCurl 0 - energy checkerMesh 0 0 : ℚ) : ℝ) ≤
      C * ((charts checkerMesh).map fun p => weight p * (gain p : ℝ)).sum := by
  apply checker_no_excess_bound_of_zero_gains
  intro p hp
  exact (hgain p hp).unique (checker_chart_patch_gain hp)

/-- Every finite weighted family of patches contained individually in level-one cubes misses the
same global excess. The family may include every such patch or repeat patches. -/
theorem checker_levelOne_patches_no_excess_bound {ι : Type*} (patches : List ι)
    (cells : ι → List Cube)
    (hcovered : ∀ p ∈ patches, ∃ B ∈ uniform 1, ∀ K ∈ cells p, K ∈ B :: B.children)
    (weight : ι → ℝ) (gain : ι → ℚ) (C : ℝ)
    (hgain : ∀ p ∈ patches,
      IsGreatest {r : ℚ | ∃ v : Flux, CheckerPatchVariation (cells p) v ∧ r = checkerGain v}
        (gain p)) :
    ¬ ((energy checkerMesh checkerCurl 0 - energy checkerMesh 0 0 : ℚ) : ℝ) ≤
      C * (patches.map fun p => weight p * (gain p : ℝ)).sum := by
  apply checker_no_excess_bound_of_zero_gains
  intro p hp
  obtain ⟨B, hB, hsub⟩ := hcovered p hp
  exact (hgain p hp).unique (checker_levelOne_patch_gain hB hsub)

end Navier.HangingFaceFlux.NineCell.Octree.Excess
