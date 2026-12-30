import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderLoop

/-! # Cut a signed lift at two original roots

The parameter on [0,1] is a rescaled spatial coordinate. Physical
time is a separate continuous function. If the signed lift travels
above physical time one, take the first and last hits of one.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeInterval

open Set Filter Topology
set_option autoImplicit false
noncomputable section

variable {X : Type*} [TopologicalSpace X] {K S : Set X} {f : X → ℝ} {x y : X}
  {t : ℝ → ℝ}

theorem section_on (cp : IsCompact K) (pc : IsPreconnected K) (ct : Continuous f)
    (inj : InjOn f K) (hx : x ∈ K) (hy : y ∈ K) (a : f x = 0) (b : f y = 1) :
    ∃ h : ℝ → X, ContinuousOn h (Icc 0 1) ∧ h 0 = x ∧ h 1 = y ∧
      ∀ u ∈ Icc (0:ℝ) 1, h u ∈ K ∧ f (h u) = u := by
  haveI : Nonempty X := ⟨x⟩
  let h := Function.invFunOn f K
  have seen (u) (hu : u ∈ Icc (0:ℝ) 1) : h u ∈ K ∧ f (h u) = u :=
    Function.invFunOn_pos (pc.intermediate_value hx hy ct.continuousOn (by rwa [a,b]))
  refine ⟨h,?_,by rw [← a]; exact inj.leftInvOn_invFunOn hx,
    by rw [← b]; exact inj.leftInvOn_invFunOn hy,seen⟩
  intro u hu
  rw [ContinuousWithinAt,tendsto_def]
  intro U openU
  have cl : IsClosed (f '' (K ∩ (interior U)ᶜ)) :=
    ((cp.inter_right isOpen_interior.isClosed_compl).image ct).isClosed
  have miss : u ∉ f '' (K ∩ (interior U)ᶜ) := by
    rintro ⟨z,⟨mem,no⟩,eq⟩
    exact no ((inj (seen u hu).1 mem ((seen u hu).2.trans eq.symm)) ▸
      mem_interior_iff_mem_nhds.mpr openU)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (cl.isOpen_compl.mem_nhds miss),
    self_mem_nhdsWithin] with z outside hz
  apply interior_subset (s := U)
  exact by_contra fun no => outside ⟨h z,⟨(seen z hz).1,no⟩,(seen z hz).2⟩

theorem enter {h : ℝ → X} (ct : Continuous f) (cont : ContinuousOn h (Icc 0 1))
    (left : h 0 = x) (a : f x = 0) (graph : ∀ u ∈ Icc (0:ℝ) 1, h u ∈ S ∧ f (h u) = u)
    (local' : ∃ U ∈ 𝓝 x, InjOn f (S ∩ U)) :
    ∀ᶠ z in 𝓝 x, z ∈ S → f z ∈ Icc (0:ℝ) 1 → h (f z) = z := by
  obtain ⟨U,hu,inj⟩ := local'
  have near : h ⁻¹' U ∈ 𝓝[Icc (0:ℝ) 1] (f x) := by
    rw [a]
    exact cont 0 (left_mem_Icc.mpr zero_le_one) (left.symm ▸ hu)
  filter_upwards [hu,ct.continuousAt.eventually (mem_nhdsWithin_iff_eventually.mp near)]
    with z hz zz mem hit
  exact inj ⟨(graph _ hit).1,zz hit⟩ ⟨mem,hz⟩ (graph _ hit).2

theorem positive (ct : ContinuousOn t (Icc 0 1))
    (nz : ∀ z ∈ Ioo (0:ℝ) 1, t z ≠ 0)
    (seed : ∃ z ∈ Ioo (0:ℝ) 1, 0 < t z) : ∀ z ∈ Ioo (0:ℝ) 1, 0 < t z := by
  obtain ⟨u,hu,up⟩ := seed
  intro z hz
  by_contra! low
  obtain ⟨w,hw,eq⟩ := isPreconnected_Ioo.intermediate_value hz hu (ct.mono Ioo_subset_Icc_self)
    (show 0 ∈ Icc (t z) (t u) from ⟨low,up.le⟩)
  exact nz w hw eq

theorem exits (ct : ContinuousOn t (Icc 0 1)) (left : t 0 = 0) (right : t 1 = 0)
    {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (above : 1 < t c) :
    ∃ a b : ℝ, 0 < a ∧ a < c ∧ c < b ∧ b < 1 ∧ t a = 1 ∧ t b = 1 ∧
      (∀ u ∈ Icc 0 a, t u ≤ 1) ∧ (∀ u ∈ Icc b 1, t u ≤ 1) := by
  let U := Icc (0:ℝ) 1 ∩ t ⁻¹' {1}
  have cp : IsCompact U := isCompact_Icc.of_isClosed_subset
    (ct.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨l,hl,el⟩ := intermediate_value_Icc hc.1 (ct.mono (Icc_subset_Icc_right hc.2))
    (show 1 ∈ Icc (t 0) (t c) from ⟨by rw [left]; norm_num,above.le⟩)
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc' hc.2 (ct.mono (Icc_subset_Icc_left hc.1))
    (show 1 ∈ Icc (t 1) (t c) from ⟨by rw [right]; norm_num,above.le⟩)
  have ne : U.Nonempty := ⟨l,⟨hl.1,hl.2.trans hc.2⟩,el⟩
  obtain ⟨a,⟨⟨a0,a1⟩,ea⟩,small⟩ := cp.exists_isLeast ne
  obtain ⟨b,⟨⟨b0,b1⟩,eb⟩,large⟩ := cp.exists_isGreatest ne
  change t a = 1 at ea
  change t b = 1 at eb
  have ac : a ≤ c := (small (show l ∈ U from ⟨⟨hl.1,hl.2.trans hc.2⟩,el⟩)).trans hl.2
  have cb : c ≤ b := hr.1.trans (large (show r ∈ U from ⟨⟨hc.1.trans hr.1,hr.2⟩,er⟩))
  refine ⟨a,b,a0.lt_of_ne ?_,ac.lt_of_ne ?_,cb.lt_of_ne ?_,b1.lt_of_ne ?_,ea,eb,?_,?_⟩
  · intro eq; rw [← eq,left] at ea; norm_num at ea
  · intro eq; exact above.ne (eq ▸ ea.symm)
  · intro eq; exact above.ne (eq.symm ▸ eb.symm)
  · intro eq; rw [eq,right] at eb; norm_num at eb
  · intro u hu
    by_contra! bad
    have ui := hu.2.trans a1
    obtain ⟨w,hw,e⟩ := intermediate_value_Icc hu.1 (ct.mono (Icc_subset_Icc_right ui))
      (show 1 ∈ Icc (t 0) (t u) from ⟨by rw [left]; norm_num,bad.le⟩)
    have h := small (show w ∈ U from ⟨⟨hw.1,hw.2.trans ui⟩,e⟩)
    exact bad.ne (congrArg t (le_antisymm (hu.2.trans h) hw.2) |>.trans e |>.symm)
  intro u hu
  by_contra! bad
  have ui := b0.trans hu.1
  obtain ⟨w,hw,e⟩ := intermediate_value_Icc' hu.2 (ct.mono (Icc_subset_Icc_left ui))
    (show 1 ∈ Icc (t 1) (t u) from ⟨by rw [right]; norm_num,bad.le⟩)
  have h := large (show w ∈ U from ⟨⟨ui.trans hw.1,hw.2⟩,e⟩)
  exact bad.ne (congrArg t (le_antisymm hw.1 (h.trans hu.1)) |>.trans e |>.symm)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeInterval
