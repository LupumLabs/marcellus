import Max.Hypotheses.PolyMax.Sheet.Proper.Extension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Basic

/-! # Two-block compactness under continuous perturbation -/

namespace Max.Hypotheses.PolyMax.Sheet.Proper

open Filter Topology Set Bidegree Metric

set_option autoImplicit false
noncomputable section

variable {α β ι E : Type} [Fintype α] [Fintype β] [TopologicalSpace E]

private theorem unit (z : α → ℝ) :
    ∃ a : ℝ, (a,a • z) ∈ sphere (0 : ℝ × (α → ℝ)) 1 ∧ ‖z‖ ≤ |a|⁻¹ := by
  let w : ℝ × (α → ℝ) := (1,z)
  have nz : w ≠ 0 := by simp [w]
  have pos := norm_pos_iff.mpr nz
  refine ⟨‖w‖⁻¹,?_,?_⟩
  · rw [show (‖w‖⁻¹,‖w‖⁻¹ • z) = ‖w‖⁻¹ • w by ext <;> simp [w]]
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
  · rw [abs_of_pos (inv_pos.mpr pos),inv_inv,Prod.norm_def]
    exact le_max_right _ _

/-- With no real zeros at the boundary of either block, all affine
zeros lie in a fixed compact set throughout a parameter neighborhood.
Only the implication from affine to homogeneous equations is needed. -/
theorem compact_of_boundary (F : E → Point α β → ι → ℝ) (e : E)
    (H : E → Blocks α β → ι → ℝ) (cont : Continuous (Function.uncurry H))
    (lift : ∀ r z, F r z = 0 → ∀ a b, H r (chart z a b) = 0)
    (away : ∀ z, z.1 ≠ 0 → z.2 ≠ 0 → H e z = 0 → z.1.1 ≠ 0 ∧ z.2.1 ≠ 0) :
    ∃ K : Set (Point α β), IsCompact K ∧ ∀ᶠ r in 𝓝 e, ∀ z, F r z = 0 → z ∈ K := by
  let S : Set (Blocks α β) := sphere 0 1 ×ˢ sphere 0 1
  have compact : IsCompact S := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  let U : Set ((E × ℝ) × Blocks α β) :=
    {y | H y.1.1 y.2 ≠ 0 ∨ y.1.2 < |y.2.1.1| ∧ y.1.2 < |y.2.2.1|}
  have opened : IsOpen U := by
    have c : Continuous (fun y : (E × ℝ) × Blocks α β => H y.1.1 y.2) :=
      cont.comp (continuous_fst.fst.prodMk continuous_snd)
    exact (isOpen_ne_fun c continuous_const).union
      ((isOpen_lt continuous_fst.snd continuous_snd.fst.fst.abs).inter
        (isOpen_lt continuous_fst.snd continuous_snd.snd.fst.abs))
  have base : {(e,(0 : ℝ))} ×ˢ S ⊆ U := by
    rintro ⟨u,z⟩ ⟨hu,hz⟩
    obtain rfl : u = (e,0) := hu
    refine or_iff_not_imp_left.mpr fun eq => ?_
    have a : z.1 ≠ 0 := by
      have h : z.1 ∈ sphere 0 1 := hz.1
      intro bad
      simp [bad] at h
    have b : z.2 ≠ 0 := by
      have h : z.2 ∈ sphere 0 1 := hz.2
      intro bad
      simp [bad] at h
    obtain ⟨da,db⟩ := away z a b (not_not.mp eq)
    exact ⟨abs_pos.mpr da,abs_pos.mpr db⟩
  obtain ⟨A,B,oA,_,ma,mb,incl⟩ :=
    generalized_tube_lemma isCompact_singleton compact opened base
  obtain ⟨R,near,D,nbd,sub⟩ := mem_nhds_prod_iff.mp (oA.mem_nhds (ma (mem_singleton _)))
  obtain ⟨δ,hδ,pos⟩ := ((eventually_mem_set.mpr
    (mem_nhdsWithin_of_mem_nhds nbd)).and self_mem_nhdsWithin).exists
    (f := 𝓝[>] (0 : ℝ))
  refine ⟨closedBall 0 δ⁻¹,isCompact_closedBall _ _,?_⟩
  filter_upwards [near] with r hr
  intro z hz
  obtain ⟨a,az,ha⟩ := unit z.1
  obtain ⟨b,bz,hb⟩ := unit z.2
  have good := incl (show ((r,δ), chart z a b) ∈ A ×ˢ B from
    ⟨sub ⟨hr,hδ⟩,mb ⟨az,bz⟩⟩)
  obtain ⟨ea,eb⟩ : δ < |a| ∧ δ < |b| := good.resolve_left (not_not.mpr (lift r z hz a b))
  rw [mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le (ha.trans (by simpa only [one_div] using one_div_le_one_div_of_le pos ea.le))
    (hb.trans (by simpa only [one_div] using one_div_le_one_div_of_le pos eb.le))

end
end Max.Hypotheses.PolyMax.Sheet.Proper
