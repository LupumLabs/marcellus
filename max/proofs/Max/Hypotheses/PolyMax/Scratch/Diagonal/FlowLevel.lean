import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAtlas

/-! # Countable planar charts for nontrivial analytic germs

At each zero choose a direction from one dense sequence with a
nearby nonzero value. The whole line segment lies in the analytic
domain. Its first nonvanishing Taylor term at the zero supplies a
regular level of an ambient directional derivative. The order and
the direction may vary across the set, including at singular zeros.
No uniform order bound, regularity of the level, or connectedness
of the domain is assumed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.FlowLevel

open Set Filter Topology Metric TopologicalSpace

set_option autoImplicit false
noncomputable section

variable {W T : Set Space} {g : Space → ℝ} {x : Space}

def along (x v : Space) (t : ℝ) := x + t • v

theorem start (x v : Space) : along x v 0 = x := by simp [along]

theorem straight (x v : Space) (t : ℝ) : HasDerivAt (along x v) v t := by
  have d := ((hasDerivAt_id' t).smul_const v).const_add x
  rw [one_smul] at d
  exact d

theorem detects (op : IsOpen W) (an : AnalyticOnNhd ℝ g W) (hx : x ∈ W)
    (live : ¬ ∀ᶠ y in 𝓝 x, g y = 0) :
    ∃ i, analyticOrderAt (g ∘ along x (denseSeq Space i)) 0 ≠ ⊤ := by
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  obtain ⟨y,ne,inB⟩ := ((show ∃ᶠ y in 𝓝 x, g y ≠ 0 from
    fun e => live (e.mono fun _ h => not_not.mp h)).and_eventually
      (ball_mem_nhds x rp)).exists
  have move : Tendsto (fun v : Space => x+v) (𝓝 (y-x)) (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id (α := Space) (x := 𝓝 (y-x)))
  have dense := mem_closure_iff_frequently.mp (denseRange_denseSeq Space (y-x))
  obtain ⟨_,⟨i,rfl⟩,inside,out⟩ := (dense.and_eventually (move.eventually
    ((isOpen_ball.eventually_mem inB).and ((an y (sub inB)).continuousAt.eventually_ne ne)))).exists
  let v := denseSeq Space i
  have small : ‖v‖ < r := by simpa [mem_ball,dist_eq_norm] using inside
  have seg : AnalyticOnNhd ℝ (g ∘ along x v) (Icc 0 1) := by
    intro t ht
    have hv : along x v t ∈ ball x r := by
      rw [mem_ball,along,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt small
    exact (an _ (sub hv)).comp (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  refine ⟨i,fun top => out ?_⟩
  have eq := seg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) (analyticOrderAt_eq_top.mp top)
  simpa [v,along] using eq (right_mem_Icc.mpr zero_le_one)

def directional (g : Space → ℝ) (v : Space) : ℕ → Space → ℝ
  | 0 => g
  | k+1 => fun y => fderiv ℝ (directional g v k) y v

theorem smooth (an : AnalyticAt ℝ g x) (v : Space) (k m : ℕ) :
    ContDiffAt ℝ m (directional g v k) x := by
  induction k generalizing m with
  | zero => exact an.contDiffAt
  | succ k ih =>
    rw [directional]
    exact ((ih (m+1)).fderiv_right (by simp)).clm_apply contDiffAt_const

theorem series (op : IsOpen W) (an : AnalyticOnNhd ℝ g W) (hx : x ∈ W)
    (v : Space) (k : ℕ) :
    iteratedDeriv k (g ∘ along x v) =ᶠ[𝓝 0] directional g v k ∘ along x v := by
  induction k with
  | zero => simp [directional]
  | succ k ih =>
    have inside := (straight x v 0).continuousAt.eventually
      (op.eventually_mem (show along x v 0 ∈ W by rwa [start]))
    rw [iteratedDeriv_succ]
    filter_upwards [ih.deriv,inside] with t eq h
    rw [eq]
    exact (((smooth (an _ h) v k 1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      t (straight x v t)).deriv

theorem cover (op : IsOpen W) (an : AnalyticOnNhd ℝ g W) (hx : x ∈ W)
    (zero : g x = 0) (live : ¬ ∀ᶠ y in 𝓝 x, g y = 0) :
    ∃ i k, directional g (denseSeq Space i) k x = 0 ∧
      fderiv ℝ (directional g (denseSeq Space i) k) x (denseSeq Space i) ≠ 0 := by
  obtain ⟨i,finite⟩ := detects op an hx live
  let v := denseSeq Space i
  have analytic : AnalyticAt ℝ (g ∘ along x v) 0 :=
    (an _ (show along x v 0 ∈ W by rwa [start])).comp
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have first := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero analytic).mp
    (Nat.cast_analyticOrderNatAt finite).symm
  have eq (k) : iteratedDeriv k (g ∘ along x v) 0 = directional g v k x := by
    simpa only [Function.comp_apply,start] using (series op an hx v k).self_of_nhds
  generalize analyticOrderNatAt (g ∘ along x (denseSeq Space i)) 0 = m at first
  cases m with
  | zero => exact (first.2 ((eq 0).trans zero)).elim
  | succ k =>
    exact ⟨i,k,(eq k).symm.trans (first.1 k (Nat.lt_succ_self _)),
      fun bad => first.2 ((eq (k+1)).trans bad)⟩

/-- Any measurable subset of this analytic zero level with nonzero germs
admits a disjoint atlas of planar patches in physical space. -/
theorem atlas (op : IsOpen W) (an : AnalyticOnNhd ℝ g W) (sub : T ⊆ W)
    (m : MeasurableSet T) (h : ∀ x ∈ T, g x = 0)
    (live : ∀ x ∈ T, ¬ ∀ᶠ y in 𝓝 x, g y = 0) :
    Nonempty (RayAtlas.Atlas T) := by
  let d := (Denumerable.eqv (ℕ × ℕ)).symm
  let D (j : ℕ) := directional g (denseSeq Space (d j).1) (d j).2
  let s (j : ℕ) := T ∩ D j ⁻¹' {0}
  have reg (j) (x) (hx : x ∈ W) : ContDiffAt ℝ 1 (D j) x := smooth (an x hx) _ _ 1
  have meas (j) : MeasurableSet (s j) := by
    have openSet : IsOpen {x | x ∈ W ∧ D j x ≠ 0} :=
      isOpen_iff_mem_nhds.mpr fun x hx =>
        inter_mem (op.mem_nhds hx.1) ((reg j x hx.1).continuousAt.eventually_ne hx.2)
    have eq : s j = T \ {x | x ∈ W ∧ D j x ≠ 0} := by
      ext x
      by_cases hx : x ∈ T
      · simp [s,hx,sub hx]
      simp [s,hx]
    exact eq.symm ▸ m.diff openSet.measurableSet
  refine RayAtlas.assemble s meas (fun _ => inter_subset_left) ?_
  intro x hx
  obtain ⟨i,k,zero,nz⟩ := cover op an (sub hx) (h x hx) (live x hx)
  obtain ⟨j,eq⟩ := d.surjective (i,k)
  have same : D j = directional g (denseSeq Space i) k := by simp [D,eq]
  refine ⟨j,⟨hx,show D j x = 0 by rwa [same]⟩,?_⟩
  exact RaySurface.near (reg j x (sub hx)) (same.symm ▸ nz) (fun _ hy => hy.2)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.FlowLevel
