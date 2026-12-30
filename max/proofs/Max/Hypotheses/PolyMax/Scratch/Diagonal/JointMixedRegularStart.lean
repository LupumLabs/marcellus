import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegularLift

/-! # Include a well-conditioned start in the interior count

Continuity along the initial regular arc costs one bit. The
observation can be arbitrarily early and stays in the original
moving component.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegularStart

open Electrostatics Conditioned SignSpread Graph Filter Set Topology
open JointMixedRegularTest JointWeakDeleteSpine JointWeakDeleteRoute JointWeakDeleteAlong

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x : Space}

theorem relax (m : ℕ) : tol (m+1) < tol m := by
  unfold tol
  rw [← one_div,← one_div]
  exact one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self m))

theorem initial (root : Nondegenerate p q x) (active : ∃ i, q i ≠ 0)
    (clear : Clear p q x m) (Q : Fin n → ℝ) :
    ∃ z ∈ connectedComponentIn (surface p q Q) (0,x), z ∈ visible p q Q (m+1) := by
  let a := base root Q
  let S := solutions p (w q Q)
  have cw := JointWeakDeleteRoute.cont q Q
  have op := (Interval.components (chart cw) a).mem_nhds mem_connectedComponent
  have near : Tendsto (Subtype.val : S → unitInterval × Space) (𝓝 a)
      (𝓝[arc root Q] (0,x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
      (show ∀ᶠ u in 𝓝 a, u ∈ connectedComponent a from op).mono
        fun u h => mem_image_of_mem _ h⟩
  let s := fun z : unitInterval × Space => slope p (w q Q z.1) z.2
  have cs : ContinuousAt s (0,x) := by
    unfold s Conditioned.slope w load
    fun_prop (disch := exact pow_ne_zero _ (dist_ne_zero.mpr (root.1.1 _)))
  have small : tol (m+1) * s (0,x)^3 < |det p q Q (0,x)| := by
    change tol (m+1) * slope p (w q Q 0) x ^ 3 < |JointWeakDeletePairs.jac p (w q Q 0) x|
    rw [start]
    exact (mul_lt_mul_of_pos_right (relax m) (pow_pos (slope_pos active root.1.1) _)).trans_le clear
  have cd := JointWeakDeleteAlong.continuous root Q _ (JointWeakDeleteRoute.initial root Q)
  have ev := near.eventually ((continuousAt_const.mul (cs.pow 3)).continuousWithinAt.tendsto.eventually_lt
    cd.abs.tendsto small)
  have atZero := (open_time cw).image_mem_nhds (inter_mem op ev)
  obtain ⟨t,lt,sub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset'
    (show time a < 1 from zero_lt_one)).mp (mem_nhdsWithin_of_mem_nhds atZero)
  obtain ⟨u,l,h⟩ := exists_between (show time a < t from lt)
  obtain ⟨z,⟨hz,pass⟩,rfl⟩ := sub ⟨l,h⟩
  let F (y : S) := ((time y : ℝ),y.val.2)
  have ct : Continuous F := (continuous_subtype_val.comp Graph.cont).prodMk continuous_subtype_val.snd
  have sub : F '' connectedComponent a ⊆ surface p q Q := by
    rintro _ ⟨v,_,rfl⟩
    exact ⟨(time v).property,Or.inl v.property.1⟩
  have here := (isPreconnected_connectedComponent.image F ct.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem F (mem_connectedComponent (x := a))) sub (mem_image_of_mem F hz)
  exact ⟨F z,here,⟨l,show time z < (1:unitInterval) from h.trans_le (unitInterval.le_one _)⟩,z.property.1,pass.le⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegularStart
