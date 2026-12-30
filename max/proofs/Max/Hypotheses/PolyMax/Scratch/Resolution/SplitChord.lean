import Max.Hypotheses.PolyMax.Scratch.Resolution.SplitGain

/-! # A chord joining finer core witnesses

The relative Taylor estimate from one endpoint first bounds the linear
term on the full chord. The field at every intermediate point is then
at most twice the larger endpoint norm. Together with the factor six
variation of the normalizing scale, this fits strictly inside the
sixteenfold margin defining the core.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.SplitChord

open Electrostatics Conditioned SplitScale SplitGain Set

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x y z w : Space}
variable {τ : ℝ}

private theorem interpolate {u v a d : Space} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (err : ‖v-u-d‖ ≤ ‖d‖ / 8) (mid : ‖a-u-t • d‖ ≤ ‖t • d‖ / 8) :
    ‖a‖ ≤ 2 * max ‖u‖ ‖v‖ := by
  have den : ‖d‖ ≤ ‖u‖ + ‖v‖ + ‖v-u-d‖ := by
    have le := norm_le_norm_sub_add d (v-u)
    rw [norm_sub_rev] at le
    linarith only [le,norm_sub_le v u]
  have bd : ‖t • d‖ ≤ ‖d‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have chord : ‖(1-t) • u + t • v‖ ≤ max ‖u‖ ‖v‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)).trans_eq (by ring)
  have err' : ‖t • (v-u-d)‖ ≤ ‖v-u-d‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have eq : (1-t) • u + t • v + (a-u-t • d) - t • (v-u-d) = a := by
    rw [sub_smul,one_smul,smul_sub,smul_sub]
    abel
  have le := (norm_sub_le ((1-t) • u + t • v + (a-u-t • d)) (t • (v-u-d))).trans
    (add_le_add_left (norm_add_le _ _) _)
  rw [eq] at le
  linarith only [le,err,mid,den,bd,chord,err',le_max_left ‖u‖ ‖v‖,
    le_max_right ‖u‖ ‖v‖,norm_nonneg u]

theorem field_bound (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (g : Gain p q x L) (hy : dist x y ≤ reach p x L) (hz : dist x z ≤ reach p x L)
    (hw : w ∈ segment ℝ y z) :
    dist x w ≤ reach p x L ∧
      ‖field p q w‖ ≤ 2 * max ‖field p q y‖ ‖field p q z‖ := by
  have h : dist x w ≤ reach p x L := by
    rw [dist_comm,← Metric.mem_closedBall]
    exact (convex_closedBall x (reach p x L)).segment_subset
      (by rwa [Metric.mem_closedBall,dist_comm]) (by rwa [Metric.mem_closedBall,dist_comm]) hw
  refine ⟨h,?_⟩
  rw [segment_eq_image'] at hw
  obtain ⟨t,ht,rfl⟩ := hw
  have mid := relative active off g hy h
  rw [add_sub_cancel_left,map_smul] at mid
  exact interpolate ht (relative active off g hy hz) mid

/-- One gain point suffices, and it need not lie on the chord. -/
theorem segment_small (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (g : Gain p q x L) (hy : dist x y ≤ reach p x L) (hz : dist x z ≤ reach p x L)
    (ht : 0 < τ) (cy : y ∈ core p q τ) (cz : z ∈ core p q τ) :
    segment ℝ y z ⊆ smallField p q τ := by
  intro w hw
  obtain ⟨distw,le⟩ := field_bound active off g hy hz hw
  have rp := reach_pos off L
  have dw : dist x w ≤ 2 * reach p x L := by linarith
  have ow := off_near off dw
  have aux (u : Space) (du : dist x u ≤ reach p x L) (cu : u ∈ core p q τ) :
      ‖field p q u‖ ≤ τ/16 * (6 * scale p q w) :=
    cu.2.trans (mul_le_mul_of_nonneg_left (scale_ratio active off (by linarith) dw)
      (by positivity))
  have b := max_le (aux _ hy cy) (aux _ hz cz)
  exact ⟨ow,by linarith only [le,b,mul_pos ht (Component.scale_positive active ow)]⟩

theorem same (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (g : Gain p q x L) (hy : dist x y ≤ reach p x L) (hz : dist x z ≤ reach p x L)
    (ht : 0 < τ) (cy : y ∈ core p q τ) (cz : z ∈ core p q τ) :
    connectedComponentIn (smallField p q τ) y = connectedComponentIn (smallField p q τ) z :=
  connectedComponentIn_eq ((convex_segment y z).isPreconnected.subset_connectedComponentIn
    (left_mem_segment ℝ y z) (segment_small active off g hy hz ht cy cz)
    (right_mem_segment ℝ y z))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.SplitChord
