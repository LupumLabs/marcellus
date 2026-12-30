import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeInterval

/-! # Entering the signed interval in the forward direction

Orient the spatial parameter from x to y. At a regular start the
Cramer sign fixes the side of the positive-time germ. The signed
lift need only be ordered and have the indicated two zero ends.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeDeparture

open Electrostatics SignSpread EventModel Set Filter Topology
open JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteMerge JointWeakDeletePairs
open JointMixedSliceMap JointOrderCoord JointOrderPhysical JointOrderTangent
open JointOrderScale JointOrderSign JointMixedEnds

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n}
  {x y : Space} {k : Axis} {S : Set Point}

def progress (k : Axis) (x y : Space) (w : Point) :=
  (height k w - x k) / (y k - x k)

theorem start (k : Axis) (x y : Space) : progress k x y (0,x) = 0 := by
  simp [progress,height,apply_coord]

theorem finish (ne : y k ≠ x k) : progress k x y (0,y) = 1 :=
  div_self (sub_ne_zero.mpr ne)

theorem cont (k : Axis) (x y : Space) : Continuous (progress k x y) :=
  ((JointOrderCoord.continuous k).sub continuous_const).div_const _

theorem recover (ne : y k ≠ x k) {w z : Point}
    (e : progress k x y w = progress k x y z) : height k w = height k z :=
  sub_left_inj.mp ((div_left_inj' (sub_ne_zero.mpr ne)).mp e)

theorem between (ne : y k ≠ x k) {z : Space}
    (e : progress k x y (0,z) ∈ Icc (0:ℝ) 1) : z k ∈ uIcc (x k) (y k) := by
  change (z k - x k) / (y k - x k) ∈ Icc (0:ℝ) 1 at e
  rcases ne.lt_or_gt with lt|gt
  · have neg := sub_neg.mpr lt
    exact mem_uIcc.mpr (.inr ⟨by linarith [(div_le_one_of_neg neg).mp e.2],
      by linarith [(le_div_iff_of_neg neg).mp e.1]⟩)
  have pos := sub_pos.mpr gt
  exact mem_uIcc.mpr (.inl ⟨by linarith [(le_div_iff₀ pos).mp e.1],
    by linarith [(div_le_one pos).mp e.2]⟩)

theorem moves {f : ℝ → ℝ} {v : ℝ} (df : HasDerivAt f v 0) (a : f 0 = 0) (pv : 0 < v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ Ioo (0:ℝ) 1 := by
  have lo := (df.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)).eventually (lt_mem_nhds pv)
  have hi := df.continuousAt.eventually_lt continuousAt_const (show f 0 < 1 by rw [a]; norm_num)
  filter_upwards [lo,hi.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hi' tp
  simp only [zero_add,a,sub_zero,smul_eq_mul] at ht
  exact ⟨pos_of_mul_pos_right ht (inv_nonneg.mpr (le_of_lt tp)),hi'⟩

variable [NeZero n]

theorem distinct (align : Aligned p q i j k x y) : y k ≠ x k := by
  intro eq
  simp [Aligned,eq] at align

theorem enter_line (r : Ready p q) (act : ∃ i, (Q-q) i ≠ 0) (rx : Equilibrium p q x)
    (align : 0 < ((x k - y k) * jac p q x) * minor p q Q k x) {h : ℝ → Point}
    (ct : ContinuousOn h (Icc 0 1)) (first : h 0 = (0,x))
    (inside : ∀ u ∈ Icc (0:ℝ) 1,
      h u ∈ graph p q Q ∧ progress k x y (h u) = u)
    (coord' : Coordinate (graph p q Q) (0,x) (height k)) :
    ∃ u ∈ Ioo (0:ℝ) 1, 0 < (h u).1 := by
  have ne : y k ≠ x k := by intro eq; simp [eq] at align
  obtain ⟨U,hu,inj⟩ := coord'.2
  have enter := JointBridgeInterval.enter (cont k x y) ct first (start ..) inside
    ⟨U,hu,fun _ a _ b e => inj a b (recover ne e)⟩
  obtain ⟨g,e,cg,ok⟩ := branch (r.prepared.initial x rx) Q
  have dg := (cg.differentiableAt one_ne_zero).hasDerivAt
  have eq := derivative (r.prepared.initial x rx) e cg ok
  have sp := (safety rx.1 ⟨0,r.prepared.active 0⟩ act).pos
  have good : 0 < deriv g 0 k / (y k-x k) := by
    rw [formula rx.1 eq] at align
    have gt : 0 < (deriv g 0 k * (y k - x k)) *
        (scaleTime p q (Q-q) x * jac p q x ^ 2) := align.trans_eq (by ring)
    exact div_pos_iff.mpr (mul_pos_iff.mp
      (pos_of_mul_pos_left gt (mul_nonneg sp.le (sq_nonneg _))))
  let w := fun t => (t,g t)
  have dw : HasDerivAt (fun t => progress k x y (w t)) (deriv g 0 k / (y k-x k)) 0 :=
    (((coord k).hasFDerivAt.comp_hasDerivAt 0 dg).sub_const (x k)).div_const _
  have pos := moves dw (by simp [w,e,start]) good
  have lim : Tendsto w (𝓝 0) (𝓝 (0,x)) :=
    tendsto_id.prodMk_nhds (e ▸ cg.continuousAt.tendsto)
  obtain ⟨t,ht,⟨first',pass⟩,tp⟩ := (pos.and (((lim.eventually enter).and ok).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin :
      ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t))).exists
  exact ⟨_,ht,by rw [first' pass (Ioo_subset_Icc_self ht)]; exact tp⟩

theorem seed (r : Ready p q) (d : Directed q i j) (rx : Equilibrium p q x)
    (align : Aligned p q i j k x y) {h : ℝ → Point}
    (ct : ContinuousOn h (Icc 0 1)) (first : h 0 = (0,x))
    (inside : ∀ u ∈ Icc (0:ℝ) 1,
      h u ∈ graph p q (merge q i j) ∧ progress k x y (h u) = u)
    (coord' : Coordinate (graph p q (merge q i j)) (0,x) (height k)) :
    ∃ u ∈ Ioo (0:ℝ) 1, 0 < (h u).1 :=
  enter_line r (live r d) rx align ct first inside coord'

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeDeparture
