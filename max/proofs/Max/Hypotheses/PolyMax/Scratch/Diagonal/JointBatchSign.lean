import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSign
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseCarry

/-! # The sign of an arbitrary visible response at a real probe

The comparison column can point either way at the original root.
The trapping argument alone keeps its sign along the anchor. No
physical pairing or even a positive clock for the comparison is used.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSign

open Electrostatics Conditioned SignSpread.EventModel Set JointWeakDeleteGeneric
open JointWeakDeleteTips JointWeakDeleteMerge JointWeakDeleteSpine JointMixedMate
open JointMixedSliceMap JointMixedStar JointMixedRegularTest JointOrderPhysical JointOrderCoord
open JointOrderScale JointOrderStar JointOrderRim JointOrderCurve
open JointBridgeDeparture JointMixedLocus
open JointBatchSection JointDoseSecant JointDoseTube
open JointMixedLinear JointOrderSpread JointDosePower
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n}
  {T : Finset Space} {x y z : Space} {k : Axis} {h : ℝ → Point} {w : Point}

def projected (p : Fin n → Space) (q b : Fin n → ℝ) (k : Axis) (x : Space) :=
  JointDoseSecant.column p b (J p q x) k x

omit [NeZero n] in
theorem cont (off : ∀ i, z ≠ p i) (q : Fin n → ℝ) (b : Fin n → ℝ) (k : Axis) :
    ContinuousAt (fun v => projected p q b k v) z := by
  have cf : ContinuousAt (fun v => (sectionAt p q b v k 1).det) z := by
    apply ContinuousLinearMap.continuous_det.continuousAt.comp
    exact ((analyticAt_field off q).fderiv.continuousAt.clm_comp
      (continuousAt_const (y := plane k))).add
      (((ContinuousLinearMap.smulRightL ℝ Space Space) (coord k)).continuous.continuousAt.comp
        (continuousAt_const.smul (analyticAt_field off b).continuousAt))
  apply cf.congr_of_eventuallyEq
  filter_upwards [Filter.eventually_all.mpr fun i => continuousAt_id.eventually_ne (off i)]
    with v hv
  change ∀ i, v ≠ p i at hv
  rw [physical hv,one_smul,projected,column,read_eq]

theorem transport (r : Ready p q) (di : Directed q i j) (act : ∃ l, (Q-q) l ≠ 0)
    (pair : Paired p q i j x y) (tx : x ∈ T)
    (out : ∀ s, x ∉ rim p q (merge q i j) Q k m T s)
    (vi : Visible p q (merge q i j) k m x) (vl : Visible p q Q k m x)
    {η : ℝ} (pos : 0 < η * projected p q (Q-q) k x) (hw : w ∈ component p q i j x) :
    0 < η * projected p q (Q-q) k w.2 := by
  have source : ∃ u, q u ≠ 0 := ⟨i,r.prepared.active i⟩
  obtain ⟨rx,hy⟩ := ends r di pair
  obtain ⟨K,sub,cp,pc,hx,a,ha,b,hb,_,_,ra,rb,lo,high⟩ :=
    flanks source (live r di) act tx ⟨rx,vi,vl⟩ out
  obtain ⟨inc,_⟩ := trapped r di pair cp pc (sub.trans inter_subset_left) hx ha hb ra rb lo high
  let g := fun a : Point => η * projected p q (Q-q) k a.2
  have eq := (JointMixedComponent.exhausted r di rx (other pair) hy).2
  have ct : ContinuousOn g (component p q i j x) := by
    intro v hv
    exact (continuousAt_const.mul ((cont (eq v hv).2.1 q (Q-q) k).comp
      (f := Prod.snd) continuousAt_snd)).continuousWithinAt
  by_contra! no
  obtain ⟨v,hv,zero⟩ := (complete r di rx).2.2.intermediate_value hw (seated rx i j) ct
    (show (0:ℝ) ∈ Icc (g w) (g (0,x)) from ⟨no,pos.le⟩)
  obtain ⟨z,hz,v,hv',rfl⟩ := inc hv
  have e := (mul_eq_zero.mp zero).resolve_left (left_ne_zero_of_mul pos.ne')
  have h := relative source act (sub hz).2 (rows z q (in_disk hv'.1 k)) (in_disk hv'.1 k)
  unfold projected at e
  change column p (Q-q) (J p q (z+plane k v)) k (z+plane k v) = 0 at e
  rw [e,zero_sub,abs_neg] at h
  linarith only [h,abs_nonneg (column p (Q-q) (J p q z) k z)]

theorem oriented {c : ℝ} (sg : 0 < minor p q (merge q i j) k x * c) :
    0 < JointDoseSign.orient p q i j k x * c := by
  unfold JointDoseSign.orient
  rcases mul_pos_iff.mp sg with h|h
  · rw [if_pos h.1,one_mul]
    exact h.2
  rw [if_neg h.1.not_gt,neg_one_mul]
  exact neg_pos.mpr h.2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSign
