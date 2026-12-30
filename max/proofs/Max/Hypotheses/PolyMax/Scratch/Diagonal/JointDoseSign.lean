import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseMargin

/-! # The comparison sign persists along the physical anchor

Orient the projected donor column once at the start. At every
point of the physical anchor its signed value is the full absolute
capacity of any agreeing sender. This also holds across folds.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSign

open Electrostatics SignSpread.EventModel JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeleteSpine JointMixedStar JointMixedSliceMap
open JointMixedMate JointMixedLocus JointMixedLinear JointOrderSpread JointOrderScale
open JointOrderStar JointBridgeSection JointDoseSecant JointDoseForce Set
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {i l j : Fin n} {x y z : Space} {k : Axis} {T : Finset Space} {w : Point}

def signed (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (k : Axis) (z : Space)
    (l : Fin n) := column p (merge q l j-q) (J p q z) k z

theorem cont (off : ∀ i, z ≠ p i) (q : Fin n → ℝ) (l j : Fin n) (k : Axis) :
    ContinuousAt (fun v => signed p q j k v l) z := by
  let b := merge q l j-q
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
  rw [physical hv,one_smul,signed,column,read_eq]

variable [NeZero n]

def orient (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (k : Axis) (x : Space) : ℝ :=
  if 0 < minor p q (merge q i j) k x then 1 else -1

theorem unit (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (k : Axis) (x : Space) :
    |orient p q i j k x| = 1 := by
  unfold orient
  split <;> simp

theorem positive (r : Ready p q) (di : Directed q i j) (dl : Directed q l j)
    (pair : Paired p q i j x y) (tx : x ∈ T) (out : x ∉ bad p q j T m)
    (same : Agree p q i l j x k m) (hw : w ∈ component p q i j x) :
    0 < orient p q i j k x * signed p q j k w.2 l := by
  obtain ⟨rx,hy⟩ := ends r di pair
  let η := orient p q i j k x
  let g := fun a : Point => η * signed p q j k a.2 l
  have start : 0 < g (0,x) := by
    have sign : 0 < η * minor p q (merge q l j) k x := by
      unfold η orient
      rcases mul_pos_iff.mp same.2.2 with h|h
      · rw [if_pos h.1,one_mul]
        exact h.2
      rw [if_neg h.1.not_gt,neg_one_mul]
      exact neg_pos.mpr h.2
    rw [minor,physical rx.1,scaled,← read_eq,mul_left_comm] at sign
    have pos := (safety rx.1 ⟨i,r.prepared.active i⟩ (JointOrderPhysical.live r dl)).pos
    exact pos_of_mul_pos_right sign pos.le
  have eq := (JointMixedComponent.exhausted r di rx (other pair) hy).2
  have ct : ContinuousOn g (component p q i j x) := by
    intro a ha
    exact (continuousAt_const.mul ((cont (eq a ha).2.1 q l j k).comp
      (f := Prod.snd) continuousAt_snd)).continuousWithinAt
  by_contra! no
  obtain ⟨a,ha,zero⟩ := (complete r di rx).2.2.intermediate_value hw (seated rx i j) ct
    (show (0:ℝ) ∈ Icc (g w) (g (0,x)) from ⟨no,start.le⟩)
  obtain ⟨f,_,_,all,_,along⟩ := JointDoseMargin.compare r di dl pair tx out same
  rw [← all] at ha
  obtain ⟨v,hv,rfl⟩ := ha
  have pos := (along v hv).2.2.2.1
  change η * signed p q j k (f v).2 l = 0 at zero
  have e := congrArg abs zero
  rw [abs_mul,show |η| = 1 from unit ..,one_mul,abs_zero] at e
  exact pos.ne' e

theorem magnitude (r : Ready p q) (di : Directed q i j) (dl : Directed q l j)
    (pair : Paired p q i j x y) (tx : x ∈ T) (out : x ∉ bad p q j T m)
    (same : Agree p q i l j x k m) (hw : w ∈ component p q i j x) :
    orient p q i j k x * signed p q j k w.2 l = capacity p q l j k w.2 := by
  rw [← abs_of_pos (positive r di dl pair tx out same hw),abs_mul,unit,one_mul]
  rfl

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSign
