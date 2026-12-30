import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeDeparture

/-! # Compare one real pair with a simultaneous change of strengths

The target may delete several sites at once. The exceptional
starts for this one fixed direction are measured in the same T.
The original pair alone supplies both ends of the new line.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSection

open Electrostatics Conditioned SignSpread.EventModel Set JointWeakDeleteGeneric
open JointWeakDeleteTips JointWeakDeleteMerge JointWeakDeleteSpine JointMixedMate
open JointMixedSliceMap JointMixedStar JointMixedRegularTest JointOrderPhysical JointOrderCoord
open JointOrderScale JointOrderSign JointOrderStar JointOrderRim JointOrderCurve
open JointBridgeDeparture JointMixedLocus
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n}
  {T : Finset Space} {x y z : Space} {k : Axis} {h : ℝ → Point} {w : Point}

structure Line (p : Fin n → Space) (q Q : Fin n → ℝ) (x y : Space)
    (k : Axis) (h : ℝ → Point) : Prop where
  cont : ContinuousOn h (Icc 0 1)
  first : h 0 = (0,x)
  last : h 1 = (0,y)
  ordered : ∀ u ∈ Icc (0:ℝ) 1, progress k x y (h u) = u
  zero : ∀ u ∈ Icc (0:ℝ) 1, h u ∈ graph p q Q
  regular : ∀ u ∈ Icc (0:ℝ) 1, JointMixedEnds.Coordinate (graph p q Q) (h u) (height k)
  positive : ∀ u ∈ Ioo (0:ℝ) 1, 0 < (h u).1

def Agree (p : Fin n → Space) (q Q : Fin n → ℝ) (i j : Fin n) (x : Space) (k : Axis)
    (m : ℕ) :=
  Visible p q (merge q i j) k m x ∧ Visible p q Q k m x ∧
    0 < minor p q (merge q i j) k x * minor p q Q k x

private theorem transfer {a b c : ℝ} (ab : 0 < a*b) (bc : 0 < b*c) : 0 < a*c :=
  pos_of_mul_pos_left ((mul_pos ab bc).trans_eq (by ring : a*b*(b*c) = a*c*b^2))
    (sq_nonneg b)

theorem lift (r : Ready p q) (di : Directed q i j) (act : ∃ l, (Q-q) l ≠ 0)
    (pair : Paired p q i j x y) (tx : x ∈ T)
    (out : ∀ s, x ∉ rim p q (merge q i j) Q k m T s) (same : Agree p q Q i j x k m) :
    ∃ K, IsCompact K ∧ IsPreconnected K ∧ x ∈ K ∧
      K ⊆ zone p q (merge q i j) k m ∧ K ⊆ zone p q Q k m ∧
      component p q i j x ⊆ curve p q (merge q i j) k m K ∧
      ∃ h, Line p q Q x y k h ∧ ∀ u ∈ Icc (0:ℝ) 1, h u ∈ curve p q Q k m K := by
  obtain ⟨vi,vl,sign⟩ := same
  have live' : ∃ u, q u ≠ 0 := ⟨i,r.prepared.active i⟩
  obtain ⟨rx,hy⟩ := ends r di pair
  obtain ⟨K,sub,cp,pc,hx,a,ha,b,hb,_,_,ra,rb,lo,high⟩ :=
    flanks live' (live r di) act tx ⟨rx,vi,vl⟩ out
  have si := sub.trans inter_subset_left
  have sl := sub.trans inter_subset_right
  obtain ⟨ci,conf⟩ := trapped r di pair cp pc si hx ha hb ra rb lo high
  have left := aligned r di pair vi conf.1
  have align := transfer left sign
  have ne := JointBridgeDeparture.distinct left
  have ii := (lifted live' (live r di) cp pc si hx rx).2.2
  have start := JointOrderCurve.start sl hx rx
  have stop := common (R := Q) live' (live r di) si (ci hy)
  obtain ⟨cl,pl,il⟩ := lifted live' act cp pc sl hx rx
  obtain ⟨graph',coord'⟩ := follows live' act sl
  have inj : InjOn (progress k x y) (curve p q Q k m K) :=
    fun _ a _ b e => il a b (recover ne e)
  obtain ⟨h,ct,first,last,inside⟩ :=
    JointBridgeInterval.section_on cl pl (JointBridgeDeparture.cont k x y) inj start stop
      (JointBridgeDeparture.start ..) (finish ne)
  have section' (u) (hu : u ∈ Icc (0:ℝ) 1) := graph' (inside u hu).1
  obtain ⟨v,hv,pv⟩ := enter_line r act rx align ct first
    (fun u hu => ⟨section' u hu,(inside _ hu).2⟩) (coord' _ start)
  refine ⟨K,cp,pc,hx,si,sl,ci,h,?_,fun _ hu => (inside _ hu).1⟩
  refine ⟨ct,first,last,fun u hu => (inside u hu).2,section',
    fun u hu => coord' _ (inside u hu).1,?_⟩
  apply JointBridgeInterval.positive (continuous_fst.comp_continuousOn ct) _ ⟨v,hv,pv⟩
  intro u hu zero
  have close := inside u (Ioo_subset_Icc_self hu)
  let z := (h u).2
  have eq : h u = (0,z) := Prod.ext zero rfl
  rw [eq] at close
  have reach := common (R := merge q i j) live' act sl close.1
  have mid : progress k x y (0,z) ∈ Icc (0:ℝ) 1 := close.2.symm ▸ Ioo_subset_Icc_self hu
  rcases JointOrderMates.adjacent r di pair ii ci reach (between ne mid) with e|e
  · exact hu.1.ne (by rw [← close.2,e,JointBridgeDeparture.start])
  exact hu.2.ne (by rw [← close.2,e,finish ne])

omit [NeZero n] in
theorem position (r : Ready p q) (di : Directed q i j) (pair : Paired p q i j x y)
    (inj : InjOn (height k) (component p q i j x)) (hw : w ∈ component p q i j x) :
    progress k x y w ∈ Icc (0:ℝ) 1 := by
  have join := minimal r di pair
  have back : JointMixedContinuum.MinimalJoin (0,y) (0,x) (component p q i j x) :=
    ⟨join.compact,join.con,join.last,join.first,
      fun _ sub cp pc a b => join.least _ sub cp pc b a⟩
  have ne : y k ≠ x k := fun e => other pair
    (congrArg Prod.snd (inj join.first join.last e.symm))
  have inj' : InjOn (progress k x y) (component p q i j x) :=
    fun _ a _ b e => inj a b (recover ne e)
  have lo := direction join (JointBridgeDeparture.cont k x y) inj' hw
  have hi := direction back (JointBridgeDeparture.cont k x y) inj' hw
  rw [finish ne,JointBridgeDeparture.start] at lo hi
  constructor <;> linarith

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSection
