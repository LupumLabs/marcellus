import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderStar

/-! # Comparison of two actual physical mates

Away from the common extremal starts, two visible donors in the
same coordinate have the same mate exactly when their normalized
minors have the same sign. Both directions require actual pairings.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderMates

open Electrostatics SignSpread.EventModel Set JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointMixedMinority JointMixedStar JointMixedNetwork
open JointOrderPhysical JointOrderRim JointOrderCoord JointOrderCurve JointOrderDetector
open JointOrderScale JointOrderStar JointMixedMate JointMixedLocus JointOrderSign

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i l j : Fin n}
  {T : Finset Space} {x y z : Space} {k : Axis} {K : Set Space}

theorem single (r : Ready p q) (d : Directed q i j)
    (pair : Paired p q i j x y) (tx : x ∈ T) (out : x ∉ bad p q j T m)
    (vis : Visible p q (merge q i j) k m x) :
    Confined p q i j k m x ∧ Aligned p q i j k x y := by
  have act : ∃ u, q u ≠ 0 := ⟨i,r.prepared.active i⟩
  have hi : i ∈ senders j := Finset.mem_erase.mpr ⟨d.ne,Finset.mem_univ _⟩
  obtain ⟨A,sub,cp,pc,hx,a,ha,b,hb,_,_,ra,rb,lo,high⟩ :=
    flanks act (live r d) (live r d) tx ⟨(ends r d pair).1,vis,vis⟩ (misses out hi hi k)
  have conf := (trapped r d pair cp pc (sub.trans inter_subset_left) hx ha hb ra rb lo high).2
  exact ⟨conf,aligned r d pair vis conf.1⟩

theorem adjacent (r : Ready p q) (d : Directed q i j) (pair : Paired p q i j x y)
    (inj : InjOn (height k) (curve p q (merge q i j) k m K))
    (sub : component p q i j x ⊆ curve p q (merge q i j) k m K)
    (hz : ((0:ℝ),z) ∈ curve p q (merge q i j) k m K) (le : z k ∈ uIcc (x k) (y k)) :
    z = x ∨ z = y := by
  obtain ⟨rx,hy⟩ := ends r d pair
  have hx := seated rx i j
  have pc := (complete r d rx).2.2
  have within : height k (0,z) ∈ height k '' component p q i j x := by
    rcases mem_uIcc.mp le with h|h
    · exact pc.intermediate_value hx hy (JointOrderCoord.continuous k).continuousOn h
    exact pc.intermediate_value hy hx (JointOrderCoord.continuous k).continuousOn h
  obtain ⟨w,hw,e⟩ := within
  exact (JointMixedComponent.exhausted r d rx (other pair) hy).1 z (inj (sub hw) hz e ▸ hw)

theorem neighbor (r : Ready p q) (di : Directed q i j) (dl : Directed q l j)
    (a : Paired p q i j x y) (b : Paired p q l j x z) (tx : x ∈ T) (out : x ∉ bad p q j T m)
    (vi : Visible p q (merge q i j) k m x) (vl : Visible p q (merge q l j) k m x)
    (side : x k < y k ↔ x k < z k) : y = z := by
  have act : ∃ u, q u ≠ 0 := ⟨i,r.prepared.active i⟩
  have hi : i ∈ senders j := Finset.mem_erase.mpr ⟨di.ne,Finset.mem_univ _⟩
  have hl : l ∈ senders j := Finset.mem_erase.mpr ⟨dl.ne,Finset.mem_univ _⟩
  obtain ⟨rx,hy⟩ := ends r di a
  obtain ⟨A,sub,cp,pc,hx,u,hu,v,hv,_,_,ru,rv,lo,high⟩ :=
    flanks act (live r di) (live r dl) tx ⟨rx,vi,vl⟩ (misses out hi hl k)
  have si := sub.trans inter_subset_left
  have sl := sub.trans inter_subset_right
  have ci := (trapped r di a cp pc si hx hu hv ru rv lo high).1
  have cl := (trapped r dl b cp pc sl hx hu hv ru rv lo high).1
  have ii := (lifted act (live r di) cp pc si hx rx).2.2
  have il := (lifted act (live r dl) cp pc sl hx rx).2.2
  have zy : z k ∈ uIcc (x k) (y k) ∨ y k ∈ uIcc (x k) (z k) := by
    rw [mem_uIcc,mem_uIcc]
    grind
  rcases zy with zy|yz
  · have hz := common (R := merge q i j) act (live r dl) sl (cl (ends r dl b).2)
    exact ((adjacent r di a ii ci hz zy).resolve_left (other b).symm).symm
  have hy' := common (R := merge q l j) act (live r di) si (ci hy)
  exact (adjacent r dl b il cl hy' yz).resolve_left (other a).symm

private theorem signs {a b c x y z : ℝ} (one : 0 < ((x-y)*c)*a)
    (two : 0 < ((x-z)*c)*b) : 0 < a*b ↔ (x < y ↔ x < z) := by
  have test : 0 < (x-y)*(x-z)*c^2*(a*b) :=
    (mul_pos one two).trans_eq (by ring)
  have eq := mul_pos_iff.mp test
  rcases eq with h|h
  · have pos := pos_of_mul_pos_left h.1 (sq_nonneg c)
    exact iff_of_true h.2
      (by rcases mul_pos_iff.mp pos with u|u <;> constructor <;> intro <;> linarith)
  have neg := neg_of_mul_neg_left h.1 (sq_nonneg c)
  exact iff_of_false h.2.not_gt (by
    intro e
    rcases mul_neg_iff.mp neg with u|u <;> simp only [sub_pos,sub_neg] at u <;> grind)

theorem same (r : Ready p q) (di : Directed q i j) (dl : Directed q l j)
    (a : Paired p q i j x y) (b : Paired p q l j x z) (tx : x ∈ T) (out : x ∉ bad p q j T m)
    (vi : Visible p q (merge q i j) k m x) (vl : Visible p q (merge q l j) k m x) :
    y = z ↔ 0 < minor p q (merge q i j) k x * minor p q (merge q l j) k x := by
  have test := signs (single r di a tx out vi).2 (single r dl b tx out vl).2
  exact ⟨fun e => test.mpr (by rw [e]),fun e => neighbor r di dl a b tx out vi vl (test.mp e)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderMates
