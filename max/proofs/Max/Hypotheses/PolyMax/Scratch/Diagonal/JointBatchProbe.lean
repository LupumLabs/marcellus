import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchCross
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSign
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseForce

/-! # One strict comparison suffices for the combined transfer

The user of a real anchor needs just the original cofactor, a
visible signed response at the start and the total projected change
at one actual anchor point. The terminal charges are arbitrary.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchProbe

open Electrostatics Conditioned SignSpread.EventModel Set JointWeakDeleteGeneric
open JointWeakDeleteTips JointWeakDeleteMerge JointWeakDeleteSpine JointMixedMate
open JointMixedSliceMap JointMixedStar JointMixedRegularTest JointOrderPhysical JointOrderCoord
open JointOrderScale JointOrderSign JointOrderStar JointOrderRim JointOrderCurve
open JointBridgeDeparture JointMixedLocus
open JointBatchSection JointBatchThrough
open JointBatchCross JointBatchSign JointMixedLinear JointOrderSpread JointDosePower
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n}
  {T : Finset Space} {x y z : Space} {k : Axis} {h : ℝ → Point} {w : Point}

def Signal (p : Fin n → Space) (q Q : Fin n → ℝ) (i j : Fin n) (k : Axis)
    (m : ℕ) (x : Space) :=
  tol m * slope p q x ^ 2 * magnitude p (Q-q) x < |projected p q (Q-q) k x| ∧
    0 < minor p q (merge q i j) k x * projected p q (Q-q) k x

def Claim (p : Fin n → Space) (q Q : Fin n → ℝ) (j : Fin n) (m : ℕ) (x : Space) :=
  ∃ i, Directed q i j ∧ ∃ y, Paired p q i j x y ∧
    ∃ k, Visible p q (merge q i j) k m x ∧ Signal p q Q i j k m x ∧
      ∃ w ∈ component p q i j x,
        250001 * (JointDoseSign.orient p q i j k x * projected p q (Q-q) k w.2) <
          250000 * JointDoseForce.demand p q k w.2

theorem raw (off : ∀ l, x ≠ p l) (q Q : Fin n → ℝ) (k : Axis) :
    minor p q Q k x = scaleTime p q (Q-q) x * projected p q (Q-q) k x := by
  rw [minor,JointMixedSliceMap.physical off,scaled,← read_eq]
  rfl

theorem agrees (r : Ready p q) (act : ∃ l, (Q-q) l ≠ 0) (off : ∀ i, x ≠ p i)
    (vi : Visible p q (merge q i j) k m x) (sig : Signal p q Q i j k m x) :
    Agree p q Q i j x k m := by
  have live' : ∃ u, q u ≠ 0 := ⟨i,r.prepared.active i⟩
  refine ⟨vi,(JointDoseCarry.normalized off live' act k _).mpr sig.1.le,?_⟩
  rw [raw off q Q,mul_left_comm]
  exact mul_pos (safety off live' act).pos sig.2

theorem protect (r : Ready p q) (di : Directed q i j) (act : ∃ l, (Q-q) l ≠ 0)
    (reg : Regular p Q) (pair : Paired p q i j x y) (tx : x ∈ T)
    (out : ∀ s, x ∉ rim p q (merge q i j) Q k m T s)
    (same : Agree p q Q i j x k m) (hw : w ∈ component p q i j x)
    (high : 250001 * (JointDoseSign.orient p q i j k x * projected p q (Q-q) k w.2) <
          250000 * JointDoseForce.demand p q k w.2) :
    ∃ z v, z ≠ v ∧ Reach p q Q x z ∧ Reach p q Q y v := by
  have live' : ∃ u, q u ≠ 0 := ⟨i,r.prepared.active i⟩
  have sign := same.2.2
  have off := (ends r di pair).1.1
  rw [raw off q Q,mul_left_comm] at sign
  have pos := JointBatchSign.oriented
    (pos_of_mul_pos_right sign (safety off live' act).pos.le)
  have good := transport r di act pair tx out same.1 same.2.1 pos hw
  rw [← abs_of_pos good,abs_mul,JointDoseSign.unit,one_mul] at high
  obtain ⟨K,cp,pc,hx,a,b,inc,h,g,along⟩ := JointBatchSection.lift r di act pair tx out same
  obtain ⟨rx,hy⟩ := ends r di pair
  have inj := (lifted live' (live r di) cp pc a hx rx).2.2.mono inc
  have ne := JointBridgeDeparture.distinct (aligned r di pair same.1 inj)
  let u := progress k x y w
  have hu : u ∈ Icc (0:ℝ) 1 := position r di pair inj hw
  have he : height k w = height k (h u) := recover ne (g.ordered u hu).symm
  obtain ⟨z,az,bz,fw,fh⟩ := JointDoseCommon.common live' act cp pc hx rx
    a b (inc hw) (along u hu) he
  have root := ((JointMixedComponent.exhausted r di rx (other pair) hy).2 w hw).2
  have cmp := (JointDoseRatio.compare live' (live r di) act az bz fw fh he
    root (g.zero u hu)).1
  rw [JointDoseForce.projected (w := w) k root] at high
  have top : 1 < |(h u).1| := by
    by_contra! low
    have le := mul_le_of_le_one_left
      (show 0 ≤ JointDoseRatio.weight p q Q k w.2 from abs_nonneg _) low
    exact high.not_ge (cmp.trans (mul_le_mul_of_nonneg_left le (by norm_num)))
  refine exits g reg hu ?_
  rcases hu.1.eq_or_lt with e|lo
  · norm_num [← e,g.first] at top
  rcases hu.2.eq_or_lt with e|hi
  · norm_num [e,g.last] at top
  rwa [abs_of_pos (g.positive u ⟨lo,hi⟩)] at top

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchProbe
