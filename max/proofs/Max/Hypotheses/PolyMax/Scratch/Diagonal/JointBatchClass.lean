import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchNine

/-! # The physical rows that the batch test pays for

All witnesses here are local to an original retained start. They
use only the prepared family and the original charges, with no
knowledge of endpoints or of the winning batch.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchClass

open Electrostatics Conditioned SignSpread.EventModel JointWeakDeleteGeneric
open JointWeakDeleteMerge (merge)
open JointWeakDeleteTips JointMixedStar JointOrderScale
open JointMixedRegularTest JointDosePower
open JointDoseSign (signed orient)
open JointBatchResponse JointBatchMerge JointBatchPay
open JointBatchProbe JointBatchSign Finset
open JointMixedSliceMap
open JointMixedNetwork JointOrderStar JointOrderReuse JointMixedMate JointWeakDeleteSpine
open JointDoseOutside JointDoseScreen
open JointDoseForce (demand capacity)
open JointBatchNine (rest pivots)
open JointBatchRoster
open JointBatchChoose JointBatchAnchor JointBatchSample
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i u j : Fin n}
  {x y z : Space} {w v : Point} {T : Finset Space} {F : Finset (Edge n)}
  {k : Axis} {B V W : Finset ↥(senders j)} {a : ↥(senders j)}

def Single (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m H : ℕ) (x : Space) :=
  ∃ i y k w V, Probe p q j T F m i x y k w V ∧ n ≤ V.card+H ∧
    ∑ l ∈ V, toll p q i j k x w.2 l ≤ 2

def Twin (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m H : ℕ) (x : Space) :=
  ∃ i u y z k w v, Probe p q j T F m i x y k w ∅ ∧ Probe p q j T F m u x z k v ∅ ∧
    minor p q (merge q i j) k x * minor p q (merge q u j) k x < 0 ∧
    ∃ V : Finset ↥(senders j), n ≤ V.card-1+H ∧
      (∑ l ∈ V, JointBatchRoster.cost p q i u j k x w v l) ≤ 2 ∧
      ∃ a ∈ V, JointBatchRoster.cost p q i u j k x w v a ≤ 6/25 ∧
        Pivotal p q j k (m+n+2) x V a

def rows (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m H : ℕ) :=
  T.filter fun x => Single p q j T F m H x ∨ Twin p q j T F m H x

variable (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F)

include r big sub good

theorem single (h : Probe p q j T F m i x y k w V) (most : n ≤ V.card+H)
    (skip : ∀ l ∈ V, l.val ≠ i) (sc : Screen p q i j k x w.2 1) :
    x ∈ rows p q j T F m H :=
  mem_filter.mpr ⟨(good.start (mem_filter.mp h.anchor).1).1,
    Or.inl ⟨i,y,k,w,V,h,most,JointBatchAnchor.double r big sub good h skip sc⟩⟩

theorem nine (h : Probe p q j T F m i x y k w ∅) (g : Probe p q j T F m u x z k v ∅)
    (opp : minor p q (merge q i j) k x * minor p q (merge q u j) k x < 0)
    (sc : exposure p q i j k x w.2 ≤ capacity p q i j k w.2)
    (sd : exposure p q u j k x v.2 ≤ capacity p q u j k v.2)
    (lots : 9 ≤ (pivots p q j k m x (rest j i u)).card) :
    x ∈ rows p q j T F m 4 := by
  have low := combined r big sub good h g (V := rest j i u)
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2) sc sd
  obtain ⟨a,ha,small⟩ := JointBatchNine.affordable (filter_subset _ _) lots
    (fun _ _ => JointBatchRoster.positive ..) low
  have most := JointBatchNine.most j i u
  obtain ⟨mem,piv⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨(good.start (mem_filter.mp h.anchor).1).1,
    Or.inr ⟨i,u,y,z,k,w,v,h,g,opp,rest j i u,by omega,low,a,mem,small,piv⟩⟩

theorem frequent (large : 9*H+24 ≤ n) (hx : x ∈ rows p q j T F m H) :
    Frequent p q j (m+n+2) H x := by
  rcases (mem_filter.mp hx).2 with ⟨i,y,k,w,V,h,many,low⟩|
    ⟨i,u,y,z,k,w,v,h,g,opp,V,many,low,a,mem,small,piv⟩
  · exact JointBatchRoster.single r big sub good h large many low
  exact JointBatchBalanced.toggle r big sub good h g opp large many low mem small piv

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchClass
