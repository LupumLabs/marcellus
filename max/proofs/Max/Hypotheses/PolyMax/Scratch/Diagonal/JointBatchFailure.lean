import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchNet

/-! # A missing cheap pivot has a stronger meaning after payment

If the two real anchor probes have the exposure margin, even
one pivotal sender in the pool outside the anchors suffices.
No individual 6/25 price test and no count of nine pivots is
needed for this payment.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchFailure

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
open JointBatchNine (pivots)
open JointBatchRoster
open JointBatchChoose JointBatchAnchor JointBatchSample
open JointMixedLinear Resolution.SplitScale JointDoseStrong
open JointBatchTrim JointBatchMenu
open JointBatchLead
open JointDoseUncovered (rest)
open JointBatchScale (mass)
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m b H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i u j : Fin n}
  {x y z : Space} {w v : Point} {T : Finset Space} {F : Finset (Edge n)}
  {k : Axis} {B V W : Finset ↥(senders j)} {a l : ↥(senders j)} {d : ℤ} {t : ℝ}

def Two (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) (x : Space) (i u : Fin n) (k : Axis) (w v : Point) :=
  (∃ y, Probe p q j T F m i x y k w ∅) ∧
    (∃ z, Probe p q j T F m u x z k v ∅) ∧
    minor p q (merge q i j) k x * minor p q (merge q u j) k x < 0

def Wide (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) (x : Space) (i u : Fin n) (k : Axis) (w v : Point) :=
  Two p q j T F m x i u k w v ∧ exposure p q i j k x w.2 ≤ capacity p q i j k w.2 ∧
    exposure p q u j k x v.2 ≤ capacity p q u j k v.2

def Missing (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) (x : Space) :=
  ∃ i u k w v, Wide p q j T F m x i u k w v ∧
    (pivots p q j k m x (JointBatchNine.rest j i u)).Nonempty ∧
    ∀ a ∈ pivots p q j k m x (JointBatchNine.rest j i u),
      6/25 < JointBatchRoster.cost p q i u j k x w v a

variable (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T) (good : Good p q j T m F)
include r big sub good

theorem pay (wide : Wide p q j T F m x i u k w v)
    (ne : (pivots p q j k m x (JointBatchNine.rest j i u)).Nonempty) :
    covers p q j T F m 1 2 x := by
  obtain ⟨⟨⟨y,h⟩,⟨z,g⟩,opp⟩,sc,sd⟩ := wide
  let V := JointBatchNine.rest j i u
  have low := combined r big sub good h g (V := V)
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2) sc sd
  obtain ⟨l,hl⟩ := ne
  obtain ⟨mem,pivot⟩ := mem_filter.mp hl
  obtain ⟨a,ha,top,piv⟩ := best mem pivot
  have cheap := (single_le_sum (f := JointBatchRoster.cost p q i u j k x w v)
    (fun _ _ => JointBatchRoster.positive ..) ha).trans low
  have nz := abs_pos.mp ((mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (JointBatchResponse.nonneg p q j (m+n+2) x V)).trans_lt piv)
  have pick : 0 < minor p q (merge q i j) k x * signed p q j k x a.val ∨
      0 < minor p q (merge q u j) k x * signed p q j k x a.val := by
    rcases mul_neg_iff.mp opp with o|o <;> rcases nz.lt_or_gt with e|e
    · exact Or.inr (mul_pos_of_neg_of_neg o.2 e)
    · exact Or.inl (mul_pos o.1 e)
    · exact Or.inl (mul_pos_of_neg_of_neg o.1 e)
    exact Or.inr (mul_pos o.2 e)
  refine ⟨V,JointBatchNine.most j i u,?_⟩
  rcases pick with sg|sg
  · exact signedSeat h ha piv top sg (measure r big sub good h).1 ((le_max_left ..).trans cheap)
  exact signedSeat g ha piv top sg (measure r big sub good g).1 ((le_max_right ..).trans cheap)

theorem none (wide : Wide p q j T F m x i u k w v)
    (out : ¬ covers p q j T F m 1 2 x) :
    pivots p q j k m x (JointBatchNine.rest j i u) = ∅ :=
  not_nonempty_iff_eq_empty.mp (fun ne => out (pay r big sub good wide ne))

omit r big sub good in
theorem price :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {j : Fin n} {T : Finset Space} {F : Finset (Edge n)}, Ready p q → Hub q j →
      F ⊆ pool p q j T → Good p q j T (2*n^17) F → 6 < n →
      let X := T.filter (Missing p q j T F (2*n^17))
      X.card ≤ K*n^58 ∧ ∀ R h H, JointDoseNet.net p q j T F R h H ≤
        JointBatchNet.due p q j T F R h H (T \ X) + 2*K*n^59 := by
  obtain ⟨K,cap⟩ := JointBatchRoll.polynomial 2
  refine ⟨K*4,?_⟩
  intro n _ p q j T F ready hub inc good high X
  have keep : X ⊆ JointBatchRoll.rows p q j T F (2*n^17) 1 2 := by
    intro x hx
    obtain ⟨tx,_,_,_,_,_,wide,ne,_⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨tx,pay ready hub inc good wide ne⟩
  have le := (card_le_card keep).trans
    (cap ready hub inc good high (by exact pow_pos (NeZero.pos n) 17))
  rw [pow_one] at le
  refine ⟨le,fun R h H => (JointBatchNet.remove ready hub inc R h H X).trans
    (Nat.add_le_add_left ?_ _)⟩
  exact (Nat.mul_le_mul_left (2*n) le).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchFailure
