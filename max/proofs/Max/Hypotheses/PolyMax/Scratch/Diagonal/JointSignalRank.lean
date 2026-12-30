import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalPool

/-! # The three largest transfers belong to the original high set

Rank by the original transfer magnitudes and allow ties.
Each leading donor can leave out the two larger ones in
its own pivotal test.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalRank

open Electrostatics Conditioned SignSpread.EventModel
open JointMixedLinear (J)
open JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open JointSignalVolume JointSignalPool Finset
open scoped RealInnerProductSpace Classical Matrix
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x v : Space} {k : Axis} {D : Labels n} {B t : ℝ}

variable [NeZero n] {a : ↥(senders j)} {V : Finset ↥(senders j)}

def above (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space)
    (B : ℝ) (i : Fin n) :=
  (univ : Finset ↥(senders j)).filter fun l => B*size p q j x i < size p q j x l.val

def leading (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :=
  (univ : Finset ↥(senders j)).filter fun a => (above p q j x 1 a.val).card ≤ 2

theorem cheap (hb : 1 ≤ B) (rank : (above p q j x B a.val).card ≤ 2) :
    Pool p q j x (n*B) a.val := by
  let V := (above p q j x B a.val)ᶜ
  have many : n ≤ V.card+3 := by
    unfold V
    rw [card_compl,Fintype.card_coe,JointMixedStar.count]
    omega
  have nn (i) : 0 ≤ size p q j x i := (norm_nonneg _).trans (le_max_right ..)
  have ha : a ∈ V := mem_compl.mpr fun e =>
    ((mem_filter.mp e).2).not_ge (le_mul_of_one_le_left (nn _) hb)
  have le (l) (hl : l ∈ V) : size p q j x l.val ≤ B*size p q j x a.val :=
    le_of_not_gt fun gt => mem_compl.mp hl (mem_filter.mpr ⟨mem_univ l,gt⟩)
  refine ⟨V,many,a,ha,rfl,(sum_le_sum le).trans ?_⟩
  rw [sum_const,nsmul_eq_mul,mul_assoc (n:ℝ)]
  have hn := (card_le_univ V).trans (JointBatchRoster.card j)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
    (mul_nonneg (by linarith) (nn _))

theorem three (count : 3 ≤ (univ : Finset ↥(senders j)).card) :
    3 ≤ (leading p q j x).card := by
  by_contra! small
  obtain ⟨a,_,out⟩ := exists_mem_notMem_of_card_lt_card (small.trans_le count)
  obtain ⟨l,hl,best⟩ := (leading p q j x)ᶜ.exists_max_image (fun i => size p q j x i.val)
    ⟨a,mem_compl.mpr out⟩
  apply mem_compl.mp hl
  refine mem_filter.mpr ⟨mem_univ _,(card_le_card ?_).trans (Nat.le_of_lt_succ small)⟩
  intro i hi
  by_contra no
  have h := (mem_filter.mp hi).2
  rw [one_mul] at h
  exact h.not_ge (best i (mem_compl.mpr no))

theorem dominant (no : ¬ SignalAt p q j x k m) (r : Ready p q) (big : Hub q j)
    (off : ∀ i, x ≠ p i) (ha : a ∈ leading p q j x) :
    a ∈ JointBatchDull.high p q j x k m := by
  have hp := positive r big off a
  let V := (above p q j x 1 a.val)ᶜ
  have many : n ≤ V.card+3 := by
    have le := (mem_filter.mp ha).2
    unfold V
    rw [card_compl,Fintype.card_coe,JointMixedStar.count]
    omega
  have mem {l} (le : size p q j x l.val ≤ size p q j x a.val) : l ∈ V := by
    simp [V,above,le.not_gt]
  have max (l) (hl : l ∈ V) : size p q j x l.val ≤ size p q j x a.val := by
    by_contra! lt
    exact mem_compl.mp hl (mem_filter.mpr ⟨mem_univ _,by rwa [one_mul]⟩)
  have dark {l : ↥(senders j)} (hi : JointOrderScale.Visible p q (merge q l.val j) k m x) :
      size p q j x l.val < size p q j x a.val := by
    by_contra! high
    let W := insert l V
    have nW : n ≤ W.card+3 :=
      many.trans (Nat.add_le_add_right (card_le_card (subset_insert _ _)) _)
    apply no
    refine ⟨W,nW,l,mem_insert_self ..,pivot r big off hi ?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact le_rfl
    exact (max t ht).trans high
  refine mem_filter.mpr ⟨mem_univ _,fun h => (dark (l := a) h).false,?_⟩
  intro l hi
  apply (JointBatchDull.total r big off no many (mem (dark (l := l) hi).le) hi).trans
  apply (sum_le_sum max).trans
  rw [sum_const,nsmul_eq_mul]
  have hn := (card_le_univ V).trans (JointBatchRoster.card j)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hp.le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalRank
