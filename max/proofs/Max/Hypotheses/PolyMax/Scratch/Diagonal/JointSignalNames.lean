import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalRank

/-! # Keep the named invisible trio on each physical row

If the same three columns have large normalized volume, an
additional invisible sender outweighs a named one by a specified
factor. The estimate does not assume the trio is maximal.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalNames

open Electrostatics Conditioned SignSpread.EventModel
open JointMixedLinear (J)
open JointMixedSliceMap JointOrderSpread JointMixedRegularTest
open JointBatchReason JointBatchResponse JointMixedStar JointBatchTrio
open JointWeakDeleteGeneric JointWeakDeleteTips JointDosePower JointBatchMerge
open JointWeakDeleteMerge (merge)
open JointDoseSign (signed)
open JointSignalRank JointSignalVolume JointSignalPool Finset
open JointMixedNetwork JointMixedColumns JointMixedGroup JointMixedGroupPrice
open JointMixedMate JointBatchTrace
open scoped RealInnerProductSpace Classical Matrix
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x v : Space} {k : Axis} {D : Labels n} {B t : ℝ}

variable [NeZero n] {a : ↥(senders j)} {V : Finset ↥(senders j)}
variable {R h H : ℕ} {T U : Finset Space} {F : Finset (Edge n)} {d : Donors n} {z : Space}

def Thin (p : Fin n → Space) (j : Fin n) (x : Space) (D : Labels n) (B : ℝ) :=
  volume p j x D ≤ 18*(tol (n+1)*(n*B))

theorem above_high (ha : a ∈ JointBatchDull.high p q j x k m) (hb : 1 ≤ B)
    {l : ↥(senders j)} (hl : l ∈ above p q j x B a.val) :
    l ∈ JointBatchDull.high p q j x k m := by
  have nn : 0 ≤ size p q j x a.val := (norm_nonneg _).trans (le_max_right ..)
  have gt : size p q j x a.val < size p q j x l.val :=
    (le_mul_of_one_le_left nn hb).trans_lt (mem_filter.mp hl).2
  have inc := mul_le_mul_of_nonneg_left gt.le (Nat.cast_nonneg (α := ℝ) n)
  have h := (mem_filter.mp ha).2.2
  refine mem_filter.mpr ⟨mem_univ _,?_,fun i hi => (h i hi).trans inc⟩
  intro vis
  have lt : (n:ℝ) < 2^(n+1) := by
    exact_mod_cast (Nat.lt_succ_self n).trans (Nat.lt_two_pow_self (n := n+1))
  exact (mul_lt_mul_of_pos_right lt (nn.trans_lt gt)).not_ge ((h l vis).trans inc)

theorem outside (tr : Triple p q j x k m D) (hb : 1 ≤ B)
    {s : Fin 3} (many : 2 < (above p q j x B (D s)).card) :
    ∃ l ∈ JointBatchDull.high p q j x k m, l.val ∉ Set.range D ∧
      B*size p q j x (D s) < size p q j x l.val := by
  choose e he eq using tr.2
  have low : ((univ.erase s).image e).card < (above p q j x B (D s)).card :=
    card_image_le.trans_lt (by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      exact many)
  obtain ⟨l,hl,out⟩ := exists_mem_notMem_of_card_lt_card low
  have gt := (mem_filter.mp hl).2
  refine ⟨l,above_high (he s) hb (by rwa [eq]),?_,gt⟩
  rintro ⟨a,ha⟩
  apply out
  refine mem_image.mpr ⟨a,mem_erase.mpr ⟨?_,mem_univ _⟩,Subtype.ext ((eq a).trans ha)⟩
  rintro rfl
  rw [ha] at gt
  exact gt.not_ge (le_mul_of_one_le_left ((norm_nonneg _).trans (le_max_right ..)) hb)

variable (r : Ready p q) (big : Hub q j) (off : ∀ i, x ≠ p i)
    (status : JointBatchReason.test p q j m x i k = .noSignal)
include r big off status

theorem price (hb : 1 ≤ B) (admissible : ∀ s, D s ∈ senders j)
    (le : ∀ s, (above p q j x B (D s)).card ≤ 2) : Thin p j x D B := by
  simp only [JointBatchReason.test] at status
  split_ifs at status
  refine JointSignalPool.test r big off (i := i) (k := k) (m := m) (by assumption)
    (by assumption) (fun s => ?_)
  exact cheap (a := ⟨D s,admissible s⟩) hb (le s)

theorem fourth (tr : Triple p q j x k m D) (hb : 1 ≤ B) (wide : ¬Thin p j x D B) :
    ∃ s, ∃ l ∈ JointBatchDull.high p q j x k m, l.val ∉ Set.range D ∧
      B*size p q j x (D s) < size p q j x l.val := by
  have ok (s) : D s ∈ senders j := by
    obtain ⟨a,_,eq⟩ := tr.2 s
    exact eq ▸ a.property
  obtain ⟨s,hs⟩ := not_forall.mp (fun le => wide (price r big off status hb ok le))
  exact ⟨s,outside tr hb (lt_of_not_ge hs)⟩

theorem leaders :
    ∃ E : Labels n, Triple p q j x k m E ∧ Thin p j x E 1 ∧
      ∀ s, (above p q j x 1 (E s)).card ≤ 2 := by
  have h : JointOrderScale.Visible p q (merge q i j) k m x ∧ ¬SignalAt p q j x k m := by
    unfold JointBatchReason.test at status
    split_ifs at status
    exact ⟨by assumption,by assumption⟩
  have ne : i ≠ j := by
    rintro rfl
    have vis := h.1
    rw [JointOrderSides.response off (slope_pos ⟨i,r.prepared.active i⟩ off)] at vis
    have zero : JointOrderCharge.vector p q i i x = 0 := by
      have unit : JointOrderCharge.unit i i = 0 := by
        simp [JointOrderCharge.unit,JointWeakDeleteDirection.step]
      simp [JointOrderCharge.vector,unit,field,weight]
    rw [zero,map_zero,abs_zero] at vis
    exact (mul_pos (pos _) (pow_pos (slope_pos ⟨i,r.prepared.active i⟩ off) 2)).not_ge vis
  have count := (JointBatchDull.three r big off h.2
    (a := ⟨i,mem_erase.mpr ⟨ne,mem_univ _⟩⟩) h.1).trans (card_le_univ _)
  have le : Fintype.card (Fin 3) ≤ Fintype.card ↥(leading p q j x) := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact three (by rwa [card_univ])
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  have rank (s) := (mem_filter.mp (e s).property).2
  exact ⟨fun s => (e s).val.val,
    ⟨fun _ _ eq => e.injective (Subtype.ext (Subtype.ext eq)),
      fun s => ⟨_,dominant h.2 r big off (e s).property,rfl⟩⟩,
    price r big off status le_rfl (fun s => (e s).val.property) rank,rank⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalNames
