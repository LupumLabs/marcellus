import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSign
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchVote

/-! # Simultaneous physical deletion into the common receiver

The signed cofactor responses add exactly. The slope and the
combined time normalization are subadditive, including at the
shared receiver.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchMerge

open Resolution.SplitScale
open Electrostatics Conditioned JointWeakDeleteMerge JointMixedStar
open JointBatchSign JointDosePower JointOrderSpread SignSpread.EventModel Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {x : Space} {k : Axis} {B W : Finset ↥(senders j)} {l : ↥(senders j)}

def delta (q : Fin n → ℝ) (j : Fin n) (l : ↥(senders j)) := merge q l.val j-q

def send (q : Fin n → ℝ) (j : Fin n) (B : Finset ↥(senders j)) :=
  q + ∑ l ∈ B, delta q j l

def remain (j : Fin n) (B : Finset ↥(senders j)) :=
  (B.map (Function.Embedding.subtype (· ∈ senders j)))ᶜ

theorem move (q : Fin n → ℝ) (j : Fin n) (B : Finset ↥(senders j)) :
    send q j B-q = ∑ l ∈ B, delta q j l := add_sub_cancel_left ..

theorem deleted (q : Fin n → ℝ) (hl : l ∈ B) : send q j B l.val = 0 := by
  have ne := (mem_erase.mp l.property).1
  rw [send,Pi.add_apply,Finset.sum_apply,sum_eq_single_of_mem l hl]
  · rw [delta,Pi.sub_apply,JointWeakDeleteMerge.zero q ne,add_sub_cancel]
  intro i _ hi
  have diff : l.val ≠ i.val := fun e => hi (Subtype.ext e.symm)
  simp [delta,merge,RaySignedPlan.add,JointWeakDeleteMerge.edge,ne,diff]

theorem support (q : Fin n → ℝ) (j : Fin n) (B : Finset ↥(senders j)) :
    (remain j B).card = n-B.card ∧ ∀ i ∉ remain j B, send q j B i = 0 := by
  refine ⟨by rw [remain,card_compl,card_map,Fintype.card_fin],?_⟩
  intro i hi
  rw [remain,mem_compl,not_not] at hi
  obtain ⟨l,hl,rfl⟩ := mem_map.mp hi
  exact deleted q hl

theorem force {ι : Type*} (p : Fin n → Space) (A : Finset ι) (b : ι → Fin n → ℝ)
    (x : Space) : field p (∑ i ∈ A, b i) x = ∑ i ∈ A, field p (b i) x := by
  unfold field weight
  rw [sum_comm (s := A)]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_apply,Finset.sum_div,Finset.sum_smul]

theorem sum (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (B : Finset ↥(senders j))
    (k : Axis) (x : Space) :
    projected p q (send q j B-q) k x = ∑ l ∈ B, JointDoseSign.signed p q j k x l.val := by
  rw [move,projected,JointDoseSecant.column,force,map_sum]
  rfl

theorem slope_le {ι : Type*} (p : Fin n → Space) (A : Finset ι) (b : ι → Fin n → ℝ)
    (x : Space) : slope p (∑ i ∈ A, b i) x ≤ ∑ i ∈ A, slope p (b i) x := by
  unfold Conditioned.slope
  rw [sum_comm (s := A)]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.sum_apply,← Finset.sum_div]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)

variable [NeZero n]

theorem size (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (j : Fin n) (B : Finset ↥(senders j)) :
    magnitude p (send q j B-q) x ≤ ∑ l ∈ B, magnitude p (delta q j l) x := by
  rw [move,magnitude]
  apply max_le
  · apply (mul_le_mul_of_nonneg_left (slope_le ..) (gap_pos off).le).trans
    rw [Finset.mul_sum]
    exact sum_le_sum fun _ _ => le_max_left ..
  rw [force]
  exact (norm_sum_le ..).trans (sum_le_sum fun _ _ => le_max_right ..)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchMerge
