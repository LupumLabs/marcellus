import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCyclePairing
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCyclePacking

/-! # All cuts of one physical pairing

At each end use the connected components of the small-field set
for that array. The two arrays can have different numbers of sites.
A single cut may select any subset of both lists and of the pole.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleFlux

open Electrostatics Index Conditioned JointWeakDeleteGeneric JointWeakDeleteTips
open JointCycleEnds JointCyclePairing JointCycleCut JointGlobalPartition Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ} {i j : Fin (m+1)}
  {r : Ready p q} {d : Directed q i j}

abbrev Vertex := Option (Bool × Set Space)

def cell [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) :=
  connectedComponentIn (smallField p q ((2:ℝ)^L)⁻¹)

def label [NeZero m] (L : ℕ) : Ends p q i j → Vertex
  | .inl a => some (true,cell p q L a.val)
  | .inr (.inl b) => some (false,cell (reduced p q i j).1 (reduced p q i j).2 L b.val)
  | .inr (.inr _) => none

def start [NeZero m] (L : ℕ) (a : Plus p q i j) := label L a.val
def stop [NeZero m] (M : Matching r d) (L : ℕ) (a : Plus p q i j) := label L (M.partner a).val

theorem split (M : Matching r d) (w : Ends p q i j → ℝ) :
    ∑ e, w e * orientation (sign e) = ∑ a, (w a.val - w (M.partner a).val) := by
  let g := fun e : Ends p q i j => w e * orientation (sign e)
  let P := fun e : Ends p q i j => 0 < sign e
  have total := sum_filter_add_sum_filter_not univ P g
  have yes : ∀ e, e ∈ univ.filter P ↔ 0 < sign e := by simp [P]
  have no : ∀ e, e ∈ univ.filter (fun a => ¬P a) ↔ sign e < 0 := by
    intro e
    simp only [mem_filter,mem_univ,true_and,P,not_lt]
    exact ⟨fun h => h.lt_of_ne (JointCycleEnds.nonzero r d e),le_of_lt⟩
  rw [sum_subtype _ yes,sum_subtype _ no] at total
  have pos (a : Plus p q i j) : g a.val = w a.val := by
    simp [g,orientation,a.property,a.property.not_gt]
  have neg (a : Minus p q i j) : g a.val = -(w a.val) := by
    simp [g,orientation,a.property,a.property.not_gt]
  have same := Fintype.sum_equiv M.partner (fun x => g (M.partner x).val)
    (fun x => g x.val) (fun _ => rfl)
  refine total.symm.trans ?_
  rw [← same,← sum_add_distrib]
  exact sum_congr rfl fun a _ => by rw [pos,neg,sub_eq_add_neg]

theorem upper [NeZero n] {P : Fin n → Space} {Q : Fin n → ℝ} {T : Finset Space}
    (h : Inventory P Q T) (L : ℕ) (test : Set Space → Prop) :
    ∑ a : ↥T, signal test (cell P Q L a.val) *
      orientation (fderiv ℝ (field P Q) a.val).det ≤ cost n L := by
  let w x := test (cell P Q L x)
  have sat : Constant P Q T L w := by
    intro x _ y _ hit
    unfold w cell
    rw [connectedComponentIn_eq hit]
  apply le_trans _ (JointGlobalPartition.signed h sat)
  rw [← sum_coe_sort T]
  refine le_of_eq (sum_congr rfl fun a _ => ?_)
  by_cases hit : w a.val
  · rw [score,if_pos hit,signal,if_pos hit,one_mul]
  rw [score,if_neg hit,signal,if_neg hit,neg_one_mul]

theorem lower [NeZero n] {P : Fin n → Space} {Q : Fin n → ℝ} {T : Finset Space}
    (h : Inventory P Q T) (L : ℕ) (test : Set Space → Prop) :
    ∑ a : ↥T, signal test (cell P Q L a.val) *
      orientation (-(fderiv ℝ (field P Q) a.val).det) ≤ cost n L := by
  refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_)) (upper h L (fun x => ¬test x))
  rw [reversed]
  by_cases hit : test (cell P Q L a.val) <;> simp [signal,hit]

def fee (m L : ℕ) := cost (m+1) L + (cost m L + 1)

theorem budget [NeZero m] (M : Matching r d) (L : ℕ) :
    Budget (start L) (stop M L) univ (fee m L) := by
  apply JointCycleCut.budget
  intro P
  unfold start stop
  rw [← split M (fun e => signal P (label L e)),Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit),fee,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  refine add_le_add (upper (before r) L (fun C => P (some (true,C)))) (add_le_add
    (lower (after r d) L (fun C => P (some (false,C)))) ?_)
  change signal P none * orientation (q i) ≤ 1
  have nz := r.prepared.active i
  rcases nz.lt_or_gt with h|h <;> by_cases w : P none <;>
    norm_num [signal,orientation,w,h,h.not_gt]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleFlux
