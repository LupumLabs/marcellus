import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchLead
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseNetTarget

/-! # Charge all surviving incidences meeting a certified start

The trimmed sums still use the original T, the prepared F and
the two-end screen receipts from that very family. Separate the
capped diversity from the additional users of each pair.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchNet

open Electrostatics JointWeakDeleteGeneric JointMixedStar JointMixedNetwork
open JointOrderReuse JointOrderStar JointDoseUncovered JointDoseNet Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n R h H b c : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
  {x y : Space} {T X U : Finset Space} {F : Finset (Edge n)}

def diversity (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (H : ℕ) (U : Finset Space) (x : Space) :=
  (∑ y ∈ U, cappedAt p q j T F H x y) - 6

def extra (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (R h H : ℕ) (U : Finset Space) (x : Space) :=
  ∑ y ∈ U, excessAt p q j T F R h H x y

def due (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (R h H : ℕ) (U : Finset Space) :=
  ∑ x ∈ U, (diversity p q j T F H U x + extra p q j T F R h H U x)

theorem both (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (R h H : ℕ) (x y : Space) :
    cappedAt p q j T F H x y + excessAt p q j T F R h H x y ≤
      (users p q j T F x y).card := by
  have := JointDoseNet.small p q j T F H x y
  unfold cappedAt excessAt
  split <;> omega

variable (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
include r big sub

omit [NeZero n] in
theorem single (x : Space) : (∑ y ∈ T, (users p q j T F x y).card) ≤ n := by
  have mem : Set.MapsTo (fun i => JointMixedMate.mate p q i j x) ↑(donors T x F) ↑T :=
    fun _ h => (JointMixedMate.used r big sub h).2.1
  have hi := (card_le_univ (donors T x F)).trans_eq (Fintype.card_fin _)
  rwa [card_eq_sum_card_fiberwise mem] at hi

theorem all (R h H : ℕ) (x : Space) :
    diversity p q j T F H T x + extra p q j T F R h H T x ≤ n := by
  apply le_trans _ (single r big sub x)
  have le := sum_le_sum (s := T) fun y _ => both p q j T F R h H x y
  rw [sum_add_distrib] at le
  unfold diversity extra
  omega

theorem bound (R h H : ℕ) :
    net p q j T F R h H ≤ n*T.card :=
  (sum_le_sum (s := T) (fun x _ => all r big sub R h H x)).trans_eq
    (by rw [sum_const,smul_eq_mul,mul_comm])

theorem remove (R h H : ℕ) (X : Finset Space) :
    net p q j T F R h H ≤ due p q j T F R h H (T \ X) + 2*n*X.card := by
  let U := T \ X
  let E := T ∩ X
  let f (V : Finset Space) (x : Space) :=
    diversity p q j T F H V x + extra p q j T F R h H V x
  have part (g : Space → ℕ) : ∑ x ∈ T, g x = (∑ x ∈ U, g x) + ∑ x ∈ E, g x :=
    by
      have dj : Disjoint U E :=
        disjoint_left.mpr fun _ hx he => (mem_sdiff.mp hx).2 (mem_inter.mp he).2
      rw [← sum_union dj]
      dsimp only [U,E]
      rw [sdiff_union_inter]
  have one (x : Space) :
      f T x ≤ f U x + ∑ y ∈ E, (users p q j T F x y).card := by
    have le := sum_le_sum (s := E) fun y _ => both p q j T F R h H x y
    rw [sum_add_distrib] at le
    unfold f diversity extra
    rw [part,part (excessAt p q j T F R h H x)]
    omega
  have left : ∑ x ∈ E, f T x ≤ n*X.card := by
    apply (sum_le_sum fun x _ => all r big sub R h H x).trans
    rw [sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (card_le_card inter_subset_right)
  have right : ∑ x ∈ U, ∑ y ∈ E, (users p q j T F x y).card ≤ n*X.card := by
    rw [sum_comm]
    have col (y) : ∑ x ∈ U, (users p q j T F x y).card ≤ n := by
      refine (sum_le_sum (fun x _ => le_of_eq (congrArg card
        (JointOrderReuse.reverse (x := x) (y := y) r big sub)))).trans ?_
      exact (sum_le_sum_of_subset sdiff_subset).trans (single r big sub y)
    apply (sum_le_sum fun y _ => col y).trans
    rw [sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (card_le_card inter_subset_right)
  have le := sum_le_sum (s := U) fun x _ => one x
  conv_rhs at le => rw [sum_add_distrib]
  change ∑ x ∈ T, f T x ≤ (∑ x ∈ U, f U x) + 2*n*X.card
  rw [part,mul_assoc 2]
  omega

omit r big sub in
theorem polynomial (c : ℕ) :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
      {T : Finset Space} {F : Finset (Edge n)} {b : ℕ},
      Ready p q → Hub q j → F ⊆ pool p q j T → Good p q j T (2*n^17) F →
      c+4 < n → b ≤ n^17 → ∀ R h H : ℕ, net p q j T F R h H ≤ due p q j T F R h H
        (T \ JointBatchRoll.rows p q j T F (2*n^17) b c) + K*4^b*n^(c+57) := by
  obtain ⟨K,cap⟩ := JointBatchRoll.polynomial c
  refine ⟨2*K,?_⟩
  intro n _ p q j T F b ready hub inc good large low R h H
  refine (remove ready hub inc R h H _).trans (Nat.add_le_add_left ?_ _)
  exact (Nat.mul_le_mul_left _ (cap ready hub inc good large low)).trans_eq
    (by rw [pow_succ _ (c+56)]; ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchNet
