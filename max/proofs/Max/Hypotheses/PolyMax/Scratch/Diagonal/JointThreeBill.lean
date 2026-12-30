import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreePopulation
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSplit

/-! # Remove actual entries from the two sums on the kept indices

The family and the full retained set do not change. Charge
each orientation using the original donor at its starting
root, before summing over the qualifying triples.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeBill

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointWeakDeleteGeneric JointMixedStar JointMixedNetwork JointMixedMate
open JointMixedColumns JointMixedGroup JointMixedGroupPrice JointOrderStar
open JointOrderReuse JointDoseUncovered JointDoseNet JointBatchNet JointBatchRemainder
open JointMixedRegularTest (tol)
open JointThreeExclude JointThreePopulation Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R h H A b W : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {j i : Fin n} {T U V X : Finset Space} {F : Finset (Edge n)}
  {x y : Space} {k : Axis}

variable (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
include r big sub

theorem budget (inc : U ⊆ T) (R h H : ℕ) (X : Finset Space) :
    due p q j T F R h H U ≤ due p q j T F R h H (U \ X) + 2*n*X.card := by
  let C (x y) := cappedAt p q j T F H x y
  let E (x y) := excessAt p q j T F R h H x y
  let f (V : Finset Space) (x : Space) :=
    diversity p q j T F H V x + extra p q j T F R h H V x
  have part (g : Space → ℕ) : ∑ x ∈ U, g x = (∑ x ∈ U \ X, g x) + ∑ x ∈ U ∩ X, g x := by
    have dj : Disjoint (U \ X) (U ∩ X) :=
      disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
    rw [← sum_union dj,sdiff_union_inter]
  have row (x) : ∑ y ∈ U, (users p q j T F x y).card ≤ n :=
    (sum_le_sum_of_subset inc).trans (single r big sub x)
  have left : ∑ x ∈ U ∩ X, f U x ≤ n*X.card := by
    have bound (x) : f U x ≤ n := by
      have b := (sum_le_sum (s := U) fun y _ => both p q j T F R h H x y).trans (row x)
      rw [sum_add_distrib] at b
      unfold f diversity extra
      omega
    exact (sum_le_sum fun x _ => bound x).trans (by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (card_le_card inter_subset_right))
  have right : ∑ x ∈ U \ X, ∑ y ∈ U ∩ X, (users p q j T F x y).card ≤ n*X.card := by
    rw [sum_comm]
    have col (y) : ∑ x ∈ U \ X, (users p q j T F x y).card ≤ n := by
      simp_rw [JointOrderReuse.reverse (y := y) r big sub]
      exact (sum_le_sum_of_subset sdiff_subset).trans (row y)
    exact (sum_le_sum fun y _ => col y).trans (by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (card_le_card inter_subset_right))
  have one (x) : f U x ≤ f (U \ X) x + ∑ y ∈ U ∩ X, (users p q j T F x y).card := by
    have b : ∑ y ∈ U ∩ X, (C x y + E x y) ≤ ∑ y ∈ U ∩ X, (users p q j T F x y).card :=
      sum_le_sum fun _ _ => both ..
    rw [sum_add_distrib] at b
    change (∑ y ∈ U, C x y)-6 + (∑ y ∈ U, E x y) ≤
      (∑ y ∈ U \ X, C x y)-6 + (∑ y ∈ U \ X, E x y) + _
    rw [part,part (E x)]
    omega
  have pairs := sum_le_sum (s := U \ X) (fun x _ => one x)
  conv_rhs at pairs => rw [sum_add_distrib]
  change ∑ x ∈ U, f U x ≤ (∑ x ∈ U \ X, f (U \ X) x) + 2*n*X.card
  rw [part,mul_assoc 2]
  omega

omit r big sub in
theorem pay (A : ℕ) :
    ∃ D K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {j : Fin n} {T : Finset Space} {F : Finset (Edge n)}, Ready p q → Hub q j →
      F ⊆ pool p q j T → ∀ R h H W, need D (A*n^17) ≤ W →
      bill p q j T F R h H ≤ due p q j T F R h H
        (kept p q j T F R h H \ rows p q T (A*n^17) W) + K*n^53 := by
  obtain ⟨D,C,limit⟩ := JointThreePopulation.count
  refine ⟨D,2*C*(A+1)^3,?_⟩
  intro n _ p q j T F ready hub inc R h H W fine
  have bound := limit p ⟨j,ready.prepared.active j⟩ T _ W fine
  have high : A*n^17+1 ≤ (A+1)*n^17 := by
    rw [add_mul,one_mul]
    have := pow_pos (NeZero.pos n) 17
    omega
  apply (budget ready hub inc (U := kept p q j T F R h H) sdiff_subset R h H _).trans
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ (bound.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high 3)))).trans_eq (by ring)) _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeBill
