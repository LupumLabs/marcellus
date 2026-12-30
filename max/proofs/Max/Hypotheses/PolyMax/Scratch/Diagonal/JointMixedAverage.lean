import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedOutside
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDegree

/-! # Average the two endpoint counts over all n−1 donors

A common-star estimate 2 Σ Pᵢ ≤ A M + B n^d gives an ordinary
K231 estimate with integral coefficient ⌊A/2⌋+1. In the sharper
recurrence the cost of rounding can be absorbed for large n.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedAverage

open Electrostatics Level Challenge RaySurface JointMixedStar JointPolynomialPrice
open JointMixedMatch
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n A B d M P D : ℕ}

theorem round (hn : 2 ≤ n) (large : 2*(A/2+1) ≤ n)
    (le : 2*((n-1)*P) ≤ A*M + B*n^d) :
    n*P ≤ (A/2+1)*M + B*n^d := by
  let c := A/2+1
  have cap : n*A ≤ 2*(n-1)*c := by
    have h := Nat.mul_le_mul_left n (show A+1 ≤ 2*c by unfold c; omega)
    have g := Nat.succ_mul (n-1) c
    rw [show (n-1).succ = n by omega] at g
    rw [mul_add,mul_one,mul_left_comm] at h
    rw [mul_assoc]
    unfold c at *
    omega
  apply le_of_mul_le_mul_left _ (by omega : 0 < 2*(n-1))
  calc
    _ = n*(2*((n-1)*P)) := by ring
    _ ≤ n*(A*M + B*n^d) := Nat.mul_le_mul_left n le
    _ = n*A*M + n*(B*n^d) := by ring
    _ ≤ 2*(n-1)*c*M + 2*(n-1)*(B*n^d) := Nat.add_le_add
      (Nat.mul_le_mul_right _ cap) (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by unfold c; ring

theorem scaled (hn : 2 ≤ n) (large : 1000*A+1 ≤ n) (depth : D ≤ n)
    (le : 2*((n-1)*P) ≤ A*M+B*n^d) :
    2000*D*(n*P) ≤ (1000*D*A+n)*M + 2000*D*B*n^d := by
  have cap : 1000*D*n*A ≤ (n-1)*(1000*D*A+n) := by
    have ok := Nat.mul_le_mul depth (show 1000*A ≤ n-1 by omega)
    have eq : 1000*D*n*A = (n-1)*(1000*D*A)+ D*(1000*A) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ n by omega)]
      ring
    rw [eq,mul_add]
    exact Nat.add_le_add_left (by rwa [mul_comm (n-1)]) _
  apply le_of_mul_le_mul_left _ (by omega : 0 < n-1)
  calc
    _ = 1000*D*n*(2*((n-1)*P)) := by ring
    _ ≤ 1000*D*n*(A*M + B*n^d) := Nat.mul_le_mul_left _ le
    _ = 1000*D*n*A*M + n*(1000*D*B*n^d) := by ring
    _ ≤ (n-1)*(1000*D*A+n)*M + 2*(n-1)*(1000*D*B*n^d) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ cap) (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

theorem choose [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
    {z : Fin (maxCount n) → Space} {τ : ℝ} {a : Plane} (hn : 2 ≤ n) (s : Sample p q 0 z)
    (le : 2*JointMixedMatch.total s τ j 8 a ≤ A*maxCount n + B*n^d) :
    ∃ i ∈ senders j, 2*((n-1)*amount s τ i j 8 a) ≤ A*maxCount n + B*n^d := by
  let f (i) := amount s τ i j 8 a
  have live : (senders j).Nonempty := Finset.card_pos.mp (by rw [JointMixedStar.count]; omega)
  obtain ⟨i,hi,best⟩ := (senders j).exists_min_image f live
  have b : (∑ _l ∈ senders j, f i) ≤ JointMixedMatch.total s τ j 8 a := Finset.sum_le_sum best
  rw [Finset.sum_const,smul_eq_mul,JointMixedStar.count] at b
  exact ⟨i,hi,(Nat.mul_le_mul_left _ b).trans le⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedAverage
