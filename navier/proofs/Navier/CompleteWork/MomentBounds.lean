import Navier.CompleteWork.MomentIndex

/-! Finite coefficient majorants for the complete ordered signed moment sum.
The triangle estimate controls every serial prefix, not only the nonnegative
final square moment. This is an arithmetic bound, with no physical premise. -/
namespace Navier.CompleteWork.MomentBounds

open scoped BigOperators
open Navier.Semantics
set_option autoImplicit false

theorem ordered_product_natAbs_le (p : FreeSurfaceTriadScaling.Polynomial) (B : ℕ)
    (bounded : ∀ t d,(p t d).natAbs≤B) (index : Fin 225) :
    (p (MomentIndex.pairChart index).1.1 (MomentIndex.pairChart index).1.2*
      p (MomentIndex.pairChart index).2.1 (MomentIndex.pairChart index).2.2).natAbs≤B*B := by
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (bounded _ _) (bounded _ _)

theorem momentTerm_natAbs_le (p : FreeSurfaceTriadScaling.Polynomial) (B : ℕ)
    (bounded : ∀ t d,(p t d).natAbs≤B) (index : Fin 225) :
    (MomentIndex.momentTerm p index).natAbs≤B*B*151200 := by
  unfold MomentIndex.momentTerm
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul (Nat.mul_le_mul (bounded _ _) (bounded _ _)) (Nat.div_le_self _ _)

theorem pairTerm_natAbs_le (p : FreeSurfaceTriadScaling.Polynomial) (B : ℕ)
    (bounded : ∀ t d,(p t d).natAbs≤B) (index : ℕ) :
    (MomentIndex.pairTerm p index).natAbs≤B*B*151200 := by
  unfold MomentIndex.pairTerm
  split
  · exact momentTerm_natAbs_le p B bounded _
  · simp only [Int.natAbs_zero,Nat.zero_le]

theorem momentPrefix_natAbs_le (p : FreeSurfaceTriadScaling.Polynomial) (B count : ℕ)
    (bounded : ∀ t d,(p t d).natAbs≤B) :
    (MomentIndex.momentPrefix p count).natAbs≤count*(B*B*151200) := by
  calc
    (MomentIndex.momentPrefix p count).natAbs≤
        ∑ index∈Finset.range count,(MomentIndex.pairTerm p index).natAbs :=
      Int.natAbs_sum_le _ _
    _≤∑ _index∈Finset.range count,B*B*151200 := by
      exact Finset.sum_le_sum (fun index _ => pairTerm_natAbs_le p B bounded index)
    _=count*(B*B*151200) := by simp

end Navier.CompleteWork.MomentBounds
