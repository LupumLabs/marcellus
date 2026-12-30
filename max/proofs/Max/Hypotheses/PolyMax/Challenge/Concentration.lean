import Max.Hypotheses.PolyMax.Challenge.Envelope
import Max.Hypotheses.PolyMax.Sheet.Imbalance

/-! # A smaller upper bound for a single signing

The extremum can be attained in general position with nonzero total
charge. Apply the signed estimate there, retaining the contributions
from the poles and infinity. -/

namespace Max.Hypotheses.PolyMax.Challenge

open Bidegree.Truncated
open Sheet.Orthant (order)

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

/-- Exact comparison of the extremum with the two rank budgets.
No asymptotic estimate for a binomial sum is used here. -/
theorem concentration (hn : 4 ≤ n) (j : Fin n) :
    2 * (maxCount n + (n+1)) + 3 * Bidegree.budget (Sheet.Relative.degrees j) 4 ≤
      6 * Bidegree.Truncated.window (n-1) (order n) := by
  obtain ⟨C,_,r,_,mass,size⟩ := maxCount_certified 0 j.pos
  let S := equilibria (charges C) (sites C)
  have finite : S.Finite := Set.finite_of_encard_eq_coe size
  letI := finite.fintype
  have card : Fintype.card S = maxCount n := by
    rw [Set.fintypeCard_eq_ncard]
    exact Nat.cast_injective (R := ℕ∞) (finite.cast_ncard_eq.trans size)
  have le := Sheet.Imbalance.physical r.injective r.active (r.position.span hn)
    mass j (x := fun x : S => x.val) Subtype.val_injective
    (fun x => r.nondegenerate x.val (mem_iff.mp x.property))
  rwa [card] at le

/-- A finite-n estimate before simplifying the lower-order terms. -/
theorem concentration_sharp (hn : 4 ≤ n) :
    32 * (maxCount n + (n+1)) ≤
      3 * 2^n * ((210*(n.sqrt+1) + 3456)*n^2 + 14112*n + 32864 +
        (120*(n.sqrt+1) + 3888)*n^2*order n) := by
  let j : Fin n := ⟨0,by omega⟩
  linarith only [concentration hn j,Sheet.Relative.window_budget_sharp j (order n)]

private theorem large (hn : 2^18 ≤ n) :
    maxCount n ≤ 12 * 2^n * n^2 * (n.sqrt+1) * (order n+2) := by
  have hs : 512 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have first : 210*(n.sqrt+1) + 3456 + 1 ≤ 256*(n.sqrt+1) := by omega
  have next : 120*(n.sqrt+1) + 3888 ≤ 128*(n.sqrt+1) := by omega
  have tail : 14112*n + 32864 ≤ n^2 := by nlinarith [Nat.mul_le_mul_right n hn]
  have cmp : (210*(n.sqrt+1) + 3456)*n^2 + 14112*n + 32864 +
      (120*(n.sqrt+1) + 3888)*n^2*order n ≤ 128*n^2*(n.sqrt+1)*(order n+2) := by
    linarith only [Nat.mul_le_mul_right (n^2) first, Nat.mul_le_mul_right (n^2*order n) next,tail]
  linarith only [concentration_sharp (by omega : 4 ≤ n),Nat.mul_le_mul_left (3*2^n) cmp]

/-- Uniform bound of order 2^n n^(5/2) log(n+1). -/
theorem concentration_bound (hn : 0 < n) :
    maxCount n ≤ 12 * 2^n * n^2 * (n.sqrt+1) * (order n+2) := by
  by_cases h : 2^18 ≤ n
  · exact large h
  have ratio : 10*(n.sqrt+1) ≤ 192*(order n+2) := by
    unfold order
    by_cases small : n < 256
    · have lt : n.sqrt < 16 := Nat.sqrt_lt.mpr small
      omega
    have log : 8 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega)
    have lt : n.sqrt < 512 := Nat.sqrt_lt.mpr (by omega)
    omega
  have simple : Sheet.cubic n ≤ 10*n^3 := by
    unfold Sheet.cubic
    have a : n ≤ n^3 := by simpa using Nat.pow_le_pow_right hn (by decide : 1 ≤ 3)
    omega
  have cost : Sheet.cubic n ≤ 192*n^2*(n.sqrt+1)*(order n+2) := by
    linarith only [simple,Nat.mul_le_mul_left (10*n^2) (Nat.lt_succ_sqrt' n).le,
      Nat.mul_le_mul_left (n^2*(n.sqrt+1)) ratio]
  linarith only [(corrected_window hn).2,Nat.mul_le_mul_left (2^n) cost]

theorem concentration_window (hn : 0 < n) :
    (n-3)^3 ≤ 96 * maxCount n + 16*n ∧
    maxCount n ≤ 12 * 2^n * n^2 * (n.sqrt+1) * (order n+2) :=
  ⟨(corrected_window hn).1,concentration_bound hn⟩

end
end Max.Hypotheses.PolyMax.Challenge
