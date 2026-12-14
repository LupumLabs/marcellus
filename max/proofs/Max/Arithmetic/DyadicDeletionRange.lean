import Max.Arithmetic.DyadicDeletionDifferenceBounds
import Max.Arithmetic.DyadicPrefixGap

/-! The only correction to the coefficient formula through depth fourteen
is one bit per odd order at depth three. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation

open DyadicExchange DyadicBlock DyadicFrontier

set_option autoImplicit false

variable {n V : ℕ} {U : ℤ}

/-- Preserve all determinant tests, including at the exceptional depth
three precisely when the order is even. -/
theorem deletion_through_fourteen (hn : 1 ≤ n) (hv : 3 ≤ V) (hV : V ≤ 14)
    (hu : depth (U - 1) = V) :
    (∀ k, Bound n (unit 9 U) k ↔ ListBound n (2 ^ V) false k) ↔ 4 ≤ V ∨ Even n := by
  rw [deletion hn hv hu, ← deletion_iff]
  rcases hv.eq_or_lt with rfl | hl
  · change simplified n 8 = coupled n 8 ↔ _
    rw [Deletion.three_cost hn, even_iff_two_dvd]
    omega
  exact iff_of_true (Deletion.difference_cost hn hl hV) (Or.inl hl)

theorem separated_through_fourteen (hn : 1 ≤ n) (hv : 4 ≤ V) (hV : V ≤ 14) :
    Separated n (2 ^ V) := by
  rw [← excess_zero_iff, excess, Deletion.difference_cost hn hv hV, Nat.sub_self]

/-- At center four the depth-three neighbor also permits every even order. -/
theorem concave_through_thirteen (hn : 1 ≤ n) (hv : 4 ≤ V) (hV : V ≤ 13)
    (ok : 5 ≤ V ∨ Even n) : ConcaveAt n V := by
  apply concave_of_separated hn hv _ (separated_through_fourteen hn (by omega) (by omega))
  rcases hv.eq_or_lt with rfl | hl
  · rw [← excess_zero_iff]
    change coupled n 8 - simplified n 8 = 0
    rw [Deletion.three_cost hn]
    rw [even_iff_two_dvd] at ok
    omega
  exact separated_through_fourteen hn (by omega) (by omega)

end Max.Arithmetic.DyadicPencil.Evaluation

namespace Max.Arithmetic.DyadicThreeSlope

open DyadicPencil.Evaluation InterpolationJetRank

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K V : ℕ}

theorem coefficient_threshold (hv : 3 ≤ V) (hV : V ≤ 14)
    (rows : ι → Row K 3) (hr : Function.Bijective rows) (k : ℕ) :
    Universal rows V k ↔ k ≤ coefficientDepth K V + if V = 3 then (K + 1) / 2 else 0 := by
  rw [universal_threshold hv rows hr, universal_split]
  rcases hv.eq_or_lt with rfl | hl
  · rw [gap_three, if_pos rfl]
  rw [if_neg (by omega : V ≠ 3), (gap_zero_iff _ _).mpr
    (fun _ hn _ => separated_through_fourteen hn hl hV)]

theorem universal_concave_through_thirteen (K : ℕ) (hv : 5 ≤ V) (hV : V ≤ 13) :
    universalDepth K (V - 1) + universalDepth K (V + 1) ≤ 2 * universalDepth K V :=
  prefix_concave K V fun _ hn _ => concave_through_thirteen hn (by omega) hV (.inl hv)

end Max.Arithmetic.DyadicThreeSlope
