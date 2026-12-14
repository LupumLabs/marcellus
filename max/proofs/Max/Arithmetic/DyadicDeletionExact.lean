import Max.Arithmetic.DyadicDeletionDilation
import Max.Arithmetic.DyadicPrefixGap

/-! The only correction to the coefficient formula is one bit per odd
order at depth three. The actual depths are concave even across that step. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation

open DyadicExchange DyadicBlock DyadicFrontier

set_option autoImplicit false

variable {n V : ℕ} {U : ℤ}

/-- Preserve all determinant tests, including at the exceptional depth
three precisely when the order is even. -/
theorem deletion_criterion (hn : 1 ≤ n) (hv : 3 ≤ V) (hu : depth (U - 1) = V) :
    (∀ k, Bound n (unit 9 U) k ↔ ListBound n (2 ^ V) false k) ↔ 4 ≤ V ∨ Even n := by
  rw [deletion hn hv hu, ← deletion_iff]
  rcases hv.eq_or_lt with rfl | hl
  · change simplified n 8 = coupled n 8 ↔ _
    rw [Deletion.three_cost hn, even_iff_two_dvd]
    omega
  exact iff_of_true (Deletion.deletion_cost hn hl) (Or.inl hl)

theorem separated (hn : 1 ≤ n) (hv : 4 ≤ V) : Separated n (2 ^ V) :=
  ((deletion_iff _ _).mp (Deletion.deletion_cost hn hv)).2

theorem excess_eq (hn : 1 ≤ n) (hv : 3 ≤ V) :
    excess n V = if V = 3 then n % 2 else 0 := by
  rcases hv.eq_or_lt with rfl | hl
  · change coupled n 8 - simplified n 8 = n % 2
    rw [Deletion.three_cost hn, Nat.add_sub_cancel_left]
  rw [if_neg hl.ne']
  exact (excess_zero_iff _ _).mpr (separated hn hl)

/-- At and above depth four the finite rectangle needs no tie test. -/
theorem weighted_exact (hn : 1 ≤ n) (hv : 4 ≤ V) (hu : depth (U - 1) = V) (k : ℕ) :
    Bound n (unit 9 U) k ↔ (k : ℕ∞) ≤ weightedDepth n V := by
  have he := actual_eq hn (show 3 ≤ V by omega)
  rw [(excess_zero_iff _ _).mpr (separated hn hv), Nat.cast_zero, add_zero] at he
  rw [← he, ENat.coe_le_coe, actual_threshold hn (by omega) hu]
  rfl

private theorem shallow (hn : 1 ≤ n) (hv : 3 ≤ V) (hV : V ≤ 5) :
    actualDepth n V + gain n (V - 3) = constantDepth n V := by
  have h (k : ℕ) : k ≤ actualDepth n V ↔ k + gain n (V - 3) ≤ constantDepth n V := by
    rw [actualDepth, ← actual_threshold hn hv (scale_depth V)]
    apply threshold hn (by decide : 2 ≤ 3) (by omega) _ (scale_depth V)
    refine ⟨hv, ?_⟩
    split
    · subst V; decide
    · exact scale_depth 3
  have := h (actualDepth n V)
  have := h (actualDepth n V + 1)
  omega

/-- At center four the excess at depth three is real. The shallow gain
formula absorbs it for every order, including odd orders. -/
theorem concave (hn : 1 ≤ n) (hv : 4 ≤ V) : ConcaveAt n V := by
  rcases hv.eq_or_lt with rfl | hl
  · have hd : 2 * gain n 1 ≤ gain n 2 := by
      rcases hn.eq_or_lt with rfl | ht
      · decide
      rcases neighbors ht with ⟨he, hv', _⟩ | ⟨he, _, hv'⟩ <;>
        simp [gain, he, show n ≠ 1 by omega] <;> omega
    have h₃ := shallow hn (by decide : 3 ≤ 3) (by decide)
    have h₄ := shallow hn (by decide : 3 ≤ 4) (by decide)
    have h₅ := shallow hn (by decide : 3 ≤ 5) (by decide)
    change actualDepth n 3 + actualDepth n 5 ≤ 2 * actualDepth n 4
    simp only [constantDepth, show gain n (3 - 3) = 0 by simp [gain],
      show 4 - 3 = 1 by rfl, show 5 - 3 = 2 by rfl] at h₃ h₄ h₅
    omega
  exact concave_of_separated hn hv (separated hn (by omega)) (separated hn (by omega))

end Max.Arithmetic.DyadicPencil.Evaluation

namespace Max.Arithmetic.DyadicThreeSlope

open DyadicPencil.Evaluation InterpolationJetRank

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K V : ℕ}

theorem gap_eq (K : ℕ) (hv : 3 ≤ V) :
    gap K V = if V = 3 then (K + 1) / 2 else 0 := by
  rcases hv.eq_or_lt with rfl | hl
  · exact gap_three K
  rw [if_neg hl.ne']
  exact (gap_zero_iff _ _).mpr (fun _ hn _ => separated hn hl)

theorem universal_coefficient_threshold (hv : 3 ≤ V)
    (rows : ι → Row K 3) (hr : Function.Bijective rows) (k : ℕ) :
    Universal rows V k ↔ k ≤ coefficientDepth K V + if V = 3 then (K + 1) / 2 else 0 := by
  rw [universal_threshold hv rows hr, universal_split, gap_eq K hv]

theorem universal_concave (K : ℕ) (hv : 4 ≤ V) :
    universalDepth K (V - 1) + universalDepth K (V + 1) ≤ 2 * universalDepth K V :=
  prefix_concave K V fun _ hn _ => concave hn hv

end Max.Arithmetic.DyadicThreeSlope
