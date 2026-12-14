import Max.Arithmetic.DyadicConcavity
import Max.Arithmetic.DyadicDominance

/-! Combine the marked slope-nine thresholds with universal slope dominance. -/

namespace Max.Arithmetic.DyadicThreeSlope

open DyadicPencil.Evaluation InterpolationJetRank Finset

set_option autoImplicit false

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K V : ℕ}

/-- At every admissible depth this is the sharp threshold over all bases. -/
def universalDepth (K V : ℕ) :=
  DyadicBlockSplit.depth K (fun n => actualDepth n V)

theorem universal_threshold (hv : 3 ≤ V) (rows : ι → Row K 3)
    (hr : Function.Bijective rows) (k : ℕ) :
    Universal rows V k ↔ k ≤ universalDepth K V := by
  have hu : 1 < 1 + (2 : ℤ) ^ V := by simp
  rw [universal_prefix hv hu (scale_depth V) rows hr,
    ← prefix_iff (by decide) hu rows hr, reorder rows hr]
  exact DyadicBlockSplit.threshold _ _ _ _
    (fun _ hn _ _ => actual_threshold hn hv (scale_depth V)) _

/-- The free-variable factorial terms are independent of depth. -/
theorem prefix_concave (K V : ℕ) (h : ∀ n, 1 ≤ n → n ≤ K → ConcaveAt n V) :
    universalDepth K (V - 1) + universalDepth K (V + 1) ≤ 2 * universalDepth K V := by
  unfold universalDepth DyadicBlockSplit.depth
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro j _
  have hi := h (K - j.val) (by omega) (by omega)
  unfold ConcaveAt at hi
  dsimp only
  omega

theorem universal_concave_of_separated (hv : 4 ≤ V)
    (h : ∀ n, 1 ≤ n → n ≤ K →
      Separated n (2 ^ (V - 1)) ∧ Separated n (2 ^ (V + 1))) :
    universalDepth K (V - 1) + universalDepth K (V + 1) ≤ 2 * universalDepth K V :=
  prefix_concave K V fun n hn hk =>
    concave_of_separated hn hv (h n hn hk).1 (h n hn hk).2

theorem universal_concave_of_cutoff (hv : 11 * K ≤ 2 * V + 2) :
    universalDepth K (V - 1) + universalDepth K (V + 1) ≤ 2 * universalDepth K V :=
  prefix_concave K V fun _ hn _ => concave_of_cutoff hn (by omega)

end

#print axioms universal_threshold
#print axioms universal_concave_of_cutoff

end Max.Arithmetic.DyadicThreeSlope
