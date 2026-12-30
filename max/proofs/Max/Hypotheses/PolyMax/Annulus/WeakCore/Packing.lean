import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Avoiding a multiset of projections on a short interval -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

variable {ι : Type} {δ : ℝ}

private def grid (δ : ℝ) (j : ℕ) := 8 * δ * (j+1 : ℝ)

/-- Remove a largest witness and every witness meeting it. Their grid points
fit in an interval with at most as many points as the removed witness. -/
private theorem pack (pd : 0 < δ) (x : ι → ℝ) (s : Finset ℕ) (A : Finset ι)
    (B : ℕ → Finset ι) (sub : ∀ j ∈ s, B j ⊆ A) (live : ∀ j ∈ s, (B j).Nonempty)
    (close : ∀ j ∈ s, ∀ i ∈ B j, |grid δ j - x i| < δ * (B j).card) :
    s.card ≤ A.card := by
  induction s using Finset.strongInductionOn generalizing A with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨j, hj, high⟩ := s.exists_max_image (fun l => (B l).card) hs
    let T := s.filter fun l => Disjoint (B j) (B l)
    have incl : T ⊆ s := filter_subset _ _
    have miss : j ∉ T := by
      obtain ⟨i, hi⟩ := live j hj
      exact fun h => disjoint_left.mp (mem_filter.mp h).2 hi hi
    have rest : T.card ≤ (A \ B j).card := by
      refine ih T ((ssubset_iff_of_subset incl).mpr ⟨j, hj, miss⟩) _ ?_
        (fun l hl => live l (incl hl)) (fun l hl => close l (incl hl))
      exact fun l hl i hi => mem_sdiff.mpr ⟨sub l (incl hl) hi,
        fun hj' => disjoint_left.mp (mem_filter.mp hl).2 hj' hi⟩
    let U := s \ T
    have hu : U.Nonempty := ⟨j, mem_sdiff.mpr ⟨hj, miss⟩⟩
    have near (l : ℕ) (hl : l ∈ U) : |grid δ l - grid δ j| < 2 * (δ * (B j).card) := by
      obtain ⟨ls, lt⟩ := mem_sdiff.mp hl
      obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.mp
        (show ¬ Disjoint (B j) (B l) from fun hd => lt (mem_filter.mpr ⟨ls, hd⟩))
      have le : δ * (B l).card ≤ δ * (B j).card := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (high l ls)) pd.le
      have hl' := (close l ls i hi').trans_le le
      have hj' := close j hj i hi
      rw [abs_lt] at hl' hj' ⊢
      constructor <;> linarith
    have span : U.max' hu < U.min' hu + (B j).card := by
      have low := (abs_lt.mp (near _ (U.min'_mem hu))).1
      have up := (abs_lt.mp (near _ (U.max'_mem hu))).2
      unfold grid at low up
      have step : (U.max' hu : ℝ) < U.min' hu + ((B j).card : ℝ) := by
        apply lt_of_mul_lt_mul_left _ pd.le
        linarith [mul_nonneg pd.le (Nat.cast_nonneg (α := ℝ) (B j).card)]
      exact_mod_cast step
    have count := card_le_card (show U ⊆ Icc (U.min' hu) (U.max' hu) from
      fun l hl => mem_Icc.mpr ⟨min'_le _ l hl, le_max' _ l hl⟩)
    rw [Nat.card_Icc] at count
    unfold U at count span
    rw [card_sdiff_of_subset incl] at count
    rw [card_sdiff_of_subset (sub j hj)] at rest
    have := card_le_card (sub j hj)
    omega

private theorem factorial_product (pd : 0 < δ) (x : ι → ℝ) (t : ℝ) (A : Finset ι)
    (far : ∀ B ⊆ A, B.Nonempty → ∃ i ∈ B, δ * B.card ≤ |t - x i|) (B : Finset ι)
    (sub : B ⊆ A) : (B.card.factorial : ℝ) * δ^B.card ≤ ∏ i ∈ B, |t - x i| := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl | hb
    · simp
    obtain ⟨i, hi, dist⟩ := far B sub hb
    have step := ih (B.erase i) (erase_ssubset hi) ((erase_subset _ _).trans sub)
    have card : B.card = (B.erase i).card + 1 := (card_erase_add_one hi).symm
    rw [← B.prod_erase_mul (fun j => |t - x j|) hi]
    refine le_trans ?_ (mul_le_mul step dist (by positivity) (by positivity))
    rw [card, Nat.factorial_succ, pow_succ]
    push_cast
    exact le_of_eq (by ring)

/-- A single threshold works on every subfamily, including repeated values. -/
theorem threshold (pd : 0 < δ) (A : Finset ι) (x : ι → ℝ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 8 * (A.card+1 : ℝ) * δ ∧
      ∀ B ⊆ A, (B.card.factorial : ℝ) * δ^B.card ≤ ∏ i ∈ B, |t - x i| := by
  let s := range (A.card + 1)
  suffices ∃ j ∈ s, ∀ B ⊆ A, B.Nonempty → ∃ i ∈ B, δ * B.card ≤ |grid δ j - x i| by
    obtain ⟨j, hj, far⟩ := this
    refine ⟨grid δ j, by unfold grid; positivity, ?_, factorial_product pd x _ A far⟩
    have le : (j : ℝ) ≤ A.card := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    unfold grid
    rw [mul_right_comm]
    gcongr
  by_contra! bad
  choose! B sub live close using bad
  have bound := pack pd x s A B sub live close
  simp [s] at bound

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore
