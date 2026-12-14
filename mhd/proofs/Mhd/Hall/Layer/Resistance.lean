import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverse comparison on a periodic resistance chain

Index nodes in traversal order (add two on the centered Hall grid). Edge
`i` goes from node `i` to node `i + 1`. For spacing ε, edge coefficient a
and source density b, use integrated resistance r = ε/a and load f = ε b.
Testing each equation against the other potential gives a product of fluxes.
Summation by parts then charges the total resistance mismatch once and
the maximum prefix mismatch once for the variation of each flux.
-/

namespace Mhd.HallLayer.Resistance

open Finset

/-- A periodic potential `u` and incoming flux `q`. The additive constant
of the potential is immaterial because the loads have zero sum. -/
structure Solution (N : ℕ) (r f u q : ℕ → ℝ) : Prop where
  periodic : u N = u 0
  flux_periodic : q N = q 0
  divergence : ∀ i < N, q i - q (i + 1) = f i
  gradient : ∀ i < N, u (i + 1) - u i = r i * q (i + 1)

variable {N : ℕ} {r s f g u v q p : ℕ → ℝ} {δ : ℝ}

theorem Solution.sum_load (hu : Solution N r f u q) : ∑ i ∈ range N, f i = 0 := by
  calc
    _ = ∑ i ∈ range N, (q i - q (i + 1)) :=
      sum_congr rfl fun i hi ↦ (hu.divergence i (mem_range.mp hi)).symm
    _ = 0 := by rw [sum_range_sub', hu.flux_periodic, sub_self]

/-- The flux offset is the resistance-weighted mean of cumulative loads.
The resulting potential has zero value at node zero. -/
theorem exists_solution (hr : ∀ i < N, 0 < r i) (hf : ∑ i ∈ range N, f i = 0) :
    ∃ u q, Solution N r f u q ∧ u 0 = 0 := by
  let F (j : ℕ) := ∑ i ∈ range j, f i
  let c := (∑ i ∈ range N, r i * F (i + 1)) / ∑ i ∈ range N, r i
  let Q (j : ℕ) := c - F j
  let U (j : ℕ) := ∑ i ∈ range j, r i * Q (i + 1)
  refine ⟨U, Q, ⟨?_, ?_, ?_, ?_⟩, by simp [U]⟩
  · by_cases hn : N = 0
    · rw [hn]
    have hpos : 0 < ∑ i ∈ range N, r i :=
      sum_pos (fun i hi ↦ hr i (mem_range.mp hi)) ⟨0, mem_range.mpr (Nat.pos_of_ne_zero hn)⟩
    simp only [U, Q, mul_sub, sum_sub_distrib, ← sum_mul, range_zero, sum_empty]
    rw [mul_div_cancel₀ _ hpos.ne', sub_self, zero_mul, sub_self]
  · simp [Q, F, hf]
  · intro i _
    simp only [Q, F, sum_range_succ]
    ring
  · intro i _
    simp [U, sum_range_succ]

theorem Solution.sum_weighted_flux (hu : Solution N r f u q) :
    ∑ i ∈ range N, r i * q (i + 1) = 0 := by
  calc
    _ = ∑ i ∈ range N, (u (i + 1) - u i) :=
      sum_congr rfl fun i hi ↦ (hu.gradient i (mem_range.mp hi)).symm
    _ = 0 := by rw [sum_range_sub, hu.periodic, sub_self]

private theorem flux_difference (hu : Solution N r f u q) {j k : ℕ}
    (hjk : j ≤ k) (hk : k ≤ N) : |q k - q j| ≤ ∑ i ∈ range N, |f i| := by
  rw [← sum_Ico_sub q hjk]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hsub : Ico j k ⊆ range N := fun i hi ↦
    mem_range.mpr ((mem_Ico.mp hi).2.trans_le hk)
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ abs_nonneg (f i))
  intro i hi
  rw [abs_sub_comm, hu.divergence i (mem_range.mp (hsub hi))]

/-- Positive weights and zero weighted mean bound the flux by its variation. -/
theorem Solution.abs_flux_le (hu : Solution N r f u q) (hr : ∀ i < N, 0 < r i)
    (hn : 0 < N) {j : ℕ} (hj : j ≤ N) : |q j| ≤ ∑ i ∈ range N, |f i| := by
  have hpos : 0 < ∑ i ∈ range N, r i :=
    sum_pos (fun i hi ↦ hr i (mem_range.mp hi)) ⟨0, mem_range.mpr hn⟩
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = |∑ i ∈ range N, r i * (q j - q (i + 1))| := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hu.sum_weighted_flux,
        sub_zero, abs_mul, abs_of_pos hpos]
    _ ≤ _ := by
      rw [sum_mul]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
      intro i hi
      have hri := hr i (mem_range.mp hi)
      rw [abs_mul, abs_of_pos hri]
      apply mul_le_mul_of_nonneg_left _ hri.le
      rcases le_total (i + 1) j with h | h
      · exact flux_difference hu h hj
      · rw [abs_sub_comm]
        exact flux_difference hu h (mem_range.mp hi)

/-- Cross-testing two periodic solutions leaves only the coefficient difference. -/
theorem inverse_bilinear_eq (hu : Solution N r f u q) (hv : Solution N s g v p) :
    ∑ i ∈ range N, (u i * g i - f i * v i) =
      ∑ i ∈ range N, (r i - s i) * q (i + 1) * p (i + 1) := by
  let W (i : ℕ) := q i * v i - u i * p i
  have hW : W N = W 0 := by
    simp only [W, hu.periodic, hu.flux_periodic, hv.periodic, hv.flux_periodic]
  calc
    _ = ∑ i ∈ range N, ((r i - s i) * q (i + 1) * p (i + 1) +
        (W (i + 1) - W i)) := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hi' := mem_range.mp hi
      simp only [W, ← hu.divergence i hi', ← hv.divergence i hi',
        sub_eq_iff_eq_add.mp (hu.gradient i hi'), sub_eq_iff_eq_add.mp (hv.gradient i hi')]
      ring
    _ = _ := by rw [sum_add_distrib, sum_range_sub, hW, sub_self, add_zero]

private theorem summation_by_parts (hu : Solution N r f u q) (hv : Solution N s g v p)
    (D : ℕ → ℝ) (hD : D 0 = 0) (hstep : ∀ i < N, D (i + 1) = D i + (r i - s i)) :
    ∑ i ∈ range N, (u i * g i - f i * v i) =
      D N * q N * p N + ∑ i ∈ range N, D i * (f i * p i + q (i + 1) * g i) := by
  rw [inverse_bilinear_eq hu hv]
  let W (i : ℕ) := D i * q i * p i
  calc
    _ = ∑ i ∈ range N, ((W (i + 1) - W i) +
        D i * (f i * p i + q (i + 1) * g i)) := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hi' := mem_range.mp hi
      simp only [W, hstep i hi', ← hu.divergence i hi', ← hv.divergence i hi']
      ring
    _ = _ := by rw [sum_add_distrib, sum_range_sub]; simp [W, hD]

private theorem variation_le (D : ℕ → ℝ) (hd : ∀ i ≤ N, |D i| ≤ δ)
    {F G : ℝ} (hq : ∀ j ≤ N, |q j| ≤ F) (hp : ∀ j ≤ N, |p j| ≤ G) :
    |∑ i ∈ range N, D i * (f i * p i + q (i + 1) * g i)| ≤
      δ * ((∑ i ∈ range N, |f i|) * G + F * ∑ i ∈ range N, |g i|) := by
  have hd0 := (abs_nonneg _).trans (hd 0 (Nat.zero_le N))
  rw [sum_mul, mul_sum, ← sum_add_distrib, mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro i hi
  have hi' := mem_range.mp hi
  rw [abs_mul]
  refine mul_le_mul (hd i hi'.le) ((abs_add_le ..).trans ?_) (abs_nonneg _) hd0
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hp i hi'.le) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hq (i + 1) hi') (abs_nonneg _))

/-- The total mismatch is charged separately from the two variation terms. -/
theorem inverse_bilinear_le_with_total (hr : ∀ i < N, 0 < r i) (hs : ∀ i < N, 0 < s i)
    (hd : ∀ j ≤ N, |∑ i ∈ range j, (r i - s i)| ≤ δ)
    (hu : Solution N r f u q) (hv : Solution N s g v p) :
    |∑ i ∈ range N, (u i * g i - f i * v i)| ≤
      (|∑ i ∈ range N, (r i - s i)| + 2 * δ) *
        (∑ i ∈ range N, |f i|) * (∑ i ∈ range N, |g i|) := by
  by_cases hn : N = 0
  · simp [hn]
  let D (j : ℕ) := ∑ i ∈ range j, (r i - s i)
  have hq (j : ℕ) (hj : j ≤ N) := hu.abs_flux_le hr (Nat.pos_of_ne_zero hn) hj
  have hp (j : ℕ) (hj : j ≤ N) := hv.abs_flux_le hs (Nat.pos_of_ne_zero hn) hj
  rw [summation_by_parts hu hv D (by simp [D]) (fun i _ ↦ sum_range_succ _ i)]
  have hboundary : |D N * q N * p N| ≤
      |D N| * (∑ i ∈ range N, |f i|) * (∑ i ∈ range N, |g i|) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hq N le_rfl) (abs_nonneg _))
      (hp N le_rfl) (abs_nonneg _) (by positivity)
  refine (abs_add_le ..).trans ((add_le_add hboundary (variation_le D hd hq hp)).trans ?_)
  unfold D
  exact le_of_eq (by ring)

/-- Inverse bilinear discrepancy from every ordered prefix, including the total. -/
theorem inverse_bilinear_le (hr : ∀ i < N, 0 < r i) (hs : ∀ i < N, 0 < s i)
    (hd : ∀ j ≤ N, |∑ i ∈ range j, (r i - s i)| ≤ δ)
    (hu : Solution N r f u q) (hv : Solution N s g v p) :
    |∑ i ∈ range N, (u i * g i - f i * v i)| ≤
      3 * δ * (∑ i ∈ range N, |f i|) * (∑ i ∈ range N, |g i|) := by
  refine (inverse_bilinear_le_with_total hr hs hd hu hv).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (add_le_add_left (hd N le_rfl) _).trans_eq (by ring)

/-- Equal totals eliminate the endpoint contribution exactly. -/
theorem inverse_bilinear_le_of_total_eq (hr : ∀ i < N, 0 < r i) (hs : ∀ i < N, 0 < s i)
    (hd : ∀ j ≤ N, |∑ i ∈ range j, (r i - s i)| ≤ δ)
    (ht : ∑ i ∈ range N, (r i - s i) = 0)
    (hu : Solution N r f u q) (hv : Solution N s g v p) :
    |∑ i ∈ range N, (u i * g i - f i * v i)| ≤
      2 * δ * (∑ i ∈ range N, |f i|) * (∑ i ∈ range N, |g i|) := by
  simpa only [ht, abs_zero, zero_add] using inverse_bilinear_le_with_total hr hs hd hu hv

end Mhd.HallLayer.Resistance
