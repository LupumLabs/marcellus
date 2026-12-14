import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! Diagonal remainder for the factored mixed-boundary heat moment. -/

namespace Navier.Semantics.DriftAffineSpectralTail

open Filter Finset
open scoped Topology

set_option autoImplicit false

theorem age_parameter_le {s : ℝ} (age : 1 / 20 ≤ s) :
    Real.exp (-(Real.pi ^ 2 * s / 4)) ≤ 9 / 10 := by
  have square : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have exponent : (9 : ℝ) / 80 ≤ Real.pi ^ 2 * s / 4 := by
    nlinarith [mul_le_mul_of_nonneg_right square (show 0 ≤ s by linarith)]
  have growth : (10 : ℝ) / 9 ≤ Real.exp (Real.pi ^ 2 * s / 4) := by
    linarith [Real.add_one_le_exp (Real.pi ^ 2 * s / 4)]
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 9 / 10)]
  norm_num at growth ⊢
  exact growth

theorem spectral_parameter_le {w : ℝ} (nonneg : 0 ≤ w) (upper : w ≤ 9 / 10) :
    w ^ 8 ≤ 9 / 20 :=
  (pow_le_pow_left₀ nonneg upper _).trans (by norm_num)

private theorem diagonal_term_le {z : ℝ} (nonneg : 0 ≤ z) (upper : z ≤ 9 / 20) (n : ℕ) :
    z ^ ((n + 4) * (n + 5)) ≤ (9 / 20 : ℝ) ^ 20 * ((9 / 20 : ℝ) ^ 10) ^ n := by
  calc
    z ^ ((n + 4) * (n + 5)) ≤ (9 / 20 : ℝ) ^ ((n + 4) * (n + 5)) :=
      pow_le_pow_left₀ nonneg upper _
    _ ≤ (9 / 20 : ℝ) ^ (20 + 10 * n) := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      nlinarith [show n * n ≥ n by exact Nat.le_mul_self n]
    _ = _ := by rw [pow_add, pow_mul]

theorem diagonal_tail_lt {z : ℝ} (nonneg : 0 ≤ z) (upper : z ≤ 9 / 20) (count : ℕ) :
    ∑ n ∈ range count, z ^ ((n + 4) * (n + 5)) < 1 / 5000000 := by
  let r : ℝ := (9 / 20 : ℝ) ^ 10
  have geo : HasSum (fun n : ℕ => (9 / 20 : ℝ) ^ 20 * r ^ n)
      ((9 / 20 : ℝ) ^ 20 * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one (show 0 ≤ r by norm_num [r])
      (show r < 1 by norm_num [r])).mul_left _
  calc
    _ ≤ ∑ n ∈ range count, (9 / 20 : ℝ) ^ 20 * r ^ n :=
      sum_le_sum fun n _ => diagonal_term_le nonneg upper n
    _ ≤ (9 / 20 : ℝ) ^ 20 * (1 - r)⁻¹ :=
      sum_le_hasSum _ (fun _ _ => by positivity) geo
    _ < _ := by norm_num [r]

/-- Bound the omitted square by its diagonal when the omitted off-diagonals are nonpositive. -/
theorem rectangle_le_of_diagonal {f : ℕ × ℕ → ℝ} {z : ℝ}
    (nonneg : 0 ≤ z) (upper : z ≤ 9 / 20) (count : ℕ)
    (off : ∀ m n, m ≠ n → f (m, n) ≤ 0)
    (diag : ∀ n, f (n, n) ≤ z ^ (n * (n + 1))) :
    (∑ i ∈ (range (4 + count) ×ˢ range (4 + count)), f i) ≤
      (∑ i ∈ (range 4 ×ˢ range 4), f i) + 1 / 5000000 := by
  let whole := range (4 + count) ×ˢ range (4 + count)
  let retained := range 4 ×ˢ range 4
  have inside : retained ⊆ whole := fun i h => by
    simp only [retained, whole, mem_product, mem_range] at h ⊢
    exact ⟨by omega, by omega⟩
  have omitted :
      (∑ i ∈ whole \ retained, f i) ≤ ∑ n ∈ range count, z ^ ((n + 4) * (n + 5)) := by
    let g : ℕ × ℕ → ℝ := fun i => if i.1 = i.2 then z ^ (i.1 * (i.1 + 1)) else 0
    have reduced : (∑ i ∈ whole \ retained, g i) =
        ∑ n ∈ range count, z ^ ((n + 4) * (n + 5)) := by
      rw [← sum_filter]
      refine sum_bij (fun i _ => i.1 - 4) ?_ ?_ ?_ ?_
      · rintro ⟨m, n⟩ h
        simp only [mem_filter, Finset.mem_sdiff, mem_product, mem_range, whole, retained] at h ⊢
        omega
      · rintro ⟨m, n⟩ h ⟨m', n'⟩ h' equal
        simp only [mem_filter, Finset.mem_sdiff, mem_product, mem_range, whole, retained] at h h'
        exact Prod.ext (by omega) (by omega)
      · intro n hn
        rw [mem_range] at hn
        refine ⟨(n + 4, n + 4), ?_, by simp⟩
        simp [whole, retained, show n + 4 < 4 + count by omega]
      · rintro ⟨m, n⟩ h
        simp only [mem_filter, Finset.mem_sdiff, mem_product, mem_range, whole, retained] at h
        have base : m - 4 + 4 = m := by omega
        change z ^ (m * (m + 1)) = z ^ ((m - 4 + 4) * (m - 4 + 5))
        rw [show m - 4 + 5 = m + 1 by omega, base]
    rw [← reduced]
    apply sum_le_sum
    rintro ⟨m, n⟩ _
    by_cases h : m = n
    · subst n
      simpa [g] using diag m
    · simpa [g, h] using off m n h
  change ∑ i ∈ whole, f i ≤ (∑ i ∈ retained, f i) + _
  rw [← sum_sdiff inside]
  rw [add_comm (∑ i ∈ retained, f i)]
  exact add_le_add_left (omitted.trans (diagonal_tail_lt nonneg upper count).le) _

end Navier.Semantics.DriftAffineSpectralTail

/-- info: 'Navier.Semantics.DriftAffineSpectralTail.rectangle_le_of_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineSpectralTail.rectangle_le_of_diagonal

/-- info: 'Navier.Semantics.DriftAffineSpectralTail.age_parameter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineSpectralTail.age_parameter_le

/-- info: 'Navier.Semantics.DriftAffineSpectralTail.diagonal_tail_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineSpectralTail.diagonal_tail_lt
