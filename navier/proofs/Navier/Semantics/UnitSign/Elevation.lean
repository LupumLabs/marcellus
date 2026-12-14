import Navier.Semantics.UnitSign.Refutations

/-! F5: degree elevation certifies the positive family `4^k (2X - 1)^2 + 1` exactly from
degree `4^k + 1` on, exponential in the bit size `2k + 3`, while two leaves split at `1/2`
certify every member at the native degree `2`. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure

set_option autoImplicit false

noncomputable section

theorem quadratic_coeff_zero (a b c : ℝ) : (C a * X ^ 2 + C b * X + C c).coeff 0 = c := by
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num

theorem quadratic_coeff_one (a b c : ℝ) : (C a * X ^ 2 + C b * X + C c).coeff 1 = b := by
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num

theorem quadratic_coeff_two (a b c : ℝ) : (C a * X ^ 2 + C b * X + C c).coeff 2 = a := by
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num

theorem lifted_quadratic (A a b c : ℝ) :
    C A * (C a * X ^ 2 + C b * X + C c) + 1 =
      C (A * a) * X ^ 2 + C (A * b) * X + C (A * c + 1) := by
  simp only [map_mul, map_add, map_one]
  ring

theorem elevated_eq (k : ℕ) :
    C ((4 : ℝ) ^ k) * (2 * X - 1) ^ 2 + 1 =
      C (4 ^ k * 4) * X ^ 2 + C (4 ^ k * -4) * X + C (4 ^ k * 1 + 1) := by
  rw [half_square_eq, lifted_quadratic]

theorem elevated_degree (k : ℕ) : (C ((4 : ℝ) ^ k) * (2 * X - 1) ^ 2 + 1).natDegree ≤ 2 := by
  compute_degree

theorem elevated_eval (k : ℕ) (u : ℝ) :
    (C ((4 : ℝ) ^ k) * (2 * X - 1) ^ 2 + 1).eval u = 4 ^ k * (2 * u - 1) ^ 2 + 1 := by
  simp

/-- Clearing `N (N - 1)`: the sign of coefficient `j` is the sign of
`N (N - 1) + 4^k ((N - 2j)^2 - N)`. -/
theorem elevated_bernstein (k : ℕ) {N : ℕ} (hN : 2 ≤ N) (j : Fin (N + 1)) :
    bernstein N (C ((4 : ℝ) ^ k) * (2 * X - 1) ^ 2 + 1) j =
      (N * (N - 1) + 4 ^ k * ((N - 2 * j) ^ 2 - N)) / (N * (N - 1)) := by
  rw [bernstein_quadratic hN (elevated_degree k), elevated_eq, quadratic_coeff_zero,
    quadratic_coeff_one, quadratic_coeff_two]
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (N : ℝ) ≠ 0 := by linarith
  have h3 : (N : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (N * (N - 1) : ℝ) ≠ 0 := mul_ne_zero h1 h3
  rw [eq_div_iff h2]
  field_simp
  ring

theorem square_dichotomy (N j : ℕ) :
    ((N : ℝ) - 2 * j) = 0 ∨ 1 ≤ ((N : ℝ) - 2 * j) ^ 2 := by
  set z : ℤ := N - 2 * j
  have hz : ((N : ℝ) - 2 * j) = z := by simp [z]
  rw [hz]
  rcases eq_or_ne z 0 with h | h
  · left
    simp [h]
  · right
    have : (1 : ℤ) ≤ z ^ 2 := by
      rcases lt_or_gt_of_ne h with h' | h' <;> nlinarith
    exact_mod_cast this

/-- F5, exact threshold: for `N ≥ 2` the degree `N` Bernstein vector of
`4^k (2X - 1)^2 + 1` has a negative entry exactly when `N ≤ 4^k`. -/
theorem elevation_threshold (k : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    (∃ j, bernstein N (C ((4 : ℝ) ^ k) * (2 * X - 1) ^ 2 + 1) j < 0) ↔ N ≤ 4 ^ k := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hden : (0 : ℝ) < N * (N - 1) := by nlinarith
  have hA : (0 : ℝ) < 4 ^ k := by positivity
  simp_rw [elevated_bernstein k hN, div_neg_iff, not_lt.mpr hden.le, and_false, false_or,
    hden, and_true]
  constructor
  · rintro ⟨j, hj⟩
    by_contra hlt
    have hgt : (4 : ℝ) ^ k + 1 ≤ N := by
      have : 4 ^ k + 1 ≤ N := by omega
      exact_mod_cast this
    rcases square_dichotomy N j with h0 | h1
    · rw [h0] at hj
      nlinarith
    · nlinarith
  · intro hle
    have hle' : (N : ℝ) ≤ 4 ^ k := by exact_mod_cast hle
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' N
    · refine ⟨⟨m, by omega⟩, ?_⟩
      push_cast at hle' hN' ⊢
      ring_nf
      nlinarith
    · have hk : k ≠ 0 := by
        rintro rfl
        simp at hle
        omega
      have heven : 2 * m + 1 < 4 ^ k := by
        obtain ⟨t, ht⟩ : ∃ t, 4 ^ k = 2 * t := ⟨2 * 4 ^ (k - 1), by
          rw [← mul_assoc, show 2 * 2 = 4 by rfl, ← pow_succ']
          congr 1
          omega⟩
        omega
      have heven' : (2 * m + 1 : ℝ) < 4 ^ k := by exact_mod_cast heven
      refine ⟨⟨m, by omega⟩, ?_⟩
      push_cast at hN' ⊢
      have hm : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith

/-- F5 on `[0, 1]`: the checker test at elevation degree `N ≥ 2` passes exactly from
`N = 4^k + 1` on. -/
theorem elevation_passes (k : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    Passes N (C ((4 : ℝ) ^ k) * (2 * X - 1) ^ 2 + 1) 0 1 ↔ 4 ^ k < N := by
  have hdeg := (elevated_degree k).trans hN
  rw [← not_le, ← elevation_threshold k hN]
  simp only [Passes, restricted_first hdeg, restricted_last hdeg, restricted_unit,
    elevated_eval, not_exists, not_lt]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, by positivity, by positivity⟩

/-- Sufficient checks for the test at formal degree `2`. -/
theorem passes_two {p : ℝ[X]} (hp : p.natDegree ≤ 2) {low width : ℝ}
    (h0 : 0 < p.eval low) (h1 : 0 ≤ restricted 2 p low width 1)
    (h2 : 0 < p.eval (low + width)) : Passes 2 p low width := by
  refine ⟨fun k => ?_, by rwa [restricted_first hp], by rwa [restricted_last hp]⟩
  fin_cases k
  · exact (restricted_first hp low width ▸ h0).le
  · exact h1
  · exact (restricted_last hp low width ▸ h2).le

/-- The two halves of `[0, 1]`. -/
def halves : List Leaf := [⟨1, 0⟩, ⟨1, 1⟩]

theorem halves_tiling : DyadicTiling halves := by
  simp only [DyadicTiling, halves, Contiguous, Leaf.high, Leaf.low, Leaf.width]
  norm_num

/-- F5, short certificate: the two halves pass at the native degree `2`, for every `k`. -/
theorem halves_certify (k : ℕ) :
    ∀ l ∈ halves, LeafPositive 2 (C ((4 : ℝ) ^ k) * (2 * X - 1) ^ 2 + 1) l := by
  have hA : (0 : ℝ) < 4 ^ k := by positivity
  intro l hl
  simp only [halves, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;>
  · refine passes_two (elevated_degree k) (by rw [elevated_eval]; positivity) ?_
      (by rw [elevated_eval]; positivity)
    rw [restricted_middle, elevated_eq, quadratic_coeff_zero, quadratic_coeff_one,
      quadratic_coeff_two]
    simp only [Leaf.low, Leaf.width]
    norm_num
    nlinarith

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.elevation_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.elevation_threshold

/-- info: 'Navier.Semantics.UnitSign.elevation_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.elevation_passes

/-- info: 'Navier.Semantics.UnitSign.halves_tiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.halves_tiling

/-- info: 'Navier.Semantics.UnitSign.halves_certify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.halves_certify
