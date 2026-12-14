import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The shared gradient grid on a parallel pair

The two conductances are `1` and `(N - 1) / N`. A common potential drop must make both
gradient currents integer multiples of `1 / N` on the shared grid.
-/

namespace Mhd.MidpointSharedGrid

/-- Conductance of the second face when the first conductance is one. -/
noncomputable def conductance (N : ℤ) : ℝ := ((N : ℝ) - 1) / N

/-- Squared residual energy for correction currents `f₁, f₂` and a common drop `s`. -/
noncomputable def gap (c f₁ f₂ s : ℝ) : ℝ := (f₁ - s) ^ 2 + (f₂ - c * s) ^ 2 / c

/-- Both gradient currents are represented by signed words on the `1 / N` grid. -/
def OnSharedGrid (N : ℤ) (s : ℝ) : Prop :=
  ∃ a b : ℤ, s = (a : ℝ) / N ∧ conductance N * s = (b : ℝ) / N

theorem conductance_range {N : ℤ} (hN : 2 ≤ N) : 0 < conductance N ∧ conductance N < 1 := by
  have two_le : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have pos : (0 : ℝ) < N := by linarith
  exact ⟨div_pos (by linarith) pos, (div_lt_one pos).2 (by linarith)⟩

/-- The two compatible current words determine an integer drop by subtraction. -/
theorem drop_eq_word_difference {N a b : ℤ} {s : ℝ} (hN : N ≠ 0)
    (first : s = (a : ℝ) / N) (second : conductance N * s = (b : ℝ) / N) :
    s = ((a - b : ℤ) : ℝ) := by
  have nonzero : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have firstProduct := (eq_div_iff nonzero).mp first
  have secondProduct := (eq_div_iff nonzero).mp second
  rw [mul_assoc, firstProduct, conductance, div_mul_eq_mul_div] at secondProduct
  have cleared := (div_eq_iff nonzero).mp secondProduct
  have wordIdentity : N * b = (N - 1) * a := by
    exact_mod_cast (mul_comm (N : ℝ) (b : ℝ)).trans cleared.symm
  have firstWord : a = N * (a - b) := calc
    a = N * a - (N - 1) * a := by ring
    _ = N * (a - b) := by rw [← wordIdentity]; ring
  rw [first]
  apply (div_eq_iff nonzero).2
  exact_mod_cast firstWord.trans (mul_comm N (a - b))

theorem shared_grid_iff_integer {N : ℤ} {s : ℝ} (hN : N ≠ 0) :
    OnSharedGrid N s ↔ ∃ k : ℤ, s = (k : ℝ) := by
  constructor
  · rintro ⟨a, b, first, second⟩
    exact ⟨a - b, drop_eq_word_difference hN first second⟩
  · rintro ⟨k, rfl⟩
    have nonzero : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    refine ⟨N * k, (N - 1) * k, ?_, ?_⟩
    · push_cast
      exact (mul_div_cancel_left₀ _ nonzero).symm
    · push_cast
      rw [conductance, div_mul_eq_mul_div]

theorem weighted_residual_identity {c : ℝ} (hc : c ≠ 0) (x y : ℝ) :
    (1 + c) * (x ^ 2 + y ^ 2 / c) - (x + y) ^ 2 = (c * x - y) ^ 2 / c := by
  field_simp [hc]
  ring

/-- The exact lower bound from the sum of the two residual currents. -/
theorem gap_ge_of_total_one {c f₁ f₂ s : ℝ} (hc : 0 < c) (feasible : f₁ + f₂ = 1) :
    (1 - (1 + c) * s) ^ 2 / (1 + c) ≤ gap c f₁ f₂ s := by
  have residualSum : f₁ - s + (f₂ - c * s) = 1 - (1 + c) * s := by linarith
  have identity := weighted_residual_identity hc.ne' (f₁ - s) (f₂ - c * s)
  have nonneg : 0 ≤ (c * (f₁ - s) - (f₂ - c * s)) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
  rw [residualSum] at identity
  apply (div_le_iff₀ (add_pos zero_lt_one hc)).2
  rw [mul_comm (gap c f₁ f₂ s) (1 + c), gap]
  linarith only [identity, nonneg]

private theorem integer_drop_sq_ge {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (k : ℤ) :
    c ^ 2 ≤ (1 - (1 + c) * (k : ℝ)) ^ 2 := by
  have coefficient : 0 ≤ 1 + c := (add_pos zero_lt_one hc).le
  rcases le_or_gt k 0 with lower | upper
  · have k_nonpos : (k : ℝ) ≤ 0 := by exact_mod_cast lower
    have product_nonpos := mul_nonpos_of_nonneg_of_nonpos coefficient k_nonpos
    have bound : c ≤ 1 - (1 + c) * (k : ℝ) := by linarith
    exact (sq_le_sq₀ hc.le (hc.le.trans bound)).2 bound
  · have k_at_least_one : (1 : ℤ) ≤ k := by omega
    have k_ge : (1 : ℝ) ≤ k := by exact_mod_cast k_at_least_one
    have product_ge := mul_le_mul_of_nonneg_left k_ge coefficient
    have bound : c ≤ -(1 - (1 + c) * (k : ℝ)) := by linarith
    simpa only [neg_sq] using (sq_le_sq₀ hc.le (hc.le.trans bound)).2 bound

/-- Every feasible real correction paired with a shared-grid gradient has this gap floor. -/
theorem shared_grid_gap_lower_bound {N : ℤ} {f₁ f₂ s : ℝ} (hN : 2 ≤ N)
    (feasible : f₁ + f₂ = 1) (grid : OnSharedGrid N s) :
    conductance N ^ 2 / (1 + conductance N) ≤ gap (conductance N) f₁ f₂ s := by
  obtain ⟨k, rfl⟩ := (shared_grid_iff_integer (by omega)).1 grid
  obtain ⟨hc, hc₁⟩ := conductance_range hN
  exact ((div_le_div_iff_of_pos_right (add_pos zero_lt_one hc)).2
    (integer_drop_sq_ge hc hc₁.le k)).trans (gap_ge_of_total_one hc feasible)

/-- Independent half-unit correction currents and potential drop give this exact gap. -/
theorem independent_midpoint_gap {c : ℝ} (hc : 0 < c) :
    gap c (1 / 2) (1 / 2) (1 / 2) = (1 - c) ^ 2 / (4 * c) := by
  unfold gap
  field_simp [hc.ne']
  ring

/-- The independent half-unit witness has strictly smaller gap for every `N ≥ 2`. -/
theorem independent_midpoint_gap_lt_shared_floor {N : ℤ} (hN : 2 ≤ N) :
    gap (conductance N) (1 / 2) (1 / 2) (1 / 2) < conductance N ^ 2 / (1 + conductance N) := by
  let c := conductance N
  change gap c (1 / 2) (1 / 2) (1 / 2) < c ^ 2 / (1 + c)
  obtain ⟨hc, hc₁⟩ := conductance_range hN
  have two_le : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have n_pos : (0 : ℝ) < N := by linarith
  have half_le : 1 / 2 ≤ c := (le_div_iff₀ n_pos).2 (by linarith)
  have half_sq_pos : 0 < (1 / 2 : ℝ) ^ 2 := by norm_num
  have small : (1 - c) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    (sq_le_sq₀ (sub_nonneg.2 hc₁.le) (by norm_num)).2 (by linarith)
  have large : (1 / 2 : ℝ) ^ 2 ≤ c ^ 2 := (sq_le_sq₀ (by norm_num) hc.le).2 half_le
  rw [independent_midpoint_gap hc]
  calc
    (1 - c) ^ 2 / (4 * c) ≤ (1 / 2 : ℝ) ^ 2 / 2 :=
      div_le_div₀ half_sq_pos.le small (by norm_num) (by linarith)
    _ < (1 / 2 : ℝ) ^ 2 / (1 + c) :=
      div_lt_div_of_pos_left half_sq_pos (add_pos zero_lt_one hc) (by linarith)
    _ ≤ c ^ 2 / (1 + c) := div_le_div_of_nonneg_right large (add_pos zero_lt_one hc).le

/-- A unit drop and the conductance-proportional real correction attain the shared-grid floor. -/
theorem shared_grid_gap_attained {N : ℤ} (hN : 2 ≤ N) :
    ∃ f₁ f₂ s : ℝ, f₁ + f₂ = 1 ∧ OnSharedGrid N s ∧
      gap (conductance N) f₁ f₂ s = conductance N ^ 2 / (1 + conductance N) := by
  let c := conductance N
  have hc : 0 < c := (conductance_range hN).1
  have sum_ne : 1 + c ≠ 0 := (add_pos zero_lt_one hc).ne'
  have grid : OnSharedGrid N 1 := (shared_grid_iff_integer (by omega)).2 ⟨1, by norm_num⟩
  refine ⟨1 / (1 + c), c / (1 + c), 1, ?_, grid, ?_⟩
  · rw [← add_div, div_self sum_ne]
  · change gap c (1 / (1 + c)) (c / (1 + c)) 1 = c ^ 2 / (1 + c)
    unfold gap
    field_simp [hc.ne', sum_ne]
    ring

example : gap (conductance 256) (1 / 2) (1 / 2) (1 / 2) = 1 / 261120 := by
  norm_num [gap, conductance]

example : conductance 256 ^ 2 / (1 + conductance 256) = 65025 / 130816 := by
  norm_num [conductance]

/-- info: 'Mhd.MidpointSharedGrid.drop_eq_word_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms drop_eq_word_difference

/-- info: 'Mhd.MidpointSharedGrid.shared_grid_iff_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shared_grid_iff_integer

/-- info: 'Mhd.MidpointSharedGrid.shared_grid_gap_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shared_grid_gap_lower_bound

/-- info: 'Mhd.MidpointSharedGrid.independent_midpoint_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms independent_midpoint_gap

/-- info: 'Mhd.MidpointSharedGrid.independent_midpoint_gap_lt_shared_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms independent_midpoint_gap_lt_shared_floor

/-- info: 'Mhd.MidpointSharedGrid.shared_grid_gap_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shared_grid_gap_attained

end Mhd.MidpointSharedGrid
