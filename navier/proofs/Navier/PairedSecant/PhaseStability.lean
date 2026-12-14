import Navier.PairedSecant.FluxSecant

/-! Primitive accuracy alone can miss an order-one shift in a critical-scale phase. -/

namespace Navier.PairedSecant.PhaseStability

open FluxSecant

noncomputable section

def spacing (blocks : ℕ) : ℝ := ((8 * (blocks + 1) : ℕ) : ℝ)⁻¹

def flat (h : ℝ) (i : ℕ) : ℝ := (i : ℝ) * h

def oscillating (h : ℝ) (i : ℕ) : ℝ :=
  flat h i + if i % 2 = 0 then 0 else h ^ 2 / 2

theorem spacing_pos (blocks : ℕ) : 0 < spacing blocks := by
  unfold spacing
  positivity

theorem spacing_le (blocks : ℕ) : spacing blocks ≤ 1 / 8 := by
  have width : (8 : ℝ) ≤ ((8 * (blocks + 1) : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) blocks]
  simpa [spacing, one_div] using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) width)

theorem abs_primitive_difference_le (h : ℝ) (i : ℕ) :
    |oscillating h i - flat h i| ≤ h ^ 2 / 2 := by
  unfold oscillating
  rw [add_sub_cancel_left]
  split_ifs
  · simpa only [abs_zero] using (by positivity : 0 ≤ h ^ 2 / 2)
  · rw [abs_of_nonneg (by positivity)]

theorem endpoints (blocks : ℕ) :
    let h := spacing blocks
    let width := 8 * (blocks + 1)
    flat h 0 = 0 ∧ flat h width = 1 ∧ oscillating h 0 = 0 ∧ oscillating h width = 1 := by
  have width_ne : ((8 * (blocks + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  have even : (8 * (blocks + 1)) % 2 = 0 := by omega
  have flat_last : flat (spacing blocks) (8 * (blocks + 1)) = 1 := mul_inv_cancel₀ width_ne
  simp [flat_last, oscillating, even, show flat (spacing blocks) 0 = 0 by simp [flat]]

private theorem alternating_density (h : ℝ) (h_ne : h ≠ 0) (i : ℕ) :
    (oscillating h (i + 1) - oscillating h i) / h =
      if i % 2 = 0 then 1 + h / 2 else 1 - h / 2 := by
  have next_even : (i + 1) % 2 = 0 ↔ i % 2 ≠ 0 := by omega
  simp only [oscillating, flat, Nat.cast_add, Nat.cast_one, next_even]
  by_cases even : i % 2 = 0
  · simp only [if_neg (not_not_intro even), if_pos even]
    field_simp [h_ne]
    ring
  · simp only [if_pos even, if_neg even]
    field_simp [h_ne]
    ring

/-- The perturbation gives positive cell averages inside the comparison tube. -/
theorem densities_in_tube (blocks i : ℕ) :
    let h := spacing blocks
    let density := (oscillating h (i + 1) - oscillating h i) / h
    0 < density ∧ |density - 1| ≤ 1 / 16 := by
  dsimp only
  rw [alternating_density _ (spacing_pos blocks).ne']
  have hpos := spacing_pos blocks
  have hbound := spacing_le blocks
  split_ifs <;> refine ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

def midpointFace (blocks : ℕ) : Face where
  position := 1 / 2
  leftWidth := spacing blocks
  rightWidth := spacing blocks
  position_nonneg := by norm_num
  position_le_one := by norm_num
  leftWidth_pos := spacing_pos blocks
  rightWidth_pos := spacing_pos blocks

def midpointStencil (nodes : ℕ → ℝ) (blocks : ℕ) : Stencil :=
  ⟨nodes (4 * blocks + 3), nodes (4 * blocks + 4), nodes (4 * blocks + 5)⟩

theorem midpoint_geometry (blocks : ℕ) :
    flat (spacing blocks) (4 * blocks + 4) = (midpointFace blocks).position := by
  have width_ne : ((8 * (blocks + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  unfold flat spacing midpointFace
  dsimp only
  field_simp [width_ne]
  push_cast
  ring

private theorem flat_density (h : ℝ) (h_ne : h ≠ 0) (i : ℕ) :
    (flat h (i + 1) - flat h i) / h = 1 := by
  unfold flat
  rw [Nat.cast_add, Nat.cast_one]
  field_simp [h_ne]
  ring

/-- On every `8 (blocks + 1)` grid the midpoint flux responds at scale `h`
to a mass-preserving primitive perturbation of size at most `h² / 2`. -/
theorem midpoint_flux_difference (blocks : ℕ) :
    let h := spacing blocks
    let face := midpointFace blocks
    flux face (1 / 20) (midpointStencil (oscillating h) blocks) -
      flux face (1 / 20) (midpointStencil (flat h) blocks) = h ^ 2 / 640 - h / 80 := by
  dsimp only
  have h_ne := (spacing_pos blocks).ne'
  have left_odd : (4 * blocks + 3) % 2 ≠ 0 := by omega
  have center_even : (4 * blocks + 4) % 2 = 0 := by omega
  have left_eq : 4 * blocks + 3 + 1 = 4 * blocks + 4 := by omega
  have right_eq : 4 * blocks + 4 + 1 = 4 * blocks + 5 := by omega
  unfold flux leftDensity rightDensity
  dsimp only [midpointFace, midpointStencil]
  rw [← left_eq, alternating_density _ h_ne, flat_density _ h_ne,
    left_eq, ← right_eq, alternating_density _ h_ne, flat_density _ h_ne]
  simp only [if_neg left_odd, if_pos center_even]
  unfold numericalFlux shape
  ring

def midpointRatioShift (blocks : ℕ) (quantum : ℝ) : ℝ :=
  let h := spacing blocks
  let face := midpointFace blocks
  (flux face (1 / 20) (midpointStencil (oscillating h) blocks) -
    flux face (1 / 20) (midpointStencil (flat h) blocks)) / quantum

/-- The unwrapped flux ratios separate even below critical quantum. -/
theorem midpoint_ratio_separation (blocks : ℕ) {quantum : ℝ}
    (quantum_pos : 0 < quantum) (quantum_le : quantum ≤ spacing blocks / 4) :
    (63 / 1280 : ℝ) ≤ |midpointRatioShift blocks quantum| := by
  rw [midpointRatioShift, midpoint_flux_difference]
  have hpos := spacing_pos blocks
  have hsquare := mul_le_mul_of_nonneg_left (spacing_le blocks) hpos.le
  have flux_nonpos : spacing blocks ^ 2 / 640 - spacing blocks / 80 ≤ 0 := by
    nlinarith only [hsquare, hpos]
  rw [abs_div, abs_of_pos quantum_pos, abs_of_nonpos flux_nonpos]
  apply (le_div_iff₀ quantum_pos).2
  nlinarith only [hsquare, hpos, quantum_le]

/-- The distance modulo two is bounded below in the critical quantum range.
The two local states live on the uniform mesh. Reachability from the benchmark
initial polynomial is separate. -/
theorem critical_midpoint_phase_separation (blocks : ℕ) {quantum : ℝ}
    (quantum_ge : spacing blocks / 8 ≤ quantum) (quantum_le : quantum ≤ spacing blocks / 4)
    (turns : ℤ) :
    (63 / 1280 : ℝ) ≤ |midpointRatioShift blocks quantum - 2 * (turns : ℝ)| := by
  have hpos := spacing_pos blocks
  have quantum_pos : 0 < quantum := by linarith only [hpos, quantum_ge]
  by_cases zero : turns = 0
  · simpa [zero] using midpoint_ratio_separation blocks quantum_pos quantum_le
  have hsquare := mul_le_mul_of_nonneg_left (spacing_le blocks) hpos.le
  have small : |midpointRatioShift blocks quantum| ≤ 1 / 10 := by
    rw [midpointRatioShift, midpoint_flux_difference, abs_div, abs_of_pos quantum_pos]
    apply (div_le_iff₀ quantum_pos).2
    apply abs_le.mpr
    constructor
    · nlinarith only [quantum_ge, sq_nonneg (spacing blocks)]
    · nlinarith only [quantum_ge, hsquare, hpos]
  obtain ⟨lower, upper⟩ := abs_le.mp small
  rcases (show turns ≤ -1 ∨ 1 ≤ turns by omega) with negative | positive
  · have turn_le : (turns : ℝ) ≤ -1 := by exact_mod_cast negative
    rw [abs_of_nonneg (by linarith only [lower, turn_le])]
    linarith only [lower, turn_le]
  · have turn_ge : 1 ≤ (turns : ℝ) := by exact_mod_cast positive
    rw [abs_of_nonpos (by linarith only [upper, turn_ge])]
    linarith only [upper, turn_ge]

/-- At a finer quantum, a nonzero ratio shift can be a whole number of periods. -/
theorem fine_quantum_alias : |midpointRatioShift 3 (1 / 262144) - 2 * ((-51 : ℤ) : ℝ)| = 0 := by
  rw [midpointRatioShift, midpoint_flux_difference]
  norm_num [spacing]

end

end Navier.PairedSecant.PhaseStability

/-- info: 'Navier.PairedSecant.PhaseStability.critical_midpoint_phase_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PairedSecant.PhaseStability.critical_midpoint_phase_separation
