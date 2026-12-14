import Navier.Stokes3Analytic.Observation.HeatRowSigned

/-! Finite heat bins for the normal defect cost. The cell average uses the
mode's radius lower bound. Only the terminal lag uses the bin's radius. -/

namespace Navier.Stokes3Analytic.Observation.HeatRowDefect

open HeatRowReference HeatSigned Reference Reference.Supplier

/-- Lowering the average's nonnegative argument and raising the width give an
outward bound on the cell factor. -/
theorem cellFactor_le_of_enclosure {c h hHi x A : ℝ} (width : 0 ≤ h) (width_upper : h ≤ hHi)
    (x_nonneg : 0 ≤ x) (x_lower : x ≤ c * h) (average_upper : (1 + x / 2) / (1 + x) ≤ A) :
    HeatDefect.cellFactor c h ≤ hHi * A := by
  have ch_nonneg := x_nonneg.trans x_lower
  have denom_pos : 0 < 1 + c * h := by linarith
  have x_pos : 0 < 1 + x := by linarith
  have average : (1 + c * h / 2) / (1 + c * h) ≤ (1 + x / 2) / (1 + x) := by
    apply (div_le_div_iff₀ denom_pos x_pos).mpr
    nlinarith only [x_lower]
  have nonneg : 0 ≤ (1 + c * h / 2) / (1 + c * h) :=
    div_nonneg (by linarith) denom_pos.le
  unfold HeatDefect.cellFactor
  exact mul_le_mul width_upper (average.trans average_upper) nonneg (width.trans width_upper)

/-- Two independent lower radii can supply the same physical mode's average
and terminal decay. If the bin radius exceeds the mode's average radius, use
their maximum as the radius in `cellCost`. -/
theorem frequency_bounds_of_bin {nu h lag q qMode qBin x a E : ℝ} (viscosity : 0 ≤ nu)
    (width : 0 ≤ h) (time : 0 ≤ lag) (mode_nonneg : 0 ≤ qMode) (bin_nonneg : 0 ≤ qBin)
    (mode_lower : qMode ≤ q) (bin_lower : qBin ≤ q)
    (x_lower : x ≤ nu * qMode ^ 2 * h) (a_lower : a ≤ nu * lag)
    (decay : Real.exp (-(a * qBin ^ 2)) ≤ E) :
    let lo := max qMode qBin
    (0 ≤ lo ∧ lo ≤ q) ∧ x ≤ nu * lo ^ 2 * h ∧ Real.exp (-(nu * lo ^ 2 * lag)) ≤ E := by
  dsimp only
  have hm := le_max_left qMode qBin
  have hb := le_max_right qMode qBin
  refine ⟨⟨mode_nonneg.trans hm, max_le mode_lower bin_lower⟩, ?_, ?_⟩
  · exact x_lower.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ mode_nonneg hm 2) viscosity) width)
  · refine (Real.exp_le_exp.mpr (neg_le_neg ?_)).trans decay
    calc
      a * qBin ^ 2 ≤ (nu * lag) * qBin ^ 2 := mul_le_mul_of_nonneg_right a_lower (sq_nonneg _)
      _ ≤ (nu * lag) * max qMode qBin ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bin_nonneg hb 2) (mul_nonneg viscosity time)
      _ = _ := by ring

/-- Grouping the positive-mode cost by bin preserves its sum, including the
factor two for the signed catalogue. -/
theorem sum_eq_bins {N B : ℕ} (bin : Mode → Fin B) (cost : Mode → ℝ) (decay : Fin B → ℝ) :
    2 * (∑ m ∈ rawModes (2 * N), cost m * decay (bin m)) =
      ∑ b : Fin B, 2 * (∑ m ∈ (rawModes (2 * N)).filter (fun m => bin m = b), cost m) * decay b := by
  rw [← Finset.sum_fiberwise (rawModes (2 * N)) bin (fun m => cost m * decay (bin m)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [(Finset.mem_filter.mp hm).2]

/-- A finite-bin sum supplies the signed `cellCost` comparison from rounded
average arguments, an upper width and outward per-bin totals. The separate
frequency and decay premises come from `frequency_bounds_of_bin`. -/
theorem cellCost_le_of_bins {K : IntMatrix} {N B : ℕ} (determinant : K.det ≠ 0)
    {nu h hHi : ℝ} (bin : Mode → Fin B) (lo W amplitude x average : Mode → ℝ) (decay total : Fin B → ℝ)
    (width : 0 ≤ h) (width_upper : h ≤ hHi)
    (row_nonneg : ∀ m ∈ rawModes (2 * N), 0 ≤ W m)
    (amplitude_nonneg : ∀ m ∈ rawModes (2 * N), 0 ≤ amplitude m)
    (decay_nonneg : ∀ b, 0 ≤ decay b)
    (x_lower : ∀ m ∈ rawModes (2 * N), 0 ≤ x m ∧ x m ≤ nu * lo m ^ 2 * h)
    (average_upper : ∀ m ∈ rawModes (2 * N), (1 + x m / 2) / (1 + x m) ≤ average m)
    (totals : ∀ b, (∑ m ∈ (rawModes (2 * N)).filter (fun m => bin m = b),
      amplitude m * (W m * (hHi * average m))) ≤ total b) :
    let reflect := mirror K (2 * N)
    cellCost K N nu h (reflect lo) (reflect W) (reflect amplitude) (reflect (fun m => decay (bin m))) ≤
      ∑ b : Fin B, 2 * total b * decay b := by
  dsimp only
  rw [HeatRowSigned.cell_cost_eq_twice determinant]
  calc
    _ ≤ 2 * ∑ m ∈ rawModes (2 * N), (amplitude m * (W m * (hHi * average m))) * decay (bin m) := by
      apply mul_le_mul_of_nonneg_left _ zero_le_two
      refine Finset.sum_le_sum fun m hm => ?_
      calc
        _ = (amplitude m * (W m * HeatDefect.cellFactor (nu * lo m ^ 2) h)) * decay (bin m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (cellFactor_le_of_enclosure width width_upper
            (x_lower m hm).1 (x_lower m hm).2 (average_upper m hm)) (row_nonneg m hm))
          (amplitude_nonneg m hm)) (decay_nonneg (bin m))
    _ = ∑ b : Fin B, 2 * (∑ m ∈ (rawModes (2 * N)).filter (fun m => bin m = b),
          amplitude m * (W m * (hHi * average m))) * decay b := sum_eq_bins bin _ decay
    _ ≤ _ := Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (totals b) zero_le_two) (decay_nonneg b)

end Navier.Stokes3Analytic.Observation.HeatRowDefect

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRowDefect.cellFactor_le_of_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRowDefect.cellFactor_le_of_enclosure

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRowDefect.frequency_bounds_of_bin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRowDefect.frequency_bounds_of_bin

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRowDefect.sum_eq_bins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRowDefect.sum_eq_bins

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRowDefect.cellCost_le_of_bins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRowDefect.cellCost_le_of_bins
