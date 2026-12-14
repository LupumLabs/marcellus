import Navier.Stokes3Analytic.Observation.HeatRow

/-! Finite box bins and the analytic complement for the heat-damped normal row. -/

namespace Navier.Stokes3Analytic.Observation.HeatRowBins

open Bilinear Mild Trace

private theorem heat_le_of_lower {nu lag lo : ℝ} {L : Lengths} {l : Mode}
    (viscosity : 0 ≤ nu) (time : 0 ≤ lag) (nonneg : 0 ≤ lo) (lower : lo ≤ ‖kappa L l‖) :
    heat nu lag L l ≤ Real.exp (-(nu * lag * lo ^ 2)) := by
  rw [heat, Real.exp_le_exp, neg_le_neg_iff, mul_right_comm nu _ lag]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg lower 2) (mul_nonneg viscosity time)

private theorem pow_le_cutoff_weight {ρ K : ℝ} {L : Lengths} {l : Mode} {p : ℕ}
    (order : p ≤ 1) (radius : 0 < ρ) (large : 1 / ρ ≤ K) (outside : K < ‖kappa L l‖) :
    ‖kappa L l‖ ^ p ≤ K ^ p * Real.exp (-(ρ * K)) * weight ρ L l := by
  interval_cases p
  · simpa only [pow_zero, one_mul] using one_le_exp_mul_weight radius.le L outside
  · simpa only [pow_one, weight] using le_mul_exp radius large outside.le

/-- An unweighted normal row bound beyond the physical cutoff. The support radius
and first moment may be supplied by outward bounds for the terminal reference. -/
theorem normal_row_le_cutoff {L : Lengths} {v : Coeff} {nu K Mv Hv : ℝ} (P : Patch)
    (viscosity : 0 ≤ nu) (finite_v : InX 0 L v) (moment_v : InH 0 L v)
    (support : ∀ m, v m ≠ 0 → ‖kappa L m‖ ≤ Mv) (moment_upper : H 0 L v ≤ Hv)
    (cutoff : Mv < K) {l : Mode} (outside : K < ‖kappa L l‖) :
    ‖leray L l (row nu L P v P.axis l)‖ ≤
      4 * nu * √(P.span 0 ^ 2 + P.span 1 ^ 2) + 2 * P.area * Hv / (K - Mv) := by
  rw [row, leray_add]
  refine (norm_add_le _ _).trans (add_le_add (norm_leray_rowVisc_normal_le L P l viscosity) ?_)
  have area : 0 ≤ 2 * P.area := mul_nonneg zero_le_two P.area_nonneg
  calc
    _ ≤ 2 * P.area * H 0 L v / (‖kappa L l‖ - Mv) :=
      norm_leray_rowPress_le L P finite_v moment_v support P.axis (cutoff.trans outside)
    _ ≤ 2 * P.area * H 0 L v / (K - Mv) :=
      div_le_div_of_nonneg_left (mul_nonneg area (H_nonneg 0 L v))
        (sub_pos.mpr cutoff) (sub_le_sub_right outside.le Mv)
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left moment_upper area)
      (sub_nonneg.mpr cutoff.le)

/-- An outward bound on every bin and on the complement supplies the full-lattice
multiplier. Use `p = 0` for the plain row and `p = 1` for its first moment. In a
bin, `W` already includes the inverse analytic weight and the power of the
physical frequency. `E` encloses the heat factor at the bin's lower radius. -/
theorem multiplierBound_of_bins {Λ : AddSubgroup Mode} {L : Lengths} {a : Coeff}
    {ρ nu lag K Ctail M : ℝ} {p B : ℕ} (N : Fin 3 → ℕ) (bin : Mode → Fin B)
    {lo W E : Fin B → ℝ} (order : p ≤ 1) (radius : 0 < ρ) (viscosity : 0 ≤ nu)
    (time : 0 ≤ lag) (large : 1 ≤ ρ * K)
    (box_cutoff : ∀ i, K * L.L i < 2 * (157 / 50) * ((N i : ℝ) + 1))
    (lo_nonneg : ∀ b, 0 ≤ lo b)
    (lo_le : ∀ l ∈ Λ, l ≠ 0 → InBox N l → lo (bin l) ≤ ‖kappa L l‖)
    (box : ∀ l ∈ Λ, l ≠ 0 → InBox N l →
      ‖leray L l (a l)‖ * ‖kappa L l‖ ^ p ≤ W (bin l) * weight ρ L l)
    (decay : ∀ b, Real.exp (-(nu * lag * lo b ^ 2)) ≤ E b)
    (bin_upper : ∀ b, W b * E b ≤ M)
    (tail_nonneg : 0 ≤ Ctail)
    (tail : ∀ l ∈ Λ, l ≠ 0 → K < ‖kappa L l‖ → ‖leray L l (a l)‖ ≤ Ctail)
    (tail_upper : Ctail * K ^ p * Real.exp (-(ρ * K) - nu * lag * K ^ 2) ≤ M) :
    0 ≤ M ∧ HeatRow.MultiplierBound Λ L a ρ nu lag p M := by
  have large' : 1 / ρ ≤ K := (div_le_iff₀ radius).mpr (by simpa only [mul_comm K ρ] using large)
  have K_nonneg : 0 ≤ K := (div_nonneg zero_le_one radius.le).trans large'
  refine ⟨(mul_nonneg (mul_nonneg tail_nonneg (pow_nonneg K_nonneg p)) (Real.exp_nonneg _)).trans
    tail_upper, ?_⟩
  intro l member nonzero
  by_cases inside : InBox N l
  · have weighted := box l member nonzero inside
    have bin_nonneg : 0 ≤ W (bin l) * weight ρ L l :=
      (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) p)).trans weighted
    have damped := (heat_le_of_lower viscosity time (lo_nonneg _) (lo_le l member nonzero inside)).trans
      (decay (bin l))
    calc
      _ ≤ (W (bin l) * weight ρ L l) * E (bin l) :=
        mul_le_mul weighted damped (heat_pos _ _ _ _).le bin_nonneg
      _ = (W (bin l) * E (bin l)) * weight ρ L l := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (bin_upper _) (weight_pos ρ L l).le
  · have outside := cutoff_lt_of_not_inBox box_cutoff inside
    have power := pow_le_cutoff_weight order radius large' outside
    have damped := heat_le_of_lower viscosity time K_nonneg outside.le
    have first := mul_le_mul (tail l member nonzero outside) power
      (pow_nonneg (norm_nonneg _) p) tail_nonneg
    calc
      _ ≤ (Ctail * (K ^ p * Real.exp (-(ρ * K)) * weight ρ L l)) * Real.exp (-(nu * lag * K ^ 2)) :=
        mul_le_mul first damped (heat_pos _ _ _ _).le
          (mul_nonneg tail_nonneg (mul_nonneg (mul_nonneg (pow_nonneg K_nonneg p) (Real.exp_nonneg _))
            (weight_pos ρ L l).le))
      _ = (Ctail * K ^ p * Real.exp (-(ρ * K) - nu * lag * K ^ 2)) * weight ρ L l := by
        rw [sub_eq_add_neg (-(ρ * K)), Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right tail_upper (weight_pos ρ L l).le

end Navier.Stokes3Analytic.Observation.HeatRowBins

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRowBins.normal_row_le_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRowBins.normal_row_le_cutoff

/-- info: 'Navier.Stokes3Analytic.Observation.HeatRowBins.multiplierBound_of_bins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatRowBins.multiplierBound_of_bins
