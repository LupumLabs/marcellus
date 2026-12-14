import Navier.Stokes3Analytic.Observation.SharpNormal
import Navier.Stokes3Analytic.Reference.FinitePath

/-! Full-lattice coverage for the sharp projected normal row of a core and a correction. -/

namespace Navier.Stokes3Analytic.Observation.SharpNormal

open Bilinear Trace Reference.FinitePath

set_option autoImplicit false

private theorem rowPress_add {L : Lengths} (P : Patch) {U δ : Coeff}
    (core : InX 0 L U) (correction : InX 0 L δ) (j : Mode) :
    rowPress L P (U + δ) P.axis j = rowPress L P U P.axis j + rowPress L P δ P.axis j := by
  have dot_add (m : Mode) :
      dot L (m + j) ((U + δ) m) = dot L (m + j) (U m) + dot L (m + j) (δ m) := by
    simp only [dot, Pi.add_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  rw [rowPress, rowPress, rowPress, ← smul_add,
    ← (rowPress_summable L P core j).tsum_add (rowPress_summable L P correction j)]
  congr 1
  exact tsum_congr fun m => by rw [dot_add, mul_add, add_div, add_smul]

private theorem correction_le {L : Lengths} (P : Patch) {δ : Coeff}
    (correction : InX 0 L δ) (j : Mode) :
    ‖leray L j (rowPress L P δ P.axis j)‖ ≤ 2 * P.area * normRho 0 L δ :=
  (norm_leray_le L j _).trans (norm_rowPress_le L P correction P.axis j)

/-- The exact projected row on a finite core. At a shifted zero output the quotient is zero. -/
theorem projected_row_eq_sum {nu : ℝ} {L : Lengths} (P : Patch) {S : Finset Mode} {U : Coeff}
    (core : OnCarrier S U) (j : Mode) :
    leray L j (row nu L P U P.axis j) =
      (2 * P.sign * patchIntegral L P j * (Complex.I * nu) * (kappa L j P.axis : ℂ)) •
        leray L j (EuclideanSpace.single P.axis 1) +
      (2 * P.sign) • ∑ m ∈ S, if m + j = 0 then 0 else
        (patchIntegral L P (m + j) * dot L (m + j) (U m) /
          ((‖kappa L (m + j)‖ ^ 2 : ℝ) : ℂ)) • leray L j (kappaC L m) := by
  rw [projected_row_eq P (inX core 0 L) j]
  congr 2
  rw [tsum_eq_sum (s := S) (fun m hm => by simp [core m hm, dot])]
  exact Finset.sum_congr rfl fun m _ => by
    by_cases zero : m + j = 0
    · simp [zero, kappa_zero]
    · simp [zero]

/-- A correction to the reference changes only the pressure row, with a uniform unweighted
allowance. The viscous and core-pressure contributions retain their common projection. -/
theorem projected_row_le_with_correction {nu : ℝ} {L : Lengths} (P : Patch) {U δ : Coeff}
    (core : InX 0 L U) (correction : InX 0 L δ) (j : Mode) :
    ‖leray L j (row nu L P (U + δ) P.axis j)‖ ≤
      ‖leray L j (row nu L P U P.axis j)‖ + 2 * P.area * normRho 0 L δ := by
  have split : row nu L P (U + δ) P.axis j = row nu L P U P.axis j + rowPress L P δ P.axis j := by
    rw [row, row, rowPress_add P core correction, add_assoc]
  rw [split, leray_add]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (correction_le P correction j))

/-- Complete high-input allowance for the already projected mixed pressure row.
Here `H 0 L U` is the first unweighted Fourier moment of the finite core. -/
theorem mixed_pressure_far {L : Lengths} {F K : ℝ} (P : Patch) {S : Finset Mode} {U δ : Coeff}
    (core : OnCarrier S U) (correction : InX 0 L δ) (wave_bound : ∀ m ∈ S, ‖kappa L m‖ ≤ K)
    (cutoff : K < F) {j : Mode} (outside : F < ‖kappa L j‖) :
    ‖leray L j (rowPress L P (U + δ) P.axis j)‖ ≤
      2 * P.area * normRho 0 L δ + 2 * P.area * H 0 L U / (F - K) := by
  have support (m : Mode) (nonzero : U m ≠ 0) : ‖kappa L m‖ ≤ K :=
    wave_bound m (by
      by_contra off_carrier
      exact nonzero (core m off_carrier))
  have finite_core := inX core 0 L
  have core_le := norm_leray_rowPress_le L P finite_core (inH core 0 L) support P.axis
    (cutoff.trans outside)
  have gap_le :
      2 * P.area * H 0 L U / (‖kappa L j‖ - K) ≤ 2 * P.area * H 0 L U / (F - K) :=
    div_le_div_of_nonneg_left (by positivity [P.area_nonneg, H_nonneg 0 L U])
      (sub_pos.mpr cutoff) (sub_le_sub_right outside.le K)
  rw [rowPress_add P finite_core correction, leray_add, add_comm]
  exact (norm_add_le _ _).trans (add_le_add (correction_le P correction j) (core_le.trans gap_le))

/-- Join a near bound for the exact core row and a far viscous bound at one physical cutoff.
The result is the pointwise hypothesis of `physical_normal_error_le` for the original reference
`U + δ`. The cutoff boundary belongs to the near side. -/
theorem projected_le_of_near_far {nu F K N C D : ℝ} {L : Lengths} {Λ : AddSubgroup Mode}
    (P : Patch) {S : Finset Mode} {U δ : Coeff} (core : OnCarrier S U) (correction : InX 0 L δ)
    (wave_bound : ∀ m ∈ S, ‖kappa L m‖ ≤ K) (cutoff : K < F)
    (near : ∀ j ∈ Λ, j ≠ 0 → ‖kappa L j‖ ≤ F → ‖leray L j (row nu L P U P.axis j)‖ ≤ N)
    (far_viscous : ∀ j ∈ Λ, j ≠ 0 → F < ‖kappa L j‖ →
      ‖leray L j (rowVisc nu L P P.axis j)‖ ≤ C)
    (near_bound : N + 2 * P.area * normRho 0 L δ ≤ D)
    (far_bound : C + (2 * P.area * normRho 0 L δ + 2 * P.area * H 0 L U / (F - K)) ≤ D) :
    ∀ j ∈ Λ, j ≠ 0 → ‖leray L j (row nu L P (U + δ) P.axis j)‖ ≤ D := by
  intro j member nonzero
  by_cases inside : ‖kappa L j‖ ≤ F
  · exact (projected_row_le_with_correction P (inX core 0 L) correction j).trans
      ((add_le_add (near j member nonzero inside) le_rfl).trans near_bound)
  · have outside := lt_of_not_ge inside
    rw [row, leray_add]
    exact (norm_add_le _ _).trans ((add_le_add (far_viscous j member nonzero outside)
      (mixed_pressure_far P core correction wave_bound cutoff outside)).trans far_bound)

end Navier.Stokes3Analytic.Observation.SharpNormal

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.projected_row_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.projected_row_eq_sum

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.projected_row_le_with_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.projected_row_le_with_correction

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.mixed_pressure_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.mixed_pressure_far

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.projected_le_of_near_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.projected_le_of_near_far
