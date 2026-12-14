import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedCapsRows

/-! Exact signed archive coefficients and their finite projected convolution. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Reference
open Lattice Supplier FinitePath Bilinear
open EnergyBasis (vecC dotQ toQ wave normSq fixtureScale fixture_scaled fixture_kappa
  dot_vecC norm_kappa_sq normSq_pos wave_ne_zero)
open ArchivedCorrection (ArchiveRow)
open ArchivedCaps (amplitude at_row coefficients coefficients_on_rows mode rowCarrier row_mode_inj rowValue)

set_option autoImplicit false

/-- The fixture's integer wave in raw coordinates. -/
def integerWave (n : Mode) : Fin 3 → ℤ := wave fixtureScale (frequency fixtureK n)

private def determinant : fixtureK.det ≠ 0 := by rw [fixtureK_det]; decide

private theorem frequency_nonzero {n : Mode} (different : n ≠ 0) : frequency fixtureK n ≠ 0 := by
  intro zero
  apply different
  apply frequency_injective determinant
  simpa only [frequency, Matrix.mulVec_zero] using zero

/-- Missing raw coefficients have exact amplitude zero. -/
def lookup (rows : List ArchiveRow) (q : Fin 4) (n : Mode) : Fin 3 → ℚ :=
  ((rows.find? fun row => decide (row.index.mode = n)).map (fun row => amplitude row q)).getD 0

/-- The unchanged imaginary sign and output character of an archived mode. -/
noncomputable def character (n : Mode) : ℂ :=
  -Complex.I * Residual.phase (fun i => (PrimarySeeds.turns i : ℝ)) n

private theorem vecC_as_real (a : Fin 3 → ℚ) :
    vecC a = Residual.complexVector (fun i => (a i : ℝ)) := by
  ext i
  simp [vecC, Residual.complexVector]

private theorem column_eq (row : ArchiveRow) (q : Fin 4) :
    rowValue row q = character row.index.mode • vecC (amplitude row q) := rfl

/-- Exact field lookup at every physical lattice index, including omitted outputs. -/
theorem coefficient_at {rows : List ArchiveRow} (keys : (rows.map ArchiveRow.index).Nodup)
    (q : Fin 4) (n : Mode) :
    coefficients rows q (frequency fixtureK n) = character n • vecC (lookup rows q n) := by
  classical
  cases found : rows.find? (fun row => decide (row.index.mode = n)) with
  | none =>
    have outside : frequency fixtureK n ∉ rowCarrier rows := by
      intro inside
      obtain ⟨row, member, eq⟩ := Finset.mem_image.mp inside
      have same : row.index.mode = n := frequency_injective determinant eq
      exact List.find?_eq_none.mp found row (List.mem_toFinset.mp member) (decide_eq_true same)
    rw [coefficients_on_rows rows q _ outside]
    have z : vecC (0 : Fin 3 → ℚ) = 0 := by ext i; simp [vecC]
    simp [lookup, found, z]
  | some row =>
    have inside := List.mem_toFinset.mpr (List.mem_of_find?_eq_some found)
    have same : row.index.mode = n := of_decide_eq_true
      (List.find?_some (p := fun r : ArchiveRow => decide (r.index.mode = n)) found)
    simp only [lookup, found, Option.map_some, Option.getD_some]
    rw [← same, show frequency fixtureK row.index.mode = mode row from rfl, at_row keys inside, column_eq]

/-- Sum the complete ordered spatial pairs at a fixed output before projecting. -/
def gather (rows : List ArchiveRow) (p q : Fin 4) (n : Mode) (i : Fin 3) : ℚ :=
  ∑ row ∈ rows.toFinset,
    dotQ (toQ (integerWave row.index.mode)) (lookup rows p (n - row.index.mode)) * amplitude row q i

/-- The integer-wave projection keeps the native Leray zero convention. -/
def project (n : Mode) (a : Fin 3 → ℚ) (i : Fin 3) : ℚ :=
  if n = 0 then 0 else a i - dotQ (toQ (integerWave n)) a / (normSq (integerWave n) : ℚ) * integerWave n i

private theorem physical_dot (n : Mode) (a : Fin 3 → ℚ) :
    (∑ i, kappa fixtureLengths (frequency fixtureK n) i * (a i : ℝ)) =
      (Real.pi / (15 : ℕ)) * (dotQ (toQ (integerWave n)) a : ℝ) := by
  simp only [fixture_kappa, dotQ, toQ, integerWave, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_intCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem term_at_row {rows : List ArchiveRow} (keys : (rows.map ArchiveRow.index).Nodup)
    (p q : Fin 4) (n : Mode) {row : ArchiveRow} (inside : row ∈ rows.toFinset) :
    term fixtureLengths (coefficients rows p) (coefficients rows q) (frequency fixtureK n) (mode row) =
      character n • ((Real.pi / (15 : ℕ) : ℝ) : ℂ) •
        vecC (fun i => dotQ (toQ (integerWave row.index.mode)) (lookup rows p (n - row.index.mode)) *
          amplitude row q i) := by
  let r := row.index.mode
  have left := coefficient_at keys p (n - r)
  have right := (at_row keys inside q).trans (column_eq row q)
  rw [vecC_as_real] at left right
  have paired := Residual.term_signed_spatial_pair fixtureLengths fixtureK
    (fun i => (PrimarySeeds.turns i : ℝ)) (n - r) r left right
  simp only [sub_add_cancel] at paired
  have physical := physical_dot r (lookup rows p (n - r))
  change _ = character n • _ at paired
  rw [show mode row = frequency fixtureK r from rfl]
  refine paired.trans ?_
  change (∑ i, kappa fixtureLengths (fixtureK.mulVec r) i * (lookup rows p (n - r) i : ℝ)) = _ at physical
  rw [physical, ← vecC_as_real]
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, vecC, Rat.cast_mul, Complex.ofReal_mul]
  push_cast
  ring

private theorem vecC_sum_rows {ι : Type} (s : Finset ι) (a : ι → Fin 3 → ℚ) :
    (∑ r ∈ s, vecC (a r)) = vecC (fun i => ∑ r ∈ s, a r i) := by
  ext i
  change ((∑ r ∈ s, vecC (a r)).ofLp i) = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [vecC, WithLp.ofLp_toLp, Rat.cast_sum]

private theorem physical_project (n : Mode) (a : Fin 3 → ℚ) :
    leray fixtureLengths (frequency fixtureK n) (vecC a) = vecC (project n a) := by
  classical
  by_cases zero : n = 0
  · subst n
    ext i
    simp [project, vecC, leray, frequency]
  · have nonzero := frequency_nonzero zero
    have wavePositive : 0 < normSq (integerWave n) := normSq_pos (wave_ne_zero fixture_scaled nonzero)
    have waveComplex : (normSq (integerWave n) : ℂ) ≠ 0 := by exact_mod_cast wavePositive.ne'
    have piComplex : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    ext i
    rw [leray_apply _ nonzero, dot_vecC fixture_scaled, norm_kappa_sq fixture_scaled, fixture_kappa]
    simp only [project, if_neg zero, vecC, WithLp.ofLp_toLp, Rat.cast_sub, Rat.cast_div,
      Rat.cast_mul, Rat.cast_intCast, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_intCast]
    change _ = (a i : ℂ) - (dotQ (toQ (integerWave n)) a : ℂ) /
      (normSq (integerWave n) : ℂ) * (integerWave n i : ℂ)
    change (a i : ℂ) - (((Real.pi : ℝ) : ℂ) / 15 * (dotQ (toQ (integerWave n)) a : ℂ)) /
      ((((Real.pi : ℝ) : ℂ) / 15) ^ 2 * (normSq (integerWave n) : ℂ)) *
      (((Real.pi : ℝ) : ℂ) / 15 * (integerWave n i : ℂ)) = _
    field_simp

/-- The actual finite bilinear coefficient has the original signed phase and the
integer-wave projected ordered-pair sum. The `pi/15` factor is physical. -/
theorem convection_at {rows : List ArchiveRow} (keys : (rows.map ArchiveRow.index).Nodup)
    (p q : Fin 4) (n : Mode) :
    B fixtureLengths (coefficients rows p) (coefficients rows q) (frequency fixtureK n) =
      character n • ((Real.pi / (15 : ℕ) : ℝ) : ℂ) • vecC (project n (gather rows p q n)) := by
  classical
  unfold B
  rw [Residual.convolve_eq_sum (coefficients_on_rows rows q), rowCarrier,
    Finset.sum_image (fun a ha b hb eq => row_mode_inj keys ha hb eq)]
  have sum : (∑ r ∈ rows.toFinset, term fixtureLengths (coefficients rows p) (coefficients rows q)
      (frequency fixtureK n) (mode r)) = character n • ((Real.pi / (15 : ℕ) : ℝ) : ℂ) •
        vecC (gather rows p q n) := by
    unfold gather
    rw [← vecC_sum_rows, Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun r inside => term_at_row keys p q n inside
  rw [sum, Residual.leray_complex_smul, Residual.leray_complex_smul, physical_project]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.coefficient_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.coefficient_at

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.convection_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.convection_at
