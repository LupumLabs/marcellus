import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedCorrection

/-! The original signed archive rows on the physical fixture lattice. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedCaps

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Reference
open EnergyBasis Lattice Supplier FinitePath Bilinear
open ArchivedCorrection

set_option autoImplicit false

/-- The physical Fourier mode of an original signed raw index. -/
def mode (row : ArchiveRow) : Mode := frequency fixtureK row.index.mode

/-- Phase-free coordinates of the original elapsed-time coefficient, including zero cubic. -/
def amplitude (row : ArchiveRow) (q : Fin 4) : Fin 3 → ℚ :=
  let a := ![row.c0, row.c1, row.c2, (0, 0, 0)] q
  ![a.1, a.2.1, a.2.2]

/-- The signed coefficient restores the same common modal phase and imaginary factor. -/
noncomputable def rowValue (row : ArchiveRow) (q : Fin 4) : EuclideanSpace ℂ (Fin 3) :=
  (-Complex.I * Residual.phase (fun i => (PrimarySeeds.turns i : ℝ)) row.index.mode) •
    vecC (amplitude row q)

/-- The existing archive coefficients viewed as a sum over the exact signed rows. -/
noncomputable def coefficients (rows : List ArchiveRow) (q : Fin 4) : Coeff :=
  fun l => ∑ row ∈ rows.toFinset, if l = mode row then rowValue row q else 0

theorem first_coefficients : firstCoefficients = coefficients firstRows := rfl

theorem second_coefficients : secondCoefficients = coefficients secondRows := rfl

def rowCarrier (rows : List ArchiveRow) : Finset Mode := rows.toFinset.image mode

private def insideBox (row : ArchiveRow) : Bool :=
  decide (0 < indexNorm row.index.mode ∧ indexNorm row.index.mode ≤ 3)

private def transverse (row : ArchiveRow) : Bool :=
  (List.finRange 4).all fun q => decide (dotQ (toQ (wave fixtureScale (mode row))) (amplitude row q) = 0)

private theorem first_box : firstRows.all insideBox = true := by decide
private theorem second_box : secondRows.all insideBox = true := by decide
private theorem first_transverse : firstRows.all transverse = true := by with_unfolding_all decide
private theorem second_transverse : secondRows.all transverse = true := by with_unfolding_all decide

private theorem determinant : fixtureK.det ≠ 0 := by rw [fixtureK_det]; decide

private theorem mode_eq_index {a b : ArchiveRow} (eq : mode a = mode b) : a.index = b.index := by
  have raw := frequency_injective determinant eq
  exact Prod.ext (congrFun raw 0) (Prod.ext (congrFun raw 1) (congrFun raw 2))

theorem first_nodup_keys : (firstRows.map ArchiveRow.index).Nodup := by decide

theorem second_nodup_keys : (secondRows.map ArchiveRow.index).Nodup := by decide

theorem row_mode_inj {rows : List ArchiveRow} (keys : (rows.map ArchiveRow.index).Nodup)
    {a b : ArchiveRow} (ha : a ∈ rows.toFinset) (hb : b ∈ rows.toFinset)
    (equal : mode a = mode b) : a = b :=
  (List.nodup_map_iff_inj_on (List.Nodup.of_map ArchiveRow.index keys)).mp keys
    a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) (mode_eq_index equal)

theorem at_row {rows : List ArchiveRow} (keys : (rows.map ArchiveRow.index).Nodup)
    {row : ArchiveRow} (inside : row ∈ rows.toFinset) (q : Fin 4) :
    coefficients rows q (mode row) = rowValue row q := by
  classical
  unfold coefficients
  rw [Finset.sum_eq_single row, if_pos rfl]
  · intro other member different
    exact if_neg fun equal => different (row_mode_inj keys member inside equal.symm)
  · exact fun missing => (missing inside).elim

theorem coefficients_on_rows (rows : List ArchiveRow) (q : Fin 4) :
    OnCarrier (rowCarrier rows) (coefficients rows q) := by
  classical
  intro l outside
  unfold coefficients
  refine Finset.sum_eq_zero fun row inside => if_neg ?_
  exact fun eq => outside (Finset.mem_image.mpr ⟨row, inside, eq.symm⟩)

private theorem row_carrier_subset {rows : List ArchiveRow} (checked : rows.all insideBox = true) :
    rowCarrier rows ⊆ carrier fixtureK 3 := by
  intro l inside
  obtain ⟨row, member, rfl⟩ := Finset.mem_image.mp inside
  have cap : 0 < indexNorm row.index.mode ∧ indexNorm row.index.mode ≤ 3 :=
    of_decide_eq_true (List.all_eq_true.mp checked row (List.mem_toFinset.mp member))
  have nonzero : mode row ≠ 0 := by
    intro zero
    have raw : row.index.mode = 0 := frequency_injective determinant
      (by simpa only [mode, frequency, Matrix.mulVec_zero] using zero)
    exact (lt_irrefl (0 : ℤ)) (by simpa [raw, indexNorm] using cap.1)
  exact frequency_mem_carrier_of_bound fixtureK row.index.mode nonzero cap.2

theorem first_carrier_subset : rowCarrier firstRows ⊆ carrier fixtureK 3 := row_carrier_subset first_box

theorem second_carrier_subset : rowCarrier secondRows ⊆ carrier fixtureK 3 := row_carrier_subset second_box

private theorem solenoidal_of_rows {rows : List ArchiveRow}
    (keys : (rows.map ArchiveRow.index).Nodup) (checked : rows.all transverse = true) (q : Fin 4) :
    Solenoidal fixtureLengths (coefficients rows q) := by
  classical
  intro l
  change dot fixtureLengths l (coefficients rows q l) = 0
  by_cases inside : l ∈ rowCarrier rows
  · obtain ⟨row, member, rfl⟩ := Finset.mem_image.mp inside
    have all := List.all_eq_true.mp checked row (List.mem_toFinset.mp member)
    have transverse : dotQ (toQ (wave fixtureScale (mode row))) (amplitude row q) = 0 :=
      of_decide_eq_true (List.all_eq_true.mp all q (List.mem_finRange q))
    rw [at_row keys member, rowValue, dot_smul, dot_vecC fixture_scaled, transverse]
    simp
  · rw [coefficients_on_rows rows q l inside]
    simp [dot]

/-- Both signs and every coefficient degree of the original first polynomial are retained. -/
theorem first_finite (q : Fin 4) : OnCarrier (carrier fixtureK 3) (firstCoefficients q) :=
  (coefficients_on_rows firstRows q).mono first_carrier_subset

/-- Both signs and every coefficient degree of the original second polynomial are retained. -/
theorem second_finite (q : Fin 4) : OnCarrier (carrier fixtureK 3) (secondCoefficients q) :=
  (coefficients_on_rows secondRows q).mono second_carrier_subset

theorem first_solenoidal (q : Fin 4) : Solenoidal fixtureLengths (firstCoefficients q) :=
  solenoidal_of_rows first_nodup_keys first_transverse q

theorem second_solenoidal (q : Fin 4) : Solenoidal fixtureLengths (secondCoefficients q) :=
  solenoidal_of_rows second_nodup_keys second_transverse q

end NavierStokes3ArchivedRowMaximumCapture.ArchivedCaps

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedCaps.first_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedCaps.first_finite

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedCaps.second_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedCaps.second_finite

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedCaps.first_solenoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedCaps.first_solenoidal

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedCaps.second_solenoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedCaps.second_solenoidal
