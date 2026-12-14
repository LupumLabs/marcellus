import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidual

/-! The exact signed archive and residual carry componentwise conjugacy on the full lattice. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation Navier.Stokes3Analytic.Reference
open Supplier FinitePath Bilinear Local
open ArchivedCorrection (ArchiveRow firstRows secondRows)
open ArchivedContinuation (first second)
open ArchivedCaps (mode amplitude rowValue coefficients rowCarrier at_row coefficients_on_rows
  first_nodup_keys second_nodup_keys first_finite second_finite)

set_option autoImplicit false

private def mirror (rows : List ArchiveRow) (row : ArchiveRow) : Bool :=
  match rows.find? (fun r => decide (r.index.mode = -row.index.mode)) with
  | none => false
  | some r => (List.finRange 4).all fun q => (List.finRange 3).all fun i =>
    decide (amplitude r q i = -amplitude row q i)

private theorem first_mirror : firstRows.all (mirror firstRows) = true := by with_unfolding_all decide
private theorem second_mirror : secondRows.all (mirror secondRows) = true := by with_unfolding_all decide

private theorem mirror_at {rows : List ArchiveRow} (checked : rows.all (mirror rows) = true)
    {row : ArchiveRow} (inside : row ∈ rows.toFinset) :
    ∃ other ∈ rows.toFinset, other.index.mode = -row.index.mode ∧
      ∀ q i, amplitude other q i = -amplitude row q i := by
  have verified := List.all_eq_true.mp checked row (List.mem_toFinset.mp inside)
  unfold mirror at verified
  split at verified
  · contradiction
  · rename_i other found
    have member := List.mem_of_find?_eq_some found
    have raw := of_decide_eq_true (List.find?_some (p := fun r : ArchiveRow =>
      decide (r.index.mode = -row.index.mode)) found)
    exact ⟨other, List.mem_toFinset.mpr member, raw, fun q i =>
      of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp verified q (List.mem_finRange q)) i (List.mem_finRange i))⟩

private theorem reality_of_rows {rows : List ArchiveRow} (keys : (rows.map ArchiveRow.index).Nodup)
    (checked : rows.all (mirror rows) = true) (q : Fin 4) : IsReal (coefficients rows q) := by
  classical
  intro l i
  by_cases inside : l ∈ rowCarrier rows
  · obtain ⟨row, member, rfl⟩ := Finset.mem_image.mp inside
    obtain ⟨other, otherMember, raw, sign⟩ := mirror_at checked member
    have physical : mode other = -mode row := by simp only [mode, raw, frequency_neg]
    rw [← physical, at_row keys otherMember, at_row keys member]
    simpa [rowValue, raw, sign, EnergyBasis.vecC] using
      (Residual.signed_amplitude_neg (fun k => (PrimarySeeds.turns k : ℝ)) row.index.mode
        (fun k => (amplitude row q k : ℝ)) i)
  · have outside : -l ∉ rowCarrier rows := by
      intro h
      obtain ⟨row, member, phys⟩ := Finset.mem_image.mp h
      obtain ⟨other, otherMember, raw, _⟩ := mirror_at checked member
      refine inside (Finset.mem_image.mpr ⟨other, otherMember, ?_⟩)
      have opposite : mode other = -mode row := by simp only [mode, raw, frequency_neg]
      rw [opposite, phys, neg_neg]
    rw [coefficients_on_rows rows q l inside, coefficients_on_rows rows q (-l) outside]
    simp

/-- Every exact coefficient of the original first slab is real. -/
theorem first_coeff_real (q : Fin 4) : IsReal (first.coeff q) := by
  change IsReal (ArchivedCorrection.firstCoefficients q)
  rw [ArchivedCaps.first_coefficients]
  exact reality_of_rows first_nodup_keys first_mirror q

/-- Every exact coefficient of the original second slab is real. -/
theorem second_coeff_real (q : Fin 4) : IsReal (second.coeff q) := by
  change IsReal (ArchivedCorrection.secondCoefficients q)
  rw [ArchivedCaps.second_coefficients]
  exact reality_of_rows second_nodup_keys second_mirror q

private theorem real_scale {v : Coeff} (h : IsReal v) (a : ℝ) : IsReal (a • v) := by
  intro l i
  simp only [Pi.smul_apply, PiLp.smul_apply, Complex.real_smul, h l i, map_mul, Complex.conj_ofReal]

private theorem residual_real {s : TwoSlab.Slab} (finite : ∀ q, OnCarrier s.carrier (s.coeff q))
    (real : ∀ q, IsReal (s.coeff q)) (d : Fin 7) :
    IsReal (Residual.residualCoefficients (1 / 20) Lattice.fixtureLengths 2 PrimarySeeds.velocity s.coeff d) := by
  have pair (p q : Fin 4) : IsReal (B Lattice.fixtureLengths (s.coeff p) (s.coeff q)) :=
    Residual.B_real (finite q) (real p) (real q)
  have zero : IsReal (0 : Coeff) := by intro l i; simp
  unfold Residual.residualCoefficients
  apply Local.IsReal.add
  · fin_cases d
    · exact Local.IsReal.add (real_scale (real 1) _) (Residual.diagonal_real
        (Local.IsReal.sub (real 0) PrimarySeeds.velocity_real) _ _)
    · exact Local.IsReal.add (real_scale (real 2) _) (Residual.diagonal_real (real 1) _ _)
    · exact Local.IsReal.add (real_scale (real 3) _) (Residual.diagonal_real (real 2) _ _)
    · exact Residual.diagonal_real (real 3) _ _
    · exact zero
    · exact zero
    · exact zero
  · fin_cases d
    · exact pair 0 0
    · exact Local.IsReal.add (pair 0 1) (pair 1 0)
    · exact Local.IsReal.add (Local.IsReal.add (pair 0 2) (pair 1 1)) (pair 2 0)
    · exact Local.IsReal.add (Local.IsReal.add (Local.IsReal.add (pair 0 3) (pair 1 2)) (pair 2 1)) (pair 3 0)
    · exact Local.IsReal.add (Local.IsReal.add (pair 1 3) (pair 2 2)) (pair 3 1)
    · exact Local.IsReal.add (pair 2 3) (pair 3 2)
    · exact pair 3 3

theorem first_real (d : Fin 7) :
    IsReal (Residual.residualCoefficients (1 / 20) Lattice.fixtureLengths 2 PrimarySeeds.velocity first.coeff d) :=
  residual_real first_finite first_coeff_real d

theorem second_real (d : Fin 7) :
    IsReal (Residual.residualCoefficients (1 / 20) Lattice.fixtureLengths 2 PrimarySeeds.velocity second.coeff d) :=
  residual_real second_finite second_coeff_real d

private theorem tail_zero (c : Fin 4 → Coeff) (zeroCubic : c 3 = 0) :
    Residual.residualCoefficients (1 / 20) Lattice.fixtureLengths 2 PrimarySeeds.velocity c 5 = 0 ∧
    Residual.residualCoefficients (1 / 20) Lattice.fixtureLengths 2 PrimarySeeds.velocity c 6 = 0 := by
  constructor
  · funext l
    change (0 : Coeff) l + (B Lattice.fixtureLengths (c 2) (c 3) l +
      B Lattice.fixtureLengths (c 3) (c 2) l) = 0
    simp [zeroCubic, Local.B_zero_left, Local.B_zero_right]
  · funext l
    change (0 : Coeff) l + B Lattice.fixtureLengths (c 3) (c 3) l = 0
    simp [zeroCubic, Local.B_zero_left]

/-- The complete residual of the first archived quadratic has no fifth or sixth power. -/
theorem first_tail_zero :
    Residual.residualCoefficients (1 / 20) Lattice.fixtureLengths 2 PrimarySeeds.velocity first.coeff 5 = 0 ∧
    Residual.residualCoefficients (1 / 20) Lattice.fixtureLengths 2 PrimarySeeds.velocity first.coeff 6 = 0 :=
  tail_zero first.coeff ArchivedCorrection.first_cubic_zero

/-- The same exact two powers vanish for the independent second archived quadratic. -/
theorem second_tail_zero :
    Residual.residualCoefficients (1 / 20) Lattice.fixtureLengths 2 PrimarySeeds.velocity second.coeff 5 = 0 ∧
    Residual.residualCoefficients (1 / 20) Lattice.fixtureLengths 2 PrimarySeeds.velocity second.coeff 6 = 0 :=
  tail_zero second.coeff ArchivedCorrection.second_cubic_zero

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_real

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_real

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_tail_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.first_tail_zero

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_tail_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.second_tail_zero
