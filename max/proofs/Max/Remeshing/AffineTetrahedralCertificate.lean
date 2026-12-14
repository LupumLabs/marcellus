import Max.Remeshing.AffineTetrahedralOverlap
import Max.Remeshing.AffineTetrahedralSteady
import Max.Remeshing.AffineTetrahedralNative

/-! Exact Cartesian moments connect the registered refinement to the physical work. -/

namespace Max.AffineTetrahedralCertificate

open MeasureTheory AffineTetrahedralOverlap
open Max.TetrahedronMoments (Point)
open scoped BigOperators

set_option autoImplicit false

noncomputable section

def affineTerm (r : Fin 4) : Point → ℝ :=
  Fin.cases (fun _ => 1) (fun d p => coord p d) r

private theorem continuous_term (r : Fin 4) : Continuous (affineTerm r) := by
  cases r using Fin.cases with
  | zero => exact continuous_const
  | succ d =>
    fin_cases d
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd

/-- Exact moment numerators in the same order and scale as the Rust actions. -/
def moments24 (t : Tet) (r : Fin 4) : ℚ :=
  Fin.cases (24 * volumeQ t) (fun d => 24 * volumeQ t * centroidQ t d) r

theorem moment_integral (t : Tet) (r : Fin 4) :
    (∫ p in carrier t, affineTerm r p) = (moments24 t r : ℝ) / 24 := by
  cases r using Fin.cases with
  | zero => simp [affineTerm, moments24, realVolume, smul_eq_mul]
  | succ d =>
    change (∫ p in carrier t, coord p d) = ((24 * volumeQ t * centroidQ t d : ℚ) : ℝ) / 24
    rw [firstMoment]
    push_cast
    ring

def overlapMoments24 {I J K : Type*} [DecidableEq I] [DecidableEq J] [Fintype K]
    (child : K → Tet) (row : K → I) (col : K → J) (i : I) (j : J) (r : Fin 4) : ℚ :=
  ∑ k ∈ Finset.univ.filter (fun k => row k = i ∧ col k = j), moments24 (child k) r

/-- Summing the labelled child integrals computes a moment of the actual physical intersection. -/
theorem overlap_moment_integral {I J K : Type*} [DecidableEq I] [DecidableEq J] [Fintype K]
    {conductor : I → Tet} {field : J → Tet} {child : K → Tet} {row : K → I} {col : K → J}
    (certificate : Certificate conductor field child row col) (i : I) (j : J) (r : Fin 4) :
    (∫ p in carrier (conductor i) ∩ carrier (field j), affineTerm r p) =
      (overlapMoments24 child row col i j r : ℝ) / 24 := by
  rw [setIntegral_congr_set (certificate.physicalOverlap i j),
    integral_children child certificate.disjoint _ _ (continuous_term r)]
  simp_rw [moment_integral]
  rw [overlapMoments24, Rat.cast_sum, Finset.sum_div]

def affineValue (coefficients : Fin 4 → ℚ) (p : Point) : ℝ :=
  ∑ r, (coefficients r : ℝ) * affineTerm r p

/-- The same exact moment table integrates every affine row on an admitted overlap. -/
theorem overlap_affine_integral {I J K : Type*} [DecidableEq I] [DecidableEq J] [Fintype K]
    {conductor : I → Tet} {field : J → Tet} {child : K → Tet} {row : K → I} {col : K → J}
    (certificate : Certificate conductor field child row col) (i : I) (j : J)
    (coefficients : Fin 4 → ℚ) :
    (∫ p in carrier (conductor i) ∩ carrier (field j), affineValue coefficients p) =
      (∑ r, overlapMoments24 child row col i j r * coefficients r : ℚ) / (24 : ℝ) := by
  have compact := (compact_carrier (conductor i)).inter (compact_carrier (field j))
  have integrable (r : Fin 4) :
      IntegrableOn (fun p => (coefficients r : ℝ) * affineTerm r p)
        (carrier (conductor i) ∩ carrier (field j)) :=
    (continuous_const.mul (continuous_term r)).continuousOn.integrableOn_compact compact
  unfold affineValue
  rw [integral_finsetSum _ (fun r _ => integrable r), Rat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  rw [integral_const_mul, overlap_moment_integral certificate, Rat.cast_mul]
  ring

def fixtureMoments : Fin 2 → Fin 2 → Fin 4 → ℚ :=
  ![![![288, 252, 252, 432], ![144, 72, 396, 216]],
    ![![144, 396, 72, 216], ![288, 576, 576, 432]]]

theorem fixture_moments : ∀ i j r,
    overlapMoments24 Fixture.child Fixture.row Fixture.col i j r = fixtureMoments i j r := by
  decide +kernel

/-- The public heat certificate's circuit target equals the integrated physical heat of the mode. -/
theorem physical_heat_of_circuit_interval (s : ℚ) {lo hi : ℝ}
    (encloses : ∀ h : ℚ, (AffineTetrahedralSteady.circuit s).IsSteadyHeat h →
      lo ≤ (h : ℝ) ∧ (h : ℝ) ≤ hi) :
    lo ≤ AffineTetrahedralSteady.physicalOhmicHeat s ∧
      AffineTetrahedralSteady.physicalOhmicHeat s ≤ hi := by
  rw [AffineTetrahedralSteady.physical_ohmic_heat]
  exact encloses _ ((AffineTetrahedralSteady.steadyHeat s _).mpr rfl)

section Native

open AffineTetrahedralNative
open Aeneas.Std (IScalar)
open MaxTetrahedralSource.tetrahedral.kernel (Geometry pair_component scale_moments)

def coefficientCount (j : Fin 2) (a : Fin 3) (r : Fin 4) : ℤ :=
  (wordAt (fieldCoefficients j a) r).val

def densityCount (positive : Bool) (i : Fin 2) (a : Fin 3) : ℤ := (currentCount positive i a).val

def forwardPiece (k : Fin 5) (a : Fin 3) : ℤ :=
  ∑ r, decodeMoments (moments (.child k)) r * coefficientCount (Fixture.col k) a r

def adjointPiece (positive : Bool) (k : Fin 5) (a : Fin 3) (r : Fin 4) : ℤ :=
  decodeMoments (moments (.child k)) r * densityCount positive (Fixture.row k) a

private def physicalCoefficients (j : Fin 2) (a : Fin 3) (r : Fin 4) : ℚ :=
  let c := AffineTetrahedralSteady.level j
  (![![6 * c, 0, 12, 6], ![12 * c, -12, 0, 0], ![6 * c, -6, 0, 0]] : Fin 3 → Fin 4 → ℚ) a r

private theorem coefficient_counts : ∀ (j : Fin 2) (a : Fin 3) (r : Fin 4),
    (coefficientCount j a r : ℚ) = physicalCoefficients j a r := by decide +kernel

/-- The actual affine field coefficients give the same field on every physical point. -/
theorem field_uses_counts (j : Fin 2) (a : Fin 3) (p : Point) :
    affineValue (fun r => (coefficientCount j a r : ℚ)) p =
      AffineTetrahedralSteady.fieldValue j p a := by
  fin_cases j <;> fin_cases a <;>
    norm_num [affineValue, affineTerm, Fin.sum_univ_succ, coefficient_counts, physicalCoefficients,
      AffineTetrahedralSteady.fieldValue, AffineTetrahedralSteady.level,
      AffineTetrahedralSteady.cross, AffineTetrahedralSteady.magnetic, Pi.smul_apply, smul_eq_mul,
      coord, Matrix.cons_val, Matrix.cons_val_two] <;> ring

def driveSign (positive : Bool) : ℚ := if positive then 1 else -1

/-- The adjoint input is the physical density produced by the steady port fluxes. -/
theorem density_uses_current (positive : Bool) : ∀ (i : Fin 2) (a : Fin 3),
    (densityCount positive i a : ℚ) / 2 =
      AffineTetrahedralSteady.currentDensity
        (AffineTetrahedralSteady.branchCurrent (driveSign positive) i) a := by
  cases positive <;> decide +kernel

def forwardNumerator (i : Fin 2) (a : Fin 3) : ℤ :=
  ∑ k ∈ Finset.univ.filter (fun k => Fixture.row k = i), forwardPiece k a

def weakNumerator (positive : Bool) (j : Fin 2) (a : Fin 3) (r : Fin 4) : ℤ :=
  ∑ k ∈ Finset.univ.filter (fun k => Fixture.col k = j), adjointPiece positive k a r

private theorem forward_counts : ∀ (i : Fin 2) (a : Fin 3),
    (forwardNumerator i a : ℚ) =
      ∑ j : Fin 2, ∑ r, overlapMoments24 Fixture.child Fixture.row Fixture.col i j r *
        (coefficientCount j a r : ℚ) := by
  decide +kernel

/-- The assembled native forward action integrates the affine field over each conductor cell. -/
theorem physical_forward_components (i : Fin 2) (a : Fin 3) :
    (forwardNumerator i a : ℝ) / 24 =
      ∑ j : Fin 2, ∫ p in carrier (Fixture.conductor i) ∩ carrier (Fixture.field j),
        AffineTetrahedralSteady.fieldValue j p a := by
  simp_rw [← field_uses_counts _ a, overlap_affine_integral physical_certificate_of_native]
  rw [← Finset.sum_div, ← Rat.cast_sum, ← forward_counts i a]
  norm_cast

private theorem weak_counts (positive : Bool) : ∀ (j : Fin 2) (a : Fin 3) (r : Fin 4),
    (weakNumerator positive j a r : ℚ) =
      ∑ i : Fin 2, overlapMoments24 Fixture.child Fixture.row Fixture.col i j r *
        (densityCount positive i a : ℚ) := by
  cases positive <;> decide +kernel

/-- Each adjoint output integrates the same steady density against one affine term. -/
theorem physical_weak_moments (positive : Bool) (j : Fin 2) (a : Fin 3) (r : Fin 4) :
    (weakNumerator positive j a r : ℝ) / 48 =
      ∑ i : Fin 2, (AffineTetrahedralSteady.currentDensity
        (AffineTetrahedralSteady.branchCurrent (driveSign positive) i) a : ℝ) *
          (∫ p in carrier (Fixture.conductor i) ∩ carrier (Fixture.field j), affineTerm r p) := by
  rw [show (weakNumerator positive j a r : ℝ) =
      ((weakNumerator positive j a r : ℚ) : ℝ) from by norm_cast,
    weak_counts positive j a r, Rat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [overlap_moment_integral physical_certificate_of_native, ← density_uses_current positive i a]
  push_cast
  ring

/-- The forward action supplies the same full voltage used by the two half links. -/
theorem projected_native_voltage : ∀ i : Fin 2,
    ((forwardNumerator i 1 - forwardNumerator i 2 : ℤ) : ℚ) / (24 * 9) =
      AffineTetrahedralSteady.modeVoltage i := by
  decide +kernel

/-- Construct the captured geometry from input vertices and read its returned moments. -/
def pieceMomentsReplay (k : Fin 5) : Option MomentWords :=
  match Geometry.new (vertices (.child k)) with
  | .ok (some g) => decodeResult id (Geometry.moments24 g)
  | _ => none

theorem piece_moments_replay (k : Fin 5) : pieceMomentsReplay k = some (moments (.child k)) := by
  simp only [pieceMomentsReplay, geometry_new, moments24_run, decodeResult, id_eq]

private def sumReplay {n : ℕ} (term : Fin n → Option ℤ) : Option ℤ :=
  ((List.finRange n).mapM term).map List.sum

/-- Replay the forward contraction on the moments returned by the captured kernel. -/
def forwardReplay (i : Fin 2) (a : Fin 3) : Option ℤ :=
  sumReplay fun k : Fin 5 => do
    if Fixture.row k ≠ i then return 0
    let values ← pieceMomentsReplay k
    decodeResult IScalar.val (pair_component values (fieldCoefficients (Fixture.col k) a))

/-- Replay the adjoint contraction on the same moments. -/
def weakReplay (positive : Bool) (j : Fin 2) (a : Fin 3) (r : Fin 4) : Option ℤ :=
  sumReplay fun k : Fin 5 => do
    if Fixture.col k ≠ j then return 0
    let values ← pieceMomentsReplay k
    decodeResult (fun load => decodeMoments load r)
      (scale_moments values (currentCount positive (Fixture.row k) a))

theorem forward_replay : ∀ i a, forwardReplay i a = some (forwardNumerator i a) := by
  decide +kernel

theorem weak_replay (positive : Bool) : ∀ j a r,
    weakReplay positive j a r = some (weakNumerator positive j a r) := by
  cases positive <;> decide +kernel

def signedForwardReplay (positive : Bool) : Option ℚ := do
  let work ← sumReplay fun i : Fin 2 => sumReplay fun a : Fin 3 => do
    let value ← forwardReplay i a
    return densityCount positive i a * value
  return -(work : ℚ) / 48

def signedWeakReplay (positive : Bool) : Option ℚ := do
  let work ← sumReplay fun j : Fin 2 => sumReplay fun a : Fin 3 => sumReplay fun r : Fin 4 => do
    let value ← weakReplay positive j a r
    return value * coefficientCount j a r
  return -(work : ℚ) / 48

private theorem paired_replays (positive : Bool) :
    signedForwardReplay positive = some (AffineTetrahedralSteady.fluidWork (driveSign positive)) ∧
    signedWeakReplay positive = some (AffineTetrahedralSteady.fluidWork (driveSign positive)) := by
  cases positive <;> decide +kernel

/-- The work replay constructs each child and feeds its returned moments into
the captured contractions. The public Rust test exercises registration and
accumulation. The unique circuit heat equals that of the same physical current. -/
theorem certified_native_powers (positive : Bool) :
    let s := driveSign positive
    let lorentz := ∫ p in AffineTetrahedralSteady.conductorDomain,
      AffineTetrahedralSteady.dot (AffineTetrahedralSteady.volumeVelocity p)
        (AffineTetrahedralSteady.cross (AffineTetrahedralSteady.volumeCurrent s p)
          AffineTetrahedralSteady.magnetic)
    (signedForwardReplay positive).map (fun w : ℚ => (w : ℝ)) = some lorentz ∧
    (signedWeakReplay positive).map (fun w : ℚ => (w : ℝ)) = some lorentz ∧
    (AffineTetrahedralSteady.circuit s).IsSteadyHeat (AffineTetrahedralSteady.volumeHeat s) ∧
    (∫ p in AffineTetrahedralSteady.conductorDomain,
      AffineTetrahedralSteady.dot (AffineTetrahedralSteady.volumeCurrent s p)
        (AffineTetrahedralSteady.volumeCurrent s p)) = (AffineTetrahedralSteady.volumeHeat s : ℝ) := by
  dsimp only
  rw [AffineTetrahedralSteady.volume_lorentz_work, AffineTetrahedralSteady.volume_current_heat,
    AffineTetrahedralSteady.steady_heat]
  have works := paired_replays positive
  exact ⟨by rw [works.1, Option.map_some], by rw [works.2, Option.map_some],
    (AffineTetrahedralSteady.steadyHeat _ _).mpr rfl, rfl⟩

end Native

end
end Max.AffineTetrahedralCertificate

/-- info: 'Max.AffineTetrahedralCertificate.certified_native_powers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffineTetrahedralCertificate.certified_native_powers
