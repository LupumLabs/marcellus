import Navier.Channel3.Certificate.Gershgorin
import Navier.Channel3.Certificate.Variation
import Navier.Channel3.Certificate.MatrixEvaluation

/-! Independent rational coefficient, thin-grid and counted-norm controls. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.BoundsRegressions

open FaceTable CenteredSelectors CenteredCoordinates CenteredRegressionEvaluation SourceRegressions
open CenteredSourceRegressions MatrixEvaluation CenteredTransport

abbrev coefficients := CenteredSourceRegressions.coefficients
abbrev spacings := CenteredSourceRegressions.spacings

def small : ChannelLayout3 := ⟨triple 3#usize 1#usize 3#usize, 9#usize, 0#usize, 18#usize⟩

theorem small_admitted : AdmittedIntegerLayout small := by
  apply admitted_of_counts
  all_goals norm_num [small, triple, nx, ny, nz, component, Std.Array.make]

theorem small_constructor : ChannelLayout3.new small.shape = ok (some small) := by
  have admitted : ShapeAdmitted small.shape := by
    constructor
    all_goals norm_num [small, triple, component, Std.Array.make, Usize.max, System.Platform.numBits_eq]
    all_goals scalar_tac
  obtain ⟨result, called, shape, counts⟩ := layout_new_spec small.shape admitted
  have same := integer_layout_unique result small counts small_admitted shape
  simpa only [same] using called

def indexField (face : Nat) : ℚ := face

def unitDirection (face : Nat) : ℚ := if face = 0 then 1 else 0

def uniformCandidate (face : Nat) : ℚ :=
  match componentAt small face with | .X => 1000000 | .Y => 0 | .Z => -2000000

def qCutDiagonal (grid : ChannelLayout3) (c : Axis3 → ℚ) (x : Nat → ℚ) (row : Nat) : ℚ :=
  c .Y * (∑ origin ∈ range grid.faces.val, qCut x (description grid origin .Y false) row row) -
  c .Y * (∑ origin ∈ range grid.faces.val, qCut x (description grid origin .Y true) row row)

theorem squared_cast (grid : ChannelLayout3) (u : Nat → ℚ) :
    squaredNorm grid (CenteredRegressionEvaluation.lift grid u) = (qSquared grid u : ℝ) := by
  rw [squaredNorm, qSquared, ← Fin.sum_univ_eq_sum_range]
  simp only [Rat.cast_sum, Rat.cast_pow, CenteredRegressionEvaluation.lift]

theorem bilinear_squared_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (v w : Nat → ℚ) :
    squaredNorm grid (B grid admitted spacings (CenteredRegressionEvaluation.lift grid v)
      (CenteredRegressionEvaluation.lift grid w)) = (qSquared grid (Regressions.qB grid coefficients v w) : ℝ) := by
  rw [squaredNorm, qSquared, ← Fin.sum_univ_eq_sum_range]
  simp only [Rat.cast_sum, Rat.cast_pow, Regressions.B_cast _ _ _ _ coefficients_exact]

theorem penalty_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (x : Nat → ℚ) (row : Faces grid) :
    rowPenalty grid (strainMatrix grid admitted spacings (CenteredRegressionEvaluation.lift grid x)) row =
      (qPenalty grid coefficients x row.val : ℝ) := by
  simp only [rowPenalty, offMass, offPart, qPenalty, ← Fin.sum_univ_eq_sum_range,
    Rat.cast_sub, Rat.cast_sum, matrix_cast _ _ _ _ coefficients_exact,
    Fin.ext_iff, apply_ite, Rat.cast_zero, Rat.cast_abs, abs_zero]


def origin (component : Fin 3) : Faces noncubicLayout :=
  if component.val = 0 then ⟨0, by decide⟩ else if component.val = 1 then ⟨60, by decide⟩ else ⟨105, by decide⟩

theorem nine_positive_numbers : ∀ component direction : Fin 3,
    Regressions.value Regressions.firstIndex Regressions.secondIndex
      (description noncubicLayout (origin component).val (SourceBridge.axisOf direction) true) > 0 := by
  decide +kernel

theorem all_nine_active (component direction : Fin 3) :
    sideFlux noncubicLayout noncubic_layout_admitted
      (CenteredRegressionEvaluation.lift noncubicLayout Regressions.firstIndex)
      (CenteredRegressionEvaluation.lift noncubicLayout Regressions.secondIndex)
      (SourceBridge.axisOf direction) true (origin component) > 0 := by
  unfold sideFlux
  rw [Regressions.value_cast, selected_description]
  exact_mod_cast nine_positive_numbers component direction

theorem norm_numbers :
    qSquared noncubicLayout (Regressions.qB noncubicLayout coefficients Regressions.firstIndex Regressions.secondIndex) = 91658314367 ∧
    qSquared noncubicLayout Regressions.firstIndex = 1511015 ∧
    qSquared noncubicLayout Regressions.secondIndex = 1538570 ∧
    qDivergence noncubicLayout coefficients Regressions.firstIndex 0 = -61 := by
  decide +kernel

theorem all_axis_counted_control :
    squaredNorm noncubicLayout (B noncubicLayout noncubic_layout_admitted spacings
      (CenteredRegressionEvaluation.lift noncubicLayout Regressions.firstIndex)
      (CenteredRegressionEvaluation.lift noncubicLayout Regressions.secondIndex)) = 91658314367 ∧
    squaredNorm noncubicLayout (CenteredRegressionEvaluation.lift noncubicLayout Regressions.firstIndex) = 1511015 ∧
    squaredNorm noncubicLayout (CenteredRegressionEvaluation.lift noncubicLayout Regressions.secondIndex) = 1538570 ∧
    kappa noncubicLayout spacings ^ 2 = 152 ∧
    ¬∀ cell, (FaceTable.model noncubicLayout noncubic_layout_admitted spacings).divergence
      (CenteredRegressionEvaluation.lift noncubicLayout Regressions.firstIndex) cell = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bilinear_squared_cast, norm_numbers.1]
    norm_num
  · rw [squared_cast, norm_numbers.2.1]
    norm_num
  · rw [squared_cast, norm_numbers.2.2.1]
    norm_num
  · rw [kappa_squared, active_formula]
    norm_num [spacings, CenteredSourceRegressions.spacings, noncubicLayout, ny, component, Std.Array.make]
  · intro closed
    have at_zero := closed ⟨0, by decide⟩
    rw [divergence_cast _ _ _ _ coefficients_exact, norm_numbers.2.2.2] at at_zero
    norm_num at at_zero

theorem sparse_numbers :
    qLink indexField (description small 0 .X true) 0 0 = 1 / 4 ∧
    qLink indexField (description small 0 .X true) 0 1 = 1 / 4 ∧
    qLink indexField (description small 0 .Z true) 9 0 = 3 / 8 ∧
    qMatrix small coefficients indexField 0 0 = -1 / 2 ∧
    qMatrix small coefficients indexField 0 1 = 1 / 2 ∧
    qPenalty small coefficients indexField 0 = 53 / 4 ∧
    qWork small indexField (qConvection small coefficients unitDirection) = 1 / 2 := by
  decide +kernel

theorem repeated_and_cross_coefficients :
    linkMatrix small (CenteredRegressionEvaluation.lift small indexField)
      (selected small small_admitted ⟨0, by decide⟩ .X true) ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 / 4 ∧
    linkMatrix small (CenteredRegressionEvaluation.lift small indexField)
      (selected small small_admitted ⟨0, by decide⟩ .X true) ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 / 4 ∧
    linkMatrix small (CenteredRegressionEvaluation.lift small indexField)
      (selected small small_admitted ⟨0, by decide⟩ .Z true) ⟨9, by decide⟩ ⟨0, by decide⟩ = 3 / 8 := by
  rw [link_cast, selected_description, link_cast, selected_description, link_cast, selected_description,
    sparse_numbers.1, sparse_numbers.2.1, sparse_numbers.2.2.1]
  norm_num

theorem nonzero_strain_control :
    strainMatrix small small_admitted spacings (CenteredRegressionEvaluation.lift small indexField)
      ⟨0, by decide⟩ ⟨0, by decide⟩ = -1 / 2 ∧
    strainMatrix small small_admitted spacings (CenteredRegressionEvaluation.lift small indexField)
      ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 / 2 ∧
    H small small_admitted spacings (CenteredRegressionEvaluation.lift small indexField)
      (CenteredRegressionEvaluation.lift small unitDirection) = -1 / 2 := by
  rw [matrix_cast _ _ _ _ coefficients_exact, matrix_cast _ _ _ _ coefficients_exact,
    Regressions.H_cast _ _ _ _ coefficients_exact,
    sparse_numbers.2.2.2.1, sparse_numbers.2.2.2.2.1, sparse_numbers.2.2.2.2.2.2]
  norm_num

theorem row_penalty_control :
    rowPenalty small (strainMatrix small small_admitted spacings (CenteredRegressionEvaluation.lift small indexField))
      ⟨0, by decide⟩ = 53 / 4 := by
  rw [penalty_cast, sparse_numbers.2.2.2.2.2.1]
  norm_num

theorem signed_numbers :
    qCutDiagonal CenteredCutRegressions.grid coefficients indexField 27 = 81 / 4 ∧
    qCutDiagonal CenteredCutRegressions.grid coefficients indexField 30 = -45 / 2 ∧
    qMatrix CenteredCutRegressions.grid coefficients indexField 27 27 = 45 / 2 ∧
    qMatrix CenteredCutRegressions.grid coefficients indexField 30 30 = -81 / 4 ∧
    qMatrix thinTwo coefficients Regressions.firstIndex 30 30 = 0 ∧
    3 * qCut Regressions.firstIndex (description thinTwo 30 .Y false) 30 30 = 93 / 4 ∧
    -3 * qCut Regressions.firstIndex (description thinTwo 30 .Y true) 30 30 = -93 / 4 := by
  decide +kernel

theorem signed_cut_control :
    (spacings .Y : ℝ) * cutMatrix thinTwo (CenteredRegressionEvaluation.lift thinTwo Regressions.firstIndex)
      (selected thinTwo thin_two_admitted ⟨30, by decide⟩ .Y false) ⟨30, by decide⟩ ⟨30, by decide⟩ = 93 / 4 ∧
    -(spacings .Y : ℝ) * cutMatrix thinTwo (CenteredRegressionEvaluation.lift thinTwo Regressions.firstIndex)
      (selected thinTwo thin_two_admitted ⟨30, by decide⟩ .Y true) ⟨30, by decide⟩ ⟨30, by decide⟩ = -93 / 4 ∧
    strainMatrix thinTwo thin_two_admitted spacings (CenteredRegressionEvaluation.lift thinTwo Regressions.firstIndex)
      ⟨30, by decide⟩ ⟨30, by decide⟩ = 0 ∧
    datum thinTwo (selected thinTwo thin_two_admitted ⟨30, by decide⟩ .Y false) = .normalCut false 30 ∧
    datum thinTwo (selected thinTwo thin_two_admitted ⟨30, by decide⟩ .Y true) = .normalCut true 30 := by
  refine ⟨?_, ?_, ?_, (thin_two_distinct_cuts 0).1, (thin_two_distinct_cuts 0).2⟩
  · rw [cut_cast, selected_description]
    change (3 : ℝ) * (qCut Regressions.firstIndex (description thinTwo 30 .Y false) 30 30 : ℝ) = _
    rw [← Rat.cast_ofNat 3, ← Rat.cast_mul, signed_numbers.2.2.2.2.2.1]
    norm_num
  · rw [cut_cast, selected_description]
    change (-3 : ℝ) * (qCut Regressions.firstIndex (description thinTwo 30 .Y true) 30 30 : ℝ) = _
    rw [← Rat.cast_ofNat 3, ← Rat.cast_neg, ← Rat.cast_mul, signed_numbers.2.2.2.2.2.2]
    norm_num
  · rw [matrix_cast _ _ _ _ coefficients_exact, signed_numbers.2.2.2.2.1]
    norm_num

theorem separate_normal_diagonals :
    strainMatrix CenteredCutRegressions.grid CenteredCutRegressions.admitted spacings
      (CenteredRegressionEvaluation.lift CenteredCutRegressions.grid indexField) ⟨27, by decide⟩ ⟨27, by decide⟩ = 45 / 2 ∧
    strainMatrix CenteredCutRegressions.grid CenteredCutRegressions.admitted spacings
      (CenteredRegressionEvaluation.lift CenteredCutRegressions.grid indexField) ⟨30, by decide⟩ ⟨30, by decide⟩ = -81 / 4 := by
  rw [matrix_cast _ _ _ _ coefficients_exact, matrix_cast _ _ _ _ coefficients_exact,
    signed_numbers.2.2.1, signed_numbers.2.2.2.1]
  norm_num

def qCandidateJump (x : Nat → ℚ) : Datum → ℚ
  | .interior minus plus _ _ => x plus - x minus
  | _ => 0

theorem uniform_numbers :
    (∀ origin : Faces small, ∀ direction : Fin 3,
      qCandidateJump uniformCandidate (description small origin.val (SourceBridge.axisOf direction) true) = 0) ∧
    (∀ origin : Faces small, ∀ forward : Bool, description small origin.val .Y forward = .closedWall forward) ∧
    qWork small uniformCandidate (qConvection small coefficients indexField) = 0 ∧
    qConvection small coefficients indexField 0 = -651 / 4 := by
  decide +kernel

theorem uniform_gamma_control :
    rowGamma small (strainMatrix small small_admitted spacings (CenteredRegressionEvaluation.lift small uniformCandidate)) = 0 ∧
    streamingGamma small small_admitted spacings (CenteredRegressionEvaluation.lift small uniformCandidate) = 0 ∧
    H small small_admitted spacings (CenteredRegressionEvaluation.lift small uniformCandidate)
      (CenteredRegressionEvaluation.lift small indexField) = 0 ∧
    convection small small_admitted spacings (CenteredRegressionEvaluation.lift small indexField) ⟨0, by decide⟩ = -651 / 4 ∧
    CenteredRegressionEvaluation.lift small uniformCandidate ⟨0, by decide⟩ = 1000000 := by
  have links_zero (origin : Faces small) (direction : Fin 3) :
      linkMatrix small (CenteredRegressionEvaluation.lift small uniformCandidate)
        (selected small small_admitted origin (SourceBridge.axisOf direction) true) = 0 := by
    funext row column
    rw [link_cast, selected_description]
    have jump := uniform_numbers.1 origin direction
    cases record : description small origin.val (SourceBridge.axisOf direction) true with
    | interior minus plus first second =>
      simp only [record, qCandidateJump] at jump
      simp [qLink, jump]
    | normalCut tag face => norm_num [qLink]
    | closedWall tag => norm_num [qLink]
  have cuts_zero (origin : Faces small) (forward : Bool) :
      cutMatrix small (CenteredRegressionEvaluation.lift small uniformCandidate)
        (selected small small_admitted origin .Y forward) = 0 := by
    funext row column
    rw [cut_cast, selected_description, uniform_numbers.2.1 origin forward]
    norm_num [qCut]
  have matrix_zero : strainMatrix small small_admitted spacings (CenteredRegressionEvaluation.lift small uniformCandidate) = 0 := by
    funext row column
    simp only [strainMatrix, links_zero, cuts_zero, Pi.zero_apply, mul_zero, sum_const_zero, zero_add, sub_self]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [matrix_zero]
    simp [rowGamma, rowPenalty, offMass, offPart]
    exact le_antisymm (Finset.sup_le (fun _ _ => le_rfl)) bot_le
  · simp [streamingGamma, streamingPenalty, links_zero, matrix_zero, offMass, offPart]
    exact le_antisymm (Finset.sup_le (fun _ _ => le_rfl)) bot_le
  · rw [Regressions.H_cast _ _ _ _ coefficients_exact, uniform_numbers.2.2.1]
    norm_num
  · rw [convection_cast _ _ _ _ coefficients_exact, uniform_numbers.2.2.2]
    norm_num
  · rfl

theorem thin_coefficient_control :
    kappa small spacings ^ 2 = 116 ∧ kappa thinTwo spacings ^ 2 = 152 := by
  rw [kappa_squared, kappa_squared, active_formula, active_formula]
  norm_num [spacings, CenteredSourceRegressions.spacings, small, thinTwo, triple, ny, component, Std.Array.make]

end Navier.Channel3.Certificate.BoundsRegressions
