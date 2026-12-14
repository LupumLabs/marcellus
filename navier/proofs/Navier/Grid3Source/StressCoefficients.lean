import Navier.Grid3Source.StressIncidence
import Navier.Arithmetic.MomentumAssembly

/-! Literal original coefficient triples and their exact finite interpretation.
The structural bridge preserves all three factors and the subtract flag. Exact
authority covers the two-term coefficient, not native force/work products. -/

namespace Navier.Grid3Source.StressCoefficients

open Aeneas Aeneas.Std Result WP Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open NavierGrid3Source.cartesian.stokes3.stress.words
open Navier.Grid3 Navier.Grid3.FaceTable Navier.Grid3.MomentumTransport
open Navier.SourceProofs
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.TripleAdmission Navier.SourceProofs.Arithmetic.TripleRow
open Navier.SourceProofs.Arithmetic.FiniteDecoding Navier.SourceProofs.Arithmetic.Signed
open scoped NNReal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

noncomputable section

abbrev SourceTerm := NavierGrid3Source.reference.triple.Term
abbrev ArithmeticTerm := NavierArithmeticSource.reference.triple.Term

def sourceTerms (nu inverse rate : U64) : Array SourceTerm 2#usize := Array.make 2#usize
  [⟨Array.make 3#usize [nu, inverse, inverse], false⟩,
   ⟨Array.make 3#usize [rate, coefficient_terms.ONE, coefficient_terms.ONE], true⟩]

theorem coefficient_terms_source (nu inverse rate : U64) :
    coefficient_terms nu inverse rate = ok (sourceTerms nu inverse rate) := rfl

theorem returned_terms (nu inverse rate : U64) (returned : Array SourceTerm 2#usize)
    (actual : coefficient_terms nu inverse rate = ok returned) : returned = sourceTerms nu inverse rate :=
  Result.ok.inj (actual.symm.trans (coefficient_terms_source nu inverse rate))

theorem one_original : coefficient_terms.ONE = 4607182418800017408#u64 := by
  unfold coefficient_terms.ONE
  rfl

theorem one_arithmetic : coefficient_terms.ONE = NavierArithmeticSource.reference.momentum.ONE := by
  rw [one_original, MomentumAssembly.one_bits]

/-- A field-for-field conversion between the two independently captured types. -/
def arithmeticTerm (term : SourceTerm) : ArithmeticTerm := ⟨term.factors, term.subtract⟩

theorem arithmeticTerm_fields (term : SourceTerm) :
    (arithmeticTerm term).factors = term.factors ∧ (arithmeticTerm term).subtract = term.subtract := ⟨rfl, rfl⟩

def arithmeticArray (terms : Array SourceTerm 2#usize) : Array ArithmeticTerm 2#usize :=
  ⟨terms.val.map arithmeticTerm, by simp only [List.length_map, terms.property]⟩

def arithmeticSlice (terms : Array SourceTerm 2#usize) : Slice ArithmeticTerm := (arithmeticArray terms).to_slice

theorem source_slice (nu inverse rate : U64) :
    arithmeticSlice (sourceTerms nu inverse rate) =
      (Array.make 2#usize [MomentumAssembly.tripleTerm false nu inverse inverse,
        MomentumAssembly.tripleTerm true rate NavierArithmeticSource.reference.momentum.ONE
          NavierArithmeticSource.reference.momentum.ONE]).to_slice := by
  simp only [arithmeticSlice, arithmeticArray, sourceTerms, arithmeticTerm,
    Array.make, List.map_cons, List.map_nil, one_arithmetic, MomentumAssembly.tripleTerm]

def WordsFinite (nu inverse rate : U64) : Prop :=
  Word.exponent nu < 2047 ∧ Word.exponent inverse < 2047 ∧ Word.exponent rate < 2047

theorem source_admitted_iff (nu inverse rate : U64) :
    InputAdmitted (arithmeticSlice (sourceTerms nu inverse rate)) ↔ WordsFinite nu inverse rate := by
  rw [source_slice]
  constructor
  · intro admitted
    have first := admitted.2 ⟨0, by change (0 : ℕ) < 2; decide⟩ (by change (0 : ℕ) < 2; decide)
    have second := admitted.2 ⟨1, by change (1 : ℕ) < 2; decide⟩ (by change (1 : ℕ) < 2; decide)
    simp only [rawAt, Array.to_slice, Array.make, List.getElem_cons_zero,
      List.getElem_cons_succ, MomentumAssembly.tripleTerm, RawFinite, rawFactor] at first second
    exact ⟨first.1, first.2.1, second.1⟩
  · rintro ⟨nu_finite, inverse_finite, rate_finite⟩
    refine ⟨by change (2 : ℕ) ≤ 17; decide, ?_⟩
    intro cell _
    have bound : cell.val < 2 := cell.isLt
    have slots : cell.val = 0 ∨ cell.val = 1 := by omega
    rcases slots with zero | one
    · simpa [rawAt, Array.to_slice, Array.make, zero,
        MomentumAssembly.tripleTerm, RawFinite, rawFactor] using
        And.intro nu_finite (And.intro inverse_finite inverse_finite)
    · simpa [rawAt, Array.to_slice, Array.make, one,
        MomentumAssembly.tripleTerm, RawFinite, rawFactor] using
        And.intro rate_finite (And.intro MomentumAssembly.one_finite MomentumAssembly.one_finite)

def rationalCoefficient (terms : Array SourceTerm 2#usize) : ℚ :=
  ((arithmeticSlice terms).val.map rationalTerm).sum

theorem source_rational (nu inverse rate : U64) :
    rationalCoefficient (sourceTerms nu inverse rate) =
      rationalWord nu * rationalWord inverse * rationalWord inverse - rationalWord rate := by
  simp only [rationalCoefficient, source_slice, Array.to_slice, Array.make, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, MomentumAssembly.tripleTerm_rational,
    MomentumAssembly.one_rational, Bool.false_eq_true, ite_false, ite_true, mul_one, add_zero]
  ring

theorem returned_rational (nu inverse rate : U64) (returned : Array SourceTerm 2#usize)
    (actual : coefficient_terms nu inverse rate = ok returned) :
    rationalCoefficient returned = rationalWord nu * rationalWord inverse * rationalWord inverse - rationalWord rate := by
  rw [returned_terms nu inverse rate returned actual]
  exact source_rational nu inverse rate

def terms (nu inverse rate : U64) : Array SourceTerm 2#usize := Classical.choose
  (show ∃ result, coefficient_terms nu inverse rate = ok result from ⟨_, coefficient_terms_source nu inverse rate⟩)

theorem terms_source (nu inverse rate : U64) : coefficient_terms nu inverse rate = ok (terms nu inverse rate) :=
  Classical.choose_spec (show ∃ result, coefficient_terms nu inverse rate = ok result from
    ⟨_, coefficient_terms_source nu inverse rate⟩)

theorem terms_eq (nu inverse rate : U64) : terms nu inverse rate = sourceTerms nu inverse rate :=
  returned_terms nu inverse rate _ (terms_source nu inverse rate)

theorem evaluation_success (nu inverse rate : U64) (finite : WordsFinite nu inverse rate) :
    ∃ row : NavierArithmeticSource.reference.triple.Row,
      NavierArithmeticSource.reference.triple.evaluate (arithmeticSlice (terms nu inverse rate)) = ok (.Ok row) ∧
      row.terms = arithmeticSlice (terms nu inverse rate) ∧
      (if row.negative then -(denote row.numerator : ℚ) else denote row.numerator) / 2^3222 =
        rationalWord nu * rationalWord inverse * rationalWord inverse - rationalWord rate := by
  have admitted : InputAdmitted (arithmeticSlice (terms nu inverse rate)) := by
    rw [terms_eq]
    exact (source_admitted_iff nu inverse rate).2 finite
  obtain ⟨row, called, retained, _⟩ := evaluate_admitted _ admitted
  refine ⟨row, called, retained, ?_⟩
  exact (successful_rational _ row called).trans (returned_rational nu inverse rate _ (terms_source nu inverse rate))

theorem evaluation_refusal (nu inverse rate : U64) (not_finite : ¬WordsFinite nu inverse rate) :
    ∃ error : NavierArithmeticSource.reference.triple.Error,
      NavierArithmeticSource.reference.triple.evaluate (arithmeticSlice (terms nu inverse rate)) = ok (.Err error) := by
  obtain ⟨returned, called, specification⟩ := spec_imp_exists (evaluate_spec (arithmeticSlice (terms nu inverse rate)))
  cases returned with
  | Err error => exact ⟨error, called⟩
  | Ok row =>
    have finite := specification.1
    rw [terms_eq] at finite
    exact False.elim (not_finite ((source_admitted_iff nu inverse rate).1 finite))

def realWord (word : U64) : ℝ := (rationalWord word : ℝ)

theorem decoded_real (word : U64) (decoded : NavierArithmeticSource.binary64.Finite)
    (valid : FiniteDecoded word decoded) :
    realWord word = (scaledFinite decoded : ℝ) / 2^1074 := by
  have signed := decoded_signed word decoded valid
  simp only [realWord, rationalWord, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat, signed]

/-- Admission supplies an actual finite decoder result, even for signed zero or subnormals. -/
theorem finite_real (word : U64) (finite : Word.exponent word < 2047) :
    ∃ decoded : NavierArithmeticSource.binary64.Finite,
      NavierArithmeticSource.binary64.Finite.from_bits word = ok (some decoded) ∧
      FiniteDecoded word decoded ∧ realWord word = (scaledFinite decoded : ℝ) / 2^1074 := by
  obtain ⟨returned, called, specification⟩ := spec_imp_exists (finite_from_bits_spec word)
  cases returned with
  | none => exact False.elim (by omega)
  | some decoded => exact ⟨decoded, called, specification, decoded_real word decoded specification⟩

/-- Physical coefficient meaning is explicit and keeps every original word. -/
structure Interpretation (s rate : Axis3 → ℝ≥0) (nu : ℝ) where
  viscosity : U64
  spacing : Axis3 → U64
  solverRate : Axis3 → U64
  viscosity_finite : Word.exponent viscosity < 2047
  spacing_finite : ∀ axis, Word.exponent (spacing axis) < 2047
  rate_finite : ∀ axis, Word.exponent (solverRate axis) < 2047
  viscosity_value : realWord viscosity = nu
  spacing_value : ∀ axis, realWord (spacing axis) = (s axis : ℝ)
  rate_value : ∀ axis, realWord (solverRate axis) = (rate axis : ℝ)

def wordCoefficient {s rate : Axis3 → ℝ≥0} {nu : ℝ} (words : Interpretation s rate nu) (direction : Fin 3) : ℝ :=
  (rationalCoefficient (terms words.viscosity (words.spacing (axisOf direction))
    (words.solverRate (axisOf direction))) : ℝ)

theorem wordCoefficient_eq {s rate : Axis3 → ℝ≥0} {nu : ℝ} (words : Interpretation s rate nu) (direction : Fin 3) :
    wordCoefficient words direction = Navier.Grid3.StressFlux.coefficient s rate nu direction := by
  unfold wordCoefficient
  rw [returned_rational _ _ _ _ (terms_source _ _ _)]
  push_cast
  change realWord words.viscosity * realWord (words.spacing (axisOf direction)) *
    realWord (words.spacing (axisOf direction)) - realWord (words.solverRate (axisOf direction)) = _
  rw [words.viscosity_value, words.spacing_value, words.rate_value]
  rfl

variable (grid : Layout3) (admitted : AdmittedIntegerLayout grid)

def sourceCorrection {s rate : Axis3 → ℝ≥0} {nu : ℝ} (words : Interpretation s rate nu)
    (u : Faces grid → ℝ) (face : Faces grid) : ℝ :=
  ∑ direction : Fin 3, wordCoefficient words direction * Navier.Grid3.StressFlux.centeredJump grid admitted
    direction (faceValue grid admitted u (FaceTable.decode grid admitted face).1) (FaceTable.decode grid admitted face).2

theorem sourceCorrection_eq {s rate : Axis3 → ℝ≥0} {nu : ℝ} (words : Interpretation s rate nu)
    (u : Faces grid → ℝ) (face : Faces grid) :
    sourceCorrection grid admitted words u face = Navier.Grid3.StressFlux.correction grid admitted s rate nu u face := by
  simp only [sourceCorrection, wordCoefficient_eq, Navier.Grid3.StressFlux.correction,
    Navier.Grid3.StressFlux.correctionComponent]

def sourceCoefficientDissipation {s rate : Axis3 → ℝ≥0} {nu : ℝ} (words : Interpretation s rate nu)
    (volume : ℝ) (u : Faces grid → ℝ) : ℝ :=
  volume * Navier.Grid3.StressWork.jumpLoss grid admitted (wordCoefficient words) u

theorem sourceCoefficientDissipation_eq {s rate : Axis3 → ℝ≥0} {nu : ℝ} (words : Interpretation s rate nu)
    (volume : ℝ) (u : Faces grid → ℝ) :
    sourceCoefficientDissipation grid admitted words volume u =
      Navier.Grid3.StressWork.coefficientDissipation grid admitted s rate nu volume u := by
  have weights : wordCoefficient words = Navier.Grid3.StressFlux.coefficient s rate nu :=
    funext (wordCoefficient_eq words)
  rw [sourceCoefficientDissipation, weights]
  rfl

theorem source_force_with_original_coefficients {s rate : Axis3 → ℝ≥0} {nu : ℝ}
    (words : Interpretation s rate nu) (u : Faces grid → ℝ) (p : Cells grid → ℝ) (face : Faces grid) :
    StressIncidence.sourceForce grid admitted s nu u p face =
      ((Viscosity.model grid admitted rate).rhs u face - (FaceTable.model grid admitted s).gradient p face) +
      nu * (FaceTable.model grid admitted s).gradient (divergence grid admitted s u) face +
      sourceCorrection grid admitted words u face := by
  rw [sourceCorrection_eq]
  exact StressIncidence.source_force_closure grid admitted s rate nu u p face

theorem source_work_with_original_coefficients {s rate : Axis3 → ℝ≥0} {nu : ℝ}
    (words : Interpretation s rate nu) (volume : ℝ) (u : Faces grid → ℝ) (p : Cells grid → ℝ) :
    StressIncidence.sourceStressPower grid admitted s nu volume u p =
      Navier.Grid3.StressWork.pressurePower grid admitted s volume u p -
      Navier.Grid3.StressWork.solverDissipation grid admitted rate volume u -
      Navier.Grid3.StressWork.divergenceDissipation grid admitted s nu volume u -
      sourceCoefficientDissipation grid admitted words volume u := by
  rw [sourceCoefficientDissipation_eq]
  exact StressIncidence.source_signed_work grid admitted s rate nu volume u p

theorem source_dissipation_decomposition {s rate : Axis3 → ℝ≥0} {nu : ℝ}
    (words : Interpretation s rate nu) (volume : ℝ) (u : Faces grid → ℝ) :
    Navier.Grid3.StressWork.symmetricStrainDissipation grid admitted s nu volume u =
      Navier.Grid3.StressWork.solverDissipation grid admitted rate volume u +
      Navier.Grid3.StressWork.divergenceDissipation grid admitted s nu volume u +
      sourceCoefficientDissipation grid admitted words volume u := by
  rw [sourceCoefficientDissipation_eq]
  exact Navier.Grid3.StressWork.dissipation_decomposition grid admitted s rate nu volume u

end
end Navier.Grid3Source.StressCoefficients
