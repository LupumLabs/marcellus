import Navier.Grid3.RadauMomentumTransport
import Navier.Grid3.MomentumMeaning

/-! Exact word-level assembly of one Radau endpoint divergence numerator.
The same admitted grid fixes all face indices. `CapturedFields` binds the
original words of one step to its source, stages, stored inverse spacings and
timestep. `RadauEndpointTermsCapture.Join` constructs this witness from the
owned selector under the layout and field premises. -/

namespace Navier.Grid3.RadauEndpointDivergence

open Aeneas Aeneas.Std Result Finset
open NavierArithmeticSource.reference.triple
open Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.TripleAdmission
open Navier.SourceProofs.Arithmetic.TripleRow
open Navier.SourceProofs.Arithmetic.MomentumAssembly (tripleTerm tripleTerm_rational)
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable MomentumTransport RadauMomentumTransport
open scoped NNReal

set_option autoImplicit false
set_option exponentiation.threshold 8192

structure FaceWords where
  front : Fin 3 → Std.U64
  back : Fin 3 → Std.U64

structure Words where
  source : FaceWords
  oneThird : FaceWords
  endpoint : FaceWords
  inverseSpacing : Fin 3 → Std.U64
  timestep : Std.U64

/-- Three factors in order are the positive tableau magnitude, the stored
inverse spacing, and the original face word. Each stencil is front minus back. -/
def axisTerms (words : Words) (axis : Fin 3) : List Term :=
  let c := words.inverseSpacing axis
  [tripleTerm false 0x4010000000000000#u64 c (words.source.front axis),
   tripleTerm true  0x4010000000000000#u64 c (words.source.back axis),
   tripleTerm true  0x4022000000000000#u64 c (words.oneThird.front axis),
   tripleTerm false 0x4022000000000000#u64 c (words.oneThird.back axis),
   tripleTerm false 0x4014000000000000#u64 c (words.endpoint.front axis),
   tripleTerm true  0x4014000000000000#u64 c (words.endpoint.back axis)]

def signedTerms (words : Words) : List Term :=
  axisTerms words 0 ++ axisTerms words 1 ++ axisTerms words 2

def firstGroup (words : Words) : Slice Term :=
  ⟨(signedTerms words).take 9, by simp [signedTerms, axisTerms]; scalar_tac⟩

def lastGroup (words : Words) : Slice Term :=
  ⟨(signedTerms words).drop 9, by simp [signedTerms, axisTerms]; scalar_tac⟩

theorem group_lengths (words : Words) :
    (firstGroup words).val.length = 9 ∧ (lastGroup words).val.length = 9 := by
  simp [firstGroup, lastGroup, signedTerms, axisTerms]

/-- Consecutive splitting retains order even across the middle axis. -/
theorem groups_append (words : Words) :
    (firstGroup words).val ++ (lastGroup words).val = signedTerms words :=
  List.take_append_drop 9 (signedTerms words)

private abbrev FiniteWord (word : Std.U64) : Prop :=
  SourceProofs.Word.exponent word < 2047

/-- Finiteness of all words fed to the two triple evaluations. -/
def WordsFinite (words : Words) : Prop :=
  ∀ axis : Fin 3, FiniteWord (words.inverseSpacing axis) ∧
    FiniteWord (words.source.front axis) ∧ FiniteWord (words.source.back axis) ∧
    FiniteWord (words.oneThird.front axis) ∧ FiniteWord (words.oneThird.back axis) ∧
    FiniteWord (words.endpoint.front axis) ∧ FiniteWord (words.endpoint.back axis)

private theorem axis_terms_finite (words : Words) (finite : WordsFinite words)
    (axis : Fin 3) (term : Term) (member : term ∈ axisTerms words axis) : RawFinite term := by
  obtain ⟨spacing, front₀, back₀, front₁, back₁, front₂, back₂⟩ := finite axis
  have four : FiniteWord 0x4010000000000000#u64 := by decide
  have nine : FiniteWord 0x4022000000000000#u64 := by decide
  have five : FiniteWord 0x4014000000000000#u64 := by decide
  simp only [axisTerms, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨four, spacing, front₀⟩
  · exact ⟨four, spacing, back₀⟩
  · exact ⟨nine, spacing, front₁⟩
  · exact ⟨nine, spacing, back₁⟩
  · exact ⟨five, spacing, front₂⟩
  · exact ⟨five, spacing, back₂⟩

/-- Both nine-term groups are within the existing 17-term admission domain. -/
theorem groups_admitted (words : Words) (finite : WordsFinite words) :
    InputAdmitted (firstGroup words) ∧ InputAdmitted (lastGroup words) := by
  have admitted (terms : Slice Term) (length : terms.val.length = 9)
      (subset : ∀ term ∈ terms.val, term ∈ signedTerms words) : InputAdmitted terms := by
    refine ⟨by rw [length]; decide, ?_⟩
    intro index _
    have member := subset (rawAt terms index) (List.getElem_mem (l := terms.val) index.isLt)
    simp only [signedTerms, List.mem_append] at member
    rcases member with (inside | inside) | inside
    · exact axis_terms_finite words finite 0 _ inside
    · exact axis_terms_finite words finite 1 _ inside
    · exact axis_terms_finite words finite 2 _ inside
  constructor
  · apply admitted _ (group_lengths words).1
    intro term member
    rw [← groups_append words, List.mem_append]
    exact Or.inl member
  · apply admitted _ (group_lengths words).2
    intro term member
    rw [← groups_append words, List.mem_append]
    exact Or.inr member

open Navier.SourceProofs.Arithmetic.Signed in
private theorem tableau_words :
    rationalWord 0x4000000000000000#u64 = 2 ∧
    rationalWord 0x4010000000000000#u64 = 4 ∧
    rationalWord 0x4022000000000000#u64 = 9 ∧
    rationalWord 0x4014000000000000#u64 = 5 := by
  norm_num [rationalWord, signedWord, SourceProofs.Word.magnitude, SourceProofs.Word.exponent,
    SourceProofs.Word.fraction]

private def wordDelta (words : FaceWords) (axis : Fin 3) : ℚ :=
  rationalWord (words.front axis) - rationalWord (words.back axis)

private def axisRational (words : Words) (axis : Fin 3) : ℚ :=
  rationalWord (words.inverseSpacing axis) *
    (4 * wordDelta words.source axis - 9 * wordDelta words.oneThird axis +
      5 * wordDelta words.endpoint axis)

private theorem axis_rational (words : Words) (axis : Fin 3) :
    ((axisTerms words axis).map rationalTerm).sum = axisRational words axis := by
  simp only [axisTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    tripleTerm_rational, tableau_words.2.1, tableau_words.2.2.1, tableau_words.2.2.2,
    Bool.false_eq_true, ↓reduceIte, axisRational, wordDelta]
  ring

private theorem terms_rational (words : Words) :
    ((signedTerms words).map rationalTerm).sum = ∑ axis : Fin 3, axisRational words axis := by
  simp only [signedTerms, List.map_append, List.sum_append, axis_rational, Fin.sum_univ_three]

variable (grid : Layout3) (admitted : AdmittedIntegerLayout grid)

/-- Word indices for the positive face and the negative-neighbor face. -/
def FaceBinding (cell : Cells grid) (words : FaceWords) (u : Faces grid → ℝ) : Prop :=
  ∀ axis : Fin 3,
    (rationalWord (words.front axis) : ℝ) = u (FaceTable.encode grid admitted (axis, cell)) ∧
    (rationalWord (words.back axis) : ℝ) =
      u (FaceTable.encode grid admitted (axis, neighbor grid admitted (axisOf axis) false cell))

/-- The stored inverse spacing is the coefficient of the real MAC model. -/
structure CapturedFields (cell : Cells grid) (words : Words) (c : Axis3 → ℝ≥0)
    (dt : ℝ) (old : Faces grid → ℝ) (stages : Stages grid) : Prop where
  source : FaceBinding grid admitted cell words.source old
  oneThird : FaceBinding grid admitted cell words.oneThird (stages 0)
  endpoint : FaceBinding grid admitted cell words.endpoint (stages 1)
  inverseSpacing : ∀ axis : Fin 3,
    (rationalWord (words.inverseSpacing axis) : ℝ) = (c (axisOf axis) : ℝ)
  timestep : (rationalWord words.timestep : ℝ) = dt

private theorem terms_eq_endpoint (cell : Cells grid) (words : Words) (c : Axis3 → ℝ≥0)
    {dt : ℝ} (step : 0 < dt) (old : Faces grid → ℝ) (stages : Stages grid)
    (capture : CapturedFields grid admitted cell words c dt old stages) :
    (((signedTerms words).map rationalTerm).sum : ℝ) =
      2 * dt * divergence grid admitted c (derivative grid dt old stages 1) cell := by
  rw [terms_rational, Rat.cast_sum, endpoint_derivative_divergence,
    mul_div_cancel₀ _ (by positivity : (2 : ℝ) * dt ≠ 0)]
  simp only [MomentumTransport.divergence, Stencils.divergence_stencil, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro axis _
  unfold axisRational wordDelta
  push_cast
  rw [capture.inverseSpacing axis, (capture.source axis).1, (capture.source axis).2,
    (capture.oneThird axis).1, (capture.oneThird axis).2,
    (capture.endpoint axis).1, (capture.endpoint axis).2]
  ring

/-- The exact returned values from the two existing evaluators add to the
scaled endpoint derivative divergence. -/
theorem returned_sum_eq_endpoint (cell : Cells grid) (words : Words)
    (c : Axis3 → ℝ≥0) {dt : ℝ} (step : 0 < dt) (old : Faces grid → ℝ)
    (stages : Stages grid) (capture : CapturedFields grid admitted cell words c dt old stages)
    (first last : Row) (firstCall : evaluate (firstGroup words) = ok (.Ok first))
    (lastCall : evaluate (lastGroup words) = ok (.Ok last)) :
    MomentumMeaning.returnedReal first + MomentumMeaning.returnedReal last =
      2 * dt * divergence grid admitted c (derivative grid dt old stages 1) cell := by
  have assembled : MomentumMeaning.returnedReal first + MomentumMeaning.returnedReal last =
      (((signedTerms words).map rationalTerm).sum : ℝ) := by
    rw [← groups_append words, List.map_append, List.sum_append, Rat.cast_add]
    exact congrArg₂ (· + ·)
      (congrArg (fun q : ℚ => (q : ℝ)) (successful_rational _ first firstCall))
      (congrArg (fun q : ℚ => (q : ℝ)) (successful_rational _ last lastCall))
  exact assembled.trans (terms_eq_endpoint grid admitted cell words c step old stages capture)

/-- The magnitude sum fits the existing 6336-bit accumulator, including when
the two rows have equal signs. -/
theorem merger_headroom (words : Words) (first last : Row)
    (firstCall : evaluate (firstGroup words) = ok (.Ok first))
    (lastCall : evaluate (lastGroup words) = ok (.Ok last)) :
    denote first.numerator + denote last.numerator < 2 ^ 6300 := by
  have firstFits := (successful_exact _ first firstCall).2.2.2.2.2
  have lastFits := (successful_exact _ last lastCall).2.2.2.2.2
  calc
    _ < 2 ^ 6299 + 2 ^ 6299 := Nat.add_lt_add firstFits lastFits
    _ = 2 ^ 6300 := ((pow_succ (2 : ℕ) 6299).trans (Nat.mul_two _)).symm

/-- Signed integer units of `2⁻³²²²` in a returned evaluator row. -/
def rowUnits (row : Row) : ℤ :=
  if row.negative then -(denote row.numerator : ℤ) else (denote row.numerator : ℤ)

private theorem row_real (row : Row) :
    MomentumMeaning.returnedReal row = (rowUnits row : ℝ) / 2 ^ 3222 := by
  simp only [MomentumMeaning.returnedReal, rowUnits, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat, apply_ite, Rat.cast_neg, Rat.cast_natCast, Int.cast_neg, Int.cast_natCast]

/-- Multiplying the original cap and timestep words by two is exact in the
same integer units as the evaluator output. -/
def thresholdTerm (timestep bound : Std.U64) : Term :=
  tripleTerm false 0x4000000000000000#u64 timestep bound

private theorem threshold_real (timestep bound : Std.U64) :
    (wordTermValue (thresholdTerm timestep bound) : ℝ) / 2 ^ 3222 =
      2 * (rationalWord timestep : ℝ) * (rationalWord bound : ℝ) := by
  have repr := congrArg (fun q : ℚ => (q : ℝ)) (term_denotes (thresholdTerm timestep bound))
  simpa only [thresholdTerm, tripleTerm_rational, tableau_words.1, Bool.false_eq_true, ↓reduceIte,
    Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_mul] using repr

/-- A single signed integer threshold comparison is equivalent to the real
absolute divergence cap. The group contributions cancel before taking `abs`. -/
theorem integer_cap_iff (cell : Cells grid) (words : Words) (c : Axis3 → ℝ≥0)
    {dt : ℝ} (step : 0 < dt) (old : Faces grid → ℝ) (stages : Stages grid)
    (capture : CapturedFields grid admitted cell words c dt old stages)
    (first last : Row) (firstCall : evaluate (firstGroup words) = ok (.Ok first))
    (lastCall : evaluate (lastGroup words) = ok (.Ok last)) (bound : Std.U64) :
    |rowUnits first + rowUnits last| ≤ wordTermValue (thresholdTerm words.timestep bound) ↔
      |divergence grid admitted c (derivative grid dt old stages 1) cell| ≤
        (rationalWord bound : ℝ) := by
  have scale : 0 < (2 : ℝ) ^ 3222 := by positivity
  have doubled : 0 < 2 * dt := by positivity
  calc
    _ ↔ |((rowUnits first + rowUnits last : ℤ) : ℝ) / 2 ^ 3222| ≤
        (wordTermValue (thresholdTerm words.timestep bound) : ℝ) / 2 ^ 3222 := by
      rw [abs_div, abs_of_pos scale, div_le_div_iff_of_pos_right scale, ← Int.cast_abs, Int.cast_le]
    _ ↔ _ := by
      rw [Int.cast_add, add_div, ← row_real, ← row_real,
        returned_sum_eq_endpoint grid admitted cell words c step old stages capture first last
          firstCall lastCall,
        threshold_real, capture.timestep, abs_mul, abs_of_pos doubled,
        mul_le_mul_iff_right₀ doubled]

end Navier.Grid3.RadauEndpointDivergence

/-- info: 'Navier.Grid3.RadauEndpointDivergence.groups_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.RadauEndpointDivergence.groups_admitted

/-- info: 'Navier.Grid3.RadauEndpointDivergence.returned_sum_eq_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.RadauEndpointDivergence.returned_sum_eq_endpoint

/-- info: 'Navier.Grid3.RadauEndpointDivergence.merger_headroom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.RadauEndpointDivergence.merger_headroom

/-- info: 'Navier.Grid3.RadauEndpointDivergence.integer_cap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.RadauEndpointDivergence.integer_cap_iff
