import Navier.Endpoint.Plan
import Mathlib.Data.Finset.Max

/-! Finite policy search produces a request-bound plan or a proved policy refusal. -/

namespace Navier.Endpoint.Uniformization

structure PrecisionPolicy where
  rungs : Finset Nat
  degreeLimit : Nat

structure AdmissionInput (request : Request) where
  active : 0 < request.ring.outgoing
  scale : ℚ
  scale_positive : 0 < scale
  normalized : request.source.mass ≤ scale
  allowance : ℚ
  allowance_positive : 0 < allowance

def AdmissionInput.tailChoices {request : Request} (input : AdmissionInput request)
    (policy : PrecisionPolicy) : Finset Nat :=
  (Finset.range (policy.rungs.sup id + 1)).filter fun r =>
    0 < r ∧ 2 * request.source.mass / (2 : ℚ) ^ r ≤ input.allowance

structure TailChoice {request : Request} (input : AdmissionInput request) (policy : PrecisionPolicy) where
  bits : TailBits
  member : bits.val ∈ input.tailChoices policy
  least : ∀ r ∈ input.tailChoices policy, bits.val ≤ r

def TailChoice.degree {request : Request} {input : AdmissionInput request} {policy : PrecisionPolicy}
    (choice : TailChoice input policy) : Nat := capDegree (requestStiffness request) choice.bits

theorem TailChoice.tail_within {request : Request} {input : AdmissionInput request} {policy : PrecisionPolicy}
    (choice : TailChoice input policy) : 2 * request.source.mass * choice.bits.fraction ≤ input.allowance := by
  have bound := (Finset.mem_filter.mp choice.member).2.2
  simpa only [TailBits.fraction, mul_one_div] using bound

def AdmissionInput.precisionChoices {request : Request} (input : AdmissionInput request)
    (policy : PrecisionPolicy) (tail : TailChoice input policy) : Finset Nat :=
  policy.rungs.filter fun p => tail.bits.val ≤ p ∧
    (requestStiffness request).val ≤ (Grid.mk p).scale ∧
    input.scale * (radiusCoefficient request.ring.cells (requestStiffness request) tail.degree : ℚ) /
      (Grid.mk p).scale ≤ input.allowance

structure DyadicFeasible {request : Request} (input : AdmissionInput request) (policy : PrecisionPolicy)
    (bits : TailBits) (precision : Nat) : Prop where
  offered : precision ∈ policy.rungs
  supports : bits.val ≤ precision
  tail : 2 * request.source.mass / (2 : ℚ) ^ bits.val ≤ input.allowance
  degree : capDegree (requestStiffness request) bits ≤ policy.degreeLimit
  resolved : (requestStiffness request).val ≤ (Grid.mk precision).scale
  arithmetic : input.scale *
    (radiusCoefficient request.ring.cells (requestStiffness request) (capDegree (requestStiffness request) bits) : ℚ) /
      (Grid.mk precision).scale ≤ input.allowance

theorem DyadicFeasible.tail_member {request : Request} {input : AdmissionInput request} {policy : PrecisionPolicy}
    {bits : TailBits} {precision : Nat} (feasible : DyadicFeasible input policy bits precision) :
    bits.val ∈ input.tailChoices policy := by
  have maximum : precision ≤ policy.rungs.sup id := Finset.le_sup (f := id) feasible.offered
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (feasible.supports.trans maximum)), bits.property, feasible.tail⟩

theorem TailChoice.degree_le {request : Request} {input : AdmissionInput request} {policy : PrecisionPolicy}
    (choice : TailChoice input policy) {bits : TailBits} {precision : Nat}
    (feasible : DyadicFeasible input policy bits precision) :
    choice.degree ≤ capDegree (requestStiffness request) bits :=
  capDegree_monotone _ (choice.least _ feasible.tail_member)

theorem TailChoice.precision_member {request : Request} {input : AdmissionInput request} {policy : PrecisionPolicy}
    (choice : TailChoice input policy) {bits : TailBits} {precision : Nat}
    (feasible : DyadicFeasible input policy bits precision) :
    precision ∈ input.precisionChoices policy choice := by
  have coefficient := radiusCoefficient_monotone request.ring.cells (requestStiffness request) (choice.degree_le feasible)
  have scaled := mul_le_mul_of_nonneg_left (show
      (radiusCoefficient request.ring.cells (requestStiffness request) choice.degree : ℚ) ≤
      (radiusCoefficient request.ring.cells (requestStiffness request) (capDegree (requestStiffness request) bits) : ℚ)
      by exact_mod_cast coefficient) input.scale_positive.le
  have arithmetic := div_le_div_of_nonneg_right scaled (Grid.scale_positive ⟨precision⟩).le
  exact Finset.mem_filter.mpr ⟨feasible.offered,
    (choice.least _ feasible.tail_member).trans feasible.supports, feasible.resolved, arithmetic.trans feasible.arithmetic⟩

structure PrecisionChoice {request : Request} {input : AdmissionInput request} {policy : PrecisionPolicy}
    (tail : TailChoice input policy) where
  bits : Nat
  member : bits ∈ input.precisionChoices policy tail
  least : ∀ p ∈ input.precisionChoices policy tail, bits ≤ p

theorem PrecisionChoice.le_feasible {request : Request} {input : AdmissionInput request}
    {policy : PrecisionPolicy} {tail : TailChoice input policy} (choice : PrecisionChoice tail)
    {bits : TailBits} {precision : Nat} (feasible : DyadicFeasible input policy bits precision) :
    choice.bits ≤ precision := choice.least _ (tail.precision_member feasible)

def PrecisionChoice.plan {request : Request} {input : AdmissionInput request} {policy : PrecisionPolicy}
    {tail : TailChoice input policy} (choice : PrecisionChoice tail) : Plan request where
  active := input.active
  scale := input.scale
  scale_positive := input.scale_positive
  normalized := input.normalized
  grid := ⟨choice.bits⟩
  resolved := (Finset.mem_filter.mp choice.member).2.2.1
  tail := .dyadic tail.bits tail.degree le_rfl

theorem PrecisionChoice.arithmetic_within {request : Request} {input : AdmissionInput request}
    {policy : PrecisionPolicy} {tail : TailChoice input policy} (choice : PrecisionChoice tail) :
    choice.plan.arithmeticRadius ≤ input.allowance :=
  (Finset.mem_filter.mp choice.member).2.2.2

theorem PrecisionChoice.tail_within {request : Request} {input : AdmissionInput request}
    {policy : PrecisionPolicy} {tail : TailChoice input policy} (choice : PrecisionChoice tail) :
    choice.plan.tailRadius ≤ input.allowance := tail.tail_within

theorem PrecisionChoice.feasible {request : Request} {input : AdmissionInput request}
    {policy : PrecisionPolicy} {tail : TailChoice input policy} (choice : PrecisionChoice tail)
    (within : tail.degree ≤ policy.degreeLimit) : DyadicFeasible input policy tail.bits choice.bits where
  offered := (Finset.mem_filter.mp choice.member).1
  supports := (Finset.mem_filter.mp choice.member).2.1
  tail := (Finset.mem_filter.mp tail.member).2.2
  degree := within
  resolved := (Finset.mem_filter.mp choice.member).2.2.1
  arithmetic := (Finset.mem_filter.mp choice.member).2.2.2

inductive AdmissionResult {request : Request} (input : AdmissionInput request) (policy : PrecisionPolicy) where
  | noTail (empty : input.tailChoices policy = ∅)
  | degreeCap (tail : TailChoice input policy) (exceeds : policy.degreeLimit < tail.degree)
  | noPrecision (tail : TailChoice input policy) (within : tail.degree ≤ policy.degreeLimit)
      (empty : input.precisionChoices policy tail = ∅)
  | admitted (tail : TailChoice input policy) (within : tail.degree ≤ policy.degreeLimit)
      (precision : PrecisionChoice tail)

def AdmissionInput.admit {request : Request} (input : AdmissionInput request) (policy : PrecisionPolicy) :
    AdmissionResult input policy :=
  if hasTail : (input.tailChoices policy).Nonempty then
    let r := (input.tailChoices policy).min' hasTail
    have member : r ∈ input.tailChoices policy := Finset.min'_mem _ _
    let tail : TailChoice input policy :=
      ⟨⟨r, (Finset.mem_filter.mp member).2.1⟩, member, fun _ h => Finset.min'_le _ _ h⟩
    if within : tail.degree ≤ policy.degreeLimit then
      if hasPrecision : (input.precisionChoices policy tail).Nonempty then
        .admitted tail within
          ⟨(input.precisionChoices policy tail).min' hasPrecision, Finset.min'_mem _ _,
            fun _ h => Finset.min'_le _ _ h⟩
      else .noPrecision tail within (Finset.not_nonempty_iff_eq_empty.mp hasPrecision)
    else .degreeCap tail (Nat.lt_of_not_ge within)
  else .noTail (Finset.not_nonempty_iff_eq_empty.mp hasTail)

def AdmissionResult.isAdmitted {request : Request} {input : AdmissionInput request} {policy : PrecisionPolicy} :
    AdmissionResult input policy → Bool
  | .admitted _ _ _ => true
  | _ => false

theorem AdmissionResult.admitted_iff {request : Request} {input : AdmissionInput request} {policy : PrecisionPolicy}
    (result : AdmissionResult input policy) :
    result.isAdmitted = true ↔ ∃ bits precision, DyadicFeasible input policy bits precision := by
  cases result with
  | noTail empty =>
    constructor
    · simp [isAdmitted]
    · rintro ⟨bits, precision, feasible⟩
      have member := feasible.tail_member
      rw [empty] at member
      exact (Finset.notMem_empty _ member).elim
  | degreeCap tail exceeds =>
    constructor
    · simp [isAdmitted]
    · rintro ⟨bits, precision, feasible⟩
      exact (Nat.not_lt_of_ge ((tail.degree_le feasible).trans feasible.degree) exceeds).elim
  | noPrecision tail _ empty =>
    constructor
    · simp [isAdmitted]
    · rintro ⟨bits, precision, feasible⟩
      have member := tail.precision_member feasible
      rw [empty] at member
      exact (Finset.notMem_empty _ member).elim
  | admitted tail within precision =>
    exact ⟨fun _ => ⟨tail.bits, precision.bits, precision.feasible within⟩, fun _ => rfl⟩

end Navier.Endpoint.Uniformization

/-- info: 'Navier.Endpoint.Uniformization.PrecisionPolicy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PrecisionPolicy

/-- info: 'Navier.Endpoint.Uniformization.AdmissionInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.AdmissionInput

/-- info: 'Navier.Endpoint.Uniformization.AdmissionInput.tailChoices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.AdmissionInput.tailChoices

/-- info: 'Navier.Endpoint.Uniformization.TailChoice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailChoice

/-- info: 'Navier.Endpoint.Uniformization.TailChoice.degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailChoice.degree

/-- info: 'Navier.Endpoint.Uniformization.TailChoice.tail_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailChoice.tail_within

/-- info: 'Navier.Endpoint.Uniformization.AdmissionInput.precisionChoices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.AdmissionInput.precisionChoices

/-- info: 'Navier.Endpoint.Uniformization.DyadicFeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.DyadicFeasible

/-- info: 'Navier.Endpoint.Uniformization.DyadicFeasible.tail_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.DyadicFeasible.tail_member

/-- info: 'Navier.Endpoint.Uniformization.TailChoice.degree_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailChoice.degree_le

/-- info: 'Navier.Endpoint.Uniformization.TailChoice.precision_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailChoice.precision_member

/-- info: 'Navier.Endpoint.Uniformization.PrecisionChoice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PrecisionChoice

/-- info: 'Navier.Endpoint.Uniformization.PrecisionChoice.le_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PrecisionChoice.le_feasible

/-- info: 'Navier.Endpoint.Uniformization.PrecisionChoice.plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PrecisionChoice.plan

/-- info: 'Navier.Endpoint.Uniformization.PrecisionChoice.arithmetic_within' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PrecisionChoice.arithmetic_within

/-- info: 'Navier.Endpoint.Uniformization.PrecisionChoice.tail_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PrecisionChoice.tail_within

/-- info: 'Navier.Endpoint.Uniformization.PrecisionChoice.feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.PrecisionChoice.feasible

/-- info: 'Navier.Endpoint.Uniformization.AdmissionResult' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.AdmissionResult

/-- info: 'Navier.Endpoint.Uniformization.AdmissionInput.admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.AdmissionInput.admit

/-- info: 'Navier.Endpoint.Uniformization.AdmissionResult.isAdmitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.AdmissionResult.isAdmitted

/-- info: 'Navier.Endpoint.Uniformization.AdmissionResult.admitted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.AdmissionResult.admitted_iff
