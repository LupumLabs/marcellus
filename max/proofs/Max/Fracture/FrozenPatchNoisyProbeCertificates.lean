import Max.Fracture.FrozenPatchLifetimeHeat
import Max.Arithmetic.FiniteProbeRecovery
import Max.Arithmetic.RationalPolynomial

/-! # Exact certificates for noisy frozen-patch heat reads

The record keeps each raw read at its original index. A certificate checks a
rational polynomial identity on each nondegenerate active interval and evaluates
singleton support points directly. The same multipliers give an exact debit for the
original independent error bounds. A checked rational state gives a separate
witness of compatibility. Both replay entry points require a caller budget.
-/

namespace Max.FrozenPatchNoisyProbeCertificates

open scoped BigOperators
set_option autoImplicit false

structure RawRead where
  epoch : ℕ
  voltage : ℚ
  observed : ℚ
  radius : ℚ

structure Record where
  mass : ℚ
  floor : ℚ
  reads : Array RawRead

/-- Check finite predicates in a single traversal of their indices. -/
@[implicit_reducible] private def decideEveryIndex {n : ℕ} {p : Fin n → Prop} [DecidablePred p] :
    Decidable (∀ i, p i) :=
  decidable_of_iff ((List.finRange n).all (fun i => decide (p i)) = true)
    (by simp [List.all_eq_true])

attribute [local instance 2000] decideEveryIndex

def Record.readAt (record : Record) (j : Fin record.reads.size) : RawRead :=
  record.reads[j.val]'j.isLt

def Record.Valid (record : Record) : Prop :=
  0 < record.mass ∧ 0 < record.floor ∧ record.floor ≤ 1 ∧
    (∀ j, 0 ≤ (record.readAt j).radius) ∧
    record.reads.toList.Pairwise (fun earlier later => earlier.epoch ≤ later.epoch)

private def epochsOrdered (reads : Array RawRead) : Prop :=
  ∀ j : Fin (reads.size - 1),
    (reads[j.val]'(by have := j.isLt; omega)).epoch ≤
      (reads[j.val + 1]'(by have := j.isLt; omega)).epoch

private theorem epochsOrdered_pairwise (reads : Array RawRead) :
    epochsOrdered reads ↔ reads.toList.Pairwise (fun earlier later => earlier.epoch ≤ later.epoch) := by
  letI : Trans (fun earlier later : RawRead => earlier.epoch ≤ later.epoch)
      (fun earlier later : RawRead => earlier.epoch ≤ later.epoch)
      (fun earlier later : RawRead => earlier.epoch ≤ later.epoch) := ⟨Nat.le_trans⟩
  rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem]
  simp only [epochsOrdered, Array.length_toList, Array.getElem_toList]
  constructor
  · intro checked j hj
    exact checked ⟨j, by omega⟩
  · intro checked j
    exact checked j.val (by have := j.isLt; omega)

instance (record : Record) : Decidable record.Valid := by
  letI : Decidable (epochsOrdered record.reads) := by unfold epochsOrdered; infer_instance
  letI : Decidable (record.reads.toList.Pairwise (fun earlier later => earlier.epoch ≤ later.epoch)) :=
    decidable_of_iff (epochsOrdered record.reads) (epochsOrdered_pairwise record.reads)
  unfold Record.Valid
  infer_instance

theorem Record.Valid.radius_nonnegative {record : Record} (valid : record.Valid)
    (j : Fin record.reads.size) : 0 ≤ (record.readAt j).radius :=
  valid.2.2.2.1 j

/-- Inclusive input limits for a replay. Degree applies to dense expansion
before cancellation. Epoch applies to each weighted bound read and every
state read. Input width counts each numerator magnitude, denominator, and raw
epoch in bits, with zero counting as one bit. The arithmetic cap applies to
a conservative bit-width estimate for each exact integer intermediate,
including cross products. The shape limits bound how many operations replay
can perform at those widths. -/
structure ReplayBudget where
  maxReads : ℕ
  maxAtoms : ℕ
  maxTermsPerInterval : ℕ
  maxDegree : ℕ
  maxEpoch : ℕ
  maxInputBits : ℕ
  maxArithmeticBits : ℕ

inductive ReplayLimit where
  | readCount
  | atomCount
  | endpointTermCount
  | expandedDegree
  | scalarEpoch
  | inputWidth
  | arithmeticBits
  deriving DecidableEq, Repr

inductive ReplayError where
  | rejectedEvidence
  | resourceRefusal (limit : ReplayLimit)
  deriving DecidableEq, Repr

/-- Inspect at most one entry beyond the declared count. -/
private def lengthAtMost {α : Type*} : ℕ → List α → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, _ :: rest => lengthAtMost n rest

private def bitWidth (n : ℕ) : ℕ := n.log2 + 1

private def rationalHeight (q : ℚ) : ℕ := max (bitWidth q.num.natAbs) (bitWidth q.den)

/-- Include the base even at exponent zero, since replay may construct it. -/
private def powerHeight (height exponent : ℕ) : ℕ := height * max 1 exponent

private def kernelHeight (epoch voltageHeight driveHeight : ℕ) : ℕ :=
  powerHeight (2 * driveHeight + 4) epoch + 2 * (voltageHeight + driveHeight + 1)

private def ReplayBudget.admitsNat (budget : ReplayBudget) (n : ℕ) : Bool :=
  decide (bitWidth n ≤ budget.maxInputBits)

private def ReplayBudget.admitsRat (budget : ReplayBudget) (q : ℚ) : Bool :=
  decide (rationalHeight q ≤ budget.maxInputBits)

private def requireLimit (limit : ReplayLimit) (within : Bool) : Except ReplayError Unit :=
  if within then .ok () else .error (.resourceRefusal limit)

/-- Two operand widths and one carry also cover unreduced products and sums. -/
private def requireArithmetic (budget : ReplayBudget) (height : ℕ) : Except ReplayError Unit :=
  requireLimit .arithmeticBits (decide (2 * height + 1 ≤ budget.maxArithmeticBits))

private def admitRecord (budget : ReplayBudget) (record : Record) : Except ReplayError Unit := do
  requireLimit .readCount (decide (record.reads.size ≤ budget.maxReads))
  requireLimit .inputWidth (budget.admitsRat record.mass && budget.admitsRat record.floor &&
    record.reads.all (fun read => budget.admitsNat read.epoch && budget.admitsRat read.voltage &&
      budget.admitsRat read.observed && budget.admitsRat read.radius))
  let validationHeight := record.reads.foldl (fun h read => max h (rationalHeight read.radius))
    (max (rationalHeight record.mass) (rationalHeight record.floor))
  requireArithmetic budget validationHeight
  if record.Valid then pure () else throw .rejectedEvidence

private def replayAfter {α : Type} (admission : Except ReplayError Unit) (replay : Unit → Option α) :
    Except ReplayError α :=
  match admission with
  | .error error => .error error
  | .ok () =>
    match replay () with
    | some value => .ok value
    | none => .error .rejectedEvidence

private theorem replayAfter_ok {α : Type} {admission : Except ReplayError Unit}
    {replay : Unit → Option α} {value : α}
    (ok : replayAfter admission replay = .ok value) : replay () = some value := by
  cases admission with
  | error e => simp [replayAfter] at ok
  | ok admitted =>
    cases admitted
    cases outcome : replay () <;> simp_all [replayAfter]

/-- The inactive drive and the two closed active intervals. -/
def Allowed {F : Type*} [Zero F] [One F] [Neg F] [LE F] (floor drive : F) : Prop :=
  drive = 0 ∨ (-1 ≤ drive ∧ drive ≤ -floor) ∨ (floor ≤ drive ∧ drive ≤ 1)

theorem allowed_iff {floor drive : ℝ} (positive : 0 < floor) :
    Allowed floor drive ↔ drive = 0 ∨ (floor ≤ |drive| ∧ |drive| ≤ 1) := by
  rcases lt_trichotomy drive 0 with neg | rfl | pos
  · simp only [Allowed, neg.ne, false_or, abs_of_neg neg]
    constructor
    · rintro (⟨lo, hi⟩ | ⟨lo, _⟩)
      · constructor <;> linarith
      · linarith
    · rintro ⟨lo, hi⟩
      left
      constructor <;> linarith
  · simp [Allowed]
  · simp only [Allowed, pos.ne', false_or, abs_of_pos pos]
    exact or_iff_right (fun h => by linarith only [h.2, pos, positive])

def kernel {F : Type*} [Field F] (read : RawRead) (drive : F) : F :=
  (1 - drive ^ 2 / 2) ^ read.epoch * ((read.voltage : F) + drive) ^ 2

def pointLifetime {F : Type*} [Field F] [DecidableEq F] (drive : F) : F :=
  if drive = 0 then 0 else 2

section Patch

variable {ι : Type*} [Fintype ι]

def prediction {F : Type*} [Field F] (read : RawRead) (drive conductance : ι → F) : F :=
  ∑ i, conductance i * kernel read (drive i)

def lifetime {F : Type*} [Field F] [DecidableEq F] (drive conductance : ι → F) : F :=
  ∑ i, conductance i * pointLifetime (drive i)

structure Fits (record : Record) (drive conductance : ι → ℝ) : Prop where
  nonnegative : ∀ i, 0 ≤ conductance i
  support : ∀ i, Allowed (record.floor : ℝ) (drive i)
  mass : ∑ i, conductance i = (record.mass : ℝ)
  bounded : ∀ j, |prediction (record.readAt j) drive conductance - (record.readAt j).observed| ≤
    ((record.readAt j).radius : ℝ)

theorem prediction_eq_frozen_read (read : RawRead) (drive conductance : ι → ℚ) :
    prediction read drive conductance =
      (FrozenPatchReachableSummary.read drive
        (FrozenPatchReachableSummary.evolve drive conductance read.epoch) read.voltage).heat := by
  rw [FrozenPatchReachableSummary.read_faces]
  simp only [prediction, kernel, Rat.cast_id, FrozenPatchReachableSummary.evolve_apply, mul_assoc]

theorem lifetime_eq_frozen_remaining (drive conductance : ι → ℚ) :
    lifetime drive conductance = FrozenPatchLifetimeHeat.remaining drive conductance 0 := by
  rw [lifetime, FrozenPatchLifetimeHeat.remaining, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : drive i = 0 <;>
    simp [pointLifetime, h, FrozenPatchLifetimeHeat.activeWeight,
      FrozenPatchReachableSummary.evolve, mul_comm]

/-- At valid bounded drives, the target is the sum of future zero-voltage heats
starting at update zero. -/
theorem lifetime_hasSum {record : Record} {drive conductance : ι → ℝ}
    (valid : record.Valid) (fits : Fits record drive conductance) :
    HasSum (fun epoch : ℕ => prediction ⟨epoch, 0, 0, 0⟩ drive conductance)
      (lifetime drive conductance) := by
  have floor : (0 : ℝ) < record.floor := by exact_mod_cast valid.2.1
  have face (i : ι) : HasSum
      (fun t : ℕ => conductance i * (1 - drive i ^ 2 / 2) ^ t * drive i ^ 2)
      (conductance i * pointLifetime (drive i)) := by
    by_cases zero : drive i = 0
    · simp [zero, pointLifetime]
    · have magnitude := ((allowed_iff floor).mp (fits.support i)).resolve_left zero
      have squared : drive i ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) magnitude.2
      let retention := 1 - drive i ^ 2 / 2
      have nonneg : 0 ≤ retention := by dsimp [retention]; linarith only [squared]
      have ltOne : retention < 1 := by dsimp [retention]; linarith only [sq_pos_of_ne_zero zero]
      have geometric := (hasSum_geometric_of_lt_one nonneg ltOne).mul_left
        (conductance i * drive i ^ 2)
      have total : conductance i * drive i ^ 2 * (1 - retention)⁻¹ =
          conductance i * pointLifetime (drive i) := by
        simp only [pointLifetime, if_neg zero, retention]
        field_simp [zero]
        ring
      rw [total] at geometric
      exact geometric.congr_fun fun t => by dsimp [retention]; ring
  simpa only [prediction, kernel, Rat.cast_zero, zero_add, ← mul_assoc, lifetime] using
    hasSum_sum (s := Finset.univ) (fun i _ => face i)

private theorem cast_prediction (read : RawRead) (drive conductance : ι → ℚ) :
    ((prediction read drive conductance : ℚ) : ℝ) =
      prediction read (fun i => (drive i : ℝ)) (fun i => (conductance i : ℝ)) := by
  simp only [prediction, kernel, Rat.cast_id]
  push_cast
  rfl

private theorem cast_lifetime (drive conductance : ι → ℚ) :
    ((lifetime drive conductance : ℚ) : ℝ) =
      lifetime (fun i => (drive i : ℝ)) (fun i => (conductance i : ℝ)) := by
  simp only [lifetime, Rat.cast_sum, Rat.cast_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : drive i = 0 <;> simp [pointLifetime, h]

end Patch

/-- Feasible target values are witnessed by finite real patches. -/
def FeasibleAt (record : Record) (heat : ℝ) : Prop :=
  ∃ (n : ℕ) (drive conductance : Fin n → ℝ),
    Fits record drive conductance ∧ lifetime drive conductance = heat

def Compatible (record : Record) : Prop := ∃ heat, FeasibleAt record heat

def Ambiguous (record : Record) (cutoff : ℝ) : Prop :=
  (∃ heat, FeasibleAt record heat ∧ heat ≤ cutoff) ∧
    (∃ heat, FeasibleAt record heat ∧ cutoff < heat)

def UniversalComplement (record : Record) (cutoff : ℝ) : Prop :=
  Compatible record ∧ ∀ heat, FeasibleAt record heat → heat ≤ cutoff

def UniversalStrict (record : Record) (cutoff : ℝ) : Prop :=
  Compatible record ∧ ∀ heat, FeasibleAt record heat → cutoff < heat

/-- A coefficient times `(x - lo)^leftPower (hi - x)^rightPower`. -/
structure EndpointTerm where
  coefficient : ℚ
  leftPower : ℕ
  rightPower : ℕ

/-- The square of a supplied polynomial times a sum of endpoint terms. -/
structure IntervalProof where
  square : List ℚ := [1]
  terms : List EndpointTerm

private def EndpointTerm.polynomial (term : EndpointTerm) (lo hi : ℚ) : RationalPolynomial :=
  if term.coefficient = 0 then [] else RationalPolynomial.scale term.coefficient
    (RationalPolynomial.mul (RationalPolynomial.pow [-lo, 1] term.leftPower) (RationalPolynomial.pow [hi, -1] term.rightPower))

private theorem EndpointTerm.eval_polynomial (term : EndpointTerm) (lo hi : ℚ) (x : ℝ) :
    RationalPolynomial.eval (term.polynomial lo hi) x =
      (term.coefficient : ℝ) * ((x - lo) ^ term.leftPower * (hi - x) ^ term.rightPower) := by
  by_cases zero : term.coefficient = 0 <;>
    simp [polynomial, zero, RationalPolynomial.eval_scale, RationalPolynomial.eval_mul, RationalPolynomial.eval_pow, RationalPolynomial.eval, sub_eq_add_neg,
      add_comm x (-(lo : ℝ))]

private def IntervalProof.polynomial (proof : IntervalProof) (lo hi : ℚ) : RationalPolynomial :=
  RationalPolynomial.mul (RationalPolynomial.pow proof.square 2)
    (RationalPolynomial.sum (proof.terms.map (fun term => term.polynomial lo hi)))

private def IntervalProof.check (proof : IntervalProof) (lo hi : ℚ) (p : RationalPolynomial) : Bool :=
  proof.terms.all (fun term => decide (0 ≤ term.coefficient)) &&
    (RationalPolynomial.trim (proof.polynomial lo hi) == RationalPolynomial.trim p)

private theorem IntervalProof.sound {proof : IntervalProof} {lo hi : ℚ} {p : RationalPolynomial}
    (ok : proof.check lo hi p = true) {x : ℝ} (left : (lo : ℝ) ≤ x) (right : x ≤ hi) :
    0 ≤ RationalPolynomial.eval p x := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨coefficients, identity⟩ := ok
  have same := congrArg (fun q => RationalPolynomial.eval q x) identity
  rw [RationalPolynomial.eval_trim, RationalPolynomial.eval_trim] at same
  rw [← same, polynomial, RationalPolynomial.eval_mul, RationalPolynomial.eval_pow, RationalPolynomial.eval_sum, List.map_map]
  apply mul_nonneg (sq_nonneg _)
  apply List.sum_nonneg
  intro y hy
  obtain ⟨term, ht, rfl⟩ := List.mem_map.mp hy
  dsimp only [Function.comp_apply]
  rw [EndpointTerm.eval_polynomial]
  have coeff : 0 ≤ term.coefficient := of_decide_eq_true (List.all_eq_true.mp coefficients term ht)
  exact mul_nonneg (by exact_mod_cast coeff)
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr left) _) (pow_nonneg (sub_nonneg.mpr right) _))

private def admitInterval (budget : ReplayBudget) (proof : IntervalProof) :
    Except ReplayError Unit := do
  requireLimit .endpointTermCount (lengthAtMost budget.maxTermsPerInterval proof.terms)
  requireLimit .expandedDegree (lengthAtMost (budget.maxDegree / 2 + 1) proof.square)
  let remaining := budget.maxDegree - 2 * (proof.square.length - 1)
  requireLimit .expandedDegree (proof.terms.all fun term =>
    term.coefficient == 0 || (decide (term.leftPower ≤ remaining) &&
      decide (term.rightPower ≤ remaining - term.leftPower)))
  requireLimit .inputWidth (proof.square.all budget.admitsRat &&
    proof.terms.all (fun term => budget.admitsRat term.coefficient))

/-- With a common denominator, bound both that denominator and the sum of
absolute integer numerators. A sum has height at most `a + b + 1`; a product
has height at most `a + b`, including partial coefficient sums during
convolution. A linear endpoint factor has height at most the endpoint's
rational height plus one. -/
private def intervalHeight (proof : IntervalProof) (loHeight hiHeight : ℕ) : ℕ :=
  let squareHeight := proof.square.foldl (fun h q => h + rationalHeight q + 1) 1
  let termsHeight := proof.terms.foldl (fun h term =>
    if term.coefficient = 0 then h else
      h + rationalHeight term.coefficient + powerHeight (loHeight + 1) term.leftPower +
        powerHeight (hiHeight + 1) term.rightPower + 1) 1
  2 * squareHeight + termsHeight

structure Multipliers (record : Record) where
  constant : ℚ
  coefficients : Vector ℚ record.reads.size

def Multipliers.coefficient {record : Record} (m : Multipliers record)
    (j : Fin record.reads.size) : ℚ :=
  m.coefficients.get j

structure Certificate (record : Record) where
  multipliers : Multipliers record
  negative : IntervalProof
  positive : IntervalProof

private structure BoundHeights where
  reported : ℕ
  points : ℕ
  dense : ℕ

private def certificateHeight (record : Record) (certificate : Certificate record)
    (rows : Array (RawRead × ℚ)) : ℕ :=
  let constant := rationalHeight certificate.multipliers.constant
  let pointOnly := record.floor == 1
  -- Both raw sums start at zero and combine with the exact mass term.
  let initial : BoundHeights := ⟨constant + rationalHeight record.mass + 4, constant, constant⟩
  let height := rows.foldl (fun h (read, coefficient) =>
    let observed := rationalHeight read.observed
    let radius := rationalHeight read.radius
    if coefficient = 0 then
      -- The reported scalar still reads these operands in products by zero.
      { h with reported := max h.reported (max observed radius) }
    else
      let coeff := rationalHeight coefficient
      let voltage := rationalHeight read.voltage
      -- On the interval path the only scalar check is at zero, where
      -- retention is exactly one at every epoch.
      let atPoint := if pointOnly then kernelHeight read.epoch voltage 1 else 6 + 2 * (voltage + 2)
      let dense := if pointOnly then h.dense else
        -- [1, 0, -1/2] has common denominator 2 and numerator norm 3.
        h.dense + coeff + powerHeight 2 read.epoch + 2 * (voltage + 1) + 1
      ⟨h.reported + 2 * coeff + observed + radius + 2, h.points + coeff + atPoint + 1, dense⟩)
    initial
  let pointHeight := max height.reported height.points
  if pointOnly then pointHeight else
    let floor := rationalHeight record.floor
    let negative := intervalHeight certificate.negative 1 floor
    let positive := intervalHeight certificate.positive floor 1
    max pointHeight (max (height.dense + 4) (max negative positive))

private def admitCertificate (budget : ReplayBudget) (record : Record)
    (certificate : Certificate record) : Except ReplayError Unit := do
  let m := certificate.multipliers
  requireLimit .inputWidth (budget.admitsRat m.constant && m.coefficients.all budget.admitsRat)
  let rows := record.reads.zip m.coefficients.toArray
  if record.floor ≠ 1 then
    requireLimit .expandedDegree (rows.all fun (read, coefficient) =>
      coefficient == 0 || (decide (2 ≤ budget.maxDegree) &&
        decide (read.epoch ≤ (budget.maxDegree - 2) / 2)))
    admitInterval budget certificate.negative
    admitInterval budget certificate.positive
  requireLimit .scalarEpoch (rows.all fun (read, coefficient) =>
    coefficient == 0 || decide (read.epoch ≤ budget.maxEpoch))
  requireArithmetic budget (certificateHeight record certificate rows)

inductive Kind where
  | lower
  | upper
  | separator

/-- The exact affine value at the original reported midpoints and mass. -/
def center (record : Record) (m : Multipliers record) : ℚ :=
  m.constant * record.mass + ∑ j, m.coefficient j * (record.readAt j).observed

/-- The exact debit for the original independent error bounds. -/
def debit (record : Record) (m : Multipliers record) : ℚ :=
  ∑ j, (record.readAt j).radius * |m.coefficient j|

private def readPolynomial (read : RawRead) : RationalPolynomial :=
  RationalPolynomial.mul (RationalPolynomial.pow [1, 0, -1/2] read.epoch) (RationalPolynomial.pow [read.voltage, 1] 2)

private theorem eval_readPolynomial (read : RawRead) (x : ℝ) :
    RationalPolynomial.eval (readPolynomial read) x = kernel read x := by
  simp only [readPolynomial, kernel, RationalPolynomial.eval_mul, RationalPolynomial.eval_pow, RationalPolynomial.eval, Rat.cast_one,
    Rat.cast_zero, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, mul_zero, add_zero, zero_add,
    mul_one]
  congr 2
  ring

private def scaledReadPolynomial (coefficient : ℚ) (read : RawRead) : RationalPolynomial :=
  if coefficient = 0 then [] else RationalPolynomial.scale coefficient (readPolynomial read)

private theorem eval_scaledReadPolynomial (coefficient : ℚ) (read : RawRead) (x : ℝ) :
    RationalPolynomial.eval (scaledReadPolynomial coefficient read) x = (coefficient : ℝ) * kernel read x := by
  by_cases zero : coefficient = 0
  · simp [scaledReadPolynomial, zero, RationalPolynomial.eval]
  · rw [scaledReadPolynomial, if_neg zero, RationalPolynomial.eval_scale, eval_readPolynomial]

private def affine (record : Record) (m : Multipliers record) : RationalPolynomial :=
  RationalPolynomial.add [m.constant] (RationalPolynomial.sum (List.ofFn (fun j =>
    scaledReadPolynomial (m.coefficient j) (record.readAt j))))

/-- Evaluate the rational affine row, skipping the kernels with zero multipliers. -/
def affineAt {F : Type*} [Field F] (record : Record) (m : Multipliers record) (x : F) : F :=
  (m.constant : F) + ∑ j, if m.coefficient j = 0 then 0 else
    (m.coefficient j : F) * kernel (record.readAt j) x

theorem affineAt_eq {F : Type*} [Field F] (record : Record)
    (m : Multipliers record) (x : F) :
    affineAt record m x = (m.constant : F) + ∑ j, (m.coefficient j : F) * kernel (record.readAt j) x := by
  unfold affineAt
  congr 1
  exact Finset.sum_congr rfl fun j _ => by split <;> simp_all

private theorem eval_affine (record : Record) (m : Multipliers record) (x : ℝ) :
    RationalPolynomial.eval (affine record m) x = affineAt record m x := by
  simp [affine, affineAt_eq, RationalPolynomial.eval_add, RationalPolynomial.eval, RationalPolynomial.eval_sum, List.map_ofFn, List.sum_ofFn,
    eval_scaledReadPolynomial]

private def activeSlack (kind : Kind) (p : RationalPolynomial) : RationalPolynomial :=
  match kind with
  | .lower => RationalPolynomial.add [2] (RationalPolynomial.scale (-1) p)
  | .upper => RationalPolynomial.add p [-2]
  | .separator => p

private def Compared {F : Type*} [Field F] [LE F] [DecidableEq F]
    (kind : Kind) (drive value : F) : Prop :=
  match kind with
  | .lower => value ≤ pointLifetime drive
  | .upper => pointLifetime drive ≤ value
  | .separator => 0 ≤ value

private instance (kind : Kind) (drive value : ℚ) : Decidable (Compared kind drive value) := by
  cases kind <;> unfold Compared <;> infer_instance

theorem cast_affineAt (record : Record) (m : Multipliers record) (x : ℚ) :
    ((affineAt record m x : ℚ) : ℝ) = affineAt record m (x : ℝ) := by
  simp only [affineAt_eq, kernel, Rat.cast_id]
  push_cast
  rfl

private theorem compare_cast {record : Record} {m : Multipliers record} {kind : Kind} {x : ℚ}
    (ok : Compared kind x (affineAt record m x)) :
    Compared kind (x : ℝ) (affineAt record m (x : ℝ)) := by
  rw [← cast_affineAt]
  cases kind <;> by_cases zero : x = 0 <;> simp [Compared, pointLifetime, zero] at ok ⊢ <;>
    exact_mod_cast ok

private def scalar (record : Record) (kind : Kind) (m : Multipliers record) : ℚ :=
  match kind with
  | .lower => center record m - debit record m
  | .upper | .separator => center record m + debit record m

private def approved (record : Record) (kind : Kind) (certificate : Certificate record) : Bool :=
  let m := certificate.multipliers
  decide (Compared kind 0 (affineAt record m (0 : ℚ))) &&
    if record.floor = 1 then
      decide (Compared kind (-1) (affineAt record m (-1 : ℚ))) &&
        decide (Compared kind 1 (affineAt record m (1 : ℚ)))
    else
      let slack := activeSlack kind (affine record m)
      certificate.negative.check (-1) (-record.floor) slack &&
        certificate.positive.check record.floor 1 slack

private def replayBound (record : Record) (kind : Kind) (certificate : Certificate record) : Option ℚ :=
  if approved record kind certificate then
    let value := scalar record kind certificate.multipliers
    match kind with
    | .lower | .upper => some value
    | .separator => if value < 0 then some value else none
  else none

/-- Admit the record and certificate before expanding polynomials or evaluating
powers. At floor one, the interval proof fields are unused. An accepted
separator has a strictly negative upper value. -/
def check (budget : ReplayBudget) (record : Record) (kind : Kind) (certificate : Certificate record) :
    Except ReplayError ℚ :=
  replayAfter (do
    admitRecord budget record
    admitCertificate budget record certificate) (fun () => replayBound record kind certificate)

private def replayExposure (record : Record) (certificate : Certificate record) : Option Unit :=
  if approved record .separator certificate &&
      decide (scalar record .separator certificate.multipliers = 0) then some () else none

/-- Check nonnegativity on the original support and an exact zero upper value,
using the same bounded arithmetic and independent raw-row debit as the
separator replay. -/
def checkExposure (budget : ReplayBudget) (record : Record) (certificate : Certificate record) :
    Except ReplayError Unit :=
  replayAfter (do
    admitRecord budget record
    admitCertificate budget record certificate) (fun () => replayExposure record certificate)

private theorem checked {budget : ReplayBudget} {record : Record} {kind : Kind}
    {certificate : Certificate record} {value : ℚ} (ok : check budget record kind certificate = .ok value) :
    approved record kind certificate = true ∧
      value = scalar record kind certificate.multipliers ∧ (kind = .separator → value < 0) := by
  have checkedReplay := replayAfter_ok ok
  unfold replayBound at checkedReplay
  split at checkedReplay
  · rename_i accepted
    refine ⟨accepted, ?_⟩
    cases kind with
    | lower => simp_all
    | upper => simp_all
    | separator =>
      dsimp only at checkedReplay
      split at checkedReplay <;> simp_all
  · simp at checkedReplay

private theorem checked_pointwise {record : Record} {kind : Kind} {certificate : Certificate record}
    (ok : approved record kind certificate = true) {drive : ℝ}
    (support : Allowed (record.floor : ℝ) drive) :
    Compared kind drive (affineAt record certificate.multipliers drive) := by
  simp only [approved, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨atZero, active⟩ := ok
  by_cases zero : drive = 0
  · simpa [zero] using compare_cast atZero
  by_cases unitFloor : record.floor = 1
  · simp only [if_pos unitFloor, Bool.and_eq_true, decide_eq_true_eq] at active
    have floor : (record.floor : ℝ) = 1 := by exact_mod_cast unitFloor
    rcases support.resolve_left zero with ⟨lo, hi⟩ | ⟨lo, hi⟩
    · rw [floor] at hi
      rw [le_antisymm hi lo]
      simpa using compare_cast active.1
    · rw [floor] at lo
      rw [le_antisymm hi lo]
      simpa using compare_cast active.2
  · simp only [if_neg unitFloor, Bool.and_eq_true] at active
    have slack : 0 ≤ RationalPolynomial.eval (activeSlack kind (affine record certificate.multipliers)) drive :=
      (support.resolve_left zero).elim
        (fun h => IntervalProof.sound active.1 (by simpa using h.1) (by simpa using h.2))
        (fun h => IntervalProof.sound active.2 h.1 (by simpa using h.2))
    rw [← eval_affine]
    cases kind <;>
      simp [Compared, activeSlack, RationalPolynomial.eval_add, RationalPolynomial.eval_scale, RationalPolynomial.eval, pointLifetime, zero]
        at slack ⊢ <;>
      linarith only [slack]

theorem checkExposure_sound {budget : ReplayBudget} {record : Record}
    {certificate : Certificate record} (ok : checkExposure budget record certificate = .ok ()) :
    center record certificate.multipliers + debit record certificate.multipliers = 0 ∧
      ∀ x : ℝ, Allowed (record.floor : ℝ) x → 0 ≤ affineAt record certificate.multipliers x := by
  have replay := replayAfter_ok ok
  unfold replayExposure at replay
  split at replay
  · rename_i admitted
    simp only [Bool.and_eq_true, decide_eq_true_eq, scalar] at admitted
    exact ⟨admitted.2, fun _ allowed => checked_pointwise admitted.1 allowed⟩
  · simp at replay

section Soundness

variable {ι : Type*} [Fintype ι]

private noncomputable def dualValue (record : Record) (m : Multipliers record)
    (drive conductance : ι → ℝ) : ℝ :=
  ∑ i, conductance i * affineAt record m (drive i)

private theorem dualValue_eq {record : Record} {drive conductance : ι → ℝ}
    (m : Multipliers record) (fits : Fits record drive conductance) :
    dualValue record m drive conductance = (m.constant : ℝ) * record.mass +
      ∑ j, (m.coefficient j : ℝ) * prediction (record.readAt j) drive conductance := by
  simp only [dualValue, affineAt_eq, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    fits.mass, Finset.mul_sum, prediction]
  rw [Finset.sum_comm]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private theorem dualValue_error {record : Record} {drive conductance : ι → ℝ}
    (m : Multipliers record) (fits : Fits record drive conductance) :
    |dualValue record m drive conductance - (center record m : ℝ)| ≤ (debit record m : ℝ) := by
  rw [dualValue_eq m fits, center, debit]
  push_cast
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  exact FiniteProbeRecovery.abs_dot_le_debit (fun j => (m.coefficient j : ℝ))
    (FiniteProbeRecovery.mem_errorBox.mpr fits.bounded)

theorem checkLower_sound {budget : ReplayBudget} {record : Record} {certificate : Certificate record}
    {value : ℚ} {drive conductance : ι → ℝ} (ok : check budget record .lower certificate = .ok value)
    (fits : Fits record drive conductance) : (value : ℝ) ≤ lifetime drive conductance := by
  obtain ⟨approved, rfl, _⟩ := checked ok
  have weighted : dualValue record certificate.multipliers drive conductance ≤
      lifetime drive conductance :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (checked_pointwise approved (fits.support i)) (fits.nonnegative i)
  have error := (abs_le.mp (dualValue_error certificate.multipliers fits)).1
  simp only [scalar, Rat.cast_sub]
  linarith only [weighted, error]

theorem checkUpper_sound {budget : ReplayBudget} {record : Record} {certificate : Certificate record}
    {value : ℚ} {drive conductance : ι → ℝ} (ok : check budget record .upper certificate = .ok value)
    (fits : Fits record drive conductance) : lifetime drive conductance ≤ (value : ℝ) := by
  obtain ⟨approved, rfl, _⟩ := checked ok
  have weighted : lifetime drive conductance ≤
      dualValue record certificate.multipliers drive conductance :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (checked_pointwise approved (fits.support i)) (fits.nonnegative i)
  have error := (abs_le.mp (dualValue_error certificate.multipliers fits)).2
  simp only [scalar, Rat.cast_add]
  linarith only [weighted, error]

theorem checkSeparator_sound {budget : ReplayBudget} {record : Record} {certificate : Certificate record}
    {value : ℚ} {drive conductance : ι → ℝ} (ok : check budget record .separator certificate = .ok value) :
    ¬ Fits record drive conductance := by
  intro fits
  obtain ⟨approved, rfl, strict⟩ := checked ok
  have weighted : 0 ≤ dualValue record certificate.multipliers drive conductance :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (fits.nonnegative i) (checked_pointwise approved (fits.support i))
  have error := (abs_le.mp (dualValue_error certificate.multipliers fits)).2
  have negative : (center record certificate.multipliers : ℝ) +
      (debit record certificate.multipliers : ℝ) < 0 := by
    exact_mod_cast strict rfl
  linarith only [weighted, error, negative]

end Soundness

structure Atom where
  drive : ℚ
  conductance : ℚ

private def stateHeight (record : Record) (atoms : Array Atom) : ℕ :=
  let (driveHeight, weights) := atoms.foldl (fun (drive, weights) atom =>
    (max drive (rationalHeight atom.drive), weights + rationalHeight atom.conductance + 1)) (1, 1)
  -- Reuse the weight sum and the largest drive height for every read.
  -- The lifetime multiplies each weight by at most two.
  let base := max driveHeight (weights + 2 * atoms.size)
  record.reads.foldl (fun h read =>
    let prediction := weights + atoms.size * kernelHeight read.epoch (rationalHeight read.voltage) driveHeight
    max h (prediction + rationalHeight read.observed + 1 + rationalHeight read.radius)) base

private def admitAtoms (budget : ReplayBudget) (record : Record) (atoms : Array Atom) :
    Except ReplayError Unit := do
  requireLimit .atomCount (decide (atoms.size ≤ budget.maxAtoms))
  requireLimit .inputWidth (atoms.all (fun atom =>
    budget.admitsRat atom.drive && budget.admitsRat atom.conductance))
  requireLimit .scalarEpoch (record.reads.all (fun read => decide (read.epoch ≤ budget.maxEpoch)))
  requireArithmetic budget (stateHeight record atoms)

def Atom.driveAt (atoms : Array Atom) (i : Fin atoms.size) : ℚ := atoms[i.val].drive

def Atom.conductanceAt (atoms : Array Atom) (i : Fin atoms.size) : ℚ := atoms[i.val].conductance

private def stateFits (record : Record) (atoms : Array Atom) : Prop :=
  (∀ i, 0 < Atom.conductanceAt atoms i) ∧ (∀ i, Allowed record.floor (Atom.driveAt atoms i)) ∧
    (∑ i, Atom.conductanceAt atoms i) = record.mass ∧
    ∀ j, |prediction (record.readAt j) (Atom.driveAt atoms) (Atom.conductanceAt atoms) -
      (record.readAt j).observed| ≤ (record.readAt j).radius

private instance (record : Record) (atoms : Array Atom) : Decidable (stateFits record atoms) := by
  unfold stateFits Allowed
  infer_instance

private def replayState (record : Record) (atoms : Array Atom) : Option ℚ :=
  if stateFits record atoms then
    some (lifetime (Atom.driveAt atoms) (Atom.conductanceAt atoms))
  else none

/-- Admit finite rational state data before checking the exact mass and floor
and every original read. Equal drives can appear as separate labeled atoms. -/
def checkState (budget : ReplayBudget) (record : Record) (atoms : Array Atom) :
    Except ReplayError ℚ :=
  replayAfter (do
    admitRecord budget record
    admitAtoms budget record atoms) (fun () => replayState record atoms)

theorem checkState_sound {budget : ReplayBudget} {record : Record} {atoms : Array Atom} {value : ℚ}
    (ok : checkState budget record atoms = .ok value) : FeasibleAt record (value : ℝ) := by
  have checkedReplay := replayAfter_ok ok
  unfold replayState at checkedReplay
  split at checkedReplay
  · rename_i admitted
    have value_eq := Option.some.inj checkedReplay
    obtain ⟨positive, support, mass, bounded⟩ := admitted
    refine ⟨atoms.size, fun i => Atom.driveAt atoms i, fun i => Atom.conductanceAt atoms i,
      ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      exact_mod_cast (positive i).le
    · intro i
      have allowed := support i
      unfold Allowed at allowed ⊢
      exact_mod_cast allowed
    · exact_mod_cast mass
    · intro j
      rw [← cast_prediction]
      exact_mod_cast bounded j
    · rw [← cast_lifetime, value_eq]
  · simp at checkedReplay

theorem checkSeparator_incompatible {budget : ReplayBudget} {record : Record}
    {certificate : Certificate record} {value : ℚ}
    (ok : check budget record .separator certificate = .ok value) : ¬ Compatible record := by
  rintro ⟨_, _, _, _, fits, _⟩
  exact checkSeparator_sound ok fits

theorem check_complement {boundBudget stateBudget : ReplayBudget} {record : Record}
    {certificate : Certificate record} {bound value : ℚ} {atoms : Array Atom} {cutoff : ℝ}
    (upper : check boundBudget record .upper certificate = .ok bound)
    (witness : checkState stateBudget record atoms = .ok value) (inclusive : (bound : ℝ) ≤ cutoff) :
    UniversalComplement record cutoff := by
  refine ⟨⟨value, checkState_sound witness⟩, ?_⟩
  rintro _ ⟨_, _, _, fits, rfl⟩
  exact (checkUpper_sound upper fits).trans inclusive

theorem check_strict {boundBudget stateBudget : ReplayBudget} {record : Record}
    {certificate : Certificate record} {bound value : ℚ} {atoms : Array Atom} {cutoff : ℝ}
    (lower : check boundBudget record .lower certificate = .ok bound)
    (witness : checkState stateBudget record atoms = .ok value) (strict : cutoff < (bound : ℝ)) :
    UniversalStrict record cutoff := by
  refine ⟨⟨value, checkState_sound witness⟩, ?_⟩
  rintro _ ⟨_, _, _, fits, rfl⟩
  exact strict.trans_le (checkLower_sound lower fits)

theorem check_ambiguity {lowBudget highBudget : ReplayBudget} {record : Record}
    {low high : Array Atom} {lo hi : ℚ} {cutoff : ℝ}
    (lower : checkState lowBudget record low = .ok lo) (upper : checkState highBudget record high = .ok hi)
    (inclusive : (lo : ℝ) ≤ cutoff) (strict : cutoff < (hi : ℝ)) : Ambiguous record cutoff :=
  ⟨⟨lo, checkState_sound lower, inclusive⟩, ⟨hi, checkState_sound upper, strict⟩⟩

end Max.FrozenPatchNoisyProbeCertificates

/-- info: 'Max.FrozenPatchNoisyProbeCertificates.lifetime_hasSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyProbeCertificates.lifetime_hasSum

/-- info: 'Max.FrozenPatchNoisyProbeCertificates.checkLower_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyProbeCertificates.checkLower_sound

/-- info: 'Max.FrozenPatchNoisyProbeCertificates.checkUpper_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyProbeCertificates.checkUpper_sound

/-- info: 'Max.FrozenPatchNoisyProbeCertificates.checkSeparator_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyProbeCertificates.checkSeparator_sound

/-- info: 'Max.FrozenPatchNoisyProbeCertificates.checkState_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyProbeCertificates.checkState_sound
