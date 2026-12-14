import Max.Whitney.EllipsoidCurlReplay

/-! Proof-bearing replay of the strict, mixed, and range certificates. -/

namespace Max.EllipsoidCurlLowerReplay

open Aeneas Aeneas.Std Result Matrix
open EllipsoidCurlVerifiedChecks EllipsoidCurlReceiptSoundness EllipsoidCurlReplay
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel (Rational)
open EllipsoidCurlWordReplay (value)

set_option autoImplicit false

variable {m n c p : ℕ} {P : Tables m n c p} {β : ℚ}
variable {r : Vec c ℚ} {y : Vec m ℚ} {t lo hi : Vec p ℚ}
variable {X : Matrix (Fin n) (Homogeneous p) ℚ}

/-- The extracted zero flag decides equality to zero for a valid word. -/
private def zeroFlag {q : ℚ} (x : Exact q) : Option (Decidable (q = 0)) :=
  let sound : x.word.numerator = 0#i128 ↔ q = 0 := by
    have hd : (x.word.denominator.val : ℚ) ≠ 0 := by exact_mod_cast x.valid.ne'
    simp [← x.exact, value, div_eq_zero_iff, hd, IScalar.eq_equiv]
  match h : x.word.is_zero with
  | .ok true => some (.isTrue (sound.mp (by simpa [Rational.is_zero] using h)))
  | .ok false => some (.isFalse (fun z => by
      simp [Rational.is_zero, sound.mpr z] at h))
  | _ => none

private def weighted {k : ℕ} {w z : Vec k ℚ} (weights : ReplayVec w) (v : ReplayVec z) :
    ReplayVec (diagonal w *ᵥ z) := fun i => do
  return (← (← weights i).mul (← v i)).reindex (by rw [mulVec_diagonal])

private theorem energy_nonnegative (valid : P.Valid) (r : Vec c ℚ) : 0 ≤ P.witnessEnergy r := by
  unfold Tables.witnessEnergy quad dotProduct
  apply Finset.sum_nonneg
  intro i _
  rw [mulVec_diagonal]
  nlinarith only [mul_nonneg (valid.1 i).le (sq_nonneg (r i))]

private def checkPair (input : Inputs P) (valid : P.Valid) (direction : ReplayVec r)
    (multipliers : ReplayVec y) :
    Option (Exact (P.witnessEnergy r) × PLift (P.equilibrium r y ∧ 0 < P.witnessEnergy r)) := do
  let wr := weighted input.curlWeights direction
  let balanced ← checkAll fun j => do
    let curl ← dotEntries (fun i => input.curl i j) wr
    curl.same (← dotEntries (fun i => input.work i j) multipliers)
  let e ← dotEntries direction wr
  match ← zeroFlag e with
  | .isTrue _ => none
  | .isFalse ne => return ⟨e, ⟨funext balanced.down, lt_of_le_of_ne (energy_nonnegative valid r) (Ne.symm ne)⟩⟩

private theorem image_energy (A : Mat p p ℚ) (w z : Vec p ℚ) :
    (A *ᵥ z) ⬝ᵥ (diagonal w *ᵥ (A *ᵥ z)) = quad (gram A w) z := by
  unfold quad gram
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec z, vecMul_transpose]

/-- The solve and its variance use the same weighted image of the supplied parameter. -/
def checkSupport (input : Inputs P) (valid : P.Valid) (budget : Option (Exact β))
    (direction : ReplayVec r) (multipliers : ReplayVec y) (solve : ReplayVec t) :
    Option (PLift (P.StrictSupport r y t β)) := do
  let (e, pair) ← checkPair input valid direction multipliers
  let applied := actionEntries input.parameter solve
  let wt := weighted input.parameterWeights applied
  let variance := (← dotEntries applied wt).reindex (image_energy P.U P.metricWeights t)
  let columns ← checkAll fun j => do
    let metric ← dotEntries (fun i => input.parameter i j) wt
    metric.same (← dotEntries (fun i => input.frame i (.inl j)) multipliers)
  let center := (← dotEntries (fun i => input.frame i (.inr ())) multipliers).reindex
    (dotProduct_comm P.center y)
  let beta ← budget
  let sign ← Exact.zero.atMost beta
  let strict ← center.strictSupport variance (← beta.mul e)
  return ⟨⟨pair.down.1, by
    rw [Tables.D, gram, ← mulVec_mulVec, ← mulVec_mulVec]
    exact funext columns.down,
    pair.down.2, sign.down, strict.down.1, strict.down.2⟩⟩

/-- The two parameters use the registered physical frame and the submitted lift. -/
def checkMixed (input : Inputs P) (valid : P.Valid) (lift : ReplayMat X) (budget : Option (Exact β))
    (low : ReplayVec lo) (high : ReplayVec hi) (direction : ReplayVec r) (multipliers : ReplayVec y) :
    Option (PLift (P.Mixed X lo hi r y β)) := do
  let lowInside ← checkInside input low
  let highInside ← checkInside input high
  let (e, pair) ← checkPair input valid direction multipliers
  let field := homAction lift (homEntries low)
  let energy ← diagonalEnergy input.curlWeights (actionEntries input.curl field)
  let beta ← budget
  let affordable ← energy.atMost beta
  let signed := (← dotEntries (datumEntries input high) multipliers).reindex
    (dotProduct_comm (P.datumRat hi) y)
  let strict ← signed.strictPoint (← beta.mul e)
  return ⟨⟨lowInside.down, highInside.down, affordable.down, pair.down.1, pair.down.2, strict.down⟩⟩

/-- Propagate arithmetic failure and stop at the first nonzero pairing in wire order. -/
private def firstNonzero : {k : ℕ} → {f : Vec k ℚ} → ReplayVec f → Option (PLift (∃ i, f i ≠ 0))
  | 0, _, _ => none
  | _ + 1, f, v => do
    match ← zeroFlag (← v 0) with
    | .isFalse nonzero => return ⟨0, nonzero⟩
    | .isTrue _ =>
      let later ← firstNonzero (f := fun i => f i.succ) (fun i => v i.succ)
      return ⟨by obtain ⟨i, h⟩ := later.down; exact ⟨i.succ, h⟩⟩

def checkRange (input : Inputs P) (annihilator : ReplayVec y) :
    Option (PLift (P.Tᵀ *ᵥ y = 0 ∧ ∃ j, (P.frameᵀ *ᵥ y) j ≠ 0)) := do
  let annihilates ← checkAll fun j => do
    match ← zeroFlag (← dotEntries (fun i => input.work i j) annihilator) with
    | .isFalse _ => none
    | .isTrue h => return PLift.up h
  let witness ← firstNonzero (f := fun i => (P.frameᵀ *ᵥ y) ((columnIndex p).symm i))
    fun j => dotEntries (fun i => input.frame i ((columnIndex p).symm j)) annihilator
  return ⟨funext annihilates.down, by
    obtain ⟨i, h⟩ := witness.down
    exact ⟨(columnIndex p).symm i, h⟩⟩

/-- A successful range replay supplies an enclosed rational parameter without a
real realization in the registered physical work rows. -/
theorem range_of_replay {W : Mat m n ℝ} (input : Inputs P) (annihilator : ReplayVec y)
    (accepted : (checkRange input annihilator).isSome) (rows : W = realMat P.T) :
    ∃ z : Vec p ℚ, quad (realMat P.D) (realVec z) ≤ 1 ∧ ¬ ∃ v, W *ᵥ v = P.datum (realVec z) := by
  obtain ⟨annihilates, j, detects⟩ := ((checkRange input annihilator).get accepted).down
  exact Tables.range_mismatch rows annihilates detects

private def singleAvailable (k : Fin 2) : ReplayVec (fun _ : Fin 2 => (1 : ℚ)) :=
  fun i => if i = k then some Exact.one else none

/-- An arithmetic failure before the witness rejects. A witness before an
unavailable later column succeeds. -/
theorem range_checked_prefix :
    (firstNonzero (singleAvailable 1)).isNone ∧ (firstNonzero (singleAvailable 0)).isSome :=
  by decide +kernel

end Max.EllipsoidCurlLowerReplay

/-- info: 'Max.EllipsoidCurlLowerReplay.checkSupport' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlLowerReplay.checkSupport

/-- info: 'Max.EllipsoidCurlLowerReplay.checkMixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlLowerReplay.checkMixed

/-- info: 'Max.EllipsoidCurlLowerReplay.checkRange' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlLowerReplay.checkRange

/-- info: 'Max.EllipsoidCurlLowerReplay.range_checked_prefix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlLowerReplay.range_checked_prefix

/-- info: 'Max.EllipsoidCurlLowerReplay.range_of_replay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlLowerReplay.range_of_replay
