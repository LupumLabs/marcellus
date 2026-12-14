import Navier.FreeSurfaceResponse.ExposureCovariance.Scaled

/-! The kernel's decision (commit `29f10577`) as a pure total function, mirroring `kernel.rs`
function by function with the same names, checks and refusals. Rust `i64`/`i128` words are
their `ℤ` values, `u32` bit counts are `ℕ`, `[_; 2]` is a pair, `Result` is `Except`, `/` and
`%` are `Int.tdiv` and `Int.tmod`, the cell slice is a `List`. Lean needs a callee before its
caller, so `time_value` and `kink_value` precede `joint_lower`, which precedes `joint`, and the
ratio tests precede `moment_stage`. A `let mut` sequence is a chain of named states. Identity
parts are abstract types compared by `DecidableEq`, as the Rust derives `PartialEq` on integer
words only. -/

namespace Navier.FreeSurfaceResponse.ExposureCovariance

set_option autoImplicit false

inductive ExposurePart
  | Parameters
  | Lineage
  | Mask
  | Rectangle
  | Shutter
  | Direction
  deriving DecidableEq, Repr

inductive ExposureWord
  | FractionalBits
  | Tolerance
  | RetainedMean
  | OmittedMean
  | Cross
  | OmittedSquare
  | RetainedVariance
  | OmittedVariance
  deriving DecidableEq, Repr

inductive ExposureInconsistency
  | OmittedVariance
  | RetainedVariance
  | CauchySchwarz
  deriving DecidableEq, Repr

inductive ExposureRefusal
  | Mismatch (part : ExposurePart)
  | Acquisition (part : ExposurePart)
  | NegativeTolerance
  | Scale
  | Range (word : ExposureWord)
  | Malformed (word : ExposureWord)
  | Inconsistent (cause : ExposureInconsistency)
  deriving DecidableEq, Repr

inductive ExposureVerdict
  | Accept
  | Violation
  | Unresolved
  deriving DecidableEq, Repr

structure MomentEvidence where
  fractional_bits : ℕ
  retained_mean : ℤ × ℤ
  omitted_mean : ℤ × ℤ
  cross : ℤ × ℤ
  omitted_square : ℤ × ℤ
  retained_variance_upper : Option ℤ
  deriving DecidableEq, Repr

structure BallEvidence where
  fractional_bits : ℕ
  retained_variance_upper : ℤ
  omitted_variance_upper : ℤ
  deriving DecidableEq, Repr

inductive ExposureEvidence
  | Moments (witness : MomentEvidence)
  | Ball (witness : BallEvidence)
  deriving DecidableEq, Repr

structure ExposureTolerance where
  fractional_bits : ℕ
  numerator : ℤ
  deriving DecidableEq, Repr

/-- Shared parameters and the committed cells, as a slice. -/
structure ExposureLineage (Pa Ce : Type) where
  parameters : Pa
  cells : List Ce

structure ExposureIdentity (Pa Ce Ma Re Sh Di : Type) where
  lineage : ExposureLineage Pa Ce
  mask : Ma
  rectangle : Re
  shutter : Sh
  direction : Di

structure ExposureClaim (Pa Ce Ma Re Sh Di : Type) where
  identity : ExposureIdentity Pa Ce Ma Re Sh Di
  tolerance : ExposureTolerance

structure ExposureWitness (Pa Ce Ma Re Sh Di : Type) where
  identity : ExposureIdentity Pa Ce Ma Re Sh Di
  evidence : ExposureEvidence

/-- Outward `(m, t)` box over `2^q`. -/
structure Stage where
  m : ℤ × ℤ
  t : ℤ × ℤ
  deriving DecidableEq, Repr

structure ExposureInterval where
  fractional_bits : ℕ
  lower : ℤ
  upper : ℤ
  deriving DecidableEq, Repr

structure Outcome where
  interval : ExposureInterval
  verdict : ExposureVerdict
  deriving DecidableEq, Repr

/-! ### Admission -/

def admitted (word : ℤ) : Bool := decide (-LIMIT < word) && decide (word < LIMIT)

def admit_bits (fractional_bits : ℕ) : Except ExposureRefusal Unit :=
  if fractional_bits > MAX_FRACTIONAL_BITS then .error (.Range .FractionalBits) else .ok ()

def admit_interval (interval : ℤ × ℤ) (word : ExposureWord) : Except ExposureRefusal Unit :=
  if !admitted interval.1 || !admitted interval.2 then .error (.Range word)
  else if interval.1 > interval.2 then .error (.Malformed word)
  else .ok ()

def admit_upper (upper : ℤ) (word : ExposureWord) (sign : ExposureInconsistency) :
    Except ExposureRefusal Unit :=
  if !admitted upper then .error (.Range word)
  else if upper < 0 then .error (.Inconsistent sign)
  else .ok ()

def admit_tolerance (tolerance : ExposureTolerance) : Except ExposureRefusal Unit := do
  admit_bits tolerance.fractional_bits
  if tolerance.numerator < 0 then .error .NegativeTolerance
  else if tolerance.numerator ≥ LIMIT then .error (.Range .Tolerance)
  else .ok ()

def admit_moments (witness : MomentEvidence) : Except ExposureRefusal Unit := do
  admit_bits witness.fractional_bits
  admit_interval witness.retained_mean .RetainedMean
  admit_interval witness.omitted_mean .OmittedMean
  admit_interval witness.cross .Cross
  admit_interval witness.omitted_square .OmittedSquare
  match witness.retained_variance_upper with
  | some upper => admit_upper upper .RetainedVariance .RetainedVariance
  | none => .ok ()

def admit_ball (witness : BallEvidence) : Except ExposureRefusal Unit := do
  admit_bits witness.fractional_bits
  admit_upper witness.retained_variance_upper .RetainedVariance .RetainedVariance
  admit_upper witness.omitted_variance_upper .OmittedVariance .OmittedVariance

def admit_evidence (evidence : ExposureEvidence) : Except ExposureRefusal ℕ :=
  match evidence with
  | .Moments witness => do
    admit_moments witness
    .ok witness.fractional_bits
  | .Ball witness => do
    admit_ball witness
    .ok witness.fractional_bits

section Identity

variable {Pa Ce Ma Re Sh Di : Type} [DecidableEq Pa] [DecidableEq Ce] [DecidableEq Ma]
  [DecidableEq Re] [DecidableEq Sh] [DecidableEq Di]

/-- The Rust loop `while same && index < claim.len()`, with `fuel` iterations left. -/
def same_cells_loop (claim witness : List Ce) : Bool → ℕ → ℕ → Bool
  | same, _, 0 => same
  | same, index, fuel + 1 =>
    if (same && decide (index < claim.length)) = true then
      same_cells_loop claim witness (decide (claim[index]? = witness[index]?)) (index + 1) fuel
    else same

/-- Literal equality of two cell sequences, every word of every cell. -/
def same_cells (claim witness : List Ce) : Bool :=
  same_cells_loop claim witness (decide (claim.length = witness.length)) 0 claim.length

def match_identity (claim witness : ExposureIdentity Pa Ce Ma Re Sh Di) :
    Except ExposureRefusal Unit :=
  if claim.lineage.parameters ≠ witness.lineage.parameters then .error (.Mismatch .Parameters)
  else if !same_cells claim.lineage.cells witness.lineage.cells then .error (.Mismatch .Lineage)
  else if claim.mask ≠ witness.mask then .error (.Mismatch .Mask)
  else if claim.rectangle ≠ witness.rectangle then .error (.Mismatch .Rectangle)
  else if claim.shutter ≠ witness.shutter then .error (.Mismatch .Shutter)
  else if claim.direction ≠ witness.direction then .error (.Mismatch .Direction)
  else .ok ()

end Identity

/-! ### Exact ratio tests -/

/-- A nonnegative rational `num / den` with `0 ≤ num < 2^124`, `0 < den < 2^62`. -/
structure Ratio where
  num : ℤ
  den : ℤ
  deriving DecidableEq, Repr

def word (value : ℤ) : Ratio := ⟨value, 1⟩

/-- `x ≤ y` exactly: floor quotients first, then the remainders crosswise. -/
def at_most (x y : Ratio) : Bool :=
  let x_quotient := Int.tdiv x.num x.den
  let y_quotient := Int.tdiv y.num y.den
  if x_quotient ≠ y_quotient then decide (x_quotient < y_quotient)
  else decide (Int.tmod x.num x.den * y.den ≤ Int.tmod y.num y.den * x.den)

/-- `x^2 ≤ k` exactly. -/
def square_at_most (x : Ratio) (k : ℤ) : Bool :=
  let quotient := Int.tdiv x.num x.den
  let remainder := Int.tmod x.num x.den
  let root := floor_sqrt k
  if quotient ≠ root ∨ remainder = 0 then decide (quotient ≤ root)
  else
    let gap := (k - root * root) * x.den - 2 * root * remainder
    if gap < 0 then false
    else if gap ≥ remainder then true
    else decide (remainder * remainder ≤ gap * x.den)

/-- Whether some `b` in `interval`, `0 ≤ interval.1`, has `k1 b ≤ top`, `k2 b ≥ bottom` and
`b^2 ≤ limit`; `state` is `(feasible, lower, upper)`. -/
def half_admits (interval slopes target : ℤ × ℤ) (limit : ℤ) : Bool :=
  let state : Bool × Ratio × Ratio :=
    (decide (interval.1 ≤ interval.2), word interval.1, word interval.2)
  -- `k1 b ≤ top`.
  let state : Bool × Ratio × Ratio :=
    if slopes.1 > 0 then
      let bound : Ratio := ⟨target.2, slopes.1⟩
      (state.1 && decide (target.2 ≥ 0), state.2.1,
        if (decide (target.2 ≥ 0) && at_most bound state.2.2) = true then bound else state.2.2)
    else if slopes.1 = 0 then (state.1 && decide (target.2 ≥ 0), state.2.1, state.2.2)
    else if target.2 < 0 then
      let bound : Ratio := ⟨-target.2, -slopes.1⟩
      (state.1, if at_most state.2.1 bound = true then bound else state.2.1, state.2.2)
    else state
  -- `k2 b ≥ bottom`.
  let state : Bool × Ratio × Ratio :=
    if slopes.2 > 0 then
      if target.1 > 0 then
        let bound : Ratio := ⟨target.1, slopes.2⟩
        (state.1, if at_most state.2.1 bound = true then bound else state.2.1, state.2.2)
      else state
    else if slopes.2 = 0 then (state.1 && decide (target.1 ≤ 0), state.2.1, state.2.2)
    else
      let bound : Ratio := ⟨-target.1, -slopes.2⟩
      (state.1 && decide (target.1 ≤ 0), state.2.1,
        if (decide (target.1 ≤ 0) && at_most bound state.2.2) = true then bound else state.2.2)
  state.1 && at_most state.2.1 state.2.2 && square_at_most state.2.1 limit

/-- With `v = 0`, some admitted `E s` must allow `E[rs] = E r E s` with `(E s)^2 ≤ E[s^2]_hi`. -/
def constant_retained_admits (witness : MomentEvidence) (scale : ℤ) : Bool :=
  let a := widen witness.retained_mean
  let b := widen witness.omitted_mean
  let c := widen witness.cross
  let target := (c.1 * scale, c.2 * scale)
  let limit := (widen witness.omitted_square).2 * scale
  let positive := decide (b.2 ≥ 0) && half_admits (larger b.1 0, b.2) (a.1, a.2) target limit
  let negative := decide (b.1 ≤ 0) && half_admits (larger (-b.2) 0, -b.1) (-a.2, -a.1) target limit
  positive || negative

/-- The endpoint of `b` nearest zero, or zero inside it. -/
def nearest_zero (b : ℤ × ℤ) : ℤ := if b.1 > 0 then b.1 else if b.2 < 0 then b.2 else 0

/-! ### Stages -/

/-- Stage 1 is exact over `2^(2q)`; `t` is intersected with `[0, ∞)`; both are rounded outward
to `2^q` by shifts. The zero-variance strata are decided at stage-1 precision first. -/
def moment_stage (witness : MomentEvidence) : Except ExposureRefusal Stage :=
  let q := witness.fractional_bits
  let scale : ℤ := (1 : ℤ) <<< q
  let b := widen witness.omitted_mean
  let means := product (widen witness.retained_mean) b
  let spread := square b
  let cross := widen witness.cross
  let second := widen witness.omitted_square
  let m := (cross.1 * scale - means.2, cross.2 * scale - means.1)
  let t_high := second.2 * scale - spread.1
  if t_high < 0 then .error (.Inconsistent .OmittedVariance)
  else if t_high = 0 then
    let pinned := product (widen witness.retained_mean) (nearest_zero b, nearest_zero b)
    if pinned.2 < cross.1 * scale ∨ pinned.1 > cross.2 * scale then
      .error (.Inconsistent .CauchySchwarz)
    else .ok ⟨(0, 0), (0, 0)⟩
  else
    let constant : Bool := witness.retained_variance_upper == some 0
    if (constant && !constant_retained_admits witness scale) = true then
      .error (.Inconsistent .CauchySchwarz)
    else
      let m := if constant = true then (0, 0) else (floor_shift m.1 q, ceil_shift m.2 q)
      let t_low := larger (second.1 * scale - spread.2) 0
      .ok ⟨m, (floor_shift t_low q, ceil_shift t_high q)⟩

def independent (stage : Stage) : ℤ × ℤ :=
  (2 * stage.m.1 + stage.t.1, 2 * stage.m.2 + stage.t.2)

/-- `floor(g(time))` at an integer time. -/
def time_value (time low v : ℤ) : ℤ :=
  if low ≥ 0 ∨ low * low ≤ v * time then time + 2 * low
  else time - ceil_sqrt (4 * v * time)

/-- `floor(g(root^2 / v))`; Rust `/` is `Int.tdiv`. -/
def kink_value (root low v : ℤ) : ℤ :=
  Int.tdiv (root * root) v + 2 * larger low (-root)

/-- Least `g(t) = t + 2 max(low, -√(v t))` over the candidate times, rounded down. -/
def joint_lower (low high : ℤ) (t : ℤ × ℤ) (v : ℤ) : ℤ :=
  let gap := if low > 0 then low else if high < 0 then -high else 0
  let least := if gap * gap > v * t.1 then kink_value gap low v else time_value t.1 low v
  let least := smaller least (time_value t.2 low v)
  let least := if t.1 ≤ v ∧ v ≤ t.2 ∧ gap ≤ v then smaller least (time_value v low v) else least
  let least :=
    if low < 0 ∧ v * t.1 ≤ low * low ∧ low * low ≤ v * t.2 then
      smaller least (kink_value (-low) low v)
    else least
  least

/-- Range of `2m + t` over the box and `m^2 ≤ v t`, rounded outward. -/
def joint (stage : Stage) (v : ℤ) : Except ExposureRefusal (ℤ × ℤ) :=
  let t := stage.t
  if t.1 < 0 ∨ t.1 > t.2 then .error (.Inconsistent .OmittedVariance)
  else if stage.m.1 > stage.m.2 then .error (.Inconsistent .CauchySchwarz)
  else
  let radicand := v * t.2
  let root := floor_sqrt radicand
  if stage.m.1 > root ∨ stage.m.2 < -root then .error (.Inconsistent .CauchySchwarz)
  else
    let reach := if root * root = radicand then root else root + 1
    let low := larger stage.m.1 (-reach)
    let high := smaller stage.m.2 reach
    let upper := t.2 + smaller (2 * high) (ceil_sqrt (4 * radicand))
    let lower := if v = 0 then t.1 else joint_lower low high t v
    .ok (lower, upper)

def interval (evidence : ExposureEvidence) : Except ExposureRefusal (ℤ × ℤ) :=
  match evidence with
  | .Moments witness => do
    let stage ← moment_stage witness
    match witness.retained_variance_upper with
    | some upper => joint stage upper
    | none => .ok (independent stage)
  | .Ball witness =>
    let v := witness.retained_variance_upper
    let t_high := witness.omitted_variance_upper
    let reach := ceil_sqrt (v * t_high)
    joint ⟨(-reach, reach), (0, t_high)⟩ v

def verdict (lower upper tolerance : ℤ) : ExposureVerdict :=
  if -tolerance ≤ lower ∧ upper ≤ tolerance then .Accept
  else if upper < -tolerance ∨ lower > tolerance then .Violation
  else .Unresolved

section Decide

variable {Pa Ce Ma Re Sh Di : Type} [DecidableEq Pa] [DecidableEq Ce] [DecidableEq Ma]
  [DecidableEq Re] [DecidableEq Sh] [DecidableEq Di]

/-- Root of the decision: tolerance, literal identity, admitted words, scale, interval. -/
def decide (claim : ExposureClaim Pa Ce Ma Re Sh Di) (witness : ExposureWitness Pa Ce Ma Re Sh Di) :
    Except ExposureRefusal Outcome := do
  admit_tolerance claim.tolerance
  match_identity claim.identity witness.identity
  let fractional_bits ← admit_evidence witness.evidence
  if fractional_bits ≠ claim.tolerance.fractional_bits then .error .Scale
  else
    let bounds ← interval witness.evidence
    .ok ⟨⟨fractional_bits, bounds.1, bounds.2⟩, verdict bounds.1 bounds.2 claim.tolerance.numerator⟩

end Decide

end Navier.FreeSurfaceResponse.ExposureCovariance
