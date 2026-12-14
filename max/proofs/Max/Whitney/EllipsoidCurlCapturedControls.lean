import Max.Whitney.EllipsoidCurlFixtureData
import Max.Whitney.EllipsoidCurlVerifiedChecks
import Max.Generated.FrozenWorkSource

/-! The shared Whitney controls replay captured word arithmetic on decoded
tables, in the verdict checks' Rust accumulation order. -/

namespace Max.EllipsoidCurlCapturedControls

open Aeneas Aeneas.Std
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open Max.EllipsoidCurlFixtureData
open Max.EllipsoidCurlVerifiedChecks (Exact)

set_option autoImplicit false

private def accepted {α : Type} : Result (Option α) → Option α
  | .ok value => value
  | _ => none

private def add (left right : Rational) : Option Rational := accepted (left.add right)
private def sub (left right : Rational) : Option Rational := accepted (left.sub right)
private def mul (left right : Rational) : Option Rational := accepted (left.mul right)

private def flag : Result Bool → Option Bool
  | .ok result => some result
  | _ => none

private def equal (left right : Rational) : Option Bool := flag (left.same right)

private def atMost (left right : Rational) : Option Bool :=
  accepted (left.at_most right)

private def below (left right : Rational) : Option Bool := do
  return (← accepted (left.compare right)) == .lt

private def word (raw : Int × Int) : Option Rational :=
  (Exact.decode raw).map Exact.word

private def budgetWord (raw : Int × Int) : Option Rational :=
  (Exact.decodeBudget raw).map Exact.word

private def one : Rational := ⟨1#i128, 1#i128⟩

private structure Table where
  rows : Nat
  columns : Nat
  values : Array Rational

private def vector (size : Nat) (raw : ChunkWords) : Option (Array Rational) :=
  if raw.hasShape size then raw.words.mapM word else none

private def table (rows columns : Nat) (raw : ChunkWords) : Option Table := do
  return ⟨rows, columns, ← vector (rows * columns) raw⟩

private def entry (data : Table) (row column : Nat) : Option Rational :=
  data.values[row * data.columns + column]?

private def sum (n : Nat) (term : Nat → Option Rational) : Option Rational := do
  let mut accum := Rational.ZERO
  for i in [0:n] do
    accum ← add accum (← term i)
  return accum

private def dot (left right : Array Rational) : Option Rational :=
  if left.size != right.size then none
  else sum left.size fun i => do mul (← left[i]?) (← right[i]?)

private def rowDot (matrix : Table) (i : Nat) (vector : Array Rational) : Option Rational :=
  sum matrix.columns fun j => do mul (← entry matrix i j) (← vector[j]?)

private def columnDot (matrix : Table) (j : Nat) (vector : Array Rational) : Option Rational :=
  sum matrix.rows fun i => do mul (← entry matrix i j) (← vector[i]?)

private def action (matrix : Table) (vector : Array Rational) : Option (Array Rational) :=
  if matrix.columns != vector.size then none
  else (Array.range matrix.rows).mapM fun i => rowDot matrix i vector

private def times (left right : Table) : Option Table := do
  if left.columns != right.rows then none
  else
    let rows ← (Array.range left.rows).mapM fun i =>
      (Array.range right.columns).mapM fun j =>
        sum left.columns fun k => do mul (← entry left i k) (← entry right k j)
    return ⟨left.rows, right.columns, rows.flatten⟩

private def gramEntry (factor : Table) (weights : Array Rational) (i j : Nat) :
    Option Rational :=
  sum weights.size fun row => do
    mul (← mul (← weights[row]?) (← entry factor row i)) (← entry factor row j)

private def weightedImageAndEnergy (factor : Table) (weights vector : Array Rational) :
    Option (Array Rational × Rational) := do
  let mut weighted := #[]
  let mut energy := Rational.ZERO
  for i in [0:factor.rows] do
    let value ← rowDot factor i vector
    let scaled ← mul (← weights[i]?) value
    weighted := weighted.push scaled
    energy ← add energy (← mul value scaled)
  return (weighted, energy)

private def equalArrays (left right : Array Rational) : Option Bool := do
  if left.size != right.size then return false
  for i in [0:left.size] do
    if !(← equal (← left[i]?) (← right[i]?)) then return false
  return true

private structure CheckedFrame where
  frame : Table
  work : Table
  parameter : Table
  parameterWeights : Array Rational
  curl : Table
  curlWeights : Array Rational
  lift : Table

private def inside (frame : CheckedFrame) (z : Array Rational) : Option Bool := do
  let (_, energy) ← weightedImageAndEnergy frame.parameter frame.parameterWeights z
  atMost energy one

private def acceptsReceipt (receipt : ReceiptWords) : Bool :=
  let rows := receipt.moments.1.length
  let cols := receipt.columns.val
  if cols > 64 || rows > 64 || receipt.source.1.length != cols ||
      receipt.gram.1.length != rows * cols || receipt.gram.2.val == 0 ||
      receipt.source.2.val == 0 || receipt.moments.2.val == 0 then false
  else
    match MaxFrozenWorkSource.frozen_work.kernel.first_mismatch receipt.columns
      receipt.gram.1 receipt.gram.2 receipt.source.1 receipt.source.2
      receipt.moments.1 receipt.moments.2 with
    | .ok none => true
    | _ => false

private def readFrame (fixture : Fixture) : Option (CheckedFrame × Array Rational) := do
  let k := fixture.parameters
  let workRows := fixture.receipt.moments.1.length
  let curlRows := fixture.curlWeights.words.size
  if k > 64 || fixture.columns > 64 || curlRows > 64 ||
      !acceptsReceipt fixture.receipt then failure
  let parameterWeights ← vector k fixture.parameterWeights
  let curlWeights ← vector curlRows fixture.curlWeights
  let data : CheckedFrame := ⟨← table workRows (k + 1) fixture.frame,
    ← table workRows fixture.columns fixture.work, ← table k k fixture.upperMetric,
    parameterWeights, ← table curlRows fixture.columns fixture.curl,
    curlWeights, ← table fixture.columns (k + 1) fixture.lift⟩
  for weight in parameterWeights ++ curlWeights do
    if !(← below Rational.ZERO weight) then failure
  for i in [0:k] do
    for j in [0:i+1] do
      let expected := if i == j then one else Rational.ZERO
      if !(← equal expected (← entry data.parameter i j)) then failure
  let actual ← vector k fixture.actualParameter
  let frozen ← (Array.range workRows).mapM fun i => do
    let numerator ← fixture.receipt.moments.1.val[i]?
    word (numerator.val, fixture.receipt.moments.2.val)
  if !(← equalArrays frozen (← action data.frame (actual.push one))) then none
  else if !(← equalArrays (← times data.work data.lift).values data.frame.values) then none
  else return (data, actual)

private def read (fixture : Fixture) : Option CheckedFrame := do
  let (data, actual) ← readFrame fixture
  if ← inside data actual then some data else none

private def upper (data : CheckedFrame) (evidence : Upper) : Option Bool := do
  let k := data.parameter.rows
  let multiplier ← word evidence.multiplier
  let budget ← budgetWord evidence.budget
  if ← flag multiplier.is_negative then return false
  let rows := evidence.weights.words.size
  if rows > k + 1 then return false
  let weights ← vector rows evidence.weights
  for weight in weights do
    if ← flag weight.is_negative then return false
  let claimed ← table rows (k + 1) evidence.coefficients
  let center ← sub budget multiplier
  let fieldCurl ← times data.curl data.lift
  let zeroMultiplier ← flag multiplier.is_zero
  for i in [0:k+1] do
    for j in [i:k+1] do
      let model ← if i < k && j < k && !zeroMultiplier then
        mul multiplier (← gramEntry data.parameter data.parameterWeights i j)
      else if i == k then some center
      else some Rational.ZERO
      let energy ← gramEntry fieldCurl data.curlWeights i j
      let factor ← gramEntry claimed weights i j
      if !(← accepted (model.upper_matches energy factor)) then return false
  return true

-- The outer option propagates arithmetic failure. The inner one carries pair rejection.
private def balancedEnergy (data : CheckedFrame) (r y : Array Rational) :
    Option (Option Rational) := do
  let weighted ← (Array.range r.size).mapM fun i => do
    mul (← data.curlWeights[i]?) (← r[i]?)
  for col in [0:data.work.columns] do
    let energyRow ← columnDot data.curl col weighted
    let workRow ← columnDot data.work col y
    if !(← equal energyRow workRow) then return none
  let energy ← dot r weighted
  if ← flag energy.is_zero then return none
  return some energy

private def exclusion (data : CheckedFrame) (budget : Int × Int) (evidence : Support) :
    Option Bool := do
  let limit ← budgetWord budget
  let r ← vector data.curl.rows evidence.curlDirection
  let y ← vector data.work.rows evidence.workMultipliers
  let t ← vector data.parameter.rows evidence.solve
  let some e ← balancedEnergy data r y | return false
  let (weighted, variance) ← weightedImageAndEnergy data.parameter data.parameterWeights t
  for col in [0:data.parameter.columns] do
    let applied ← columnDot data.parameter col weighted
    let signed ← columnDot data.frame col y
    if !(← equal applied signed) then return false
  let center ← columnDot data.frame data.parameter.columns y
  accepted (center.strict_support variance (← mul limit e))

private def mixed (data : CheckedFrame) (budget : Int × Int) (low high : ChunkWords)
    (evidence : Support) : Option Bool := do
  let limit ← budgetWord budget
  let affordable ← vector data.parameter.rows low
  let expensive ← vector data.parameter.rows high
  if !(← inside data affordable) then return false
  if !(← inside data expensive) then return false
  let r ← vector data.curl.rows evidence.curlDirection
  let y ← vector data.work.rows evidence.workMultipliers
  let some e ← balancedEnergy data r y | return false
  let v ← action data.lift (affordable.push one)
  let (_, energy) ← weightedImageAndEnergy data.curl data.curlWeights v
  if !(← atMost energy limit) then return false
  let signed ← sum data.frame.rows fun row => do
    mul (← rowDot data.frame row (expensive.push one)) (← y[row]?)
  accepted (signed.strict_point (← mul limit e))

private def paddedHard : Upper := {
  hardSlack with
  weights := #[⟨#[294, 102, 2142, 119, 0], 1071⟩]
  coefficients := hardSlack.coefficients.push ⟨#[0, 0, 0, 0], 1⟩
}

example : paddedHard.weights.size = 1 ∧ paddedHard.weights.hasShape 5 ∧
    paddedHard.coefficients.hasShape 20 := by decide +kernel

private def replay : Option (List Bool) := do
  let exact ← read neutral
  let thin ← read near
  let sharp ← read hard
  let (out, outsideParameter) ← readFrame outside
  let neutralSupport := { nearSupport with solve := #[⟨#[0], 1⟩] }
  let unbalanced := { nearSupport with curlDirection := #[⟨#[-3, 0, 0], 4⟩] }
  let diagonalOnly : Upper := ⟨(101, 150), (1, 150), #[], #[]⟩
  -- Closed admission, strict separation, tangent mixed, and the irrational boundary.
  return [← upper exact neutralUpper, ← exclusion exact supportBudget neutralSupport,
    ← exclusion exact neutralUpper.budget neutralSupport,
    ← upper thin nearUpper, ← upper thin nearEquality, ← upper thin diagonalOnly,
    ← exclusion thin supportBudget nearSupport, ← exclusion thin nearMinimum nearSupport,
    ← exclusion thin nearUpper.budget nearSupport, ← exclusion thin nearUpper.budget unbalanced,
    ← mixed thin nearMinimum low high nearSupport,
    ← mixed thin supportBudget outside.actualParameter high nearSupport,
    ← upper sharp hardSlack, ← upper sharp paddedHard, ← upper sharp hardSharp,
    ← upper sharp { hardSlack with budget := hardSharp.budget }, acceptsReceipt outside.receipt,
    ← inside out outsideParameter, (read outside).isNone]

/-- info: some [true, true, false, true, true, false, true, false, false, false, true, false, true, false, false, false, true, false, true] -/
#guard_msgs (whitespace := lax) in
#eval replay

private def correlatedSupport : Option (Bool × Bool) := do
  let unit : ChunkWords := #[⟨#[1], 1⟩]
  let frame : ChunkWords := #[⟨#[1, 0, 2], 1⟩]
  let original : Slice I64 × U32 := ((Aeneas.Std.Array.make 1#usize [2#i64]).to_slice, 3#u32)
  let data ← read {
    columns := 1
    parameters := 2
    work := unit
    frame
    curl := unit
    curlWeights := unit
    upperMetric := #[⟨#[1, 1, 0, 1], 1⟩]
    parameterWeights := #[⟨#[1, 1], 1⟩]
    lift := frame
    actualParameter := #[⟨#[-4, 2], 3⟩]
    receipt := ⟨1#usize, ((Aeneas.Std.Array.make 1#usize [1#i32]).to_slice, 1#u32),
      original, original⟩
  }
  let support : Support := ⟨unit, unit, #[⟨#[2, -1], 1⟩]⟩
  return (← exclusion data (1, 4) support,
    ← exclusion data (1, 2) { support with solve := #[⟨#[1, 0], 1⟩] })

/-- info: some (true, false) -/
#guard_msgs in
#eval correlatedSupport

private def supportVarianceOverflow : Option Bool := do
  let data ← read { near with parameterWeights := #[⟨#[3], 1⟩] }
  let solve := #[⟨#[2 ^ 63 - 1], 1⟩]
  return (exclusion data supportBudget { nearSupport with solve }).isNone

/-- info: some true -/
#guard_msgs in
#eval supportVarianceOverflow

private def wireControls : Option (Bool × Bool × Bool × Bool) := do
  let data ← read { near with upperMetric := #[⟨#[2], 2⟩] }
  let zeros := (Aeneas.Std.Array.make 10#usize (List.replicate 10 0#i64)).to_slice
  let other := { near.receipt with source := (zeros, 1#u32) }
  return (← upper data nearEquality, (exclusion data (-1, 2) nearSupport).isNone,
    !acceptsReceipt other, (read { near with work := near.work.push ⟨#[], 1⟩ }).isNone)

/-- info: some (true, true, true, true) -/
#guard_msgs in
#eval wireControls

end Max.EllipsoidCurlCapturedControls
