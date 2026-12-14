import Navier.Stokes3Analytic.DefectRecord

namespace Navier.Stokes3Analytic.BernsteinDefect

@[extern "navier_read_replay_file"]
private opaque readReplayFileNative (_path : @& String) (_byteLimit : USize)
    (_checkTrailer : Bool) (_expected : @& ByteArray) : IO (Option ByteArray) :=
  pure none

private def hexNibble (c : UInt8) : Option UInt8 :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48)
  else if 97 ≤ c ∧ c ≤ 102 then some (c - 87)
  else none

private def parseSha256 (text : String) : Option ByteArray :=
  let raw := text.toUTF8
  if raw.size != 64 then none else do
    let mut digest := ByteArray.empty
    for i in List.range 32 do
      let high ← hexNibble (raw.get! (2 * i))
      let low ← hexNibble (raw.get! (2 * i + 1))
      digest := digest.push (16 * high + low)
    return digest

/-- Consume a leading digest option. A supplied digest uses 64 lowercase hexadecimal digits. -/
def takeExpectedSha256 (flag : String) (args : List String) : Option (ByteArray × List String) :=
  match args with
  | key :: rest =>
    if key == flag then
      match rest with
      | value :: tail => (parseSha256 value).map fun digest => (digest, tail)
      | [] => none
    else some (ByteArray.empty, args)
  | [] => some (ByteArray.empty, [])

/-- Follow the decimal grammar of `String.toNat?` while keeping each digit prefix bounded.
The quotient and remainder test precedes the multiply, including on a saturated input. -/
private def parseDecimal (limit : Nat) (saturate : Bool) (text : String.Slice) : Option Nat := do
  let quotient := limit / 10
  let remainder := limit % 10
  let mut value := 0
  let mut lastWasDigit := false
  for c in text do
    if c == '_' then
      unless lastWasDigit do failure
      lastWasDigit := false
    else
      unless c.isDigit do failure
      let digit := c.toNat - '0'.toNat
      if quotient < value || (quotient == value && remainder < digit) then
        unless saturate do failure
        value := limit
      else
        value := 10 * value + digit
      lastWasDigit := true
  if lastWasDigit then return value else failure

/-- A decimal natural through the inclusive limit. -/
def parseDecimalAtMost (limit : Nat) (text : String.Slice) : Option Nat :=
  parseDecimal limit false text

/-- Read a decimal request whose consumer already clamps it to an effective maximum. -/
def parseDecimalClamped (limit : Nat) (text : String.Slice) : Option Nat :=
  parseDecimal limit true text

/-- The largest magnitude of the 160-limb Rust certificate register used by the text
producer. This includes derived rationals that exceed the Bernstein wire operand width. -/
def replayMagnitudeMax : Nat := 2 ^ (replayExponentLimit + 1) - 1

/-- A nonnegative certificate rational `a` or `a/b` with two bounded magnitudes and positive
denominator. As in the original text grammar, padding and unreduced fractions are accepted. -/
def parseReplayRat (text : String.Slice) : Option Rat := do
  match ((text.split '/').take 3).toList with
  | [a] => (parseDecimalAtMost replayMagnitudeMax a).map fun n => (n : Rat)
  | [a, b] =>
    let n ← parseDecimalAtMost replayMagnitudeMax a
    let d ← parseDecimalAtMost replayMagnitudeMax b
    if d = 0 then failure else return (n : Rat) / (d : Rat)
  | _ => failure

private def readReplayInput (path : System.FilePath) (limit : USize) (checkTrailer : Bool)
    (expected : ByteArray) : IO (Option ByteArray) := do
  try
    readReplayFileNative path.toString limit checkTrailer expected
  catch
    | error@(.otherError ..) =>
      IO.eprintln (toString error)
      return none
    | error => throw error

/-- Read a bounded regular file through a single descriptor opened in nonblocking mode.
When supplied, the expected digest binds the contents returned from that descriptor.
The native reader supports Darwin and Linux. An operating-system read failure reports
its context before returning absence to the CLI. -/
def readReplayFile (path : System.FilePath) (byteLimit : Nat)
    (expected : ByteArray := ByteArray.empty) : IO (Option ByteArray) :=
  readReplayInput path (min byteLimit recordByteLimit).toUSize false expected

/-- Apply the inclusive byte cap before reading, verify the V1 trailer against the bytes
preceding it, then decode the same buffer. A supplied digest binds the entire record. -/
def readRecordAtMost (path : System.FilePath) (byteLimit : Nat)
    (expected : ByteArray := ByteArray.empty) : IO (Option BRecord) := do
  return (← readReplayInput path (min byteLimit recordByteLimit).toUSize true expected).bind decode

/-- Verify and decode a V1 record under the general record byte cap. -/
def readRecord (path : System.FilePath) (expected : ByteArray := ByteArray.empty) : IO (Option BRecord) :=
  readRecordAtMost path recordByteLimit expected

end Navier.Stokes3Analytic.BernsteinDefect
