/-! The Bernstein reference record of `bernstein/codec.rs` and the integer atoms of its per-cell
defect, without Mathlib.

`decode` reads the version 1 layout field by field: magic, version, schema, problem bytes, `N_v`,
`C`, the rationals `h`, `b`, `rho` (a sign byte, then numerator and denominator as a `u16` byte
count and little-endian magnitude), the scale `e` (`i32`), `d` (`u64`), the `R` rows as `i64`
triples, `C` bound triples, `C` defects `eps_c`, the control count `(6 C + 1) R` and the controls,
then the 32-byte trailer. The pure decoder retains the trailer as a field. Native replay checks
the trailer and any expected whole-file digest on the buffer before calling the decoder.
The decoder requires the exact identity of the N4 fixture problem. It checks the Rust byte, count and
canonical rational limits and the physical header conditions used by the replay.
The wire exponent is an i32. The replay limit is the
largest signed unit shift supported by the Rust certificate register.

The controls are not decoded: `mant B c k r a` reads the `i64` of control `6 c + k`, row `r`,
component `a` from the bytes, control-major as in `cell_controls`. Its value is the mantissa of
the control `m 2^e / d`. The problem constants of the torus `(2, 3, 5)` (`fixtureLengths`
of `Lattice.lean`) are pinned in `problem`: `D = 15`, waves `n = (15 l_1, 10 l_2, 6 l_3)`,
`ν = 1/20`, `|T| = 30`. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

/-! ### Triples -/

/-- Integer triples: frequencies, waves and control mantissas. -/
abbrev Z3 := Int × Int × Int

/-- Component `a` of a triple, the last one for `a ≥ 2`. -/
def cmp (t : Z3) : Nat → Int
  | 0 => t.1
  | 1 => t.2.1
  | _ => t.2.2

/-- Integer dot product. -/
def dot3 (a b : Z3) : Int := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- Sum of triples. -/
def add3 (a b : Z3) : Z3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Negated triple. -/
def neg3 (a : Z3) : Z3 := (-a.1, -a.2.1, -a.2.2)

/-- `kernel.rs` `parallel`: the cross product vanishes. -/
def parallel (p q : Z3) : Bool :=
  decide (p.2.1 * q.2.2 = p.2.2 * q.2.1) && decide (p.2.2 * q.1 = p.1 * q.2.2) &&
    decide (p.1 * q.2.1 = p.2.1 * q.1)

/-- `kernel.rs` `positive`: the first nonzero component is positive. -/
def positive (l : Z3) : Bool :=
  if l.1 ≠ 0 then decide (0 < l.1) else if l.2.1 ≠ 0 then decide (0 < l.2.1) else decide (0 < l.2.2)

/-! ### The problem -/

/-- The constants of the defect: `kappa = (pi/D) n`, `n_a = c_a l_a`, viscosity `ν`, volume `|T|`. -/
structure Problem where
  D : Nat
  c : Z3
  ν : Rat
  vol : Rat

/-- The wave factors `c` of the torus `(2, 3, 5)`, `D = 15`. -/
def factors : Z3 := (15, 10, 6)

/-- Fixture torus side lengths `(2, 3, 5)`. -/
def problem : Problem := ⟨15, factors, 1 / 20, 30⟩

/-- The integer wave `n(l)`. -/
def wave (l : Z3) : Z3 := (factors.1 * l.1, factors.2.1 * l.2.1, factors.2.2 * l.2.2)

/-- `|n(l)|^2`. -/
def nn (l : Z3) : Int := dot3 (wave l) (wave l)

/-- `C(5, k)`. -/
def b5 (k : Nat) : Int := [1, 5, 10, 10, 5, 1].getD k 0

/-- `C(6, k)`. -/
def b6 (k : Nat) : Int := [1, 6, 15, 20, 15, 6, 1].getD k 0

/-- `C(7, k)`. -/
def b7 (k : Nat) : Int := [1, 7, 21, 35, 35, 21, 7, 1].getD k 0

/-- `C(12, k)`. -/
def b12 (k : Nat) : Int := [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1].getD k 0

/-! ### Bytes -/

/-- The `n` bytes at `o`, little-endian. -/
def leNat (B : ByteArray) (o : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (B.get! o).toNat + 256 * leNat B (o + 1) n

/-- Two's complement reading of a `w`-bit word. -/
def signed (w v : Nat) : Int := if v < 2 ^ (w - 1) then v else (v : Int) - 2 ^ w

/-- The `i64` at `o`. -/
def readI64 (B : ByteArray) (o : Nat) : Int := signed 64 (leNat B o 8)

/-! ### The record -/

/-- The record codec's maximum payload, including its digest. -/
def recordByteLimit : Nat := 2 ^ 30

/-- The record codec's maximum number of cells. -/
def recordCellLimit : Nat := 2400

/-- The record codec's maximum number of representative rows. -/
def recordRowLimit : Nat := 4096

/-- The record codec's maximum byte length of either rational magnitude. -/
def rationalByteLimit : Nat := 32

/-- A nonzero unit shift in Rust's 160-limb, 64-bit certificate register. -/
def replayExponentLimit : Nat := 160 * 64 - 1

/-- A decoded record. `bytes` is the whole record; the controls start at byte `ctrl`. -/
structure BRecord where
  bytes : ByteArray
  problemId : ByteArray
  support : Nat
  cells : Nat
  h : Rat
  horizon : Rat
  rho : Rat
  e : Int
  d : Nat
  rows : Array Z3
  bounds : Array (Rat × Rat × Rat)
  eps : Array Rat
  ctrl : Nat
  trailer : ByteArray

/-- A position-threading reader. -/
abbrev Rd := StateT Nat Option

/-- Refusal. -/
def fail {α : Type} : Rd α := fun _ => none

/-- `n` bytes as a little-endian number. -/
def uN (B : ByteArray) (n : Nat) : Rd Nat := fun o =>
  if o + n ≤ B.size then some (leNat B o n, o + n) else none

/-- `n` raw bytes. -/
def raw (B : ByteArray) (n : Nat) : Rd ByteArray := fun o =>
  if o + n ≤ B.size then some (B.extract o (o + n), o + n) else none

/-- A `u16` byte count, then that many bytes. -/
def prefixed (B : ByteArray) : Rd ByteArray := do
  let n ← uN B 2
  raw B n

/-- A bounded minimal little-endian magnitude. -/
def magnitude (B : ByteArray) : Rd Nat := do
  let n ← uN B 2
  if rationalByteLimit < n then fail else
  let o ← get
  let value ← uN B n
  if n != 0 && B.get! (o + n - 1) == 0 then fail else
  pure value

/-- A canonical rational: sign byte, numerator, denominator. -/
def rational (B : ByteArray) : Rd Rat := do
  let s ← uN B 1
  if 1 < s then fail else
  let num ← magnitude B
  let den ← magnitude B
  if den = 0 ∨ (s = 1 ∧ num = 0) then fail else
  let numerator : Int := if s = 1 then -(num : Int) else num
  let value := mkRat numerator den
  if value.num ≠ numerator ∨ value.den ≠ den then fail else
  pure value

/-- `n` items. -/
def many {α : Type} (x : Rd α) : Nat → Rd (List α)
  | 0 => pure []
  | n + 1 => do
    let a ← x
    let as ← many x n
    pure (a :: as)

/-- An `i64` triple. -/
def triple (B : ByteArray) : Rd Z3 := do
  let a ← uN B 8
  let b ← uN B 8
  let c ← uN B 8
  pure (signed 64 a, signed 64 b, signed 64 c)

/-- Equal bytes. -/
def same (a b : ByteArray) : Bool := a.toList == b.toList

/-- The 256 bytes of `TerminalProblem3::id().as_bytes()` for `problem()` in
`tests/stokes3/terminal_verdict.rs`, encoded by Rust's `terminal-problem.v2` encoder.
The compiled fixture constructor and both retained Bernstein records agree on
SHA-256 `3df4a265bfad7443dfe373c5698202c7dbaed167f1b8bd722a45d73399737025`. -/
private def fixtureProblemId : ByteArray :=
  ⟨#[
    0x6e, 0x61, 0x76, 0x69, 0x65, 0x72, 0x2e, 0x73, 0x74, 0x6f, 0x6b, 0x65,
    0x73, 0x33, 0x2e, 0x74, 0x65, 0x72, 0x6d, 0x69, 0x6e, 0x61, 0x6c, 0x2d,
    0x70, 0x72, 0x6f, 0x62, 0x6c, 0x65, 0x6d, 0x2e, 0x76, 0x32, 0x00, 0x00,
    0x01, 0x02, 0x00, 0x01, 0x01, 0x00, 0x00, 0x01, 0x03, 0x00, 0x01, 0x01,
    0x00, 0x00, 0x01, 0x05, 0x00, 0x01, 0x01, 0x00, 0x00, 0x01, 0x01, 0x00,
    0x01, 0x14, 0x00, 0x00, 0x01, 0x01, 0x00, 0x01, 0x05, 0x03, 0x00, 0x00,
    0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00,
    0x01, 0x01, 0x00, 0x01, 0x0a, 0x01, 0x00, 0x01, 0x03, 0x00, 0x01, 0x0a,
    0x00, 0x00, 0x01, 0x01, 0x00, 0x01, 0x04, 0x00, 0x00, 0x01, 0x01, 0x00,
    0x01, 0x07, 0x00, 0x00, 0x01, 0x01, 0x00, 0x01, 0x0a, 0x00, 0x00, 0x00,
    0x01, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x01,
    0x01, 0x00, 0x01, 0x14, 0x00, 0x00, 0x01, 0x09, 0x00, 0x01, 0x28, 0x00,
    0x00, 0x01, 0x01, 0x00, 0x01, 0x08, 0x00, 0x00, 0x01, 0x02, 0x00, 0x01,
    0x09, 0x01, 0x00, 0x01, 0x07, 0x00, 0x01, 0x64, 0x00, 0x00, 0x00, 0x02,
    0x00, 0x00, 0x00, 0x01, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x01, 0x01,
    0x00, 0x01, 0x19, 0x01, 0x00, 0x01, 0x03, 0x00, 0x01, 0x32, 0x00, 0x00,
    0x01, 0x01, 0x00, 0x01, 0x0a, 0x00, 0x00, 0x01, 0x03, 0x00, 0x01, 0x0b,
    0x00, 0x00, 0x01, 0x01, 0x00, 0x01, 0x19, 0x00, 0x00, 0x01, 0x02, 0x00,
    0x01, 0x19, 0x00, 0x00, 0x01, 0x01, 0x00, 0x01, 0x0d, 0x00, 0x00, 0x01,
    0x03, 0x00, 0x01, 0x32, 0x00, 0x00, 0x01, 0x02, 0x00, 0x01, 0x11, 0x01,
    0x00, 0x01, 0x01, 0x00, 0x01, 0x14, 0x00, 0x00, 0x01, 0x03, 0x00, 0x01,
    0x13, 0x01, 0x01, 0x02
  ]⟩

private def recordMagic : ByteArray := "navier.bernstein".toUTF8

private def recordSchema : ByteArray := "navier.bernstein_sine.v1".toUTF8

private def recordControlCount (cells rows : Nat) : Nat := (6 * cells + 1) * rows

/-- V1 wire-length cap for the fixture problem at the given row cap.
The header includes three rationals. Each cell adds three bound rationals
and one defect rational. Each row and control triple uses three i64 words. -/
def recordByteLimitForRows (rows : Nat) : Nat :=
  let rationalBytes := 1 + 2 * (2 + rationalByteLimit)
  let header := recordMagic.size + 2 + (2 + recordSchema.size) + (2 + fixtureProblemId.size) +
    4 + 4 + 3 * rationalBytes + 4 + 8 + 4
  let cellBytes := recordCellLimit * 4 * rationalBytes
  let tripleBytes := 3 * 8
  header + rows * tripleBytes + cellBytes + 8 +
    recordControlCount recordCellLimit rows * tripleBytes + 32

/-- Read a bounded version-1 record with the shape required by native replay. -/
def decode (B : ByteArray) : Option BRecord :=
  if recordByteLimit < B.size then none else (go.run 0).map Prod.fst
where
  go : Rd BRecord := do
    let magic ← raw B recordMagic.size
    if !same magic recordMagic then fail else
    let version ← uN B 2
    if version ≠ 1 then fail else
    let schema ← prefixed B
    if !same schema recordSchema then fail else
    let problemId ← prefixed B
    if !same problemId fixtureProblemId then fail else
    let support ← uN B 4
    let cells ← uN B 4
    if support = 0 ∨ 40 < support ∨ cells = 0 ∨ recordCellLimit < cells then fail else
    let h ← rational B
    let horizon ← rational B
    let rho ← rational B
    if h ≤ 0 ∨ horizon ≠ (cells : Rat) * h ∨ rho ≤ 0 then fail else
    let e := signed 32 (← uN B 4)
    if replayExponentLimit < e.natAbs then fail else
    let d ← uN B 8
    if d % 2 = 0 then fail else
    let R ← uN B 4
    if recordRowLimit < R then fail else
    let rows ← many (triple B) R
    let bounds ← many (do
      let v ← rational B
      let dd ← rational B
      let hh ← rational B
      if v < 0 ∨ dd < 0 ∨ hh < 0 then fail else pure (v, dd, hh)) cells
    let eps ← many (do
      let value ← rational B
      if value < 0 then fail else pure value) cells
    let count ← uN B 8
    if count ≠ recordControlCount cells R then fail else
    let ctrl ← get
    if B.size ≠ ctrl + 24 * count + 32 then fail else
    pure { bytes := B, problemId, support, cells, h, horizon, rho, e, d,
           rows := rows.toArray, bounds := bounds.toArray, eps := eps.toArray, ctrl,
           trailer := B.extract (B.size - 32) B.size }

namespace BRecord

variable (B : BRecord)

/-- `R`, the number of rows. -/
def R : Nat := B.rows.size

/-- Row `r`. -/
def row (r : Nat) : Z3 := B.rows.getD r (0, 0, 0)

/-- `eps_c`. -/
def epsC (c : Nat) : Rat := B.eps.getD c 0

/-- Mantissa of component `a` of control `6 c + k` of row `r`. -/
def mant (c k r a : Nat) : Int := readI64 B.bytes (B.ctrl + 8 * (3 * ((6 * c + k) * B.R + r) + a))

/-- The mantissa triple of control `6 c + k` of row `r`. -/
def m3 (c k r : Nat) : Z3 := (B.mant c k r 0, B.mant c k r 1, B.mant c k r 2)

/-! ### Signed inputs -/

/-- Signed input `i`: row `i` for `i < R`, the conjugate `-row (i - R)` above. -/
def sig (i : Nat) : Z3 := if i < B.R then B.row i else neg3 (B.row (i - B.R))

/-- The row of signed input `i`. -/
def base (i : Nat) : Nat := if i < B.R then i else i - B.R

/-- The sign `±1` of signed input `i`: the conjugate carries `-b`. -/
def sgn (i : Nat) : Int := if i < B.R then 1 else -1

/-- `y_(i,k,a) = ± C(6, k) m`. -/
def y (c i k a : Nat) : Int := B.sgn i * (b6 k * B.mant c k (B.base i) a)

/-- `d_(p,q,i) = n(q) . y_(p,i)`. -/
def dd (c p q i : Nat) : Int :=
  dot3 (wave (B.sig q)) (B.y c p i 0, B.y c p i 1, B.y c p i 2)

/-- An admitted ordered pair: not parallel, with a positive sum. -/
def pairOk (p q : Nat) : Bool :=
  !parallel (B.sig p) (B.sig q) && positive (add3 (B.sig p) (B.sig q))

/-- The output candidates: the rows, then every admitted pair sum, with repetitions. -/
def outList : List Z3 :=
  B.rows.toList ++ (List.range (2 * B.R)).flatMap fun p =>
    ((List.range (2 * B.R)).filter (B.pairOk p)).map fun q => add3 (B.sig p) (B.sig q)

/-- Every control of cell `c` is solenoidal, `n(l) . m = 0`. -/
def solOk (c : Nat) : Bool :=
  (List.range 7).all fun k => (List.range B.R).all fun r => decide (dot3 (wave (B.row r)) (B.m3 c k r) = 0)

end BRecord

end Navier.Stokes3Analytic.BernsteinDefect

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.decode

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.outList' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.outList

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.solOk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.solOk
