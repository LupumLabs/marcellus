import Navier.FreeSurfaceResponse.ExposureMoments.Model

/-! The moment producer, `moments/{time,contract}.rs` and `moments.rs` (commit `56b90f5b`).
The identity is the kernel's `ExposureIdentity` at concrete word types and carries every word of
the Rust identity, field for field: parameter words, every word of every cell, mask, rectangle,
shutter and direction. Its `u64` words are `Word`s, below `2^64` by type, the rectangle's by its
invariants. `decode`, `local_time` and the word arithmetic read the natural value of a word; on a
natural below `2^64` `decode` is the Rust `decode` of that `u64`, while above it a bit from 64 up
would be read as the sign. Theorems about these functions on arbitrary naturals are about the
Rust words only through that bound. A cell loop that stops at its first refusal is a fold whose
state carries the refusal; table loops are closed forms. -/

namespace Navier.FreeSurfaceResponse.ExposureMoments

open Navier.FreeSurfaceResponse.ExposureCovariance (ExposureWord MomentEvidence ExposureEvidence
  ExposureWitness ExposureIdentity ExposureLineage)

set_option autoImplicit false

/-! ### Words -/

/-- A Rust `u64` word: a natural below `2^64`, so no bit above bit 63 can be set. -/
abbrev Word := Fin (2 ^ 64)

/-- `ExposureCellWords`, every word in Rust order: `steps`, `start`, `duration`, `stage_times`,
`stages`, `source_height`, `stage_height`. The producer reads `duration`, `stages` and the
heights; `steps`, `start` and `stage_times` take part only in identity equality. -/
structure CellWords where
  steps : Word
  start : Word
  duration : Word
  stage_times : Word × Word
  stages : ℕ
  source_height : Fin 3 → Fin 2 → Word
  stage_height : Fin 2 → Fin 3 → Fin 2 → Word
  deriving DecidableEq

/-- `Parameters::bits`; `k0` is word 5. -/
abbrev ParameterWords := Fin 6 → Word

/-- `HorizontalObservationMask::retained`. -/
abbrev Mask := Fin 3 → Bool

/-- The acquisition words at concrete types: shutter and direction are two `u64` words each. -/
abbrev Identity := ExposureIdentity ParameterWords CellWords Mask Rectangle (Word × Word) (Word × Word)

inductive ExposureMomentRefusal
  | FractionalBits
  | Lineage
  | Wavenumber
  | Direction
  | LocalTime
  | Duration (cell : ℕ)
  | DurationGrid
  | Height (cell : ℕ)
  | Amplitude (cell : ℕ)
  | Weight
  | Range (word : ExposureWord)
  deriving DecidableEq, Repr

/-! ### `time.rs` -/

def TIME_BITS : ℕ := 62

def TIME_ONE : ℤ := 2 ^ 62

def MASS_BITS : ℕ := 53

def AMPLITUDE_BITS : ℕ := 50

def AMPLITUDE_LIMIT : ℤ := 2 ^ 62

def TERM_BITS : ℤ := 124

def DURATION_BITS : ℤ := 57

def NODE_BITS : ℕ := 49

def CELL_BITS : ℕ := 46

def NODES : ℕ := 3

def GRAM_LIMIT : ℤ := 81 * 2 ^ 56

def MEAN_LIMIT : ℤ := 9 * 2 ^ 59

def MAX_CELLS : ℕ := 256

/-- `2 l_α` in powers of `θ`: Euler `1 - θ, θ`. -/
def EULER : Fin 3 → Fin 3 → ℤ := ![![2, -2, 0], ![0, 2, 0], ![0, 0, 0]]

/-- Radau IIA through `0, 1/3, 1`. -/
def RADAU : Fin 3 → Fin 3 → ℤ := ![![2, -8, 6], ![0, 9, -9], ![0, -1, 3]]

structure TimeTables where
  mean : Fin 6 → Interval
  pair : Fin 6 → Fin 6 → Interval

structure Binary64 where
  negative : Bool
  mantissa : ℕ
  exponent : ℤ
  deriving DecidableEq, Repr

/-- `decode` of `time.rs` on the natural value of a word: the Rust `decode` for `bits < 2^64`,
which every identity word meets; at or above `2^64` a bit above 63 sets `negative`. -/
def decode (bits : ℕ) : Option Binary64 :=
  let biased := (bits >>> 52) &&& 0x7ff
  let fraction := bits &&& (2 ^ 52 - 1)
  if biased = 0x7ff then none
  else if biased = 0 then some ⟨bits >>> 63 ≠ 0, fraction, -1074⟩
  else some ⟨bits >>> 63 ≠ 0, fraction ||| 2 ^ 52, (biased : ℤ) - 1075⟩

def bit_length (x : ℕ) : ℕ :=
  (List.range 128).foldl (fun length index => if (x >>> index) &&& 1 = 1 then index + 1 else length) 0

def trailing_zeros (x : ℕ) : ℕ :=
  (List.range 64).reverse.foldl (fun count index => if (x >>> index) &&& 1 = 1 then index else count) 64

def local_time (bits : ℕ) : Option ℤ :=
  match decode bits with
  | none => none
  | some value =>
    if value.mantissa = 0 then some 0
    else if value.negative then none
    else
      let shift := value.exponent + TIME_BITS
      let word : Option ℤ :=
        if shift > 62 then none
        else if shift ≥ 0 then some ((value.mantissa : ℤ) <<< shift.toNat)
        else if -shift < 64 ∧ value.mantissa &&& (2 ^ (-shift).toNat - 1) = 0 then
          some ((value.mantissa >>> (-shift).toNat : ℕ) : ℤ)
        else none
      match word with
      | some x => if x ≤ TIME_ONE then some x else none
      | none => none

def shutter_words (identity : Identity) : Except ExposureMomentRefusal (ℤ × ℤ) :=
  match local_time identity.shutter.1, local_time identity.shutter.2 with
  | some opening, some closing =>
    if identity.lineage.cells.length = 1 ∧ opening > closing then .error .LocalTime
    else .ok (opening, closing)
  | _, _ => .error .LocalTime

def clipped (index count : ℕ) (shutter : ℤ × ℤ) : ℤ × ℤ :=
  (if index = 0 then shutter.1 else 0, if index + 1 = count then shutter.2 else TIME_ONE)

/-- State of the first `durations` loop: parts, `grid`, `top`, first failure. -/
structure DurationScan where
  parts : List Binary64
  grid : ℤ
  top : ℤ
  failure : Option ExposureMomentRefusal

def duration_step (scan : DurationScan) (entry : ℕ × CellWords) : DurationScan :=
  if scan.failure.isSome then scan
  else
    match decode entry.2.duration with
    | some value =>
      if !value.negative ∧ value.mantissa ≠ 0 then
        let low := value.exponent + trailing_zeros value.mantissa
        let high := value.exponent + bit_length value.mantissa
        { parts := scan.parts ++ [value]
          grid := if low < scan.grid then low else scan.grid
          top := if high > scan.top then high else scan.top
          failure := none }
      else { scan with failure := some (.Duration entry.1) }
    | none => { scan with failure := some (.Duration entry.1) }

def duration_word (grid : ℤ) (value : Binary64) : ℤ :=
  let shift := value.exponent - grid
  if shift ≥ 0 then (value.mantissa : ℤ) <<< shift.toNat
  else ((value.mantissa >>> (-shift).toNat : ℕ) : ℤ)

def durations (cells : List CellWords) : Except ExposureMomentRefusal (List ℤ) :=
  let scan := (cells.zipIdx.map fun entry => (entry.2, entry.1)).foldl duration_step
    ⟨[], 2 ^ 31 - 1, -2 ^ 31, none⟩
  match scan.failure with
  | some refusal => .error refusal
  | none =>
    if scan.top - scan.grid > DURATION_BITS then .error .DurationGrid
    else .ok (scan.parts.map (duration_word scan.grid))

/-- One pass of the restoring division on `(quotient, remainder)`. -/
def ratio_step (total : ℤ) (state : ℤ × ℤ) (_ : ℕ) : ℤ × ℤ :=
  if state.2 ≥ total - state.2 then (2 * state.1 + 1, state.2 - (total - state.2))
  else (2 * state.1, state.2 + state.2)

def ratio (w total : ℤ) (bits : ℕ) : Interval :=
  let quotient := w.tdiv total
  let state := (List.range bits).foldl (ratio_step total) (quotient, w - quotient * total)
  (state.1, if state.2 = 0 then state.1 else state.1 + 1)

/-- `powers(θ)[n]`, `n ≤ 4`. -/
def power (theta : ℤ) : ℕ → Interval
  | 0 => (TIME_ONE, TIME_ONE)
  | n + 1 => product_words (power theta n) (theta, theta) TIME_BITS

def power_mean (times : ℤ × ℤ) (degree : ℕ) : Interval :=
  let total := (List.range (degree + 1)).foldl
    (fun total j => sum total (product_words (power times.2 j) (power times.1 (degree - j))
      TIME_BITS)) (0, 0)
  let divisor : ℤ := degree + 1
  clamp (floor_div total.1 divisor, ceil_div total.2 divisor) TIME_ONE

structure Gram where
  mean : Fin 3 → Interval
  pair : Fin 3 → Fin 3 → Interval

def basis_of (stages : ℕ) : Fin 3 → Fin 3 → ℤ := if stages = 1 then EULER else RADAU

def gram (stages : ℕ) (means : ℕ → Interval) : Gram where
  mean alpha := clamp (outward ((List.finRange 3).foldl
    (fun single degree => sum single (scaled (means degree.val) (basis_of stages alpha degree)))
    (0, 0)) 1) MEAN_LIMIT
  pair alpha beta := clamp (outward ((List.finRange 3).foldl (fun total j =>
    (List.finRange 3).foldl (fun total k =>
      sum total (scaled (means (j.val + k.val)) (basis_of stages alpha j * basis_of stages beta k)))
      total) (0, 0)) 2) GRAM_LIMIT

structure Factors where
  k0 : Binary64
  direction : Binary64 × Binary64

def factors (identity : Identity) : Except ExposureMomentRefusal Factors :=
  match decode (identity.lineage.parameters 5) with
  | some value =>
    if !value.negative ∧ value.mantissa ≠ 0 then
      match decode identity.direction.1, decode identity.direction.2 with
      | some first, some second => .ok ⟨value, (first, second)⟩
      | _, _ => .error .Direction
    else .error .Wavenumber
  | none => .error .Wavenumber

def ceil_shift_unsigned (x s : ℕ) : ℕ :=
  let floor := x >>> s
  if floor <<< s = x then floor else floor + 1

def triple (x y z : Binary64) (n : ℕ) : Option Interval :=
  if n = 0 ∨ x.mantissa = 0 ∨ y.mantissa = 0 ∨ z.mantissa = 0 then some (0, 0)
  else
    let pair := x.mantissa * y.mantissa
    let excess := if bit_length pair > 64 then bit_length pair - 64 else 0
    let low := pair >>> excess
    let high := if low <<< excess = pair then low else low + 1
    let bottom := n * low * z.mantissa
    let top := n * high * z.mantissa
    let exponent := x.exponent + y.exponent + z.exponent + excess + AMPLITUDE_BITS
    let magnitude : Option Interval :=
      if exponent ≥ 0 then
        if (bit_length top : ℤ) + exponent > TERM_BITS then none
        else some (((bottom <<< exponent.toNat : ℕ) : ℤ), ((top <<< exponent.toNat : ℕ) : ℤ))
      else if -exponent ≥ 121 then some (0, 1)
      else some (((bottom >>> (-exponent).toNat : ℕ) : ℤ),
        ((ceil_shift_unsigned top (-exponent).toNat : ℕ) : ℤ))
    match magnitude with
    | some words =>
      if xor (xor x.negative y.negative) z.negative then some (-words.2, -words.1) else some words
    | none => none

/-- `k0 (d · WAVES[mode]) h` at Q50, the sum of its two axis terms. -/
def amplitude (factors : Factors) (mode : Fin 3) (height : Binary64) : Option Interval :=
  let term (axis : Fin 2) : Option Interval :=
    let component := if axis = 0 then (WAVES mode).1 else (WAVES mode).2
    let direction := if axis = 0 then factors.direction.1 else factors.direction.2
    match triple factors.k0 direction height (magnitude component) with
    | some term => some (if component < 0 then scaled term (-1) else term)
    | none => none
  match term 0, term 1 with
  | some first, some second =>
    let total := sum (sum (0, 0) first) second
    if -AMPLITUDE_LIMIT < total.1 ∧ total.2 < AMPLITUDE_LIMIT then some total else none
  | _, _ => none

/-- Height words of node `α` of a cell: the source, then the stages. -/
def node_heights (cell : CellWords) (node : ℕ) : Fin 3 → Fin 2 → Word :=
  if node = 0 then cell.source_height else if node = 1 then cell.stage_height 0
  else cell.stage_height 1

/-- One `(node, b)` pass of `amplitudes`. -/
def amplitude_step (cell : CellWords) (factors : Factors) (index : ℕ)
    (state : Except ExposureMomentRefusal (Fin 3 → Fin 6 → Interval)) (site : ℕ × Fin 6) :
    Except ExposureMomentRefusal (Fin 3 → Fin 6 → Interval) :=
  match state with
  | .error refusal => .error refusal
  | .ok out =>
    match decode (node_heights cell site.1 (modeOf site.2) (phaseOf site.2)) with
    | some height =>
      match amplitude factors (modeOf site.2) height with
      | some words => .ok fun node b =>
          if node.val = site.1 ∧ b = site.2 then words else out node b
      | none => .error (.Amplitude index)
    | none => .error (.Height index)

/-- The `(node, b)` sites in loop order; an Euler cell reads two nodes. -/
def amplitude_sites (stages : ℕ) : List (ℕ × Fin 6) :=
  (List.range (stages + 1)).flatMap fun node => (List.finRange 6).map fun b => (node, b)

def amplitudes (cell : CellWords) (factors : Factors) (index : ℕ) :
    Except ExposureMomentRefusal (Fin 3 → Fin 6 → Interval) :=
  (amplitude_sites cell.stages).foldl (amplitude_step cell factors index) (.ok fun _ _ => (0, 0))

/-- `Σ_β G[α][β] a[β][b]` at Q49. -/
def node_value (gram : Gram) (amplitude : Fin 3 → Fin 6 → Interval) (alpha : Fin 3) (b : Fin 6) :
    Interval :=
  outward ((List.finRange 3).foldl (fun total beta =>
    sum total (product (gram.pair alpha beta) (amplitude beta b))) (0, 0))
    (TIME_BITS + AMPLITUDE_BITS - NODE_BITS)

/-- One cell's mean of the amplitude `b`, at Q46. -/
def cell_mean (gram : Gram) (amplitude : Fin 3 → Fin 6 → Interval) (b : Fin 6) : Interval :=
  outward ((List.finRange 3).foldl (fun single alpha =>
    sum single (product (gram.mean alpha) (amplitude alpha b))) (0, 0))
    (TIME_BITS + AMPLITUDE_BITS - CELL_BITS)

/-- One cell's mean of the product of amplitudes `a` and `b`, at Q46. -/
def cell_pair (gram : Gram) (amplitude : Fin 3 → Fin 6 → Interval) (a b : Fin 6) : Interval :=
  outward ((List.finRange 3).foldl (fun total alpha =>
    sum total (product (amplitude alpha a) (node_value gram amplitude alpha b))) (0, 0))
    (AMPLITUDE_BITS + NODE_BITS - CELL_BITS)

def accumulate (tables : TimeTables) (mass : Interval) (gram : Gram)
    (amplitude : Fin 3 → Fin 6 → Interval) : TimeTables where
  mean first := sum (tables.mean first)
    (product_words mass (cell_mean gram amplitude first) (MASS_BITS + CELL_BITS - TIME_BITS))
  pair first second :=
    if first ≤ second then sum (tables.pair first second)
      (product_words mass (cell_pair gram amplitude first second) (MASS_BITS + CELL_BITS - TIME_BITS))
    else tables.pair first second

/-- The cell loop on `(tables, failure)`, stopping at the first refusal. -/
def cell_step (factors : Factors) (shutter : ℤ × ℤ) (weights : List ℤ) (total : ℤ) (count : ℕ)
    (state : Except ExposureMomentRefusal TimeTables) (entry : ℕ × CellWords) :
    Except ExposureMomentRefusal TimeTables :=
  match state with
  | .error refusal => .error refusal
  | .ok tables =>
    match amplitudes entry.2 factors entry.1 with
    | .ok amplitude =>
      let means := power_mean (clipped entry.1 count shutter)
      let mass := ratio (weights.getD entry.1 0) total MASS_BITS
      .ok (accumulate tables mass (gram entry.2.stages means) amplitude)
    | .error refusal => .error refusal

def shaped (cells : List CellWords) : Bool :=
  decide (0 < cells.length ∧ cells.length ≤ MAX_CELLS) &&
    cells.all fun cell => decide (cell.stages = 1 ∨ cell.stages = 2)

def time_tables (identity : Identity) : Except ExposureMomentRefusal TimeTables :=
  let cells := identity.lineage.cells
  let count := cells.length
  if !shaped cells then .error .Lineage
  else do
    let factors ← factors identity
    let shutter ← shutter_words identity
    let durations ← durations cells
    let weights := (List.range count).map fun index =>
      durations.getD index 0 * ((clipped index count shutter).2 - (clipped index count shutter).1)
    let total := weights.foldl (· + ·) 0
    if total = 0 then .error .Weight
    else
      let tables ← (cells.zipIdx.map fun entry => (entry.2, entry.1)).foldl
        (cell_step factors shutter weights total count) (.ok ⟨fun _ => (0, 0), fun _ _ => (0, 0)⟩)
      .ok { mean := tables.mean
            pair := fun first second =>
              if first ≤ second then tables.pair first second else tables.pair second first }

/-! ### `contract.rs` -/

def FACTOR_BITS : ℕ := 48

def LIMIT : ℤ := 2 ^ 62

structure MomentWords where
  fractional_bits : ℕ
  retained_mean : Interval
  omitted_mean : Interval
  cross : Interval
  omitted_square : Interval
  retained_variance : ℤ
  deriving DecidableEq, Repr

structure Sums where
  retained_mean : Interval
  omitted_mean : Interval
  cross : Interval
  omitted_square : Interval
  retained_square : Interval

/-- `Σ` of `f a` over the basis, folded from `(0, 0)` in loop order. -/
def basis_sum (f : Fin 6 → Interval) : Interval :=
  (List.finRange 6).foldl (fun total a => sum total (f a)) (0, 0)

def mean_term (space : SpaceTables) (time : TimeTables) (a : Fin 6) : Interval :=
  product_words (space.mean a) (outward (time.mean a) (TIME_BITS - FACTOR_BITS))
    (2 * FACTOR_BITS - TIME_BITS)

def pair_term (space : SpaceTables) (time : TimeTables) (a b : Fin 6) : Interval :=
  product_words (space.pair a b) (outward (time.pair a b) (TIME_BITS - FACTOR_BITS))
    (2 * FACTOR_BITS - TIME_BITS)

def sums (space : SpaceTables) (time : TimeTables) (retained : Mask) : Sums where
  retained_mean := basis_sum fun a =>
    if retained (modeOf a) then mean_term space time a else (0, 0)
  omitted_mean := basis_sum fun a =>
    if retained (modeOf a) then (0, 0) else mean_term space time a
  cross := basis_sum fun a => basis_sum fun b =>
    if retained (modeOf a) ∧ !retained (modeOf b) then pair_term space time a b else (0, 0)
  omitted_square := basis_sum fun a => basis_sum fun b =>
    if !retained (modeOf a) ∧ !retained (modeOf b) then pair_term space time a b else (0, 0)
  retained_square := basis_sum fun a => basis_sum fun b =>
    if retained (modeOf a) ∧ retained (modeOf b) then pair_term space time a b else (0, 0)

def word (x : Interval) (q : ℕ) (name : ExposureWord) : Except ExposureMomentRefusal Interval :=
  let rounded := outward x (TIME_BITS - q)
  if -LIMIT < rounded.1 ∧ rounded.2 < LIMIT then .ok rounded else .error (.Range name)

def words (sums : Sums) (q : ℕ) : Except ExposureMomentRefusal MomentWords := do
  let retained_mean ← word sums.retained_mean q .RetainedMean
  let omitted_mean ← word sums.omitted_mean q .OmittedMean
  let cross ← word sums.cross q .Cross
  let omitted_square ← word sums.omitted_square q .OmittedSquare
  let square := ceil_shift sums.retained_square.2 (TIME_BITS - q)
  let nearest := if retained_mean.1 > 0 then retained_mean.1
    else if retained_mean.2 < 0 then retained_mean.2 else 0
  let variance := larger (square - floor_shift (nearest * nearest) q) 0
  if variance ≥ LIMIT then .error (.Range .RetainedVariance)
  else .ok ⟨q, retained_mean, omitted_mean, cross, omitted_square, variance⟩

def produce (evaluate : Evaluator) (identity : Identity) (q : ℕ) :
    Except ExposureMomentRefusal MomentWords :=
  if q > 62 then .error .FractionalBits
  else do
    let time ← time_tables identity
    let space := space_tables evaluate identity.rectangle
    words (sums space time identity.mask) q

/-! ### `moments.rs` -/

/-- `ExposureIdentity::moment_witness`. -/
def moment_witness (evaluate : Evaluator) (identity : Identity) (q : ℕ) :
    Except ExposureMomentRefusal
      (ExposureWitness ParameterWords CellWords Mask Rectangle (Word × Word) (Word × Word)) := do
  let words ← produce evaluate identity q
  .ok ⟨identity, .Moments ⟨words.fractional_bits, words.retained_mean, words.omitted_mean,
    words.cross, words.omitted_square, some words.retained_variance⟩⟩

end Navier.FreeSurfaceResponse.ExposureMoments
