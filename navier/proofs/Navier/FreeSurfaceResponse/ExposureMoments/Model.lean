import Navier.FreeSurfaceResponse.ExposureCovariance.Model

/-! The moment producer (commit `56b90f5b`, `moments/{outward,centre,sinc,space}.rs`) as pure
total functions, function by function with the Rust names and order of checks. Rust `i128`
words are their `ℤ` values, internal `u128`/`u64` values and `u32` counts are `ℕ`, identity
words are bounded (the rectangle's by its invariants, the others as `Word`, below `2^64`),
`[_; 2]` is a pair, `/` and `%` on signed words are `Int.tdiv` and `Int.tmod`, `>>` is `>>>`.
The phase evaluator `phase::evaluate` is a parameter `evaluate : Evaluator`, specified by
`EvaluatorSound`, not re-modelled. Loops that fill a table are given by their closed form, entry
by entry. -/

namespace Navier.FreeSurfaceResponse.ExposureMoments

set_option autoImplicit false

/-- `[lower, upper]` numerators over a power of two the caller fixes. -/
abbrev Interval := ℤ × ℤ

/-! ### `outward.rs` -/

def smaller (a b : ℤ) : ℤ := if a < b then a else b

def larger (a b : ℤ) : ℤ := if a < b then b else a

def floor_shift (x : ℤ) (s : ℕ) : ℤ := x >>> s

def ceil_shift (x : ℤ) (s : ℕ) : ℤ := -((-x) >>> s)

def outward (x : Interval) (s : ℕ) : Interval := (floor_shift x.1 s, ceil_shift x.2 s)

def product (a b : Interval) : Interval :=
  let first := a.1 * b.1
  let second := a.1 * b.2
  let third := a.2 * b.1
  let fourth := a.2 * b.2
  (smaller (smaller first second) (smaller third fourth),
    larger (larger first second) (larger third fourth))

def product_words (a b : Interval) (s : ℕ) : Interval := outward (product a b) s

def sum (a b : Interval) : Interval := (a.1 + b.1, a.2 + b.2)

def scaled (a : Interval) (k : ℤ) : Interval :=
  let lower := a.1 * k
  let upper := a.2 * k
  if k < 0 then (upper, lower) else (lower, upper)

def floor_div (x d : ℤ) : ℤ :=
  let quotient := x.tdiv d
  if x.tmod d < 0 then quotient - 1 else quotient

def ceil_div (x d : ℤ) : ℤ :=
  let quotient := x.tdiv d
  if x.tmod d > 0 then quotient + 1 else quotient

def clamp (x : Interval) (bound : ℤ) : Interval :=
  (smaller (larger x.1 (-bound)) bound, larger (smaller x.2 bound) (-bound))

/-! ### The evaluator -/

/-- `phase::evaluate (mode, coordinates)`: Q48 `(cosine, sine)` endpoints (`lower_q48`,
`upper_q48`) for an `i32` mode and two `u64` turn words. -/
abbrev Evaluator := ℤ × ℤ → ℕ × ℕ → Interval × Interval

/-! ### `centre.rs` -/

def PHASE_BITS : ℕ := 48

def PHASE_ONE : ℤ := 2 ^ 48

def ROOT_LO : ℤ := 398065729532860

def MAX_WAVE_NORM : ℤ := 16

def SCALED_PAD : ℤ := 2

/-- `EXPOSURE_TURN_Q64`. -/
def TURN : ℕ := 2 ^ 64

/-- `ExposureRectangle`: `u64` origin words and spans in `[1, 2^64]`, the invariants of
`ExposureRectangle::new` and `TurnCoordinate`. -/
structure Rectangle where
  origin : ℕ × ℕ
  span : ℕ × ℕ
  origin_lt : origin.1 < 2 ^ 64 ∧ origin.2 < 2 ^ 64
  span_pos : 1 ≤ span.1 ∧ 1 ≤ span.2
  span_le : span.1 ≤ 2 ^ 64 ∧ span.2 ≤ 2 ^ 64
  deriving DecidableEq

def centre (rectangle : Rectangle) : ℕ × ℕ :=
  ((rectangle.origin.1 + (rectangle.span.1 >>> 1)) % TURN,
    (rectangle.origin.2 + (rectangle.span.2 >>> 1)) % TURN)

def directed (n : ℤ) (upper : Bool) : ℤ :=
  let divisor := if decide (n ≥ 0) = upper then ROOT_LO else ROOT_LO + 1
  if upper then ceil_div (n * PHASE_ONE) divisor else floor_div (n * PHASE_ONE) divisor

def normalized (x : Interval) : Interval :=
  let lower := directed x.1 false - 1
  let upper := directed x.2 true + 1
  (larger lower (-PHASE_ONE), smaller upper PHASE_ONE)

def unit_phase (evaluate : Evaluator) (mode : ℤ × ℤ) (centre : ℕ × ℕ) : Interval × Interval :=
  if mode.1 = 0 ∧ mode.2 = 0 then ((PHASE_ONE, PHASE_ONE), (0, 0))
  else
    let pair := evaluate mode centre
    (normalized pair.1, normalized pair.2)

def padded (x : Interval) : Interval := (x.1 - SCALED_PAD, x.2 + SCALED_PAD)

def scaled_phase (evaluate : Evaluator) (mode : ℤ × ℤ) (centre : ℕ × ℕ) : Interval × Interval :=
  let pair := evaluate mode centre
  (padded pair.1, padded pair.2)

/-! ### `sinc.rs` -/

def SINC_BITS : ℕ := 62

def SINC_ONE : ℤ := 2 ^ 62

def PI_LO : ℤ := 884279719003555

def MAX_MULTIPLE : ℕ := 16

def TAYLOR_LIMIT : ℤ := 2 ^ 61

def DENOMINATORS : List ℤ := [6, 20, 42, 72, 110, 156, 210, 272]

def argument (multiple_span : ℤ) (bits : ℕ) : Interval :=
  let shift := 112 - bits
  (floor_shift (PI_LO * multiple_span) shift, ceil_shift ((PI_LO + 1) * multiple_span) shift)

/-- One pass of the `polynomial` loop on `(low, high, total)`. -/
def polynomial_step (square : Interval) (state : ℤ × ℤ × Interval) (index : ℕ) :
    ℤ × ℤ × Interval :=
  let low := (floor_shift (state.1 * square.1) SINC_BITS).tdiv (DENOMINATORS.getD index 1)
  let high := ceil_div (ceil_shift (state.2.1 * square.2) SINC_BITS) (DENOMINATORS.getD index 1)
  let total := state.2.2
  let total := if index % 2 = 0 then (total.1 - high, total.2 - low)
    else (total.1 + low, total.2 + high)
  (low, high, total)

def polynomial (z : ℤ) : Interval :=
  let square := (floor_shift (z * z) SINC_BITS, ceil_shift (z * z) SINC_BITS)
  ((List.range 8).foldl (polynomial_step square) (SINC_ONE, SINC_ONE, (SINC_ONE, SINC_ONE))).2.2

def taylor (bracket : Interval) : Interval :=
  let lower := (polynomial bracket.2).1 - 1
  let upper := (polynomial bracket.1).2 + 1
  clamp (lower, upper) SINC_ONE

def quotient (evaluate : Evaluator) (multiple_span : ℕ) : Interval :=
  let word := (multiple_span >>> 1) % TURN
  let pair := evaluate (1, 0) (word, 0)
  let sine := normalized pair.2
  let divisor := argument multiple_span 48
  let numerator := (sine.1 * SINC_ONE, sine.2 * SINC_ONE)
  let lower := if numerator.1 ≥ 0 then floor_div numerator.1 divisor.2
    else floor_div numerator.1 divisor.1
  let upper := if numerator.2 ≥ 0 then ceil_div numerator.2 divisor.1
    else ceil_div numerator.2 divisor.2
  clamp (lower, upper) SINC_ONE

def sinc (evaluate : Evaluator) (multiple : ℕ) (span : ℕ) : Interval :=
  let multiple_span := multiple * span
  if multiple = 0 then (SINC_ONE, SINC_ONE)
  else if multiple_span &&& (TURN - 1) = 0 then (0, 0)
  else
    let bracket := argument multiple_span SINC_BITS
    if bracket.2 ≤ TAYLOR_LIMIT then taylor bracket else quotient evaluate multiple_span

def magnitude (component : ℤ) : ℕ := if component < 0 then (-component).toNat else component.toNat

def window (evaluate : Evaluator) (mode : ℤ × ℤ) (span : ℕ × ℕ) : Interval :=
  let first := sinc evaluate (magnitude mode.1) span.1
  let second := sinc evaluate (magnitude mode.2) span.2
  clamp (product_words first second SINC_BITS) SINC_ONE

/-! ### `space.rs` -/

def MODES : ℕ := 3

def BASIS : ℕ := 6

/-- `WAVES`. -/
def WAVES : Fin 3 → ℤ × ℤ := ![(1, 0), (0, 2), (1, 2)]

/-- `ROTATED`: `rotate e_p`. -/
def ROTATED : Fin 2 → ℤ × ℤ := ![(0, -1), (1, 0)]

/-- Mode `i` of basis `b = 2 i + p`. -/
def modeOf (b : Fin 6) : Fin 3 := ⟨b.val / 2, by omega⟩

/-- Phase `p` of basis `b = 2 i + p`. -/
def phaseOf (b : Fin 6) : Fin 2 := ⟨b.val % 2, by omega⟩

def wave_sub (k l : ℤ × ℤ) : ℤ × ℤ := (k.1 - l.1, k.2 - l.2)

def wave_add (k l : ℤ × ℤ) : ℤ × ℤ := (k.1 + l.1, k.2 + l.2)

structure SpaceTables where
  mean : Fin 6 → Interval
  pair : Fin 6 → Fin 6 → Interval

def weighted (evaluate : Evaluator) (mode : ℤ × ℤ) (span : ℕ × ℕ) (words : ℕ × ℕ) :
    Interval × Interval :=
  let factor := window evaluate mode span
  let phase := unit_phase evaluate mode words
  (product_words factor phase.1 SINC_BITS, product_words factor phase.2 SINC_BITS)

def pair_entry (first second : Fin 2) (difference total : Interval × Interval) : Interval :=
  let a := ROTATED first
  let b := ROTATED second
  let minus := (a.1 * b.1 + a.2 * b.2, a.2 * b.1 - a.1 * b.2)
  let plus := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
  sum (sum (scaled difference.1 minus.1) (scaled difference.2 minus.2))
    (sum (scaled total.1 plus.1) (scaled total.2 plus.2))

/-- `tables.mean[b]`: `-w sqrt 2 sin` for `p = 0`, `w sqrt 2 cos` for `p = 1`. -/
def space_mean (evaluate : Evaluator) (rectangle : Rectangle) (b : Fin 6) : Interval :=
  let words := centre rectangle
  let factor := window evaluate (WAVES (modeOf b)) rectangle.span
  let phase := scaled_phase evaluate (WAVES (modeOf b)) words
  if phaseOf b = 0 then scaled (product_words factor phase.2 SINC_BITS) (-1)
  else product_words factor phase.1 SINC_BITS

/-- The entry the loop writes at `[2 i + p][2 j + q]` for `i < j`, or `i = j` and `p ≤ q`. -/
def ordered_pair (evaluate : Evaluator) (rectangle : Rectangle) (i j : Fin 3) (p q : Fin 2) :
    Interval :=
  let words := centre rectangle
  let minus := weighted evaluate (wave_sub (WAVES i) (WAVES j)) rectangle.span words
  let plus := weighted evaluate (wave_add (WAVES i) (WAVES j)) rectangle.span words
  pair_entry p q minus plus

/-- `tables.pair[a][b]`: the ordered entry, or its mirror. -/
def space_pair (evaluate : Evaluator) (rectangle : Rectangle) (a b : Fin 6) : Interval :=
  if modeOf a < modeOf b ∨ (modeOf a = modeOf b ∧ phaseOf a ≤ phaseOf b) then
    ordered_pair evaluate rectangle (modeOf a) (modeOf b) (phaseOf a) (phaseOf b)
  else ordered_pair evaluate rectangle (modeOf b) (modeOf a) (phaseOf b) (phaseOf a)

def space_tables (evaluate : Evaluator) (rectangle : Rectangle) : SpaceTables where
  mean := space_mean evaluate rectangle
  pair := space_pair evaluate rectangle

end Navier.FreeSurfaceResponse.ExposureMoments
