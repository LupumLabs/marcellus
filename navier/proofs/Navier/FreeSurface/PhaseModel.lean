import Mathlib.Tactic

/-! Exact integer model of the bounded phase evaluator. -/

namespace Navier.FreeSurface.PhaseModel

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def scale : ℕ := 281474976710656
def period : ℕ := 18446744073709551616
def quarter : ℕ := 4611686018427387904
def eighth : ℕ := 2305843009213693952
def half : ℕ := 9223372036854775808
def piWord : ℕ := 884279719003555
def rootWord : ℕ := 398065729532860

def denominator (offset index : ℕ) : ℕ :=
  scale * (2 * index + offset) * (2 * index + offset + 1)

def term (initial square offset : ℕ) : ℕ → ℕ
  | 0 => initial
  | index + 1 => term initial square offset index * square / denominator offset index

def series (initial square offset : ℕ) : ℤ :=
  (term initial square offset 0 : ℤ) - term initial square offset 1 +
    term initial square offset 2 - term initial square offset 3 +
    term initial square offset 4 - term initial square offset 5 +
    term initial square offset 6 - term initial square offset 7 +
    term initial square offset 8

theorem scale_pos : 0 < scale := by norm_num [scale]

theorem denominator_ge (offset index : ℕ) (positive : 0 < offset) :
    scale ≤ denominator offset index := by
  unfold denominator
  have first : 1 ≤ 2 * index + offset := by omega
  have second : 1 ≤ 2 * index + offset + 1 := by omega
  nlinarith [Nat.mul_le_mul_left scale first,
    Nat.mul_le_mul_left (scale * (2 * index + offset)) second]

theorem term_step_le (value square denominator : ℕ)
    (bound : square ≤ denominator) : value * square / denominator ≤ value := by
  by_cases zero : denominator = 0
  · simp [zero]
  · have positive : 0 < denominator := Nat.pos_of_ne_zero zero
    have upper : value * square ≤ value * denominator := Nat.mul_le_mul_left value bound
    exact (Nat.div_le_div_right upper).trans (by simp [Nat.mul_div_cancel _ positive])

theorem term_le (initial square offset index : ℕ)
    (squareBound : square ≤ scale) (positive : 0 < offset) :
    term initial square offset index ≤ initial := by
  induction index with
  | zero => rfl
  | succ index induction =>
    exact (term_step_le _ _ _ (squareBound.trans (denominator_ge offset index positive))).trans induction

theorem term_decreasing (initial square offset index : ℕ)
    (squareBound : square ≤ scale) (positive : 0 < offset) :
    term initial square offset (index + 1) ≤ term initial square offset index :=
  term_step_le _ _ _ (squareBound.trans (denominator_ge offset index positive))

theorem series_bounds (initial square offset : ℕ)
    (squareBound : square ≤ scale) (positive : 0 < offset) :
    0 ≤ series initial square offset ∧ series initial square offset ≤ initial := by
  have h0 := term_decreasing initial square offset 0 squareBound positive
  have h1 := term_decreasing initial square offset 1 squareBound positive
  have h2 := term_decreasing initial square offset 2 squareBound positive
  have h3 := term_decreasing initial square offset 3 squareBound positive
  have h4 := term_decreasing initial square offset 4 squareBound positive
  have h5 := term_decreasing initial square offset 5 squareBound positive
  have h6 := term_decreasing initial square offset 6 squareBound positive
  have h7 := term_decreasing initial square offset 7 squareBound positive
  norm_num only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6 h7
  have initialValue : term initial square offset 0 = initial := rfl
  simp only [series]
  constructor <;> omega

def modularProduct (mode : ℤ) (coordinate : ℕ) : ℕ :=
  (mode * coordinate % (period : ℤ)).toNat

def reducedPhase (firstMode secondMode : ℤ) (firstCoordinate secondCoordinate : ℕ) : ℕ :=
  ((firstMode * firstCoordinate + secondMode * secondCoordinate) % (period : ℤ)).toNat

theorem modularProduct_lt (mode : ℤ) (coordinate : ℕ) :
    modularProduct mode coordinate < period := by
  have positive : (0 : ℤ) < period := by norm_num [period]
  have lower := Int.emod_nonneg (mode * coordinate) (ne_of_gt positive)
  have upper := Int.emod_lt_of_pos (mode * coordinate) positive
  unfold modularProduct
  omega

theorem modularProduct_nonnegative (mode : ℤ) (coordinate : ℕ) (nonnegative : 0 ≤ mode) :
    modularProduct mode coordinate = mode.natAbs * coordinate % period := by
  have productNonnegative : 0 ≤ mode * (coordinate : ℤ) := mul_nonneg nonnegative (by positivity)
  have magnitude : (mode * (coordinate : ℤ)).natAbs = mode.natAbs * coordinate := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [modularProduct, ← Int.emod_natAbs_of_nonneg productNonnegative, magnitude]

theorem modularProduct_negative (mode : ℤ) (coordinate : ℕ) (negative : mode < 0) :
    modularProduct mode coordinate =
      if mode.natAbs * coordinate % period = 0 then 0
      else period - mode.natAbs * coordinate % period := by
  have represented : mode = -(mode.natAbs : ℤ) := Int.eq_neg_natAbs_of_nonpos negative.le
  unfold modularProduct
  conv_lhs => rw [represented, neg_mul, ← Nat.cast_mul, Int.neg_emod]
  simp only [Int.natCast_dvd_natCast, Int.natAbs_natCast]
  by_cases divides : period ∣ mode.natAbs * coordinate
  · simp [divides, Nat.mod_eq_zero_of_dvd divides]
  · have nonzero : mode.natAbs * coordinate % period ≠ 0 :=
      fun zero => divides (Nat.dvd_of_mod_eq_zero zero)
    have bound := Nat.mod_lt (mode.natAbs * coordinate) (by norm_num [period] : 0 < period)
    simp only [if_neg divides, if_neg nonzero]
    rw [← Int.natCast_emod, ← Int.natCast_sub (Nat.le_of_lt bound), Int.toNat_natCast]

theorem reducedPhase_add (firstMode secondMode : ℤ) (firstCoordinate secondCoordinate : ℕ) :
    reducedPhase firstMode secondMode firstCoordinate secondCoordinate =
      (modularProduct firstMode firstCoordinate + modularProduct secondMode secondCoordinate) % period := by
  have firstNonnegative := Int.emod_nonneg (firstMode * firstCoordinate)
    (by norm_num [period] : (period : ℤ) ≠ 0)
  have secondNonnegative := Int.emod_nonneg (secondMode * secondCoordinate)
    (by norm_num [period] : (period : ℤ) ≠ 0)
  unfold reducedPhase modularProduct
  rw [Int.add_emod]
  rw [← Int.toNat_add firstNonnegative secondNonnegative]
  exact Int.toNat_emod (by omega) (by norm_num [period])

def folded (phase : ℕ) : ℕ :=
  let within := phase % quarter
  if eighth < within then quarter - within else within

def angle (phase : ℕ) : ℕ := piWord * folded phase / half
def square (phase : ℕ) : ℕ := angle phase * angle phase / scale

def normalize (value : ℤ) : ℤ :=
  if value < 0 then -((rootWord * value.natAbs / scale : ℕ) : ℤ)
  else (rootWord * value.natAbs / scale : ℕ)

def centers (phase : ℕ) : ℤ × ℤ :=
  let c := normalize (series scale (square phase) 1)
  let s := normalize (series (angle phase) (square phase) 2)
  let cosine := if eighth < phase % quarter then s else c
  let sine := if eighth < phase % quarter then c else s
  if phase / quarter = 0 then (cosine, sine)
  else if phase / quarter = 1 then (-sine, cosine)
  else if phase / quarter = 2 then (-cosine, -sine)
  else (sine, -cosine)

theorem folded_bound (phase : ℕ) : folded phase ≤ eighth := by
  have within : phase % quarter < quarter := Nat.mod_lt _ (by norm_num [quarter])
  dsimp only [folded]
  split <;> norm_num [quarter, eighth] at * <;> omega

theorem angle_bound (phase : ℕ) : angle phase < scale := by
  have foldBound := folded_bound phase
  have product := Nat.mul_le_mul_left piWord foldBound
  have bound : piWord * folded phase < scale * half := by
    norm_num [scale, half, piWord, eighth] at *
    omega
  exact (Nat.div_lt_iff_lt_mul (by norm_num [half])).mpr bound

theorem square_bound (phase : ℕ) : square phase < scale := by
  have a := angle_bound phase
  have bound : angle phase * angle phase < scale * scale := by nlinarith [scale_pos]
  exact (Nat.div_lt_iff_lt_mul scale_pos).mpr bound

end Navier.FreeSurface.PhaseModel
