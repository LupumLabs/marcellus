import Navier.HangingFaceFlux.NineCell.Witness
import Navier.HangingFaceFluxSource.RangeKernel.RT0Repair

/-! N5: the fixed-point arithmetic that a three-dimensional relative repair test would perform,
transcribed as `RangeKernel.Expr` over `ℤ`. No Rust kernel exists for the nine-cell patch; every
statement here is about this transcription, evaluated by `RangeKernel.eval`, `bound` and `run`, or
about the identities between decoded words and the exact rational model of `Patch` and
`Witness`. The transcription is modelled on the planar `RangeKernel.RT0`. Target faces `6 K + f`,
candidate faces `54 + 6 K + f` and the witness amplitude `108` are `i32` words over `65536`; the
factor `109` is a `u16` word over `256` (`env`, `testLeft`). The mismatch numerator is `8` times
the coarse cell form plus the eight fine cell forms, over `24 · 65536²`; the dual numerator is
the amplitude times the pairing with `xWitness` minus `24` times the squared amplitude, over the
same denominator. -/

namespace Navier.HangingFaceFlux.NineCell.Kernel

open Navier.HangingFaceFluxSource.RangeKernel

/-- Input boxes: the factor `109` is a `u16` word and every other input an `i32` word; inputs
above `109` are not read by the transcription. -/
def env (i : ℕ) : Box := if i = 109 then RT0.u16 else RT0.i32

/-- Input `6 K + f` minus input `54 + 6 K + f`. For `K < 9` and `f < 6`, the only arguments used
in this module, it is target minus candidate on face `f` of cell `K`. -/
def diff (K f : ℕ) : Expr := .var (6 * K + f) - .var (54 + 6 * K + f)

/-- The cell form of cell `K`, for `K < 9`. -/
def cellForm (K : ℕ) : Expr :=
  RT0.segment (diff K 0) (diff K 1) + RT0.segment (diff K 2) (diff K 3) +
    RT0.segment (diff K 4) (diff K 5)

/-- The mismatch numerator, over `24 · 65536²`. -/
def mismatch : Expr :=
  .const 8 * cellForm 0 + cellForm 1 + cellForm 2 + cellForm 3 + cellForm 4 + cellForm 5 +
    cellForm 6 + cellForm 7 + cellForm 8

/-- The pairing term of a near cell `K`, used for `K = 1, 3, 5, 7`. -/
def near (K : ℕ) : Expr := .const 3 * (diff K 0 + diff K 1)

/-- The pairing term of a far cell `K`, used for `K = 2, 4, 6, 8`. -/
def far (K : ℕ) : Expr := .const 2 * diff K 0 + diff K 1

/-- `48` times the pairing with `xWitness`, in words. -/
def pairing : Expr :=
  .const 8 * (diff 0 0 + .const 2 * diff 0 1) + near 1 + far 2 + near 3 + far 4 + near 5 + far 6 +
    near 7 + far 8

def amplitude : Expr := .var 108

def factor : Expr := .var 109

/-- The dual numerator, over `24 · 65536²`. -/
def dual : Expr := amplitude * pairing - .const 24 * amplitude * amplitude

def testLeft : Expr := mismatch * (.const 256 * .const 256)

def testRight : Expr := factor * factor * .pos dual

/-! ## Decided ranges -/

theorem mismatch_fits : fits RT0.i128 env mismatch = true := by decide +kernel

theorem dual_fits : fits RT0.i128 env dual = true := by decide +kernel

/-- With the boxes of `env`, every intermediate of both sides of the relative test fits `i128`. -/
theorem test_fits : fits RT0.i128 env testLeft = true ∧ fits RT0.i128 env testRight = true := by
  decide +kernel

/-- The interval of `mismatch` ends below `2 ^ 72`. -/
theorem mismatch_hi : (bound env mismatch).hi < 2 ^ 72 := by decide +kernel

/-- The interval of the clamped dual numerator ends below `2 ^ 71`. -/
theorem lower_hi : (bound env (.pos dual)).hi < 2 ^ 71 := by decide +kernel

/-- The interval of the right side of the relative test ends below `2 ^ 103`. -/
theorem testRight_hi : (bound env testRight).hi < 2 ^ 103 := by decide +kernel

/-- In the transcription, with `i32` face words and amplitude and a `u16` factor (`env`), no
`i128` step of either side of the relative test fails, and the checked value of each side is its
value. -/
theorem relative_test_exact {ρ : ℕ → ℤ} (hρ : ∀ i, (env i).Mem (ρ i)) :
    run RT0.i128 ρ testLeft = some (eval ρ testLeft) ∧
      run RT0.i128 ρ testRight = some (eval ρ testRight) :=
  ⟨run_eq_eval hρ _ test_fits.1, run_eq_eval hρ _ test_fits.2⟩

/-- Target faces at the top of `i32`, candidate faces at the bottom, and zero elsewhere. -/
def extreme (i : ℕ) : ℤ := if i < 54 then 2 ^ 31 - 1 else if i < 108 then -2 ^ 31 else 0

theorem extreme_mem (i : ℕ) : (env i).Mem (extreme i) := by
  unfold env extreme
  split_ifs <;> first | decide | (exfalso; omega)

/-- Checked evaluation of `mismatch` in the `i64` word fails on the extreme inputs. -/
theorem mismatch_overflows_i64 : run RT0.i64 extreme mismatch = none := by decide +kernel

/-- The extreme words with amplitude and factor at the top of `i32`; the factor leaves `u16`. -/
def extremeWide (i : ℕ) : ℤ :=
  if i < 54 then 2 ^ 31 - 1 else if i < 108 then -2 ^ 31 else 2 ^ 31 - 1

/-- Control for the factor box: on `extremeWide`, whose factor is an `i32` word outside `u16`,
checked evaluation of `testRight` in the `i128` word fails. -/
theorem testRight_overflows_wide_factor :
    RT0.i32.Mem (extremeWide 109) ∧ ¬ RT0.u16.Mem (extremeWide 109) ∧
      run RT0.i128 extremeWide testRight = none := by
  decide +kernel

/-! ## Identities with the exact model -/

/-- The decoded difference of target and candidate words. -/
def decode (ρ : ℕ → ℤ) : Field :=
  fun K f => ((ρ (6 * K.val + f.val) - ρ (54 + 6 * K.val + f.val) : ℤ) : ℚ) / 65536

theorem bil_decode (ρ : ℕ → ℤ) (K : Cell) :
    bil (decode ρ K) (decode ρ K) = (eval ρ (cellForm K.val) : ℚ) / (3 * 65536 ^ 2) := by
  simp only [bil, Fin.sum_univ_three, axisForm, decode, cellForm, RT0.segment, diff,
    Expr.add_def, Expr.sub_def, Expr.mul_def, eval, lo, hi, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  push_cast
  ring

/-- The mismatch numerator over `24 · 65536²` is the squared mismatch of the decoded words. -/
theorem normSq_decode (ρ : ℕ → ℤ) : normSq (decode ρ) = eval ρ mismatch / (24 * 65536 ^ 2) := by
  have hs : ∀ i : Fin 8, side i.succ = 1 / 2 := fun i => by
    simp [side, coarse, Fin.succ_ne_zero]
  simp only [normSq, inner, bil_decode, Fin.sum_univ_succ (n := 8), Fin.sum_univ_eight, hs]
  simp only [mismatch, Expr.add_def, Expr.mul_def, eval, side, coarse, if_true, Fin.val_zero,
    Fin.val_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  push_cast
  norm_num
  ring

theorem weights_sum (d : Field) : ∑ K, ∑ f, xWitnessWeights K f * d K f =
    8 * d 0 0 + 16 * d 0 1 + 3 * (d 1 0 + d 1 1) + (2 * d 2 0 + d 2 1) + 3 * (d 3 0 + d 3 1) +
      (2 * d 4 0 + d 4 1) + 3 * (d 5 0 + d 5 1) + (2 * d 6 0 + d 6 1) + 3 * (d 7 0 + d 7 1) +
      (2 * d 8 0 + d 8 1) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, xWitnessWeights, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num
  ring_nf
  rfl

/-- The dual numerator over `24 · 65536²` is the completed-square score of the decoded words at
amplitude `ρ 108 / 65536`. -/
theorem score_decode (ρ : ℕ → ℤ) :
    2 * ((ρ 108 : ℚ) / 65536) * inner (decode ρ) xWitness - ((ρ 108 : ℚ) / 65536) ^ 2 *
      normSq xWitness = eval ρ dual / (24 * 65536 ^ 2) := by
  rw [score_eq, show inner xWitness (decode ρ) = (48 * inner xWitness (decode ρ)) / 48 by ring,
    inner_xWitness, weights_sum]
  simp only [decode, dual, pairing, near, far, diff, amplitude, Expr.add_def, Expr.sub_def,
    Expr.mul_def, eval]
  norm_num
  ring

end Navier.HangingFaceFlux.NineCell.Kernel
