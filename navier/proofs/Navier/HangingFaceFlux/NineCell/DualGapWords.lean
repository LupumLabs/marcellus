import Navier.HangingFaceFlux.NineCell.DualGap
import Navier.HangingFaceFluxSource.RangeKernel.RT0Repair

/-! O5: fixed-point words for one leaf of `DualGap`, transcribed as `RangeKernel.Expr` over `ℤ`.
Every statement here is about this transcription, evaluated by `RangeKernel.eval`, `bound` and
`run`, or about its identity with the rational `residual` and `leafGap` of `DualGap`.

Words of a cube `K` of level `l`: face words `U f` and `Q f` (inputs `f` and `6 + f`, `f < 6`)
over `S`, a potential word `Φ` (input `12`) and four trace words `T f i` (input `13 + 4 f + i`,
`i < 4`) per face over `P = 6 * 2 ^ n * S`. `rho k f` is the slot numerator
`k (2 (U f - Q f) + (U f' - Q f')) ± (4 Φ - Σ i, T f i)`, with `f' = partner f` and the sign
`sgn f`. When the words decode `u K`, `q K` and the potential of `K`,
`k * 2 ^ (3 l) = 2 ^ (2 l + 2) * 2 ^ n`, and the integrated trace of face `f` is
`side K ^ 2 / 4` times the sum of the four trace values, the residual is `rho k f` over
`R l n S = 6 * 2 ^ (2 l + 2) * 2 ^ n * S` (`residual_decode`). When that holds on every face of
`K`, the leaf gap is `leafNum k` over `9 * 2 ^ (l + 4) * 2 ^ (2 n) * S ^ 2` (`leafGap_decode`).
On a face meeting no cube of `L`, `traceFlux` is `side K ^ 2` times the cube's own trace, which
is that form with four equal trace words.

The range checks below are at depth `D = 12` and cover exactly `c = 0` and `c = 2` and the levels
`0 ≤ l ≤ 12`, with `n = 12 + c` and `k = 2 ^ (14 + c - l)` (`coeff_spec`); the potential and
trace words are then over `6 * 2 ^ (12 + c) * S`. No range is claimed for other `c` or `l`, and
nothing here says which `c` the strong duals of depth-`12` optima need; `scale_octree` rules out
potentials over `6 * 2 ^ D * S` only at depth `D = 2`, on `oneRefined`.

* For these `c` and `l`, with `i32` face words and `i64` potential and trace words (`envWide`),
  every slot numerator fits `i128` (`rho_fits`), and checked evaluation (`RangeKernel.run`) of the
  leaf numerator in `i128` fails on `extremeWide`: zero face words, potential `-2 ^ 63` and trace
  words `2 ^ 63 - 1` (`leafNum_overflows`).
* For these `c` and `l`, with `i32` words throughout (`envNarrow`), the leaf numerator fits
  `i128` (`leafNum_fits`); at the largest coefficient `2 ^ 16` its interval ends below `2 ^ 103`
  (`leafNum_hi`). -/

namespace Navier.HangingFaceFlux.NineCell.Octree.DualGap.Words

open Navier.HangingFaceFluxSource.RangeKernel

/-- `2 (U f - Q f) + (U f' - Q f')`. -/
def eslot (f : Fin 6) : Expr :=
  .const 2 * (.var f.val - .var (6 + f.val)) + (.var (partner f).val - .var (6 + (partner f).val))

/-- `4 Φ - Σ i, T f i`. -/
def dpart (f : Fin 6) : Expr :=
  .const 4 * .var 12 -
    (.var (13 + 4 * f.val) + .var (14 + 4 * f.val) + .var (15 + 4 * f.val) +
      .var (16 + 4 * f.val))

/-- The slot numerator of face `f` with mass coefficient `k`. -/
def rho (k : ℤ) (f : Fin 6) : Expr :=
  if bit f = 1 then .const k * eslot f + dpart f else .const k * eslot f - dpart f

/-- `a ^ 2 - a b + b ^ 2` for the two slots of axis `t`. -/
def axisNum (k : ℤ) (t : Fin 3) : Expr :=
  rho k (faceIx t 0) * rho k (faceIx t 0) - rho k (faceIx t 0) * rho k (faceIx t 1) +
    rho k (faceIx t 1) * rho k (faceIx t 1)

/-- The leaf numerator. -/
def leafNum (k : ℤ) : Expr := axisNum k 0 + axisNum k 1 + axisNum k 2

/-- `i32` face words and `i64` potential and trace words; inputs above `36` are not read. -/
def envWide (i : ℕ) : Box := if i < 12 then RT0.i32 else RT0.i64

/-- `i32` words throughout. -/
def envNarrow (_ : ℕ) : Box := RT0.i32

/-- The slot denominator `6 * 2 ^ (2 l + 2) * 2 ^ n * S`. -/
def R (l n : ℕ) (S : ℚ) : ℚ := 6 * 2 ^ (2 * l + 2) * 2 ^ n * S

theorem eval_rho (ρ : ℕ → ℤ) (k : ℤ) (f : Fin 6) :
    (eval ρ (rho k f) : ℚ) = k * (2 * ((ρ f.val : ℚ) - ρ (6 + f.val)) +
      ((ρ (partner f).val : ℚ) - ρ (6 + (partner f).val))) +
      sgn f * (4 * (ρ 12 : ℚ) - (ρ (13 + 4 * f.val) + ρ (14 + 4 * f.val) +
        ρ (15 + 4 * f.val) + ρ (16 + 4 * f.val))) := by
  fin_cases f <;>
    simp [rho, eslot, dpart, eval, sgn, bit, partner, Expr.add_def, Expr.sub_def, Expr.mul_def] <;>
    ring

/-- The residual of face `f` of `K` is `rho k f` over `R K.l n S`, when the words decode the
fields of `K`, `k * 2 ^ (3 K.l) = 2 ^ (2 K.l + 2) * 2 ^ n`, and the integrated trace of face `f`
is `side K ^ 2 / 4` times the sum of the four trace values. -/
theorem residual_decode {D : ℕ} {L : List Cube} {u q : Flux} {dual : Dual} {K : Cube}
    {S : ℚ} (hS : S ≠ 0) {n : ℕ} {k : ℤ} (hk : (k : ℚ) * 2 ^ (3 * K.l) = 2 ^ (2 * K.l + 2) * 2 ^ n)
    (ρ : ℕ → ℤ) (hu : ∀ g : Fin 6, u K g = ρ g.val / S)
    (hq : ∀ g : Fin 6, q K g = ρ (6 + g.val) / S)
    (hφ : dual.potential K = ρ 12 / (6 * 2 ^ n * S)) (f : Fin 6)
    (ht : traceFlux (cubeIncidence D) L.toFinset dual.trace K f =
      side K ^ 2 / 4 * ((ρ (13 + 4 * f.val) + ρ (14 + 4 * f.val) + ρ (15 + 4 * f.val) +
        ρ (16 + 4 * f.val) : ℚ) / (6 * 2 ^ n * S))) :
    residual D L u q dual K f = eval ρ (rho k f) / R K.l n S := by
  have h2 : (2 : ℚ) ^ K.l ≠ 0 := pow_ne_zero _ two_ne_zero
  have hk' : (k : ℚ) = 2 ^ (2 * K.l + 2) * 2 ^ n / 2 ^ (3 * K.l) := by
    rw [eq_div_iff (pow_ne_zero _ two_ne_zero)]; exact hk
  rw [eval_rho, residual, massSlot, dualSlot, ht, hu, hu, hq, hq, hφ, hk', R, side]
  field_simp
  ring

theorem invForm_div (r : Fin 6 → ℚ) (c : ℚ) : invForm (fun f => r f / c) = invForm r / c ^ 2 := by
  by_cases hc : c = 0
  · simp [invForm, hc]
  · simp only [invForm, Fin.sum_univ_three, f00, f01, f10, f11, f20, f21]
    field_simp

theorem eval_leafNum (ρ : ℕ → ℤ) (k : ℤ) :
    (eval ρ (leafNum k) : ℚ) = invForm fun f => (eval ρ (rho k f) : ℚ) := by
  simp only [leafNum, axisNum, invForm, Fin.sum_univ_three, Expr.add_def, Expr.sub_def,
    Expr.mul_def, eval]
  push_cast
  ring

/-- The leaf gap of `K` is `leafNum k` over `9 * 2 ^ (K.l + 4) * 2 ^ (2 n) * S ^ 2` when every
residual of `K` is `rho k f` over `R K.l n S`. -/
theorem leafGap_decode {D : ℕ} {L : List Cube} {u q : Flux} {dual : Dual} {K : Cube}
    {S : ℚ} (hS : S ≠ 0) {n : ℕ} {k : ℤ} (ρ : ℕ → ℤ)
    (h : ∀ f, residual D L u q dual K f = eval ρ (rho k f) / R K.l n S) :
    leafGap D L u q dual K = eval ρ (leafNum k) / (9 * 2 ^ (K.l + 4) * 2 ^ (2 * n) * S ^ 2) := by
  have hr : residual D L u q dual K = fun f => (eval ρ (rho k f) : ℚ) / R K.l n S := funext h
  rw [leafGap, hr, invForm_div, ← eval_leafNum, R, side]
  have h2 : (2 : ℚ) ^ K.l ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp
  ring

/-! ## Decided ranges at depth `12` -/

/-- For `c = 0, 2`, every level `l ≤ 12` and every face, the slot numerator with `i64` potential
and trace words fits `i128`. -/
theorem rho_fits : ∀ c ∈ [0, 2], ∀ l ∈ List.range 13, ∀ f : Fin 6,
    fits RT0.i128 envWide (rho (2 ^ (14 + c - l)) f) = true := by decide +kernel

/-- Zero face words, potential `-2 ^ 63` and trace words `2 ^ 63 - 1`. -/
def extremeWide (i : ℕ) : ℤ := if i < 12 then 0 else if i = 12 then -2 ^ 63 else 2 ^ 63 - 1

theorem extremeWide_mem (i : ℕ) : (envWide i).Mem (extremeWide i) := by
  unfold envWide extremeWide
  split_ifs <;> decide

/-- For `c = 0, 2` and every level `l ≤ 12`, checked evaluation of the leaf numerator in `i128`
fails on `extremeWide`. -/
theorem leafNum_overflows : ∀ c ∈ [0, 2], ∀ l ∈ List.range 13,
    HangingFaceFluxSource.RangeKernel.run RT0.i128 extremeWide (leafNum (2 ^ (14 + c - l))) =
      none := by
  decide +kernel

/-- With `i32` words throughout, the leaf numerator fits `i128` for `c = 0, 2` and every level
`l ≤ 12`. -/
theorem leafNum_fits : ∀ c ∈ [0, 2], ∀ l ∈ List.range 13,
    fits RT0.i128 envNarrow (leafNum (2 ^ (14 + c - l))) = true := by decide +kernel

/-- With `i32` words throughout, the interval of the leaf numerator at the largest coefficient
`2 ^ 16` (`c = 2`, `l = 0`) ends below `2 ^ 103`. -/
theorem leafNum_hi : (bound envNarrow (leafNum (2 ^ 16))).hi < 2 ^ 103 := by decide +kernel

/-- The coefficients `2 ^ (14 + c - l)` satisfy the hypothesis of `residual_decode` with
`n = 12 + c`. -/
theorem coeff_spec : ∀ c ∈ [0, 2], ∀ l ∈ List.range 13,
    ((2 ^ (14 + c - l) : ℤ) : ℚ) * 2 ^ (3 * l) = 2 ^ (2 * l + 2) * 2 ^ (12 + c) := by
  decide +kernel

end Navier.HangingFaceFlux.NineCell.Octree.DualGap.Words
