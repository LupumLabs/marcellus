import Navier.Semantics.FreeSurfaceExposureMomentsWindow
import Navier.Semantics.FreeSurfaceExposureMomentsCatalogue
import Navier.Semantics.FreeSurfaceExposureMomentsSinc
import Navier.Semantics.FreeSurfaceExposureCovarianceWindow
import Navier.Semantics.FreeSurfaceExposureMomentsProducer

/-! The exposure moment regressions include exact counterexamples
(`*_is_not_*`) and a sharp variance bracket (`bracket_variance_sharp`). Centred
bounds are in `FreeSurfaceExposureMomentsCentredRegressions`.
`two_cell_weight` gives the weights on two cells of equal duration and clipped length.
`uniform_correction` gives the correction for two equal-duration cells clipped to
`[0, 1]`, with zero retained slope and omitted slope `ramp`.
The physical-time regressions pin each clause and each side of `Shutter.Partitions`: overlap,
gap, a shift past either end, and one true partition with touching clips and zero-length clips
outside and inside the nonempty ones.
`quotient_words_corners` pins each branch of the production quotient words at its worst corner.

### Mutation table

One row per clause or side of a production definition; the named regression, restated at the
mutant, is refuted in Lean (each row was run as a scratch mutant), except where a row says that
the proof fails or that the mutant is equivalent.

`Shutter.weight` (`ν_c = dur_c / T`, `T = Σ dur Δθ`), each mutant run against every fixture that
pins a weight or a shutter mean: `two_cell_weight`, `first_cell_weight_is_not_shutter`,
`uniform_correction`, `overlap_mean`, `gap_mean`, the means of `shift_needs_inside` and
`shift_left_needs_inside`, `unequal_duration_weights`, `unequal_clip_weights`, and
`shutterMean_eq_mean` of the centred file.
* a free weight field asked only `nonneg` and `total`: `two_cell_weight`,
  `first_cell_weight_is_not_shutter`, `uniform_correction` (`5/48` against `0` for the free
  weights `(1, 0)`, `first_cell_correction`).
* `ν = dur`: killed by `two_cell_weight`, `uniform_correction`, `overlap_mean`, `gap_mean`, both
  unequal fixtures and `shutterMean_eq_mean`.
* `ν = 1 / T`: killed by `two_cell_weight`, `uniform_correction`, both unequal fixtures and
  `shutterMean_eq_mean`; survives `overlap_mean`, `gap_mean` (unit durations).
* `ν = dur / Σ dur`: killed by `two_cell_weight` (`L = 2`), `overlap_mean`, `gap_mean`,
  `unequal_clip_weights`; survives `uniform_correction`, `unequal_duration_weights` and
  `shutterMean_eq_mean` (unit clips).
* `ν = 1 / Σ Δθ`, durations ignored: killed by `unequal_duration_weights`,
  `unequal_clip_weights`; survives every fixture of equal durations.
* `ν = dur Δθ / T`: killed by `two_cell_weight`, `overlap_mean`, `gap_mean`,
  `unequal_clip_weights`; survives the fixtures of unit clips.
* `ν = dur / (Σ dur · Δθ_c)`: killed by `overlap_mean`, `gap_mean`, `unequal_clip_weights`;
  survives `two_cell_weight`, `uniform_correction`, `unequal_duration_weights`,
  `shutterMean_eq_mean`.
* `ν = 1 / (n Δθ_c)`: killed by `overlap_mean`, `gap_mean`, both unequal fixtures; survives
  `two_cell_weight`, `uniform_correction`, `shutterMean_eq_mean`.
* `ν = Δθ / T`: killed by `two_cell_weight`, `uniform_correction`, `overlap_mean`, `gap_mean`,
  both unequal fixtures and `shutterMean_eq_mean`.
* every mutant survives `first_cell_weight_is_not_shutter` and the two one-cell shift means.
`unequal_clip_weights` kills all eight. Survival is of two kinds. On
`first_cell_weight_is_not_shutter` it needs only positive weights, not agreement: on two unit
clips of duration `2`, `ν = dur` gives `2` where production gives `1 / 2`, and both satisfy the
regression. On every other fixture each survival is proved as agreement with the production
weight on that fixture.

`Acquisition.change`: a body not definitionally equal to the copy `correction` fails the proof
`rfl` of `change_eq_correction` (run for the retained variance dropped and for the omitted
variance subtracted in its place); this is a proof failure, not a refutation.
`uniform_correction` evaluates the copy.

`Shutter.Partitions`:
* `inside` dropped: `shift_needs_inside`, `shift_left_needs_inside`.
* `inside` without its lower side: `shift_left_needs_inside` (clip `(-1, 0)` on `(0, 1)`).
* `inside` without its upper side: `shift_needs_inside` (clip `(1, 2)` on `(0, 1)`).
* `inside` on closed clips: `adjacent_partition` (clip `[0, 1]` touches `a = 0`).
* `inside` widened by a slack `δ > 0` at either end: `inside_overshoot_is_refused` at `ε < δ`,
  with `adjacent_partition` admitting clips that end exactly at `a` and `b`.
* `disjoint` dropped: `overlap_needs_disjoint`.
* `disjoint` on closed clips: `adjacent_partition` (clips touch at `1`).
* `disjoint` read in index order (`physStop c ≤ physStart d` for `c < d`): `adjacent_partition`
  (clips listed out of time order).
* `length` dropped, or weakened to `≤`: `gap_needs_length` (`3/2 < 2`).
* `length` read with a tolerance `δ > 0`: `length_shortfall_is_refused` at `ε < δ`, with
  `adjacent_partition` admitting the exact length.
* `length` weakened to `≥`: equivalent mutant, proved by `partitions_iff_length_ge`
  (`inside` and `disjoint` force `≤`, `partition_length_le`).
* `length` without durations, `Σ Δθ_c`: `adjacent_partition` (`6 ≠ 2`).
* `physStart` without durations: `adjacent_partition` (clip 2 would map to `(6, 7)`).
* `physStop` without durations: `adjacent_partition` (clip 2 would map to `(7, 8)`).
* zero-length clips read as their point in `inside`: `adjacent_partition` (`7` outside `(0, 2)`).
* zero-length clips read as their point in `disjoint`: `adjacent_partition` (`1/2` inside
  `(0, 1)`, `3/2` inside `(1, 2)`).

`quotientWordLower`, `quotientWordUpper`, `ceilDiv`, fixture `[nlo, nhi] = ±3`,
`[dlo, dhi] = [4, 8]`, `q = 1`; each row breaks `quotient_words_corners`, and every row that
breaks soundness also breaks `newton_reciprocal_is_not_needed`:
* lower word, `0 ≤ n` branch by `dlo`: `1/2` above the corner `3/8`.
* lower word, `n < 0` branch by `dhi`: `-1/2` above the corner `-3/4`.
* upper word, `0 ≤ n` branch by `dhi`: `1/2` below the corner `3/4`.
* upper word, `n < 0` branch by `dlo`: `-1/2` below the corner `-3/8`.
* `ceilDiv` as floor division (`1/2`, `-1/2`) or on truncation toward zero (`1/2`): below their
  corners.
* the lower floor as a ceiling (`1/2`, `-1/2`) or as truncation toward zero (`-1/2`): above
  their corners.
* a lower word one unit lower or an upper word one unit higher: the second half of the same
  conjunct, tightness to one unit.
* sign test `0 ≤ n` as `0 < n`: equivalent mutant, proved by `quotient_words_sign_test`
  (both branches give `0` at `n = 0`, `quotient_words_zero`).
* `ceilDiv a b` as `a / b + 1`: agrees with the ceiling at every non-integral quotient, so it
  survives `quotient_words_corners` (all four corners are non-integral) and
  `quotient_words_zero` (both sides call the helper). Killed by `quotient_words_exact`: at the
  exact quotient `8 / 4` it gives `3` for the word `2`, and at a zero numerator `1` for `0`.
* precondition witness: `quotient_word_needs_positive_divisor` shows why a caller of
  `quotientWordLower` needs `0 < dlo` (at `dlo = 0` the lower word `0` lies above `-3`). The
  helper does not test `0 < dlo`, so this is not the kill of a dropped check. Its exact-zero
  conjunct does depend on the helper: the divisor swap on the `n < 0` branch (dividing by `dhi`)
  turns `quotientWordLower (-3) 0 8 1` from `0` into `-1` and falsifies it.

`κ`: a catalogue mode, sum or difference leaving `|k₀| ≤ 2`, `|k₁| ≤ 4`:
`catalogue_centre_modes` (run with the third mode `(2, 2)`). A mode changed within those bounds
survives it.

`sinePolynomial` with eight terms for nine: `sinePolynomial_eq_seven` (false at `z = 1`).

`lineMean` without its normalization: `lineCov_cos_period` (`π` for `1/2`), `lineCov_const`
(`-2` at `[0, 2]`, `c = 1`). `lineCov` without its centring: `lineCov_const` (`1`);
`lineCov_cos_period` survives it, the mean of `cos` over a period being `0`.

The term-count, rounder, variance, and other standalone counterexamples are stated with
their exact witnesses. -/

namespace Navier.Semantics.FreeSurfaceExposureMoments

open Set FreeSurfaceHorizontalRealization
open Navier.Semantics.FreeSurfaceExposureCovariance (Weights lineMean lineCov lineMean_cos_combo
  cosWindow_period)
open Navier.Semantics.FreeSurfacePhaseTaylor (sinePolynomial sinePolynomial_error_le)
open Navier.FreeSurfaceResponse.ExposureCovariance (InWords)

set_option autoImplicit false

noncomputable section

/-! ### H61 truncated angle -/

/-- H61, false: `x = ⌊a / h⌋ h` bounds both `sin a` and `cos a` from below. Witness
`a = π / 4`, `h = 1 / 4`, `x = 3 / 4`: `cos (3 / 4) > cos (π / 4)`. -/
theorem truncated_angle_is_not_lower_bound :
    ¬ ∀ a h : ℝ, 0 ≤ a → 0 < h →
      Real.sin (⌊a / h⌋ * h) ≤ Real.sin a ∧ Real.cos (⌊a / h⌋ * h) ≤ Real.cos a := by
  intro H
  have hf : ⌊Real.pi / 4 / (1 / 4)⌋ = 3 := by
    rw [Int.floor_eq_iff]
    constructor <;> [linarith [Real.pi_gt_three]; linarith [Real.pi_lt_four]]
  obtain ⟨_, hc⟩ := H (Real.pi / 4) (1 / 4) (by positivity) (by norm_num)
  rw [hf] at hc
  have lt : Real.cos (Real.pi / 4) < Real.cos (3 / 4) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_gt_three])
  push_cast at hc
  linarith

/-- H61, true form on `[0, π / 2]`: `sin x ≤ sin a < sin x + h`, `cos x - h < cos a ≤ cos x`. -/
theorem truncated_angle_bounds {a x h : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a) (hah : a < x + h)
    (ha : a ≤ Real.pi / 2) :
    Real.sin x ≤ Real.sin a ∧ Real.sin a < Real.sin x + h ∧
      Real.cos x - h < Real.cos a ∧ Real.cos a ≤ Real.cos x := by
  have d : |a - x| < h := by rw [abs_of_nonneg (by linarith)]; linarith
  have s := Real.abs_sin_sub_sin_le a x
  have c := Real.abs_cos_sub_cos_le x a
  rw [abs_sub_comm x a] at c
  refine ⟨Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) ha hxa, ?_, ?_,
    Real.cos_le_cos_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos]) hxa⟩
  · linarith [le_abs_self (Real.sin a - Real.sin x)]
  · linarith [le_abs_self (Real.cos x - Real.cos a)]

theorem floor_truncation (a : ℝ) {h : ℝ} (hh : 0 < h) :
    (⌊a / h⌋ : ℝ) * h ≤ a ∧ a < (⌊a / h⌋ : ℝ) * h + h := by
  have l := Int.floor_le (a / h)
  have u := Int.lt_floor_add_one (a / h)
  constructor
  · calc (⌊a / h⌋ : ℝ) * h ≤ a / h * h := mul_le_mul_of_nonneg_right l hh.le
      _ = a := div_mul_cancel₀ a hh.ne'
  · calc a = a / h * h := (div_mul_cancel₀ a hh.ne').symm
      _ < ((⌊a / h⌋ : ℝ) + 1) * h := mul_lt_mul_of_pos_right u hh
      _ = _ := by ring

/-! ### H62 term counts -/

/-- H62, true: T1's counts `9/8, 11/10, 12/12, 14/14` at `q = p + 8`, `p = 48, 64, 80, 100`,
meet `R_c, R_s ≤ 16 h`, `R_c = (4/5)^(2 N_c) / (2 N_c)!`, `R_s = (4/5)^(2 N_s + 1) / (2 N_s + 1)!`. -/
theorem t1_term_counts :
    (4 / 5 : ℚ) ^ 18 / (Nat.factorial 18) ≤ 16 / 2 ^ 56 ∧
      (4 / 5 : ℚ) ^ 17 / (Nat.factorial 17) ≤ 16 / 2 ^ 56 ∧
      (4 / 5 : ℚ) ^ 22 / (Nat.factorial 22) ≤ 16 / 2 ^ 72 ∧
      (4 / 5 : ℚ) ^ 21 / (Nat.factorial 21) ≤ 16 / 2 ^ 72 ∧
      (4 / 5 : ℚ) ^ 24 / (Nat.factorial 24) ≤ 16 / 2 ^ 88 ∧
      (4 / 5 : ℚ) ^ 25 / (Nat.factorial 25) ≤ 16 / 2 ^ 88 ∧
      (4 / 5 : ℚ) ^ 28 / (Nat.factorial 28) ≤ 16 / 2 ^ 108 ∧
      (4 / 5 : ℚ) ^ 29 / (Nat.factorial 29) ≤ 16 / 2 ^ 108 := by
  norm_num [Nat.factorial]

/-- H62: with seven sine terms at `p = 48` the remainder is between `1938 h` and `1939 h`. -/
theorem t1_seven_sine_remainder :
    1938 / 2 ^ 56 < (4 / 5 : ℚ) ^ 15 / (Nat.factorial 15) ∧
      (4 / 5 : ℚ) ^ 15 / (Nat.factorial 15) < 1939 / 2 ^ 56 := by
  norm_num [Nat.factorial]

/-- The seven-term sine polynomial. -/
def sevenSine (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 7, (-1 : ℝ) ^ j * z ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)

theorem sinePolynomial_eq_seven (z : ℝ) :
    sinePolynomial z = sevenSine z - z ^ 15 / (Nat.factorial 15 : ℝ) +
      z ^ 17 / (Nat.factorial 17 : ℝ) := by
  simp only [sinePolynomial, sevenSine, Finset.sum_range_succ]
  norm_num
  ring

/-- H62, false: one sine term fewer still meets the T1 budget `12 h + 32 h` on the octant.
At `z = 3 / 4 < π / 4` the exact truncation error alone exceeds `44 h`, `h = 2⁻⁵⁶`. -/
theorem seven_sine_terms_is_not_enough :
    ¬ ∀ z : ℝ, 0 ≤ z → z ≤ Real.pi / 4 → |Real.sin z - sevenSine z| ≤ 44 / 2 ^ 56 := by
  intro H
  have h := H (3 / 4) (by norm_num) (by linarith [Real.pi_gt_three])
  have e := sinePolynomial_error_le (z := 3 / 4) (by norm_num) (by norm_num)
  rw [sinePolynomial_eq_seven] at e
  have e' := (abs_le.mp e).1
  have h' := (abs_le.mp h).1
  norm_num [Nat.factorial] at e' h'
  linarith

/-! ### H63 one-ulp stepping -/

/-- Abstract rounding: the computed value is within one stepping width of the exact one. -/
structure Rounder where
  round : ℝ → ℝ
  ulp : ℝ → ℝ
  close : ∀ x, |round x - x| ≤ ulp (round x)

namespace Rounder

variable (r : Rounder)

/-- Round, then step down one width. -/
def down (x : ℝ) : ℝ := r.round x - r.ulp (r.round x)

/-- Round, then step up one width. -/
def up (x : ℝ) : ℝ := r.round x + r.ulp (r.round x)

theorem down_le (x : ℝ) : r.down x ≤ x := by
  have := (abs_le.mp (r.close x)).2
  unfold down
  linarith

theorem le_up (x : ℝ) : x ≤ r.up x := by
  have := (abs_le.mp (r.close x)).1
  unfold up
  linarith

end Rounder

/-- H63, true: stepping after each operation of `x y - 1` encloses it. -/
theorem step_each_encloses (r : Rounder) (x y : ℝ) :
    r.down (r.down (x * y) - 1) ≤ x * y - 1 ∧ x * y - 1 ≤ r.up (r.up (x * y) - 1) := by
  constructor
  · linarith [r.down_le (r.down (x * y) - 1), r.down_le (x * y)]
  · linarith [r.le_up (r.up (x * y) - 1), r.le_up (x * y)]

/-- Binary64 nearest at the witness: `1 - 2⁻¹⁰⁴` is nearer to `1` than to its binary64
predecessor `1 - 2⁻⁵³`. -/
theorem witness_nearest :
    |(1 - 1 / 2 ^ 104 : ℝ) - 1| < |(1 - 1 / 2 ^ 104 : ℝ) - (1 - 1 / 2 ^ 53)| := by
  norm_num [abs_of_pos, abs_of_neg]

/-- The rounder that agrees with binary64 nearest on the chain `(1 + 2⁻⁵²)(1 - 2⁻⁵²) - 1`:
the product rounds to `1`, `1 - 1 = 0` is exact, the width at `1` is `2⁻⁵³` below and at `0`
the subnormal step `2⁻¹⁰⁷⁴`. -/
def witnessRounder : Rounder where
  round x := if x = 1 - 1 / 2 ^ 104 then 1 else x
  ulp x := if x = 1 then 1 / 2 ^ 53 else 1 / 2 ^ 1074
  close x := by
    by_cases h : x = 1 - 1 / 2 ^ 104
    · subst h
      norm_num [abs_of_pos]
    · simp only [if_neg h, sub_self, abs_zero]
      split_ifs <;> positivity

/-- H63, false: stepping a two-operation chain once at the end encloses. The chain value is
`0`, its one step `[-2⁻¹⁰⁷⁴, 2⁻¹⁰⁷⁴]` misses `-2⁻¹⁰⁴`. -/
theorem step_once_is_not_enclosing :
    ¬ ∀ (r : Rounder) (x y : ℝ),
      r.round (r.round (x * y) - 1) - r.ulp (r.round (r.round (x * y) - 1)) ≤ x * y - 1 := by
  intro H
  have h := H witnessRounder (1 + 1 / 2 ^ 52) (1 - 1 / 2 ^ 52)
  have p : (1 + 1 / 2 ^ 52 : ℝ) * (1 - 1 / 2 ^ 52) = 1 - 1 / 2 ^ 104 := by norm_num
  rw [p] at h
  have r1 : witnessRounder.round (1 - 1 / 2 ^ 104) = 1 := if_pos rfl
  have r0 : witnessRounder.round 0 = 0 := by
    simp only [witnessRounder]
    rw [if_neg (by norm_num)]
  have u0 : witnessRounder.ulp 0 = 1 / 2 ^ 1074 := by
    simp only [witnessRounder]
    rw [if_neg (by norm_num)]
  rw [r1, sub_self, r0, u0] at h
  have key : (1 : ℝ) / 2 ^ 1074 < 1 / 2 ^ 104 :=
    one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by norm_num))
  generalize (1 : ℝ) / 2 ^ 1074 = t at h key
  linarith

/-! ### H64 variance of a bracketed field -/

theorem lineMean_const_of_lt {a b : ℝ} (hab : a < b) (c : ℝ) : lineMean a b (fun _ => c) = c := by
  simp only [lineMean, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [(sub_pos.mpr hab).ne']

theorem lineCov_const {a b : ℝ} (hab : a < b) (c : ℝ) : lineCov a b (fun _ => c) (fun _ => c) = 0 := by
  simp only [lineCov, lineMean_const_of_lt hab]
  ring

/-- `Var cos = 1 / 2` over `[0, 2π]`. -/
theorem lineCov_cos_period : lineCov 0 (2 * Real.pi) Real.cos Real.cos = 1 / 2 := by
  have hab : (0 : ℝ) < 2 * Real.pi := by positivity
  have sq : (fun x => Real.cos x * Real.cos x) = fun x =>
      1 / 2 + 1 / 2 * Real.cos (((2 : ℤ) : ℝ) * x) + 0 * Real.cos (((0 : ℤ) : ℝ) * x) := by
    funext x
    push_cast
    rw [Real.cos_two_mul]
    ring
  have one : (Real.cos) = fun x => 0 + 1 * Real.cos (((1 : ℤ) : ℝ) * x) +
      0 * Real.cos (((0 : ℤ) : ℝ) * x) := by
    funext x
    simp
  rw [lineCov, sq, lineMean_cos_combo hab, one, lineMean_cos_combo hab,
    cosWindow_period 2 (by norm_num), cosWindow_period 1 (by norm_num)]
  ring

/-- H64, false: pointwise `lo ≤ f ≤ hi` puts `Var f` below the larger endpoint variance.
Witness `lo = -1`, `hi = 1`, `f = cos` on `[0, 2π]`: `1 / 2` against `0`. -/
theorem bracket_variance_is_not_endpoint_bounded :
    ¬ ∀ f lo hi : ℝ → ℝ, (∀ x, lo x ≤ f x ∧ f x ≤ hi x) →
      lineCov 0 (2 * Real.pi) f f ≤
        max (lineCov 0 (2 * Real.pi) lo lo) (lineCov 0 (2 * Real.pi) hi hi) := by
  intro H
  have hab : (0 : ℝ) < 2 * Real.pi := by positivity
  have h := H Real.cos (fun _ => -1) (fun _ => 1)
    (fun x => ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩)
  rw [lineCov_cos_period, lineCov_const hab, lineCov_const hab, max_self] at h
  norm_num at h

/-- H64, sharp form (Popoviciu) on finite weights: `lo ≤ f ≤ hi` gives
`Var f ≤ ((hi - lo) / 2)^2`. -/
theorem Weights.cov_le_of_bracket {ι : Type*} [Fintype ι] (w : Weights ι) (f : ι → ℝ)
    {lo hi : ℝ} (h : ∀ i, lo ≤ f i ∧ f i ≤ hi) : w.cov f f ≤ ((hi - lo) / 2) ^ 2 := by
  set m := w.mean f
  set c := (lo + hi) / 2
  have shift : ∑ i, w.p i * (f i - c) ^ 2 = w.cov f f + (m - c) ^ 2 := by
    rw [w.cov_eq_centered]
    have e : ∀ i, w.p i * (f i - c) ^ 2 = w.p i * ((f i - m) * (f i - m)) +
        2 * (m - c) * (w.p i * f i) - 2 * (m - c) * m * w.p i + (m - c) ^ 2 * w.p i := by
      intro i
      ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, w.total]
    simp only [m, Weights.mean]
    ring
  have bound : ∑ i, w.p i * (f i - c) ^ 2 ≤ ∑ i, w.p i * ((hi - lo) / 2) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (w.nonneg i)
    obtain ⟨h1, h2⟩ := h i
    apply sq_le_sq' <;> simp only [c] <;> linarith
  rw [← Finset.sum_mul, w.total, one_mul] at bound
  nlinarith [sq_nonneg (m - c)]

/-- Two equal masses at `±1` attain the bound `1`. -/
def twoPoint : Weights (Fin 2) where
  p _ := 1 / 2
  nonneg _ := by norm_num
  total := by norm_num

theorem bracket_variance_sharp :
    twoPoint.cov ![-1, 1] ![-1, 1] = ((1 - (-1)) / 2) ^ 2 := by
  simp [Weights.cov, Weights.mean, twoPoint, Fin.sum_univ_two]
  norm_num

/-! ### H65 sinc of an interval -/

/-- H65, false: `sinc` on `[a, b]` lies between its endpoint values. Witness `[π, 2π]`:
`sinc π = sinc 2π = 0`, `sinc (3π/2) = -2 / (3π)`. -/
theorem sinc_endpoints_is_not_enclosure :
    ¬ ∀ a b x : ℝ, a ≤ x → x ≤ b →
      min (Real.sinc a) (Real.sinc b) ≤ Real.sinc x ∧ Real.sinc x ≤ max (Real.sinc a) (Real.sinc b) := by
  intro H
  have hp := Real.pi_pos
  have h := (H Real.pi (2 * Real.pi) (Real.pi / 2 + Real.pi) (by linarith) (by linarith)).1
  rw [Real.sinc_of_ne_zero hp.ne', Real.sinc_of_ne_zero (by positivity : 2 * Real.pi ≠ 0),
    Real.sinc_of_ne_zero (by positivity : Real.pi / 2 + Real.pi ≠ 0), Real.sin_pi,
    Real.sin_two_pi, Real.sin_add_pi, Real.sin_pi_div_two, zero_div, zero_div, min_self] at h
  have : (0 : ℝ) < Real.pi / 2 + Real.pi := by positivity
  have : -1 / (Real.pi / 2 + Real.pi) < 0 := div_neg_of_neg_of_pos (by norm_num) this
  linarith

theorem sinc_three_pi_div_two : Real.sinc (3 * Real.pi / 2) = -2 / (3 * Real.pi) := by
  have hp := Real.pi_pos
  rw [Real.sinc_of_ne_zero (by positivity), show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two]
  field_simp
  ring

/-- H65, true on `[0, π]`: endpoints enclose, reversed. -/
theorem sinc_interval_encloses {a b x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (hb : b ≤ Real.pi) : Real.sinc b ≤ Real.sinc x ∧ Real.sinc x ≤ Real.sinc a :=
  ⟨sinc_antitoneOn ⟨ha.trans hax, hxb.trans hb⟩ ⟨(ha.trans hax).trans hxb, hb⟩ hxb,
    sinc_antitoneOn ⟨ha, hax.trans (hxb.trans hb)⟩ ⟨ha.trans hax, hxb.trans hb⟩ hax⟩

/-! ### H68 the dropped centre bit -/

/-- The catalogue modes `(1,0), (0,2), (1,2)`, and every sum and difference of two of them, have
`|k₀| ≤ 2` and `|k₁| ≤ 4`: the premises of `catalogue_centre_pad` hold at every wavevector where
the centre slopes and `pairMoment` are evaluated. -/
theorem catalogue_centre_modes (i j : Fin 3) :
    (|κ i 0| ≤ 2 ∧ |κ i 1| ≤ 4) ∧ (|(κ i + κ j) 0| ≤ 2 ∧ |(κ i + κ j) 1| ≤ 4) ∧
      (|(κ i - κ j) 0| ≤ 2 ∧ |(κ i - κ j) 1| ≤ 4) := by
  fin_cases i <;> fin_cases j <;>
    simp only [κ, Pi.add_apply, Pi.sub_apply, Navier.FreeSurfaceResponse.catalogue_words] <;> decide

/-- H68, true for the catalogue: centre modes with `|k₀| ≤ 2`, `|k₁| ≤ 4`, which every catalogue
mode and every sum and difference of two meet (`catalogue_centre_modes`), lose at most `2⁻⁴⁸` from
a half-unit drop on both axes; the debt `(|k₀| + |k₁|) π / 2^64 ≤ 6 π / 2^64`. -/
theorem catalogue_centre_pad (k : Wavevector) (hk0 : |k 0| ≤ 2) (hk1 : |k 1| ≤ 4)
    (c c' : Horizontal) (h0 : |c 0 - c' 0| ≤ Real.pi / 2 ^ 64)
    (h1 : |c 1 - c' 1| ≤ Real.pi / 2 ^ 64) :
    |angle k c - angle k c'| ≤ 6 * Real.pi / 2 ^ 64 ∧
      |Real.cos (angle k c) - Real.cos (angle k c')| ≤ 1 / 2 ^ 48 ∧
      |Real.sin (angle k c) - Real.sin (angle k c')| ≤ 1 / 2 ^ 48 := by
  have r0 : |(k 0 : ℝ)| ≤ 2 := by rw [← Int.cast_abs]; exact_mod_cast hk0
  have r1 : |(k 1 : ℝ)| ≤ 4 := by rw [← Int.cast_abs]; exact_mod_cast hk1
  refine ⟨?_, centre_pad k c c' (by linarith) h0 h1⟩
  calc _ ≤ (|(k 0 : ℝ)| + |(k 1 : ℝ)|) * (Real.pi / 2 ^ 64) := centre_shift_le k c c' h0 h1
    _ ≤ 6 * (Real.pi / 2 ^ 64) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- H68, false: the half-unit drop costs below one Q48 unit for every `i32` mode. Witness
`k = (2^31 - 1, 0)` at the angle `π / 2`: the cosine moves by `sin ε`,
`ε = (2^31 - 1) π / 2^64 ≈ 3.66e-10`, above `2⁻⁴⁸`. -/
theorem dropped_centre_bit_is_not_free :
    ¬ ∀ (k : Wavevector), |k 0| < 2 ^ 31 → |k 1| < 2 ^ 31 → ∀ c c' : Horizontal,
      |c 0 - c' 0| ≤ Real.pi / 2 ^ 64 → |c 1 - c' 1| ≤ Real.pi / 2 ^ 64 →
        |Real.cos (angle k c) - Real.cos (angle k c')| ≤ 1 / 2 ^ 48 := by
  intro H
  have hnpos : (0 : ℝ) < 2147483647 := by norm_num
  let k : Wavevector := ![2147483647, 0]
  let c' : Horizontal := ![Real.pi / (2 * 2147483647), 0]
  let c : Horizontal := ![Real.pi / (2 * 2147483647) + Real.pi / 2 ^ 64, 0]
  have h := H k (by simp only [k, Matrix.cons_val_zero]; norm_num)
    (by simp only [k, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_zero]; norm_num) c c'
    (by
      simp only [c, c', Matrix.cons_val_zero]
      rw [add_sub_cancel_left, abs_of_nonneg (by positivity)])
    (by
      simp only [c, c', Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, abs_zero]
      positivity)
  have ac' : angle k c' = Real.pi / 2 := by
    simp only [angle, k, c', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    ring
  have ac : angle k c = 2147483647 * (Real.pi / 2 ^ 64) + Real.pi / 2 := by
    simp only [angle, k, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    ring
  rw [ac, ac', Real.cos_add_pi_div_two, Real.cos_pi_div_two, sub_zero, abs_neg] at h
  have hε0 : (0 : ℝ) ≤ 2147483647 * (Real.pi / 2 ^ 64) := by positivity
  have hε1 : (2147483647 : ℝ) * (Real.pi / 2 ^ 64) ≤ Real.pi / 2 := by
    have := Real.pi_pos
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hs := Real.mul_le_sin hε0 hε1
  rw [abs_of_nonneg ((mul_nonneg (by positivity) hε0).trans hs)] at h
  have e : 2 / Real.pi * (2147483647 * (Real.pi / 2 ^ 64)) = 2 * 2147483647 / 2 ^ 64 := by
    field_simp
  rw [e] at hs
  have : (1 : ℝ) / 2 ^ 48 < 2 * 2147483647 / 2 ^ 64 := by norm_num
  linarith

/-! ### H69 no Newton reciprocal -/

/-- H69: a sinc quotient by a data-dependent divisor needs a Newton reciprocal; refuted on the
production words: for any `N / D` with `nlo ≤ N ≤ nhi` and `0 < dlo ≤ D ≤ dhi`,
`quotientWordLower` (one floor division) and `quotientWordUpper` (one `ceilDiv`) enclose it at
`2⁻ᵠ`. `sinc_quotient_words` is the sinc instance. -/
theorem newton_reciprocal_is_not_needed {N D : ℝ} {nlo nhi dlo dhi : ℤ} (q : ℕ) (hd : 0 < dlo)
    (hD1 : (dlo : ℝ) ≤ D) (hD2 : D ≤ dhi) (hN1 : (nlo : ℝ) ≤ N) (hN2 : N ≤ nhi) :
    InWords q (quotientWordLower nlo dlo dhi q, quotientWordUpper nhi dlo dhi q) (N / D) := by
  have hdr : (0 : ℝ) < dlo := by exact_mod_cast hd
  have hdh : (0 : ℝ) < dhi := hdr.trans_le (hD1.trans hD2)
  have hdh' : 0 < dhi := by exact_mod_cast hdh
  have hQ : (0 : ℝ) < 2 ^ q := by positivity
  have enc := div_encloses hdr hD1 hD2 hN1 hN2
  have scale (n d : ℤ) : (n : ℝ) / d = ((n * 2 ^ q : ℤ) : ℝ) / d / 2 ^ q := by
    push_cast
    rw [mul_div_right_comm, mul_div_cancel_right₀ _ hQ.ne']
  constructor
  · refine le_trans ?_ enc.1
    unfold quotientWordLower quotientLower
    by_cases h : 0 ≤ nlo
    · rw [if_pos h, if_pos (by exact_mod_cast h : (0 : ℝ) ≤ nlo), scale nlo dhi]
      exact div_le_div_of_nonneg_right (intDiv_le _ _ hdh') hQ.le
    · rw [if_neg h, if_neg (by exact_mod_cast h), scale nlo dlo]
      exact div_le_div_of_nonneg_right (intDiv_le _ _ hd) hQ.le
  · refine le_trans enc.2 ?_
    unfold quotientWordUpper quotientUpper
    by_cases h : 0 ≤ nhi
    · rw [if_pos h, if_pos (by exact_mod_cast h : (0 : ℝ) ≤ nhi), scale nhi dlo]
      exact div_le_div_of_nonneg_right (le_ceilDiv _ _ hd) hQ.le
    · rw [if_neg h, if_neg (by exact_mod_cast h), scale nhi dhi]
      exact div_le_div_of_nonneg_right (le_ceilDiv _ _ hdh') hQ.le

/-- H69, each branch at its worst corner: numerators `±3`, divisors `[4, 8]`, `q = 1`. The lower
word is the floor of `nlo / dhi` for `nlo ≥ 0` and of `nlo / dlo` for `nlo < 0`; the upper word
the ceiling of `nhi / dlo` for `nhi ≥ 0` and of `nhi / dhi` for `nhi < 0`. Each corner is a value
of `N / D` on the box, so each first half is enclosure there and each second half is tightness to
one unit. A swapped divisor, a floor for the ceiling or a ceiling or truncation for the floor
moves a word to the wrong side of its corner. -/
theorem quotient_words_corners :
    ((quotientWordLower 3 4 8 1 : ℝ) / 2 ^ 1 ≤ (3 : ℤ) / (8 : ℤ) ∧
        ((3 : ℤ) : ℝ) / (8 : ℤ) < (quotientWordLower 3 4 8 1 + 1 : ℝ) / 2 ^ 1) ∧
      ((quotientWordLower (-3) 4 8 1 : ℝ) / 2 ^ 1 ≤ (-3 : ℤ) / (4 : ℤ) ∧
        ((-3 : ℤ) : ℝ) / (4 : ℤ) < (quotientWordLower (-3) 4 8 1 + 1 : ℝ) / 2 ^ 1) ∧
      ((quotientWordUpper 3 4 8 1 - 1 : ℝ) / 2 ^ 1 < (3 : ℤ) / (4 : ℤ) ∧
        ((3 : ℤ) : ℝ) / (4 : ℤ) ≤ (quotientWordUpper 3 4 8 1 : ℝ) / 2 ^ 1) ∧
      ((quotientWordUpper (-3) 4 8 1 - 1 : ℝ) / 2 ^ 1 < (-3 : ℤ) / (8 : ℤ) ∧
        ((-3 : ℤ) : ℝ) / (8 : ℤ) ≤ (quotientWordUpper (-3) 4 8 1 : ℝ) / 2 ^ 1) := by
  have l0 : quotientWordLower 3 4 8 1 = 0 := by decide
  have l1 : quotientWordLower (-3) 4 8 1 = -2 := by decide
  have u0 : quotientWordUpper 3 4 8 1 = 2 := by decide
  have u1 : quotientWordUpper (-3) 4 8 1 = 0 := by decide
  rw [l0, l1, u0, u1]
  norm_num

/-- At a zero numerator the sign test selects between equal words: the production word equals
the other branch's word (`quotient_words_sign_test`). -/
theorem quotient_words_zero (dlo dhi : ℤ) (q : ℕ) :
    quotientWordLower 0 dlo dhi q = 0 * 2 ^ q / dlo ∧
      quotientWordUpper 0 dlo dhi q = ceilDiv (0 * 2 ^ q) dhi := by
  unfold quotientWordLower quotientWordUpper ceilDiv
  rw [if_pos (Int.le_refl 0), if_pos (Int.le_refl 0)]
  simp only [Int.zero_mul, Int.zero_ediv, Int.neg_zero, and_self]

/-- Exact division and a zero numerator. At `n = 4`, `q = 1`, `[dlo, dhi] = [4, 8]` the upper
quotient `8 / 4` is exact and the upper word is `2`; the lower word is `8 / 8 = 1`. At a zero
numerator both words are `0`, for every pair of divisor words. Kills ceiling division computed as
`a / b + 1`, which gives `3` and `1` for the two upper words. -/
theorem quotient_words_exact (dlo dhi : ℤ) (q : ℕ) :
    quotientWordUpper 4 4 8 1 = 2 ∧ quotientWordLower 4 4 8 1 = 1 ∧
      quotientWordLower 0 dlo dhi q = 0 ∧ quotientWordUpper 0 dlo dhi q = 0 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · unfold quotientWordLower
    rw [if_pos (Int.le_refl 0)]
    simp only [Int.zero_mul, Int.zero_ediv]
  · unfold quotientWordUpper ceilDiv
    rw [if_pos (Int.le_refl 0)]
    simp only [Int.zero_mul, Int.neg_zero, Int.zero_ediv]

/-- The mutant sign test `0 < n` for `0 ≤ n`, lower word. -/
def quotientWordLowerStrict (nlo dlo dhi : ℤ) (q : ℕ) : ℤ :=
  if 0 < nlo then nlo * 2 ^ q / dhi else nlo * 2 ^ q / dlo

/-- The mutant sign test `0 < n` for `0 ≤ n`, upper word. -/
def quotientWordUpperStrict (nhi dlo dhi : ℤ) (q : ℕ) : ℤ :=
  if 0 < nhi then ceilDiv (nhi * 2 ^ q) dlo else ceilDiv (nhi * 2 ^ q) dhi

/-- The sign test `0 < n` for `0 ≤ n` is an equivalent mutant: both words agree everywhere. -/
theorem quotient_words_sign_test (n dlo dhi : ℤ) (q : ℕ) :
    quotientWordLowerStrict n dlo dhi q = quotientWordLower n dlo dhi q ∧
      quotientWordUpperStrict n dlo dhi q = quotientWordUpper n dlo dhi q := by
  unfold quotientWordLowerStrict quotientWordLower quotientWordUpperStrict quotientWordUpper
  rcases Int.lt_trichotomy n 0 with h | h | h
  · rw [if_neg (Int.not_lt.mpr (Int.le_of_lt h)), if_neg (Int.not_le.mpr h),
      if_neg (Int.not_lt.mpr (Int.le_of_lt h)), if_neg (Int.not_le.mpr h)]
    exact ⟨rfl, rfl⟩
  · subst h
    rw [if_neg (Int.lt_irrefl 0), if_pos (Int.le_refl 0), if_neg (Int.lt_irrefl 0),
      if_pos (Int.le_refl 0)]
    simp only [ceilDiv, Int.zero_mul, Int.zero_ediv, Int.neg_zero, and_self]
  · rw [if_pos h, if_pos (Int.le_of_lt h), if_pos h, if_pos (Int.le_of_lt h)]
    exact ⟨rfl, rfl⟩

/-- The unchecked precondition `0 < dlo` of `quotientWordLower`: at `dlo = 0` the lower word is
`0`, above `N / D = -3` at `D = 1 ∈ [0, 8]`. -/
theorem quotient_word_needs_positive_divisor :
    quotientWordLower (-3) 0 8 1 = 0 ∧
      ¬ InWords 1 (quotientWordLower (-3) 0 8 1, quotientWordUpper (-3) 0 8 1)
        ((-3 : ℤ) / (1 : ℝ)) := by
  have l : quotientWordLower (-3) 0 8 1 = 0 := by decide
  refine ⟨l, fun h => ?_⟩
  have := h.1
  rw [l] at this
  norm_num at this

/-! ### H70 the rotation radius -/

/-- Truncating each of `n` terms toward `-∞` costs in `[0, n]` units in total. -/
theorem truncated_sum_error {n : ℕ} (y : Fin n → ℝ) :
    0 ≤ ∑ j, y j - ∑ j, (⌊y j⌋ : ℝ) ∧ ∑ j, y j - ∑ j, (⌊y j⌋ : ℝ) ≤ n := by
  rw [← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg fun j _ => sub_nonneg.mpr (Int.floor_le _)
  · calc ∑ j, (y j - ⌊y j⌋) ≤ ∑ _j : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => by linarith [Int.lt_floor_add_one (y j)]
      _ = n := by simp

/-- H70, false: fifteen truncated terms on a Q100 grid stay within one unit `2⁻¹⁰⁰`. Witness:
fifteen half units. The exact octant widths (15, 17, 19 units) are a property of the captured
`rotation.rs` routine; the label that holds is radius below `2⁻⁹⁶`. -/
theorem fifteen_term_rotation_is_not_one_unit :
    ¬ ∀ y : Fin 15 → ℝ, ∑ j, y j - ∑ j, (⌊y j⌋ : ℝ) ≤ 1 := by
  intro H
  have h := H fun _ => 1 / 2
  have f : ⌊(1 / 2 : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  simp only [f, Int.cast_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  norm_num at h

theorem rotation_radius_label : (19 / 2 : ℝ) / 2 ^ 100 < 1 / 2 ^ 96 := by norm_num

/-! ### P2 the derived weights -/

section Uniform

open FreeSurfaceFiniteFootprint (Rectangle)

/-- P2, weights forced: on two cells of equal duration and equal clipped length `L`, every
shutter has `ν_c = 1 / (2 L)`. Kills a free weight field: were `weight` a field asked only
`nonneg` and `total`, `ν = (1 / L, 0)` would be a shutter on these cells. -/
theorem two_cell_weight (S : Shutter (Fin 2)) {L : ℝ} (hL : ∀ c, S.stop c - S.start c = L)
    (hdur : S.dur 0 = S.dur 1) (c : Fin 2) : S.weight c = 1 / (2 * L) := by
  have hT : ∑ c', S.dur c' * (S.stop c' - S.start c') = 2 * S.dur 0 * L := by
    rw [Fin.sum_univ_two, hL, hL, ← hdur]
    ring
  have hpos := S.exposed
  rw [hT] at hpos
  have hd : S.dur 0 ≠ 0 := fun h => by rw [h] at hpos; simp at hpos
  have hl : L ≠ 0 := fun h => by rw [h] at hpos; simp at hpos
  have hc : S.dur c = S.dur 0 := by fin_cases c <;> simp [hdur]
  unfold Shutter.weight
  rw [hT, hc]
  field_simp

/-- P2: all weight on the first cell is no shutter on two cells of equal duration and equal
clipped length. Kills a free weight field. -/
theorem first_cell_weight_is_not_shutter {L : ℝ} :
    ¬ ∃ S : Shutter (Fin 2), (∀ c, S.stop c - S.start c = L) ∧ S.dur 0 = S.dur 1 ∧
      S.weight 1 = 0 := by
  rintro ⟨S, hL, hdur, h1⟩
  have hpos := S.exposed
  rw [Fin.sum_univ_two, hL, hL] at hpos
  have hl : L ≠ 0 := fun h => by rw [h] at hpos; simp at hpos
  rw [two_cell_weight S hL hdur 1] at h1
  exact one_div_ne_zero (mul_ne_zero two_ne_zero hl) h1

/-- The reviewer's omitted slope in time: zero on the first cell, `θ` on the second. -/
def rampTime (c : Fin 2) (θ : ℝ) : ℝ := if c = 0 then 0 else θ

/-- `rampTime`, constant in space. -/
def ramp : Field (Fin 2) := fun c θ _ => rampTime c θ

/-- `V(r + s) - V(r)` under the exposure mean of `R` and `S`: the body of `Acquisition.change`
(`change_eq_correction`). -/
def correction {κ : Type*} [Fintype κ] (R : Rectangle) (S : Shutter κ) (r s : Field κ) : ℝ :=
  (exposureMean R S (fun c θ x => (r c θ x + s c θ x) ^ 2) -
      exposureMean R S (fun c θ x => r c θ x + s c θ x) ^ 2) -
    (exposureMean R S (fun c θ x => r c θ x ^ 2) - exposureMean R S r ^ 2)

theorem change_eq_correction {κ : Type*} [Fintype κ] (A : Acquisition κ)
    (a : κ → ℝ → Navier.FreeSurfaceResponse.CatalogueObservation.Coefficients) :
    A.change a = correction A.rectangle A.shutter (A.retainedOf a) (A.omittedOf a) := rfl

/-- P2, the correction under derived weights: on any rectangle, with retained slope `0` and
omitted slope `ramp`, the variance correction is the variance of `rampTime` under the shutter
mean; on two cells clipped to `[0, 1]` with equal durations that is `1/6 - (1/4)^2 = 5/48 > 0`.
Kills a free weight field: the weights `(1, 0)` give `0` (`first_cell_correction`). -/
theorem uniform_correction (R : Rectangle) (S : Shutter (Fin 2)) (h0 : ∀ c, S.start c = 0)
    (h1 : ∀ c, S.stop c = 1) (hdur : S.dur 0 = S.dur 1) :
    correction R S (fun _ _ _ => 0) ramp =
        S.mean (fun c θ => rampTime c θ ^ 2) - S.mean rampTime ^ 2 ∧
      S.mean (fun c θ => rampTime c θ ^ 2) - S.mean rampTime ^ 2 = 5 / 48 ∧
      0 < correction R S (fun _ _ _ => 0) ramp := by
  have hw : ∀ c, S.weight c = 1 / 2 := fun c => by
    rw [two_cell_weight S (L := 1) (fun c => by rw [h0, h1]; norm_num) hdur c]
    norm_num
  have e1 : correction R S (fun _ _ _ => 0) ramp =
      S.mean (fun c θ => rampTime c θ ^ 2) - S.mean rampTime ^ 2 := by
    have z : ∀ a : ℝ, S.mean (fun _ _ => a) = a := S.mean_const
    simp only [correction, ramp, zero_add, exposureMean, Rectangle.mean_const, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, z]
    ring
  have e2 : S.mean (fun c θ => rampTime c θ ^ 2) - S.mean rampTime ^ 2 = 5 / 48 := by
    simp only [rampTime, Shutter.mean, Fin.sum_univ_two, hw, h0, h1]
    simp [integral_pow]
    norm_num
  exact ⟨e1, e2, by rw [e1, e2]; norm_num⟩

/-- The mean of the mutant shutter with a free weight field: `Σ_c w_c ∫ f c`, asking of `w`
only `w ≥ 0` and `Σ w_c Δθ_c = 1`. On `S.weight` it is `Shutter.mean`
(`shutter_mean_eq_free`). -/
def freeMean {κ : Type*} [Fintype κ] (w start stop : κ → ℝ) (f : κ → ℝ → ℝ) : ℝ :=
  ∑ c, w c * ∫ θ in start c..stop c, f c θ

theorem shutter_mean_eq_free {κ : Type*} [Fintype κ] (S : Shutter κ) (f : κ → ℝ → ℝ) :
    S.mean f = freeMean S.weight S.start S.stop f := rfl

/-- P2, the mutant: on the same cells the free weights `(1, 0)` meet `nonneg` and `total`, and
the variance of `rampTime` under them is `0`, against `5/48` under every shutter on these cells
(`uniform_correction`, `shutter_mean_eq_free`). -/
theorem first_cell_correction :
    (∀ c, 0 ≤ ![(1 : ℝ), 0] c) ∧ ∑ c, ![(1 : ℝ), 0] c * (1 - 0) = 1 ∧
      freeMean ![1, 0] (fun _ => 0) (fun _ => 1) (fun c θ => rampTime c θ ^ 2) -
        freeMean ![1, 0] (fun _ => 0) (fun _ => 1) rampTime ^ 2 = 0 := by
  refine ⟨fun c => by fin_cases c <;> simp, by simp [Fin.sum_univ_two], ?_⟩
  simp [freeMean, rampTime, Fin.sum_univ_two]

/-- Two clips `[0, 1]` of durations `1` and `2`. -/
def unequalDurations : Shutter (Fin 2) :=
  Shutter.ofDurations (fun _ => 0) (fun _ => 1) ![1, 2] (fun _ => zero_le_one)
    (fun c => by fin_cases c <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)

/-- Unequal durations on equal clips: `ν = (1/3, 2/3)`, and the mean of the indicator of cell 1
is `2/3`. Kills the weights that ignore durations (`1 / Σ Δθ`, `1 / (n Δθ)`), `1 / T`, `Δθ / T`
and `ν = dur`. -/
theorem unequal_duration_weights :
    unequalDurations.weight 0 = 1 / 3 ∧ unequalDurations.weight 1 = 2 / 3 ∧
      unequalDurations.mean (fun c _ => if c = 1 then 1 else 0) = 2 / 3 := by
  simp [Shutter.weight, Shutter.mean, unequalDurations, Shutter.ofDurations, Fin.sum_univ_two]
  norm_num

/-- Clips `[0, 1]` and `[0, 1/2]` of durations `1` and `4`. -/
def unequalClips : Shutter (Fin 2) :=
  Shutter.ofDurations (fun _ => 0) ![1, 1 / 2] ![1, 4] (fun c => by fin_cases c <;> norm_num)
    (fun c => by fin_cases c <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)

/-- Unequal durations on unequal clips: `T = 1 + 4 · 1/2 = 3`, `ν = (1/3, 4/3)`, and the mean of
the indicator of cell 1, its share of exposed time, is `2/3`. Kills in addition the weights that
agree with production on equal clips: `dur / Σ dur`, `dur Δθ / T` and `dur / (Σ dur Δθ_c)`. -/
theorem unequal_clip_weights :
    unequalClips.weight 0 = 1 / 3 ∧ unequalClips.weight 1 = 4 / 3 ∧
      unequalClips.mean (fun c _ => if c = 1 then 1 else 0) = 2 / 3 := by
  simp [Shutter.weight, Shutter.mean, unequalClips, Shutter.ofDurations, Fin.sum_univ_two]
  norm_num

end Uniform

/-! ### Physical-time partitions -/

section Partition

open Function

/-- The reviewer's overlapping cells: unit durations, one origin `0`, clips `[0, 1]` and
`[0, 1/2]`. -/
def overlapCells : Shutter (Fin 2) :=
  Shutter.ofDurations (fun _ => 0) ![1, 1 / 2] (fun _ => 1)
    (fun c => by fin_cases c <;> norm_num) (fun _ => zero_le_one)
    (by norm_num [Fin.sum_univ_two])

/-- On `overlapCells` the shutter mean of `F t = t` is `5/12`. -/
theorem overlap_mean : overlapCells.mean (fun c θ => 0 + overlapCells.dur c * θ) = 5 / 12 := by
  simp [Shutter.mean, Shutter.weight, overlapCells, Shutter.ofDurations, Fin.sum_univ_two]
  norm_num

/-- The uniform mean of `t` is `3/4` over `[0, 3/2]` and `1/2` over the union `[0, 1]`. -/
theorem overlap_uniform :
    (3 / 2 - 0 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..3 / 2, t = 3 / 4 ∧
      (1 - 0 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
  simp [integral_id]
  norm_num

/-- Kills dropping `Partitions.disjoint`: `overlapCells` from origin `0` meet `inside` and `length`
on `[0, 3/2]`, yet their mean `5/12` (`overlap_mean`) is not the uniform `3/4`
(`overlap_uniform`), so they are no partition. -/
theorem overlap_needs_disjoint :
    (∀ c, Ioo (overlapCells.physStart (fun _ => 0) c) (overlapCells.physStop (fun _ => 0) c) ⊆
        Ioo 0 (3 / 2)) ∧
      ∑ c, overlapCells.dur c * (overlapCells.stop c - overlapCells.start c) = 3 / 2 - 0 ∧
      ¬ overlapCells.Partitions (fun _ => 0) 0 (3 / 2) := by
  refine ⟨fun c => ?_, ?_, fun h => ?_⟩
  · fin_cases c <;>
      simp [Shutter.physStart, Shutter.physStop, overlapCells, Shutter.ofDurations] <;>
      exact Ioo_subset_Ioo le_rfl (by norm_num)
  · simp [overlapCells, Shutter.ofDurations, Fin.sum_univ_two]
    norm_num
  · have e := h.mean_eq (F := fun t => t) (continuous_id'.intervalIntegrable _ _)
    rw [overlap_mean, overlap_uniform.1] at e
    norm_num at e

/-- Cells with a gap: unit durations, clips `[0, 1/2]` and `[0, 1]`; from origins `0, 1` they
map to `[0, 1/2]` and `[1, 2]`. -/
def gapCells : Shutter (Fin 2) :=
  Shutter.ofDurations (fun _ => 0) ![1 / 2, 1] (fun _ => 1)
    (fun c => by fin_cases c <;> norm_num) (fun _ => zero_le_one)
    (by norm_num [Fin.sum_univ_two])

theorem integral_one_add : ∫ θ in (0 : ℝ)..1, 1 + θ = 3 / 2 := by
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (continuous_id'.intervalIntegrable _ _)]
  simp [integral_id]
  norm_num

/-- On `gapCells` from origins `0, 1` the shutter mean of `F t = t` is `13/12`. -/
theorem gap_mean : gapCells.mean (fun c θ => ![0, 1] c + gapCells.dur c * θ) = 13 / 12 := by
  simp [Shutter.mean, Shutter.weight, gapCells, Shutter.ofDurations, Fin.sum_univ_two, integral_id,
    integral_one_add]
  norm_num

/-- The uniform mean of `t` over `[0, 2]` is `1`. -/
theorem gap_uniform : (2 - 0 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..2, t = 1 := by
  simp [integral_id]
  norm_num

/-- Kills dropping `Partitions.length`: `gapCells` from origins `0, 1` meet `inside` and
`disjoint` on `[0, 2]`, yet their mean `13/12` (`gap_mean`) is not the uniform `1`
(`gap_uniform`), so they are no partition. -/
theorem gap_needs_length :
    (∀ c, Ioo (gapCells.physStart ![0, 1] c) (gapCells.physStop ![0, 1] c) ⊆ Ioo 0 2) ∧
      Pairwise (Disjoint on fun c => Ioo (gapCells.physStart ![0, 1] c) (gapCells.physStop ![0, 1] c)) ∧
      ¬ gapCells.Partitions ![0, 1] 0 2 := by
  refine ⟨fun c => ?_, ?_, fun h => ?_⟩
  · fin_cases c <;>
      simp [Shutter.physStart, Shutter.physStop, gapCells, Shutter.ofDurations] <;>
      exact Ioo_subset_Ioo (by norm_num) (by norm_num)
  · intro c d hcd
    fin_cases c <;> fin_cases d <;>
      simp_all [Function.onFun, Shutter.physStart, Shutter.physStop, gapCells, Shutter.ofDurations,
        Set.Ioo_disjoint_Ioo] <;> norm_num
  · have e := h.mean_eq (F := fun t => t) (continuous_id'.intervalIntegrable _ _)
    rw [gap_mean, gap_uniform] at e
    norm_num at e

/-- One unit cell clipped to `[0, 1]`. -/
def unitCell : Shutter (Fin 1) :=
  Shutter.ofDurations (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => zero_le_one) (by norm_num)

/-- Kills dropping `Partitions.inside` or its upper side: `unitCell` from origin `1` maps to
`[1, 2]`, which starts at `b = 1` and ends past it; on `[0, 1]` it meets `disjoint` and `length`,
yet its mean of `F t = t` is `3/2`, not the uniform `1/2`, so it is no partition. -/
theorem shift_needs_inside :
    unitCell.mean (fun c θ => 1 + unitCell.dur c * θ) = 3 / 2 ∧
      (1 - 0 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, t = 1 / 2 ∧
      Pairwise (Disjoint on fun c => Ioo (unitCell.physStart (fun _ => 1) c)
        (unitCell.physStop (fun _ => 1) c)) ∧
      ∑ c, unitCell.dur c * (unitCell.stop c - unitCell.start c) = 1 - 0 ∧
      ¬ unitCell.Partitions (fun _ => 1) 0 1 := by
  have m : unitCell.mean (fun c θ => 1 + unitCell.dur c * θ) = 3 / 2 := by
    simp [Shutter.mean, Shutter.weight, unitCell, Shutter.ofDurations, integral_one_add]
  have u : (1 - 0 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, t = 1 / 2 := overlap_uniform.2
  refine ⟨m, u, fun c d hcd => absurd (Subsingleton.elim c d) hcd, by simp [unitCell,
    Shutter.ofDurations], fun h => ?_⟩
  have e := h.mean_eq (F := fun t => t) (continuous_id'.intervalIntegrable _ _)
  rw [m, u] at e
  norm_num at e

theorem integral_neg_one_add : ∫ θ in (0 : ℝ)..1, -1 + θ = -1 / 2 := by
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (continuous_id'.intervalIntegrable _ _)]
  simp [integral_id]
  norm_num

/-- Kills dropping the lower side of `Partitions.inside`: `unitCell` from origin `-1` maps to
`[-1, 0]`, which ends at `a = 0` and starts before it; on `[0, 1]` it meets `disjoint` and
`length`, yet its mean of `F t = t` is `-1/2`, not the uniform `1/2`, so it is no partition. -/
theorem shift_left_needs_inside :
    unitCell.mean (fun c θ => -1 + unitCell.dur c * θ) = -1 / 2 ∧
      (1 - 0 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, t = 1 / 2 ∧
      Pairwise (Disjoint on fun c => Ioo (unitCell.physStart (fun _ => -1) c)
        (unitCell.physStop (fun _ => -1) c)) ∧
      ∑ c, unitCell.dur c * (unitCell.stop c - unitCell.start c) = 1 - 0 ∧
      ¬ unitCell.Partitions (fun _ => -1) 0 1 := by
  have m : unitCell.mean (fun c θ => -1 + unitCell.dur c * θ) = -1 / 2 := by
    simp [Shutter.mean, Shutter.weight, unitCell, Shutter.ofDurations, integral_neg_one_add]
  have u : (1 - 0 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, t = 1 / 2 := overlap_uniform.2
  refine ⟨m, u, fun c d hcd => absurd (Subsingleton.elim c d) hcd, by simp [unitCell,
    Shutter.ofDurations], fun h => ?_⟩
  have e := h.mean_eq (F := fun t => t) (continuous_id'.intervalIntegrable _ _)
  rw [m, u] at e
  norm_num at e

/-- Five clips; from origins `1, 0, 7, 1/2, 1` they map to `[1, 2]`, `[0, 1]`, and three points.
Clips 2 and 3 have duration zero and local bounds `[-1, 1]`, at `7` (outside `(0, 2)`) and at
`1/2` (inside `(0, 1)`); clip 4 has duration one and local bounds `[1/2, 1/2]`, at `3/2` (inside
`(1, 2)`). -/
def adjacentCells : Shutter (Fin 5) :=
  Shutter.ofDurations ![0, 0, -1, -1, 1 / 2] ![1, 1, 1, 1, 1 / 2] ![1, 1, 0, 0, 1]
    (fun c => by fin_cases c <;> norm_num) (fun c => by fin_cases c <;> norm_num)
    (by simp [Fin.sum_univ_five])

/-- A true partition of `[0, 2]`, its clips listed out of time order: `(1, 2)` and `(0, 1)` touch
each other at `1` and the ends `a = 0`, `b = 2`. The three clips of zero length (two of duration
zero, one with `start = stop`) meet `inside` and `disjoint` vacuously, one outside `(0, 2)` and
two strictly inside the nonempty clips, and add nothing to `length`, while the local lengths sum
to `6`. Kills the mutants that refuse this partition: closed clips in `inside` or `disjoint`,
`disjoint` read in index order, zero-length clips read as their point, `length` without
durations, and `physStart` or `physStop` without durations (clip 2 would map to `(6, 7)` or to
`(7, 8)`). -/
theorem adjacent_partition : adjacentCells.Partitions ![1, 0, 7, 1 / 2, 1] 0 2 ∧
    ∑ c, (adjacentCells.stop c - adjacentCells.start c) = 6 := by
  refine ⟨⟨fun c => ?_, fun c d hcd => ?_, ?_⟩, ?_⟩
  · fin_cases c <;>
      simp [Shutter.physStart, Shutter.physStop, adjacentCells, Shutter.ofDurations] <;>
      exact Ioo_subset_Ioo (by norm_num) (by norm_num)
  · fin_cases c <;> fin_cases d <;>
      simp_all [Function.onFun, Shutter.physStart, Shutter.physStop, adjacentCells,
        Shutter.ofDurations, Set.Ioo_disjoint_Ioo]
  · simp [adjacentCells, Shutter.ofDurations, Fin.sum_univ_five]
    norm_num
  · simp [adjacentCells, Shutter.ofDurations, Fin.sum_univ_five]
    norm_num

/-- `inside` and `disjoint` force `Σ dur_c Δθ_c ≤ b - a`, so `length` weakened to `≥` is an
equivalent mutant of `Partitions`. -/
theorem partition_length_le {κ : Type*} [Fintype κ] (S : Shutter κ) {origin : κ → ℝ} {a b : ℝ}
    (hin : ∀ c, Ioo (S.physStart origin c) (S.physStop origin c) ⊆ Ioo a b)
    (hd : Pairwise (Disjoint on fun c => Ioo (S.physStart origin c) (S.physStop origin c))) :
    ∑ c, S.dur c * (S.stop c - S.start c) ≤ b - a := by
  have hvol := MeasureTheory.measure_mono (μ := MeasureTheory.volume) (iUnion_subset hin)
  rw [MeasureTheory.measure_iUnion hd (fun c => measurableSet_Ioo), tsum_fintype,
    Real.volume_Ioo] at hvol
  simp only [Real.volume_Ioo] at hvol
  rw [← ENNReal.ofReal_sum_of_nonneg fun c _ =>
    sub_nonneg.mpr (S.physStart_le_physStop origin c)] at hvol
  have e : ∑ c, (S.physStop origin c - S.physStart origin c) =
      ∑ c, S.dur c * (S.stop c - S.start c) :=
    Finset.sum_congr rfl fun c _ => by unfold Shutter.physStart Shutter.physStop; ring
  rw [e, ENNReal.ofReal_le_ofReal_iff'] at hvol
  rcases hvol with h | h
  · exact h
  · linarith [S.exposed]

/-- The equivalence of `length` weakened to `≥`: `Partitions` holds iff `inside`, `disjoint` and
`b - a ≤ Σ dur_c Δθ_c` do. -/
theorem partitions_iff_length_ge {κ : Type*} [Fintype κ] (S : Shutter κ) (origin : κ → ℝ)
    (a b : ℝ) :
    S.Partitions origin a b ↔
      (∀ c, Ioo (S.physStart origin c) (S.physStop origin c) ⊆ Ioo a b) ∧
        Pairwise (Disjoint on fun c => Ioo (S.physStart origin c) (S.physStop origin c)) ∧
        b - a ≤ ∑ c, S.dur c * (S.stop c - S.start c) := by
  constructor
  · rintro ⟨hin, hd, hl⟩
    exact ⟨hin, hd, hl.ge⟩
  · rintro ⟨hin, hd, hl⟩
    exact ⟨hin, hd, le_antisymm (partition_length_le S hin hd) hl⟩

/-- The boundary of `Partitions.inside` at both ends: a unit clip on `[0, 1]` shifted by any
`ε ∈ (0, 1)` either way is refused, while `disjoint` and `length` hold. With `adjacent_partition`
(clips ending exactly at `a` and `b` admitted) this kills `inside` widened by any slack `δ > 0`
at either end: take `ε < δ`. -/
theorem inside_overshoot_is_refused {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    (∀ origin : Fin 1 → ℝ, Pairwise (Disjoint on fun c => Ioo (unitCell.physStart origin c)
        (unitCell.physStop origin c))) ∧
      ∑ c, unitCell.dur c * (unitCell.stop c - unitCell.start c) = 1 - 0 ∧
      ¬ unitCell.Partitions (fun _ => ε) 0 1 ∧ ¬ unitCell.Partitions (fun _ => -ε) 0 1 := by
  refine ⟨fun _ c d hcd => absurd (Subsingleton.elim c d) hcd,
    by simp [unitCell, Shutter.ofDurations], fun h => ?_, fun h => ?_⟩
  · have m : (1 : ℝ) ∈ Ioo (unitCell.physStart (fun _ => ε) 0)
        (unitCell.physStop (fun _ => ε) 0) := by
      simp only [Shutter.physStart, Shutter.physStop, unitCell, Shutter.ofDurations, mem_Ioo]
      constructor <;> linarith
    exact lt_irrefl _ (h.inside 0 m).2
  · have m : (0 : ℝ) ∈ Ioo (unitCell.physStart (fun _ => -ε) 0)
        (unitCell.physStop (fun _ => -ε) 0) := by
      simp only [Shutter.physStart, Shutter.physStop, unitCell, Shutter.ofDurations, mem_Ioo]
      constructor <;> linarith
    exact lt_irrefl _ (h.inside 0 m).1

/-- The boundary of `Partitions.length`: a unit clip on `[0, 1 + ε]` meets `inside` and
`disjoint` and is refused for every `ε > 0`. With `adjacent_partition` (exact length admitted)
this kills `length` read with any tolerance `δ > 0` on the short side; the long side is
`partition_length_le`. -/
theorem length_shortfall_is_refused {ε : ℝ} (h0 : 0 < ε) :
    (∀ c, Ioo (unitCell.physStart (fun _ => 0) c) (unitCell.physStop (fun _ => 0) c) ⊆
        Ioo 0 (1 + ε)) ∧
      Pairwise (Disjoint on fun c => Ioo (unitCell.physStart (fun _ => 0) c)
        (unitCell.physStop (fun _ => 0) c)) ∧
      ¬ unitCell.Partitions (fun _ => 0) 0 (1 + ε) := by
  refine ⟨fun c => ?_, fun c d hcd => absurd (Subsingleton.elim c d) hcd, fun h => ?_⟩
  · simp only [Shutter.physStart, Shutter.physStop, unitCell, Shutter.ofDurations]
    exact Ioo_subset_Ioo (by norm_num) (by linarith)
  · have e := h.length
    simp [unitCell, Shutter.ofDurations] at e
    linarith

end Partition

end
end Navier.Semantics.FreeSurfaceExposureMoments

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.truncated_angle_is_not_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.truncated_angle_is_not_lower_bound

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.truncated_angle_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.truncated_angle_bounds

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.floor_truncation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.floor_truncation

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.t1_term_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.t1_term_counts

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.t1_seven_sine_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.t1_seven_sine_remainder

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.sinePolynomial_eq_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.sinePolynomial_eq_seven

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.seven_sine_terms_is_not_enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.seven_sine_terms_is_not_enough

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Rounder.down_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Rounder.down_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Rounder.le_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Rounder.le_up

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.step_each_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.step_each_encloses

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.witness_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.witness_nearest

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.step_once_is_not_enclosing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.step_once_is_not_enclosing

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.lineMean_const_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.lineMean_const_of_lt

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.lineCov_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.lineCov_const

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.lineCov_cos_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.lineCov_cos_period

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.bracket_variance_is_not_endpoint_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.bracket_variance_is_not_endpoint_bounded

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Weights.cov_le_of_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Weights.cov_le_of_bracket

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.bracket_variance_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.bracket_variance_sharp

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.sinc_endpoints_is_not_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.sinc_endpoints_is_not_enclosure

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.sinc_three_pi_div_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.sinc_three_pi_div_two

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.sinc_interval_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.sinc_interval_encloses

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.catalogue_centre_pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.catalogue_centre_pad

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.dropped_centre_bit_is_not_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.dropped_centre_bit_is_not_free

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.newton_reciprocal_is_not_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.newton_reciprocal_is_not_needed

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.quotient_words_corners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.quotient_words_corners

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.quotient_words_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.quotient_words_zero

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.quotient_words_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.quotient_words_exact

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.quotient_words_sign_test' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.quotient_words_sign_test

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.quotient_word_needs_positive_divisor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.quotient_word_needs_positive_divisor

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.truncated_sum_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.truncated_sum_error

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.fifteen_term_rotation_is_not_one_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.fifteen_term_rotation_is_not_one_unit

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.rotation_radius_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.rotation_radius_label

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.catalogue_centre_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.catalogue_centre_modes

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.two_cell_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.two_cell_weight

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.first_cell_weight_is_not_shutter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.first_cell_weight_is_not_shutter

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.change_eq_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.change_eq_correction

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.uniform_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.uniform_correction

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.shutter_mean_eq_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.shutter_mean_eq_free

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.first_cell_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.first_cell_correction

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.overlap_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.overlap_mean

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.overlap_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.overlap_uniform

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.overlap_needs_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.overlap_needs_disjoint

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.gap_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.gap_mean

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.gap_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.gap_uniform

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.gap_needs_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.gap_needs_length

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.integral_one_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.integral_one_add

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.shift_needs_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.shift_needs_inside

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.integral_neg_one_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.integral_neg_one_add

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.shift_left_needs_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.shift_left_needs_inside

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.adjacent_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.adjacent_partition

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.partition_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.partition_length_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.inside_overshoot_is_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.inside_overshoot_is_refused

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.length_shortfall_is_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.length_shortfall_is_refused

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.partitions_iff_length_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.partitions_iff_length_ge

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.unequal_duration_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.unequal_duration_weights

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.unequal_clip_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.unequal_clip_weights
