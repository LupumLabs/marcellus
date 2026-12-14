import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersComparisonBounds
import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersComparisons
import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersCross
import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersCrossDiag
import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersForwardF3
import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersForwardF4
import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersForwardH1
import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersPositive
import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersReverseF1
import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersReverseF2
import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersReverseH2

/-!
# Lower bounds for the diamond order polynomials of the interval `[-3/4, 3/4]`

The kernel checks of the modules `Max.SimplexBernsteinDiamondThreeQuartersPositive`, `Cross`,
`CrossDiag`, `ComparisonBounds`, `ForwardH1`, `ForwardF3`, `ForwardF4`, `ReverseH2`, `ReverseF1`
and `ReverseF2` (all with the prefix `Max.SimplexBernsteinDiamondThreeQuarters`) become real lower
bounds here, through `le_eval_affine_of_bernstein`.

Write `A = (-3/4, -3/4)`, `B = (3/4, 3/4)`, `C = (-3/4, 3/4)`, `O = (0, 0)`, `M1 = (-3/8, -3/8)`
and `M2 = (3/8, 3/8)`. The main chart `(4, (-3, 6, 0), (-3, 6, 6))` maps the standard triangle onto
`ABC`, the triangle `-3/4 ≤ s ≤ t ≤ 3/4` (`le_eval_main_of_bernstein`). The charts
`H1 = (4, (-3, 3, 0), (-3, 3, 6))` and `H2 = (4, (0, 3, -3), (0, 3, 3))` map onto `AOC` and `OBC`,
which contain the points of `ABC` with `s + t ≤ 0` and with `0 ≤ s + t`
(`le_eval_halves_of_bernstein`). The charts `F1 = (8, (-6, 3, 0), (-6, 3, 12))`,
`F2 = (8, (-3, 3, -3), (-3, 3, 9))`, `F3 = (8, (0, 3, -6), (0, 3, 6))` and
`F4 = (8, (3, 3, -9), (3, 3, 3))` map onto `AM1C`, `M1OC`, `OM2C` and `M2BC`. The points of `ABC`
with `3 s + t ≤ -3/2` lie in `AM1C`, those with `-3/2 ≤ 3 s + t` and `s + t ≤ 0` in `M1OC`, those
with `0 ≤ s + t` and `s + 3 t ≤ 3/2` in `OM2C`, and those with `3/2 ≤ s + 3 t` in `M2BC`; so `F1`,
`F2`, `H2` cover `ABC` (`le_eval_left_of_bernstein`) and so do `H1`, `F3`, `F4`
(`le_eval_right_of_bernstein`). A polynomial of one variable read through `liftS` is bounded on
`-3/4 ≤ a ≤ 3/4` from the main chart (`le_rowEval_main_of_bernstein`).

For `-3/4 ≤ s ≤ t ≤ 3/4`, each of the cross polynomials `cross00`, `cross01Quotient`,
`cross10Quotient`, `cross11` and each of the four comparison quotients is at least a positive
rational: the declared bound of the main chart, or the least of the declared bounds of its charts.
For `-3/4 ≤ a ≤ 3/4`, `frameUK` and `scale` are at least their declared bounds. Every bound is
positive (`bounds_pos`).
-/

namespace Max.SimplexBernsteinDiamondThreeQuartersData

open Max.SimplexBernstein

set_option autoImplicit false

/-! ## Charts -/

/-- `le_eval_affine_of_bernstein` on the main chart: the bound holds on `-3/4 ≤ s ≤ t ≤ 3/4`. -/
theorem le_eval_main_of_bernstein {d : ℕ} {P : List (List ℚ)} {m : ℚ} (fits : Fits d P)
    (bound : ∀ r ∈ bernsteinAffine d 4 (-3, 6, 0) (-3, 6, 6) P, ∀ b ∈ r, m ≤ b) {s t : ℝ}
    (hs : -3 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 3 / 4) : (m : ℝ) ≤ eval P s t := by
  have := le_eval_affine_of_bernstein (by norm_num) fits bound (x := (4 * s + 3) / 6)
    (z := 2 * (t - s) / 3) ⟨by linarith, by linarith, by linarith⟩
  simp only [affine] at this
  push_cast at this
  convert this using 2 <;> ring

/-- A lower bound `m` on the tables of `H1` and `H2` holds on `-3/4 ≤ s ≤ t ≤ 3/4`. -/
theorem le_eval_halves_of_bernstein {d : ℕ} {P : List (List ℚ)} {m : ℚ} (fits : Fits d P)
    (bound1 : ∀ r ∈ bernsteinAffine d 4 (-3, 3, 0) (-3, 3, 6) P, ∀ b ∈ r, m ≤ b)
    (bound2 : ∀ r ∈ bernsteinAffine d 4 (0, 3, -3) (0, 3, 3) P, ∀ b ∈ r, m ≤ b) {s t : ℝ}
    (hs : -3 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 3 / 4) : (m : ℝ) ≤ eval P s t := by
  rcases le_total (s + t) 0 with h | h
  · have := le_eval_affine_of_bernstein (by norm_num) fits bound1 (x := (4 * s + 3) / 3)
      (z := 2 * (t - s) / 3) ⟨by linarith, by linarith, by linarith⟩
    simp only [affine] at this
    push_cast at this
    convert this using 2 <;> ring
  · have := le_eval_affine_of_bernstein (by norm_num) fits bound2 (x := 2 * (s + t) / 3)
      (z := 2 * (t - s) / 3) ⟨by linarith, by linarith, by linarith⟩
    simp only [affine] at this
    push_cast at this
    convert this using 2 <;> ring

/-- A lower bound `m` on the tables of `F1`, `F2` and `H2` holds on `-3/4 ≤ s ≤ t ≤ 3/4`. -/
theorem le_eval_left_of_bernstein {d : ℕ} {P : List (List ℚ)} {m : ℚ} (fits : Fits d P)
    (bound1 : ∀ r ∈ bernsteinAffine d 8 (-6, 3, 0) (-6, 3, 12) P, ∀ b ∈ r, m ≤ b)
    (bound2 : ∀ r ∈ bernsteinAffine d 8 (-3, 3, -3) (-3, 3, 9) P, ∀ b ∈ r, m ≤ b)
    (bound3 : ∀ r ∈ bernsteinAffine d 4 (0, 3, -3) (0, 3, 3) P, ∀ b ∈ r, m ≤ b) {s t : ℝ}
    (hs : -3 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 3 / 4) : (m : ℝ) ≤ eval P s t := by
  rcases le_total 0 (s + t) with h | h
  · have := le_eval_affine_of_bernstein (by norm_num) fits bound3 (x := 2 * (s + t) / 3)
      (z := 2 * (t - s) / 3) ⟨by linarith, by linarith, by linarith⟩
    simp only [affine] at this
    push_cast at this
    convert this using 2 <;> ring
  rcases le_total (3 * s + t) (-3 / 2) with h' | h'
  · have := le_eval_affine_of_bernstein (by norm_num) fits bound1 (x := (8 * s + 6) / 3)
      (z := 2 * (t - s) / 3) ⟨by linarith, by linarith, by linarith⟩
    simp only [affine] at this
    push_cast at this
    convert this using 2 <;> ring
  · have := le_eval_affine_of_bernstein (by norm_num) fits bound2
      (x := (2 * (3 * s + t) + 3) / 3) (z := 2 * (t - s) / 3)
      ⟨by linarith, by linarith, by linarith⟩
    simp only [affine] at this
    push_cast at this
    convert this using 2 <;> ring

/-- A lower bound `m` on the tables of `H1`, `F3` and `F4` holds on `-3/4 ≤ s ≤ t ≤ 3/4`. -/
theorem le_eval_right_of_bernstein {d : ℕ} {P : List (List ℚ)} {m : ℚ} (fits : Fits d P)
    (bound1 : ∀ r ∈ bernsteinAffine d 4 (-3, 3, 0) (-3, 3, 6) P, ∀ b ∈ r, m ≤ b)
    (bound2 : ∀ r ∈ bernsteinAffine d 8 (0, 3, -6) (0, 3, 6) P, ∀ b ∈ r, m ≤ b)
    (bound3 : ∀ r ∈ bernsteinAffine d 8 (3, 3, -9) (3, 3, 3) P, ∀ b ∈ r, m ≤ b) {s t : ℝ}
    (hs : -3 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 3 / 4) : (m : ℝ) ≤ eval P s t := by
  rcases le_total (s + t) 0 with h | h
  · have := le_eval_affine_of_bernstein (by norm_num) fits bound1 (x := (4 * s + 3) / 3)
      (z := 2 * (t - s) / 3) ⟨by linarith, by linarith, by linarith⟩
    simp only [affine] at this
    push_cast at this
    convert this using 2 <;> ring
  rcases le_total (s + 3 * t) (3 / 2) with h' | h'
  · have := le_eval_affine_of_bernstein (by norm_num) fits bound2 (x := 4 * (s + t) / 3)
      (z := 2 * (t - s) / 3) ⟨by linarith, by linarith, by linarith⟩
    simp only [affine] at this
    push_cast at this
    convert this using 2 <;> ring
  · have := le_eval_affine_of_bernstein (by norm_num) fits bound3
      (x := (2 * (s + 3 * t) - 3) / 3) (z := 2 * (t - s) / 3)
      ⟨by linarith, by linarith, by linarith⟩
    simp only [affine] at this
    push_cast at this
    convert this using 2 <;> ring

theorem eval_liftS (p : List ℚ) (x z : ℝ) : eval (liftS p) x z = rowEval (Rat.castHom ℝ) p x :=
  evalWith_liftS _ p x z

/-- A polynomial of one variable read through `liftS` with a lower bound `m` on the table of the
main chart is at least `m` on `-3/4 ≤ a ≤ 3/4`. -/
theorem le_rowEval_main_of_bernstein {d : ℕ} {p : List ℚ} {m : ℚ} (fits : Fits d (liftS p))
    (bound : ∀ r ∈ bernsteinAffine d 4 (-3, 6, 0) (-3, 6, 6) (liftS p), ∀ b ∈ r, m ≤ b) {a : ℝ}
    (ha : -3 / 4 ≤ a) (ha' : a ≤ 3 / 4) : (m : ℝ) ≤ rowEval (Rat.castHom ℝ) p a := by
  rw [← eval_liftS p a a]
  exact le_eval_main_of_bernstein fits bound ha le_rfl ha'

/-- A lower bound read off a `leastEntry` and weakened to `m`. -/
theorem bound_of_least {T : List (List ℚ)} {b m : ℚ} (h : leastEntry T = some b) (le : m ≤ b) :
    ∀ r ∈ T, ∀ c ∈ r, m ≤ c :=
  fun r hr c hc => le.trans (le_of_leastEntry h r hr c hc)

/-! ## The ten conditions -/

section Triangle

variable {s t : ℝ} (hs : -3 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 3 / 4)
include hs hst ht

theorem cross00_ge : (cross00Bound : ℝ) ≤ eval cross00 s t :=
  le_eval_main_of_bernstein cross00_fits (le_of_leastEntry cross00_least) hs hst ht

theorem cross01Quotient_ge : (cross01QuotientBoundH1 : ℝ) ≤ eval cross01Quotient s t :=
  le_eval_halves_of_bernstein cross01Quotient_fits (le_of_leastEntry cross01Quotient_least_H1)
    (bound_of_least cross01Quotient_least_H2
      (by norm_num [cross01QuotientBoundH1, cross01QuotientBoundH2])) hs hst ht

theorem cross10Quotient_ge : (cross10QuotientBoundH2 : ℝ) ≤ eval cross10Quotient s t :=
  le_eval_halves_of_bernstein cross10Quotient_fits
    (bound_of_least cross10Quotient_least_H1
      (by norm_num [cross10QuotientBoundH1, cross10QuotientBoundH2]))
    (le_of_leastEntry cross10Quotient_least_H2) hs hst ht

theorem cross11_ge : (cross11Bound : ℝ) ≤ eval cross11 s t :=
  le_eval_main_of_bernstein cross11_fits (le_of_leastEntry cross11_least) hs hst ht

theorem forward0Quotient_ge : (forward0QuotientBoundF1 : ℝ) ≤ eval forward0Quotient s t :=
  le_eval_left_of_bernstein forward0Quotient_fits (le_of_leastEntry forward0Quotient_least_F1)
    (bound_of_least forward0Quotient_least_F2
      (by norm_num [forward0QuotientBoundF1, forward0QuotientBoundF2]))
    (bound_of_least forward0Quotient_least_H2
      (by norm_num [forward0QuotientBoundF1, forward0QuotientBoundH2])) hs hst ht

theorem forward1Quotient_ge : (forward1QuotientBoundF3 : ℝ) ≤ eval forward1Quotient s t :=
  le_eval_right_of_bernstein forward1Quotient_fits
    (bound_of_least forward1Quotient_least_H1
      (by norm_num [forward1QuotientBoundF3, forward1QuotientBoundH1]))
    (le_of_leastEntry forward1Quotient_least_F3)
    (bound_of_least forward1Quotient_least_F4
      (by norm_num [forward1QuotientBoundF3, forward1QuotientBoundF4])) hs hst ht

theorem reverse0Quotient_ge : (reverse0QuotientBoundF4 : ℝ) ≤ eval reverse0Quotient s t :=
  le_eval_right_of_bernstein reverse0Quotient_fits
    (bound_of_least reverse0Quotient_least_H1
      (by norm_num [reverse0QuotientBoundF4, reverse0QuotientBoundH1]))
    (bound_of_least reverse0Quotient_least_F3
      (by norm_num [reverse0QuotientBoundF4, reverse0QuotientBoundF3]))
    (le_of_leastEntry reverse0Quotient_least_F4) hs hst ht

theorem reverse1Quotient_ge : (reverse1QuotientBoundF2 : ℝ) ≤ eval reverse1Quotient s t :=
  le_eval_left_of_bernstein reverse1Quotient_fits
    (bound_of_least reverse1Quotient_least_F1
      (by norm_num [reverse1QuotientBoundF2, reverse1QuotientBoundF1]))
    (le_of_leastEntry reverse1Quotient_least_F2)
    (bound_of_least reverse1Quotient_least_H2
      (by norm_num [reverse1QuotientBoundF2, reverse1QuotientBoundH2])) hs hst ht

end Triangle

section Interval

variable {a : ℝ} (ha : -3 / 4 ≤ a) (ha' : a ≤ 3 / 4)
include ha ha'

theorem frameUK_ge : (frameUKBound : ℝ) ≤ rowEval (Rat.castHom ℝ) frameUK a :=
  le_rowEval_main_of_bernstein frameUK_fits (le_of_leastEntry frameUK_least) ha ha'

theorem scale_ge : (scaleBound : ℝ) ≤ rowEval (Rat.castHom ℝ) scale a :=
  le_rowEval_main_of_bernstein scale_fits (le_of_leastEntry scale_least) ha ha'

end Interval

/-- Every bound used above is positive. -/
theorem bounds_pos :
    0 < cross00Bound ∧ 0 < cross01QuotientBoundH1 ∧ 0 < cross10QuotientBoundH2 ∧
      0 < cross11Bound ∧ 0 < forward0QuotientBoundF1 ∧ 0 < forward1QuotientBoundF3 ∧
      0 < reverse0QuotientBoundF4 ∧ 0 < reverse1QuotientBoundF2 ∧ 0 < frameUKBound ∧
      0 < scaleBound := by
  norm_num [cross00Bound, cross01QuotientBoundH1, cross10QuotientBoundH2, cross11Bound,
    forward0QuotientBoundF1, forward1QuotientBoundF3, reverse0QuotientBoundF4,
    reverse1QuotientBoundF2, frameUKBound, scaleBound]

end Max.SimplexBernsteinDiamondThreeQuartersData

/-- info: 'Max.SimplexBernsteinDiamondThreeQuartersData.cross11_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondThreeQuartersData.cross11_ge

/-- info: 'Max.SimplexBernsteinDiamondThreeQuartersData.forward1Quotient_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondThreeQuartersData.forward1Quotient_ge

/-- info: 'Max.SimplexBernsteinDiamondThreeQuartersData.reverse1Quotient_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondThreeQuartersData.reverse1Quotient_ge
