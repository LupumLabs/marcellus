import Max.Remeshing.SimplexBernsteinDiamondWideComparisonBounds
import Max.Remeshing.SimplexBernsteinDiamondWideComparisons
import Max.Remeshing.SimplexBernsteinDiamondWideCross
import Max.Remeshing.SimplexBernsteinDiamondWidePositive
import Max.Remeshing.SimplexBernsteinDiamondWideSplit

/-!
# Lower bounds for the diamond order polynomials of the wider interval

The kernel checks of `Max.SimplexBernsteinDiamondWidePositive`,
`Max.SimplexBernsteinDiamondWideCross`, `Max.SimplexBernsteinDiamondWideComparisonBounds` and
`Max.SimplexBernsteinDiamondWideSplit` become real lower bounds here, through
`le_eval_affine_of_bernstein`.

The main chart `(2, (-1, 2, 0), (-1, 2, 2))` maps the standard triangle onto
`-1/2 ≤ s ≤ t ≤ 1/2` (`le_eval_main_of_bernstein`). The charts `T1 = (4, (-2, 2, 0), (-2, 2, 2))`,
`T2 = (4, (0, 2, 0), (0, 2, 2))`, `T3 = (4, (-2, 2, 0), (0, 2, 2))` and
`T4 = (4, (0, -2, 0), (2, -2, -2))` cover that triangle: its points with `t ≤ 0` lie in the image of
`T1`, those with `0 ≤ s` in that of `T2`, and those with `s ≤ 0 ≤ t` in that of `T3` when
`1/2 ≤ t - s` and of `T4` when `t - s ≤ 1/2` (`le_eval_split_of_bernstein`). A polynomial of one
variable read through `liftS` is bounded on `-1/2 ≤ a ≤ 1/2` from the main chart
(`le_rowEval_main_of_bernstein`) or from `T1` and `T2` (`le_rowEval_halves_of_bernstein`).

For `-1/2 ≤ s ≤ t ≤ 1/2`, each of the four cross polynomials `cross00`, `cross01Quotient`,
`cross10Quotient`, `cross11` and each of the eight quotients of the forward and reverse differences
is at least a positive rational; for the four quotients with `k = h` and for the cross polynomials
the bound is the declared bound of the main chart, and for the four quotients with `k = hp` it is
the least of the declared bounds of `T1` to `T4`. For `-1/2 ≤ a ≤ 1/2`, the frame forms
`frameUGram`, `frameVGram`, the start forms `startH0`, `startH1`, `startHp0`, `startHp1` and the
brackets `bracketH`, `bracketHp` are at least positive rationals, from the main chart except for
`bracketHp`, which uses `T1` and `T2`. Every bound is positive (`bounds_pos`).
-/

namespace Max.SimplexBernsteinDiamondWideData

open Max.SimplexBernstein

set_option autoImplicit false

/-! ## Charts -/

/-- `le_eval_affine_of_bernstein` on the main chart: the bound holds on `-1/2 ≤ s ≤ t ≤ 1/2`. -/
theorem le_eval_main_of_bernstein {d : ℕ} {P : List (List ℚ)} {m : ℚ} (fits : Fits d P)
    (bound : ∀ r ∈ bernsteinAffine d 2 (-1, 2, 0) (-1, 2, 2) P, ∀ b ∈ r, m ≤ b) {s t : ℝ}
    (hs : -1 / 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 2) : (m : ℝ) ≤ eval P s t := by
  have := le_eval_affine_of_bernstein (by norm_num) fits bound (x := s + 1 / 2) (z := t - s)
    ⟨by linarith, by linarith, by linarith⟩
  simp only [affine] at this
  push_cast at this
  convert this using 2 <;> ring

/-- A lower bound `m` on the tables of the four charts `T1` to `T4` holds on
`-1/2 ≤ s ≤ t ≤ 1/2`. -/
theorem le_eval_split_of_bernstein {d : ℕ} {P : List (List ℚ)} {m : ℚ} (fits : Fits d P)
    (bound1 : ∀ r ∈ bernsteinAffine d 4 (-2, 2, 0) (-2, 2, 2) P, ∀ b ∈ r, m ≤ b)
    (bound2 : ∀ r ∈ bernsteinAffine d 4 (0, 2, 0) (0, 2, 2) P, ∀ b ∈ r, m ≤ b)
    (bound3 : ∀ r ∈ bernsteinAffine d 4 (-2, 2, 0) (0, 2, 2) P, ∀ b ∈ r, m ≤ b)
    (bound4 : ∀ r ∈ bernsteinAffine d 4 (0, -2, 0) (2, -2, -2) P, ∀ b ∈ r, m ≤ b) {s t : ℝ}
    (hs : -1 / 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 2) : (m : ℝ) ≤ eval P s t := by
  rcases le_total t 0 with ht0 | ht0
  · have := le_eval_affine_of_bernstein (by norm_num) fits bound1 (x := 2 * s + 1)
      (z := 2 * (t - s)) ⟨by linarith, by linarith, by linarith⟩
    simp only [affine] at this
    push_cast at this
    convert this using 2 <;> ring
  rcases le_total 0 s with hs0 | hs0
  · have := le_eval_affine_of_bernstein (by norm_num) fits bound2 (x := 2 * s)
      (z := 2 * (t - s)) ⟨by linarith, by linarith, by linarith⟩
    simp only [affine] at this
    push_cast at this
    convert this using 2 <;> ring
  rcases le_total (1 / 2) (t - s) with hw | hw
  · have := le_eval_affine_of_bernstein (by norm_num) fits bound3 (x := 2 * s + 1)
      (z := 2 * t - 2 * s - 1) ⟨by linarith, by linarith, by linarith⟩
    simp only [affine] at this
    push_cast at this
    convert this using 2 <;> ring
  · have := le_eval_affine_of_bernstein (by norm_num) fits bound4 (x := -2 * s)
      (z := 1 + 2 * s - 2 * t) ⟨by linarith, by linarith, by linarith⟩
    simp only [affine] at this
    push_cast at this
    convert this using 2 <;> ring

theorem eval_liftS (p : List ℚ) (x z : ℝ) : eval (liftS p) x z = rowEval (Rat.castHom ℝ) p x :=
  evalWith_liftS _ p x z

/-- A polynomial of one variable read through `liftS` with a lower bound `m` on the table of the
main chart is at least `m` on `-1/2 ≤ a ≤ 1/2`. -/
theorem le_rowEval_main_of_bernstein {d : ℕ} {p : List ℚ} {m : ℚ} (fits : Fits d (liftS p))
    (bound : ∀ r ∈ bernsteinAffine d 2 (-1, 2, 0) (-1, 2, 2) (liftS p), ∀ b ∈ r, m ≤ b) {a : ℝ}
    (ha : -1 / 2 ≤ a) (ha' : a ≤ 1 / 2) : (m : ℝ) ≤ rowEval (Rat.castHom ℝ) p a := by
  rw [← eval_liftS p a a]
  exact le_eval_main_of_bernstein fits bound ha le_rfl ha'

/-- A polynomial of one variable read through `liftS` with a lower bound `m` on the tables of `T1`
and `T2` is at least `m` on `-1/2 ≤ a ≤ 1/2`. -/
theorem le_rowEval_halves_of_bernstein {d : ℕ} {p : List ℚ} {m : ℚ} (fits : Fits d (liftS p))
    (bound1 : ∀ r ∈ bernsteinAffine d 4 (-2, 2, 0) (-2, 2, 2) (liftS p), ∀ b ∈ r, m ≤ b)
    (bound2 : ∀ r ∈ bernsteinAffine d 4 (0, 2, 0) (0, 2, 2) (liftS p), ∀ b ∈ r, m ≤ b) {a : ℝ}
    (ha : -1 / 2 ≤ a) (ha' : a ≤ 1 / 2) : (m : ℝ) ≤ rowEval (Rat.castHom ℝ) p a := by
  rw [← eval_liftS p a a]
  rcases le_total a 0 with h | h
  · have := le_eval_affine_of_bernstein (by norm_num) fits bound1 (x := 2 * a + 1) (z := 0)
      ⟨by linarith, le_rfl, by linarith⟩
    simp only [affine] at this
    push_cast at this
    convert this using 2 <;> ring
  · have := le_eval_affine_of_bernstein (by norm_num) fits bound2 (x := 2 * a) (z := 0)
      ⟨by linarith, le_rfl, by linarith⟩
    simp only [affine] at this
    push_cast at this
    convert this using 2 <;> ring

/-- A lower bound read off a `leastEntry` and weakened to `m`. -/
theorem bound_of_least {T : List (List ℚ)} {b m : ℚ} (h : leastEntry T = some b) (le : m ≤ b) :
    ∀ r ∈ T, ∀ c ∈ r, m ≤ c :=
  fun r hr c hc => le.trans (le_of_leastEntry h r hr c hc)

/-! ## The twenty conditions -/

section Triangle

variable {s t : ℝ} (hs : -1 / 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 2)
include hs hst ht

theorem cross00_ge : (cross00Bound : ℝ) ≤ eval cross00 s t :=
  le_eval_main_of_bernstein cross00_fits (le_of_leastEntry cross00_least) hs hst ht

theorem cross01Quotient_ge : (cross01QuotientBound : ℝ) ≤ eval cross01Quotient s t :=
  le_eval_main_of_bernstein cross01Quotient_fits (le_of_leastEntry cross01Quotient_least) hs hst
    ht

theorem cross10Quotient_ge : (cross10QuotientBound : ℝ) ≤ eval cross10Quotient s t :=
  le_eval_main_of_bernstein cross10Quotient_fits (le_of_leastEntry cross10Quotient_least) hs hst
    ht

theorem cross11_ge : (cross11Bound : ℝ) ≤ eval cross11 s t :=
  le_eval_main_of_bernstein cross11_fits (le_of_leastEntry cross11_least) hs hst ht

theorem forwardH0Quotient_ge : (forwardH0QuotientBound : ℝ) ≤ eval forwardH0Quotient s t :=
  le_eval_main_of_bernstein forwardH0Quotient_fits (le_of_leastEntry forwardH0Quotient_least) hs
    hst ht

theorem forwardH1Quotient_ge : (forwardH1QuotientBound : ℝ) ≤ eval forwardH1Quotient s t :=
  le_eval_main_of_bernstein forwardH1Quotient_fits (le_of_leastEntry forwardH1Quotient_least) hs
    hst ht

theorem reverseH0Quotient_ge : (reverseH0QuotientBound : ℝ) ≤ eval reverseH0Quotient s t :=
  le_eval_main_of_bernstein reverseH0Quotient_fits (le_of_leastEntry reverseH0Quotient_least) hs
    hst ht

theorem reverseH1Quotient_ge : (reverseH1QuotientBound : ℝ) ≤ eval reverseH1Quotient s t :=
  le_eval_main_of_bernstein reverseH1Quotient_fits (le_of_leastEntry reverseH1Quotient_least) hs
    hst ht

theorem forwardHp0Quotient_ge : (forwardHp0QuotientBoundT4 : ℝ) ≤ eval forwardHp0Quotient s t :=
  le_eval_split_of_bernstein forwardHp0Quotient_fits
    (bound_of_least forwardHp0Quotient_least_T1
      (by norm_num [forwardHp0QuotientBoundT1, forwardHp0QuotientBoundT4]))
    (bound_of_least forwardHp0Quotient_least_T2
      (by norm_num [forwardHp0QuotientBoundT2, forwardHp0QuotientBoundT4]))
    (bound_of_least forwardHp0Quotient_least_T3
      (by norm_num [forwardHp0QuotientBoundT3, forwardHp0QuotientBoundT4]))
    (le_of_leastEntry forwardHp0Quotient_least_T4) hs hst ht

theorem forwardHp1Quotient_ge : (forwardHp1QuotientBoundT2 : ℝ) ≤ eval forwardHp1Quotient s t :=
  le_eval_split_of_bernstein forwardHp1Quotient_fits
    (bound_of_least forwardHp1Quotient_least_T1
      (by norm_num [forwardHp1QuotientBoundT1, forwardHp1QuotientBoundT2]))
    (le_of_leastEntry forwardHp1Quotient_least_T2)
    (bound_of_least forwardHp1Quotient_least_T3
      (by norm_num [forwardHp1QuotientBoundT3, forwardHp1QuotientBoundT2]))
    (bound_of_least forwardHp1Quotient_least_T4
      (by norm_num [forwardHp1QuotientBoundT4, forwardHp1QuotientBoundT2])) hs hst ht

theorem reverseHp0Quotient_ge : (reverseHp0QuotientBoundT4 : ℝ) ≤ eval reverseHp0Quotient s t :=
  le_eval_split_of_bernstein reverseHp0Quotient_fits
    (bound_of_least reverseHp0Quotient_least_T1
      (by norm_num [reverseHp0QuotientBoundT1, reverseHp0QuotientBoundT4]))
    (bound_of_least reverseHp0Quotient_least_T2
      (by norm_num [reverseHp0QuotientBoundT2, reverseHp0QuotientBoundT4]))
    (bound_of_least reverseHp0Quotient_least_T3
      (by norm_num [reverseHp0QuotientBoundT3, reverseHp0QuotientBoundT4]))
    (le_of_leastEntry reverseHp0Quotient_least_T4) hs hst ht

theorem reverseHp1Quotient_ge : (reverseHp1QuotientBoundT1 : ℝ) ≤ eval reverseHp1Quotient s t :=
  le_eval_split_of_bernstein reverseHp1Quotient_fits
    (le_of_leastEntry reverseHp1Quotient_least_T1)
    (bound_of_least reverseHp1Quotient_least_T2
      (by norm_num [reverseHp1QuotientBoundT2, reverseHp1QuotientBoundT1]))
    (bound_of_least reverseHp1Quotient_least_T3
      (by norm_num [reverseHp1QuotientBoundT3, reverseHp1QuotientBoundT1]))
    (bound_of_least reverseHp1Quotient_least_T4
      (by norm_num [reverseHp1QuotientBoundT4, reverseHp1QuotientBoundT1])) hs hst ht

end Triangle

section Interval

variable {a : ℝ} (ha : -1 / 2 ≤ a) (ha' : a ≤ 1 / 2)
include ha ha'

theorem frameUGram_ge : (frameUGramBound : ℝ) ≤ rowEval (Rat.castHom ℝ) frameUGram a :=
  le_rowEval_main_of_bernstein frameUGram_fits (le_of_leastEntry frameUGram_least) ha ha'

theorem frameVGram_ge : (frameVGramBound : ℝ) ≤ rowEval (Rat.castHom ℝ) frameVGram a :=
  le_rowEval_main_of_bernstein frameVGram_fits (le_of_leastEntry frameVGram_least) ha ha'

theorem startH0_ge : (startH0Bound : ℝ) ≤ rowEval (Rat.castHom ℝ) startH0 a :=
  le_rowEval_main_of_bernstein startH0_fits (le_of_leastEntry startH0_least) ha ha'

theorem startH1_ge : (startH1Bound : ℝ) ≤ rowEval (Rat.castHom ℝ) startH1 a :=
  le_rowEval_main_of_bernstein startH1_fits (le_of_leastEntry startH1_least) ha ha'

theorem startHp0_ge : (startHp0Bound : ℝ) ≤ rowEval (Rat.castHom ℝ) startHp0 a :=
  le_rowEval_main_of_bernstein startHp0_fits (le_of_leastEntry startHp0_least) ha ha'

theorem startHp1_ge : (startHp1Bound : ℝ) ≤ rowEval (Rat.castHom ℝ) startHp1 a :=
  le_rowEval_main_of_bernstein startHp1_fits (le_of_leastEntry startHp1_least) ha ha'

theorem bracketH_ge : (bracketHBound : ℝ) ≤ rowEval (Rat.castHom ℝ) bracketH a :=
  le_rowEval_main_of_bernstein bracketH_fits (le_of_leastEntry bracketH_least) ha ha'

theorem bracketHp_ge : (bracketHpBoundT1 : ℝ) ≤ rowEval (Rat.castHom ℝ) bracketHp a :=
  le_rowEval_halves_of_bernstein bracketHp_fits (le_of_leastEntry bracketHp_least_T1)
    (bound_of_least bracketHp_least_T2 (by norm_num [bracketHpBoundT1, bracketHpBoundT2])) ha ha'

end Interval

/-- Every bound used above is positive. -/
theorem bounds_pos :
    0 < cross00Bound ∧ 0 < cross01QuotientBound ∧ 0 < cross10QuotientBound ∧ 0 < cross11Bound ∧
      0 < forwardH0QuotientBound ∧ 0 < forwardH1QuotientBound ∧ 0 < reverseH0QuotientBound ∧
      0 < reverseH1QuotientBound ∧ 0 < forwardHp0QuotientBoundT4 ∧
      0 < forwardHp1QuotientBoundT2 ∧ 0 < reverseHp0QuotientBoundT4 ∧
      0 < reverseHp1QuotientBoundT1 ∧ 0 < frameUGramBound ∧ 0 < frameVGramBound ∧
      0 < startH0Bound ∧ 0 < startH1Bound ∧ 0 < startHp0Bound ∧ 0 < startHp1Bound ∧
      0 < bracketHBound ∧ 0 < bracketHpBoundT1 := by
  norm_num [cross00Bound, cross01QuotientBound, cross10QuotientBound, cross11Bound,
    forwardH0QuotientBound, forwardH1QuotientBound, reverseH0QuotientBound,
    reverseH1QuotientBound, forwardHp0QuotientBoundT4, forwardHp1QuotientBoundT2,
    reverseHp0QuotientBoundT4, reverseHp1QuotientBoundT1, frameUGramBound, frameVGramBound,
    startH0Bound, startH1Bound, startHp0Bound, startHp1Bound, bracketHBound, bracketHpBoundT1]

end Max.SimplexBernsteinDiamondWideData
