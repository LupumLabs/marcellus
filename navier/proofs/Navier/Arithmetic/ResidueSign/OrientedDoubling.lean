import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact interval tests and finite sign recovery for oriented doubling. -/

namespace Navier.Arithmetic.ResidueSign

set_option autoImplicit false
set_option warningAsError true

/-- The circular image of the half-open interval covers this residue class. -/
def Covers (M grid anchor width value : ℤ) : Prop :=
  ∃ shift : ℤ, anchor * M ≤ grid * (value + shift * M) ∧
    grid * (value + shift * M) < (anchor + width) * M

theorem Covers.congr {M grid anchor width value other : ℤ}
    (cover : Covers M grid anchor width value) (same : value ≡ other [ZMOD M]) :
    Covers M grid anchor width other := by
  obtain ⟨shift, hlo, hhi⟩ := cover
  obtain ⟨offset, hoffset⟩ := Int.modEq_iff_dvd.mp same
  have hvalue : other + (shift - offset) * M = value + shift * M := by
    nlinarith only [hoffset]
  exact ⟨shift - offset, by rw [hvalue]; exact hlo, by rw [hvalue]; exact hhi⟩

/-- A nonzero representative strictly inside the centered interval. -/
def Centered (M value : ℤ) : Prop :=
  value ≠ 0 ∧ 2 * |value| < M

inductive Branch where
  | positive
  | negative
  | midpoint
  | seam
  deriving DecidableEq, Repr

/-- Strict crossings alone require a transformation. -/
def classify (grid anchor width : ℤ) : Branch :=
  if 2 * (anchor + width) ≤ grid then .positive
  else if grid ≤ 2 * anchor ∧ anchor + width ≤ grid then .negative
  else if 2 * anchor < grid then .midpoint
  else .seam

/-- Mathematical representative after doubling across the midpoint. -/
def midpointValue (M value : ℤ) : ℤ :=
  2 * value - Int.sign value * M

structure DoubleSpec (M value next orientation : ℤ) : Prop where
  nonzero : next ≠ 0
  quarter : 4 * |next| < M
  sign : Int.sign next = orientation * Int.sign value
  congruent : next ≡ 2 * value [ZMOD M]

theorem DoubleSpec.centered {M value next orientation : ℤ}
    (step : DoubleSpec M value next orientation) : Centered M next := by
  exact ⟨step.nonzero, by linarith only [abs_nonneg next, step.quarter]⟩

private theorem centered_bounds {M value : ℤ} (centered : Centered M value) :
    -M < 2 * value ∧ 2 * value < M := by
  have hlow := neg_le_abs value
  have hhigh := le_abs_self value
  have habs := centered.2
  omega

private theorem lift_range {M grid anchor width value : ℤ}
    (hM : 0 < M) (hgrid : 0 < grid) (hanchor : 0 ≤ anchor) (hanchor' : anchor < grid)
    (hwidth : 8 * width ≤ grid) (centered : Centered M value)
    (cover : Covers M grid anchor width value) :
    ∃ shift : ℤ, (shift = 0 ∨ shift = 1) ∧ 0 ≤ value + shift * M ∧
      anchor * M ≤ grid * (value + shift * M) ∧
      grid * (value + shift * M) < (anchor + width) * M := by
  obtain ⟨shift, hlo, hhi⟩ := cover
  have hzero : 0 ≤ value + shift * M :=
    nonneg_of_mul_nonneg_right ((mul_nonneg hanchor hM.le).trans hlo) hgrid
  have hend : 2 * (anchor + width) < 3 * grid := by omega
  have hscaled := mul_lt_mul_of_pos_right hend hM
  have hupper : 2 * (value + shift * M) < 3 * M := Int.lt_of_mul_lt_mul_left (by
    nlinarith only [hscaled, hhi]) hgrid.le
  obtain ⟨hleft, hright⟩ := centered_bounds centered
  have hs0 : 0 ≤ shift := by
    by_contra! hs
    have hshift : shift * M ≤ (-1) * M := mul_le_mul_of_nonneg_right (by omega) hM.le
    omega
  have hs1 : shift ≤ 1 := by
    by_contra! hs
    have hshift : 2 * M ≤ shift * M := mul_le_mul_of_nonneg_right (by omega) hM.le
    omega
  exact ⟨shift, by omega, hzero, hlo, hhi⟩

private theorem positive_lift {M grid anchor width value shift : ℤ}
    (hM : 0 < M) (hgrid : 0 < grid) (centered : Centered M value)
    (hshift : shift = 0 ∨ shift = 1) (hzero : 0 ≤ value + shift * M)
    (hhi : grid * (value + shift * M) < (anchor + width) * M)
    (hbranch : 2 * (anchor + width) ≤ grid) : 0 < value := by
  have hscaled := mul_le_mul_of_nonneg_right hbranch hM.le
  have hupper : 2 * (value + shift * M) < M := Int.lt_of_mul_lt_mul_left (by
    nlinarith only [hhi, hscaled]) hgrid.le
  obtain ⟨hleft, _⟩ := centered_bounds centered
  have hnonzero := centered.1
  rcases hshift with (rfl | rfl) <;>
    simp only [zero_mul, add_zero, one_mul] at hzero hupper <;> omega

private theorem negative_lift {M grid anchor width value shift : ℤ}
    (hM : 0 < M) (hgrid : 0 < grid) (centered : Centered M value)
    (hshift : shift = 0 ∨ shift = 1)
    (hlo : anchor * M ≤ grid * (value + shift * M))
    (hhi : grid * (value + shift * M) < (anchor + width) * M)
    (hbranch : grid ≤ 2 * anchor ∧ anchor + width ≤ grid) : value < 0 := by
  have hscaled := mul_le_mul_of_nonneg_right hbranch.1 hM.le
  have hlower : M ≤ 2 * (value + shift * M) := Int.le_of_mul_le_mul_left (by
    nlinarith only [hlo, hscaled]) hgrid
  have hupper : value + shift * M < M := Int.lt_of_mul_lt_mul_left
    (hhi.trans_le (mul_le_mul_of_nonneg_right hbranch.2 hM.le)) hgrid.le
  obtain ⟨_, hright⟩ := centered_bounds centered
  rcases hshift with (rfl | rfl) <;>
    simp only [zero_mul, add_zero, one_mul] at hlower hupper <;> omega

private theorem midpoint_lift {M grid anchor width value shift : ℤ}
    (hM : 0 < M) (hgrid : 0 < grid) (hwidth : 8 * width ≤ grid)
    (hshift : shift = 0 ∨ shift = 1)
    (hlo : anchor * M ≤ grid * (value + shift * M))
    (hhi : grid * (value + shift * M) < (anchor + width) * M)
    (hbranch₁ : 2 * anchor < grid) (hbranch₂ : grid < 2 * (anchor + width)) :
    3 * M < 8 * |value| := by
  have hstart : 3 * grid < 8 * anchor := by omega
  have hend : 8 * (anchor + width) < 5 * grid := by omega
  have hscaled₁ := mul_lt_mul_of_pos_right hstart hM
  have hscaled₂ := mul_lt_mul_of_pos_right hend hM
  have hlower : 3 * M < 8 * (value + shift * M) := Int.lt_of_mul_lt_mul_left (by
    nlinarith only [hlo, hscaled₁]) hgrid.le
  have hupper : 8 * (value + shift * M) < 5 * M := Int.lt_of_mul_lt_mul_left (by
    nlinarith only [hhi, hscaled₂]) hgrid.le
  rcases hshift with (rfl | rfl)
  · have habs := le_abs_self value
    simp only [zero_mul, add_zero] at hlower
    omega
  · have habs := neg_le_abs value
    simp only [one_mul] at hupper
    omega

private theorem seam_lift {M grid anchor width value shift : ℤ}
    (hM : 0 < M) (hgrid : 0 < grid) (hanchor' : anchor < grid)
    (hwidth : 8 * width ≤ grid) (centered : Centered M value)
    (hshift : shift = 0 ∨ shift = 1)
    (hlo : anchor * M ≤ grid * (value + shift * M))
    (hhi : grid * (value + shift * M) < (anchor + width) * M)
    (hbranch : grid < anchor + width) : 8 * |value| < M := by
  have hstart : 7 * grid < 8 * anchor := by omega
  have hend : 8 * (anchor + width) < 9 * grid := by omega
  have hscaled₁ := mul_lt_mul_of_pos_right hstart hM
  have hscaled₂ := mul_lt_mul_of_pos_right hend hM
  have hlower : 7 * M < 8 * (value + shift * M) := Int.lt_of_mul_lt_mul_left (by
    nlinarith only [hlo, hscaled₁]) hgrid.le
  have hupper : 8 * (value + shift * M) < 9 * M := Int.lt_of_mul_lt_mul_left (by
    nlinarith only [hhi, hscaled₂]) hgrid.le
  rcases hshift with (rfl | rfl)
  · obtain ⟨_, hright⟩ := centered_bounds centered
    simp only [zero_mul, add_zero] at hlower
    omega
  · simp only [one_mul] at hlower hupper
    rcases le_total 0 value with hn | hn
    · rw [abs_of_nonneg hn]
      omega
    · rw [abs_of_nonpos hn]
      omega

private theorem midpoint_step {M value : ℤ} (centered : Centered M value)
    (hmidpoint : 3 * M < 8 * |value|) :
    DoubleSpec M value (midpointValue M value) (-1) := by
  have hcongruent : midpointValue M value ≡ 2 * value [ZMOD M] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨Int.sign value, ?_⟩
    unfold midpointValue
    ring
  have habs := centered.2
  rcases lt_trichotomy value 0 with hn | hz | hp
  · have hsign := Int.sign_eq_neg_one_of_neg hn
    have hnext : midpointValue M value = 2 * value + M := by simp [midpointValue, hsign]
    rw [abs_of_neg hn] at habs hmidpoint
    have hnextpos : 0 < midpointValue M value := by omega
    refine ⟨ne_of_gt hnextpos, ?_, ?_, hcongruent⟩
    · rw [abs_of_pos hnextpos, hnext]
      omega
    · rw [Int.sign_eq_one_of_pos hnextpos, hsign]
      norm_num
  · exact (centered.1 hz).elim
  · have hsign := Int.sign_eq_one_of_pos hp
    have hnext : midpointValue M value = 2 * value - M := by simp [midpointValue, hsign]
    rw [abs_of_pos hp] at habs hmidpoint
    have hnextneg : midpointValue M value < 0 := by omega
    refine ⟨ne_of_lt hnextneg, ?_, ?_, hcongruent⟩
    · rw [abs_of_neg hnextneg, hnext]
      omega
    · rw [Int.sign_eq_neg_one_of_neg hnextneg, hsign]
      norm_num

private theorem seam_step {M value : ℤ} (nonzero : value ≠ 0)
    (hseam : 8 * |value| < M) : DoubleSpec M value (2 * value) 1 := by
  refine ⟨mul_ne_zero (by norm_num) nonzero, ?_, ?_, Int.ModEq.refl _⟩
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    omega
  · simp [Int.sign_eq_one_of_pos (by norm_num : (0 : ℤ) < 2)]

/-- A classification certifies the exact sign or a valid oriented doubling. -/
theorem classify_spec {M grid anchor width value : ℤ}
    (hM : 0 < M) (hgrid : 0 < grid) (hanchor : 0 ≤ anchor) (hanchor' : anchor < grid)
    (hwidth : 8 * width ≤ grid) (centered : Centered M value)
    (cover : Covers M grid anchor width value) :
    match classify grid anchor width with
    | .positive => 0 < value
    | .negative => value < 0
    | .midpoint => 3 * M < 8 * |value| ∧ DoubleSpec M value (midpointValue M value) (-1)
    | .seam => 8 * |value| < M ∧ DoubleSpec M value (2 * value) 1 := by
  obtain ⟨shift, hshift, hzero, hlo, hhi⟩ :=
    lift_range hM hgrid hanchor hanchor' hwidth centered cover
  by_cases hpositive : 2 * (anchor + width) ≤ grid
  · simpa [classify, hpositive] using positive_lift hM hgrid centered hshift hzero hhi hpositive
  by_cases hnegative : grid ≤ 2 * anchor ∧ anchor + width ≤ grid
  · simpa [classify, hpositive, hnegative] using
      negative_lift hM hgrid centered hshift hlo hhi hnegative
  by_cases hmidpoint : 2 * anchor < grid
  · have hlarge := midpoint_lift hM hgrid hwidth hshift hlo hhi hmidpoint (lt_of_not_ge hpositive)
    simp only [classify, if_neg hpositive, if_neg hnegative, if_pos hmidpoint]
    exact ⟨hlarge, midpoint_step centered hlarge⟩
  · have hcross : grid < anchor + width := by omega
    have hsmall := seam_lift hM hgrid hanchor' hwidth centered hshift hlo hhi hcross
    simp only [classify, if_neg hpositive, if_neg hnegative, if_neg hmidpoint]
    exact ⟨hsmall, seam_step centered.1 hsmall⟩

/-- Evaluate successive enclosures, carrying the orientation of the original sign. -/
def signLoop (grid width : ℤ) (anchor : ℕ → ℤ) (round fuel : ℕ) (orientation : ℤ) :
    Option ℤ :=
  match fuel with
  | 0 => none
  | remaining + 1 =>
    match classify grid (anchor round) width with
    | .positive => some orientation
    | .negative => some (-orientation)
    | .midpoint => signLoop grid width anchor (round + 1) remaining (-orientation)
    | .seam => signLoop grid width anchor (round + 1) remaining orientation
termination_by structural fuel

private def RoundCovers (M grid width : ℤ) (anchor : ℕ → ℤ) (round fuel : ℕ)
    (value : ℤ) : Prop :=
  ∀ offset < fuel, 0 ≤ anchor (round + offset) ∧ anchor (round + offset) < grid ∧
    Covers M grid (anchor (round + offset)) width ((2 : ℤ) ^ offset * value)

private theorem RoundCovers.head {M grid width value : ℤ} {anchor : ℕ → ℤ} {round fuel : ℕ}
    (enclosures : RoundCovers M grid width anchor round (fuel + 1) value) :
    0 ≤ anchor round ∧ anchor round < grid ∧ Covers M grid (anchor round) width value := by
  simpa only [Nat.add_zero, pow_zero, one_mul] using enclosures 0 (Nat.zero_lt_succ fuel)

private theorem RoundCovers.advance {M grid width value next : ℤ} {anchor : ℕ → ℤ}
    {round fuel : ℕ} (enclosures : RoundCovers M grid width anchor round (fuel + 1) value)
    (step : next ≡ 2 * value [ZMOD M]) :
    RoundCovers M grid width anchor (round + 1) fuel next := by
  intro offset hoffset
  have hind : round + (offset + 1) = round + 1 + offset := by omega
  obtain ⟨hlo, hhi, hcover⟩ := enclosures (offset + 1) (Nat.succ_lt_succ hoffset)
  rw [hind] at hlo hhi hcover
  have hcongruent := step.mul_left ((2 : ℤ) ^ offset)
  have hdoubled : (2 : ℤ) ^ (offset + 1) * value = (2 : ℤ) ^ offset * (2 * value) := by
    rw [pow_succ, mul_assoc]
  rw [← hdoubled] at hcongruent
  exact ⟨hlo, hhi, hcover.congr hcongruent.symm⟩

/-- Once small, every further ambiguous step doubles the magnitude. -/
private theorem signLoop_small {M grid width : ℤ} {anchor : ℕ → ℤ} (fuel : ℕ)
    {round : ℕ} {orientation value : ℤ}
    (hM : 0 < M) (hgrid : 0 < grid) (hwidth : 8 * width ≤ grid)
    (centered : Centered M value) (hquarter : 4 * |value| < M)
    (enclosures : RoundCovers M grid width anchor round fuel value) :
    signLoop grid width anchor round fuel orientation = some (orientation * Int.sign value) ∨
      (signLoop grid width anchor round fuel orientation = none ∧
        (2 : ℤ) ^ fuel * |value| < M) := by
  induction fuel generalizing round orientation value with
  | zero =>
    right
    refine ⟨rfl, ?_⟩
    simp only [pow_zero, one_mul]
    linarith only [abs_nonneg value, hquarter]
  | succ fuel ih =>
    obtain ⟨hlo, hhi, cover⟩ := enclosures.head
    have hcase := classify_spec hM hgrid hlo hhi hwidth centered cover
    cases hbranch : classify grid (anchor round) width with
    | positive =>
      have hpos : 0 < value := by simpa only [hbranch] using hcase
      left
      simp [signLoop, hbranch, Int.sign_eq_one_of_pos hpos]
    | negative =>
      have hneg : value < 0 := by simpa only [hbranch] using hcase
      left
      simp [signLoop, hbranch, Int.sign_eq_neg_one_of_neg hneg]
    | midpoint =>
      have hmid : 3 * M < 8 * |value| :=
        (show _ ∧ _ from by simpa only [hbranch] using hcase).1
      omega
    | seam =>
      have step : DoubleSpec M value (2 * value) 1 :=
        (show _ ∧ _ from by simpa only [hbranch] using hcase).2
      rcases ih (orientation := orientation) step.centered step.quarter
          (enclosures.advance step.congruent) with hsign | ⟨hnone, hgrowth⟩
      · left
        rw [signLoop, hbranch, hsign, step.sign, one_mul]
      · right
        refine ⟨by rw [signLoop, hbranch, hnone], ?_⟩
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)] at hgrowth
        simpa only [pow_succ, mul_assoc] using hgrowth

/-- A returned sign is exact. Exhausting positive fuel requires enough room for its
    ambiguous doublings after the first round. -/
theorem signLoop_spec {M grid width value orientation : ℤ} {anchor : ℕ → ℤ}
    {round fuel : ℕ} (hM : 0 < M) (hgrid : 0 < grid) (hwidth : 8 * width ≤ grid)
    (centered : Centered M value)
    (enclosures : ∀ offset < fuel, 0 ≤ anchor (round + offset) ∧
      anchor (round + offset) < grid ∧
      Covers M grid (anchor (round + offset)) width ((2 : ℤ) ^ offset * value)) :
    signLoop grid width anchor round fuel orientation = some (orientation * Int.sign value) ∨
      (signLoop grid width anchor round fuel orientation = none ∧
        (fuel = 0 ∨ (2 : ℤ) ^ (fuel - 1) < M)) := by
  cases fuel with
  | zero => exact Or.inr ⟨rfl, Or.inl rfl⟩
  | succ fuel =>
    have henclosures : RoundCovers M grid width anchor round (fuel + 1) value := enclosures
    obtain ⟨hlo, hhi, cover⟩ := henclosures.head
    have hcase := classify_spec hM hgrid hlo hhi hwidth centered cover
    have hcontinue {next factor newOrientation : ℤ}
        (step : DoubleSpec M value next factor)
        (same : newOrientation * Int.sign next = orientation * Int.sign value) :
        signLoop grid width anchor (round + 1) fuel newOrientation =
            some (orientation * Int.sign value) ∨
          (signLoop grid width anchor (round + 1) fuel newOrientation = none ∧
            (2 : ℤ) ^ fuel < M) := by
      rcases signLoop_small fuel hM hgrid hwidth step.centered step.quarter
          (orientation := newOrientation) (henclosures.advance step.congruent) with
        hsign | ⟨hnone, hgrowth⟩
      · exact Or.inl (by simpa only [same] using hsign)
      · have habs : 1 ≤ |next| := by
          have hpos := abs_pos.mpr step.nonzero
          omega
        have hpower := mul_le_mul_of_nonneg_left habs
          (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) fuel)
        rw [mul_one] at hpower
        exact Or.inr ⟨hnone, hpower.trans_lt hgrowth⟩
    cases hbranch : classify grid (anchor round) width with
    | positive =>
      have hpos : 0 < value := by simpa only [hbranch] using hcase
      left
      simp [signLoop, hbranch, Int.sign_eq_one_of_pos hpos]
    | negative =>
      have hneg : value < 0 := by simpa only [hbranch] using hcase
      left
      simp [signLoop, hbranch, Int.sign_eq_neg_one_of_neg hneg]
    | midpoint =>
      have step : DoubleSpec M value (midpointValue M value) (-1) :=
        (show _ ∧ _ from by simpa only [hbranch] using hcase).2
      have hsign : (-orientation) * Int.sign (midpointValue M value) =
          orientation * Int.sign value := by
        rw [step.sign]
        ring
      simpa only [signLoop, hbranch, Nat.succ_ne_zero, false_or, Nat.succ_sub_one]
        using hcontinue step hsign
    | seam =>
      have step : DoubleSpec M value (2 * value) 1 :=
        (show _ ∧ _ from by simpa only [hbranch] using hcase).2
      have hsign : orientation * Int.sign (2 * value) = orientation * Int.sign value := by
        rw [step.sign, one_mul]
      simpa only [signLoop, hbranch, Nat.succ_ne_zero, false_or, Nat.succ_sub_one]
        using hcontinue step hsign

/-- Bounded completeness from the enclosures for at most `B + 2` rounds. -/
theorem signLoop_complete {M grid width value : ℤ} {anchor : ℕ → ℤ} (B : ℕ)
    (hM : 0 < M) (hgrid : 0 < grid) (hwidth : 8 * width ≤ grid) (centered : Centered M value)
    (hsize : M < (2 : ℤ) ^ B)
    (enclosures : ∀ round < B + 2, 0 ≤ anchor round ∧ anchor round < grid ∧
      Covers M grid (anchor round) width ((2 : ℤ) ^ round * value)) :
    signLoop grid width anchor 0 (B + 2) 1 = some (Int.sign value) := by
  have hspec := signLoop_spec (anchor := anchor) (round := 0) (orientation := 1)
    hM hgrid hwidth centered (fuel := B + 2) (by simpa only [Nat.zero_add] using enclosures)
  rcases hspec with hsign | ⟨_, hzero | hgrowth⟩
  · simpa only [one_mul] using hsign
  · omega
  · have hpower : (2 : ℤ) ^ (B + 2 - 1) = (2 : ℤ) ^ B * 2 := by
      rw [show B + 2 - 1 = B + 1 by omega, pow_succ]
    omega

section Regressions

theorem unit_seam_regression :
    classify 16 15 2 = .seam ∧ DoubleSpec 101 1 2 1 ∧ DoubleSpec 101 (-1) (-2) 1 := by
  have hbranch : classify 16 15 2 = .seam := by decide
  have positive : Covers 101 16 15 2 1 := ⟨1, by decide, by decide⟩
  have negative : Covers 101 16 15 2 (-1) := ⟨1, by decide, by decide⟩
  have hpos := classify_spec (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Centered]) positive
  have hneg := classify_spec (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Centered]) negative
  rw [hbranch] at hpos hneg
  exact ⟨hbranch, hpos.2, hneg.2⟩

private def edgeAnchors (round : ℕ) : ℤ :=
  match round with
  | 0 => 7
  | 1 => 15
  | _ => 14

private theorem edgeAnchors_cover {M value : ℤ}
    (first : Covers M 16 7 2 value) (second : Covers M 16 15 2 (2 * value))
    (third : Covers M 16 14 2 (4 * value)) :
    ∀ round < 3, 0 ≤ edgeAnchors round ∧ edgeAnchors round < 16 ∧
      Covers M 16 (edgeAnchors round) 2 ((2 : ℤ) ^ round * value) := by
  intro round hround
  have hcases : round = 0 ∨ round = 1 ∨ round = 2 := by omega
  rcases hcases with (rfl | rfl | rfl)
  · exact ⟨by decide, by decide, by simpa [edgeAnchors] using first⟩
  · exact ⟨by decide, by decide, by simpa [edgeAnchors] using second⟩
  · exact ⟨by decide, by decide, by simpa [edgeAnchors] using third⟩

theorem largest_centered_regression :
    (∀ round < 3, 0 ≤ edgeAnchors round ∧ edgeAnchors round < 16 ∧
      Covers 101 16 (edgeAnchors round) 2 ((2 : ℤ) ^ round * 50)) ∧
    midpointValue 101 50 = -1 ∧ signLoop 16 2 edgeAnchors 0 2 1 = none ∧
    signLoop 16 2 edgeAnchors 0 3 1 = some 1 := by
  exact ⟨edgeAnchors_cover ⟨0, by decide, by decide⟩ ⟨0, by decide, by decide⟩
    ⟨-1, by decide, by decide⟩, by decide, by decide, by decide⟩

theorem even_product_regression :
    (∀ round < 3, 0 ≤ edgeAnchors round ∧ edgeAnchors round < 16 ∧
      Covers 100 16 (edgeAnchors round) 2 ((2 : ℤ) ^ round * 49)) ∧
    Centered 100 (midpointValue 100 49) ∧ midpointValue 100 49 = -2 ∧
    signLoop 16 2 edgeAnchors 0 3 1 = some 1 := by
  have cover : Covers 100 16 7 2 49 := ⟨0, by decide, by decide⟩
  have hstep := classify_spec (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Centered]) cover
  rw [show classify 16 7 2 = .midpoint by decide] at hstep
  exact ⟨edgeAnchors_cover cover ⟨0, by decide, by decide⟩ ⟨-1, by decide, by decide⟩,
    hstep.2.centered, by decide, by decide⟩

theorem half_open_threshold_regression :
    Covers 16 16 2 2 2 ∧ ¬ Covers 16 16 0 2 2 ∧
    classify 16 6 2 = .positive ∧ classify 16 14 2 = .negative := by
  refine ⟨⟨0, by decide, by decide⟩, ?_, by decide, by decide⟩
  rintro ⟨shift, hlo, hhi⟩
  omega

end Regressions

end Navier.Arithmetic.ResidueSign
