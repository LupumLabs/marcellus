import Max.Heat.BranchHeatProjection
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-! # Real shared-baseline projection with independently tagged endpoints -/

namespace Max.BranchHeatRealProjection

open BranchHeatProjection (Endpoints HeatScale)
open scoped BigOperators

set_option autoImplicit false

structure Reading where
  change : ℚ
  positiveReplacement : -1 < change
  lower : ℚ
  upper : ℚ
  lowerTag : Endpoints
  upperTag : Endpoints
  nonempty : (lowerTag.pair upperTag).allows lower upper

structure Transcript (n : ℕ) where
  scale : HeatScale
  reading : Fin (n + 1) → Reading
  baseline : (reading 0).change = 0
  edited : ∀ i : Fin n, (reading i.succ).change ≠ 0

theorem Transcript.zero_change_iff {n : ℕ} (t : Transcript n) (i : Fin (n + 1)) :
    (t.reading i).change = 0 ↔ i = 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [t.baseline]
  · simp [t.edited j]

structure Domain (a z : ℝ) : Prop where
  positiveCompliance : 0 < a
  nonnegativeDrop : 0 ≤ z
  cap : a + z ≤ 1

def denominator (a : ℝ) (r : Reading) : ℝ := 1 + a * r.change

theorem denominator_pos {a z : ℝ} (h : Domain a z) (r : Reading) : 0 < denominator a r := by
  have ed : (-1 : ℝ) < r.change := by exact_mod_cast r.positiveReplacement
  have ca : a ≤ 1 := by linarith only [h.cap, h.nonnegativeDrop]
  unfold denominator
  rcases le_total 0 (r.change : ℝ) with hpos | hneg
  · linarith only [mul_nonneg h.positiveCompliance.le hpos]
  · linarith only [mul_le_mul_of_nonpos_right ca hneg, ed]

def heat (scale : HeatScale) (z : ℝ) : ℝ := (scale.value : ℝ) * z ^ 2

noncomputable def floorPower (scale : HeatScale) (a z : ℝ) : ℝ := (scale.value : ℝ) * z * (1 - z) / a

noncomputable def rise (scale : HeatScale) (a z : ℝ) (r : Reading) : ℝ :=
  heat scale z * r.change / denominator a r

def pairResidual (scale : HeatScale) (a z : ℝ) (i j : Reading) : ℝ :=
  ((i.lower : ℝ) - j.upper) * denominator a i * denominator a j -
    heat scale z * ((i.change : ℝ) - j.change)

def floorResidual (scale : HeatScale) (a z : ℝ) (j : Reading) : ℝ :=
  (scale.value : ℝ) * z * denominator a j - heat scale z - a * j.upper * denominator a j

variable {n : ℕ}

def Transcript.Fits (t : Transcript n) (a z b : ℝ) : Prop :=
  floorPower t.scale a z ≤ b ∧ ∀ i,
    ((t.reading i).lowerTag).allows ((t.reading i).lower : ℝ) (b + rise t.scale a z (t.reading i)) ∧
    ((t.reading i).upperTag).allows (b + rise t.scale a z (t.reading i)) ((t.reading i).upper : ℝ)

def Transcript.Projected (t : Transcript n) (a z : ℝ) : Prop :=
  (∀ i j, ((t.reading i).lowerTag.pair (t.reading j).upperTag).allows
    (pairResidual t.scale a z (t.reading i) (t.reading j)) 0) ∧
  ∀ j, (t.reading j).upperTag.allows (floorResidual t.scale a z (t.reading j)) 0

private theorem shift_iff (tag : Endpoints) (x y d : ℝ) :
    tag.allows x (y + d) ↔ tag.allows (x - d) y := by
  cases tag <;> simp only [Endpoints.allows, sub_le_iff_le_add, sub_lt_iff_lt_add]

private theorem upper_shift_iff (tag : Endpoints) (x y d : ℝ) :
    tag.allows (x + d) y ↔ tag.allows x (y - d) := by
  cases tag <;> simp only [Endpoints.allows, le_sub_iff_add_le, lt_sub_iff_add_lt]

private theorem pair_factor {a z : ℝ} (h : Domain a z) (scale : HeatScale) (i j : Reading) :
    (((i.lower : ℝ) - rise scale a z i) - ((j.upper : ℝ) - rise scale a z j)) *
      (denominator a i * denominator a j) = pairResidual scale a z i j := by
  unfold rise pairResidual
  field_simp [(denominator_pos h i).ne', (denominator_pos h j).ne']
  unfold denominator
  ring

private theorem floor_factor {a z : ℝ} (h : Domain a z) (scale : HeatScale) (j : Reading) :
    (floorPower scale a z - ((j.upper : ℝ) - rise scale a z j)) *
      (a * denominator a j) = floorResidual scale a z j := by
  unfold floorPower rise floorResidual
  field_simp [h.positiveCompliance.ne', (denominator_pos h j).ne']
  unfold denominator heat
  ring

/-- Eliminates the common baseline on real directions with independent endpoint tags. -/
theorem Transcript.projected_iff (t : Transcript n) {a z : ℝ} (h : Domain a z) :
    t.Projected a z ↔ ∃ b, t.Fits a z b := by
  let lower (i : Fin (n + 1)) := ((t.reading i).lower : ℝ) - rise t.scale a z (t.reading i)
  let upper (i : Fin (n + 1)) := ((t.reading i).upper : ℝ) - rise t.scale a z (t.reading i)
  have pair {i j : Fin (n + 1)} :
      ((t.reading i).lowerTag.pair (t.reading j).upperTag).allows
        (pairResidual t.scale a z (t.reading i) (t.reading j)) 0 ↔
      ((t.reading i).lowerTag.pair (t.reading j).upperTag).allows (lower i) (upper j) := by
    rw [← pair_factor h]
    exact Endpoints.residual_iff _ (mul_pos (denominator_pos h _) (denominator_pos h _))
  have floor {j : Fin (n + 1)} :
      (t.reading j).upperTag.allows (floorResidual t.scale a z (t.reading j)) 0 ↔
      (t.reading j).upperTag.allows (floorPower t.scale a z) (upper j) := by
    rw [← floor_factor h]
    exact Endpoints.residual_iff _ (mul_pos h.positiveCompliance (denominator_pos h _))
  let shared := Endpoints.exists_between_iff lower upper
    (fun i => (t.reading i).lowerTag) (fun i => (t.reading i).upperTag) (floorPower t.scale a z)
  constructor
  · rintro ⟨pairOK, floorOK⟩
    obtain ⟨b, hb, fit⟩ := shared.mpr ⟨fun i j => pair.mp (pairOK i j), fun j => floor.mp (floorOK j)⟩
    exact ⟨b, hb, fun i => ⟨(shift_iff ..).mpr (fit i).1, (upper_shift_iff ..).mpr (fit i).2⟩⟩
  · rintro ⟨b, hb, fit⟩
    obtain ⟨pairOK, floorOK⟩ := shared.mp
      ⟨b, hb, fun i => ⟨(shift_iff ..).mp (fit i).1, (upper_shift_iff ..).mp (fit i).2⟩⟩
    exact ⟨fun i j => pair.mpr (pairOK i j), fun j => floor.mpr (floorOK j)⟩

private def Reading.ofRational (r : BranchHeatProjection.Reading) : Reading where
  change := r.change
  positiveReplacement := r.allowed
  lower := r.power.lower
  upper := r.power.upper
  lowerTag := r.power.endpoints
  upperTag := r.power.endpoints
  nonempty := by cases h : r.power.endpoints <;> simpa [h, Endpoints.pair] using r.power.ordered

/-- Keep both endpoints' acquisition tag when lifting the existing rational readings. -/
def Transcript.ofRational (scale : HeatScale) (r : BranchHeatProjection.Readings n) : Transcript n where
  scale := scale
  reading i := Reading.ofRational (r.record i)
  baseline := r.baseline
  edited := r.edited

theorem domain_of_rational (point : BranchHeatProjection.Coordinates) : Domain point.compliance point.drop :=
  ⟨by exact_mod_cast point.compliancePositive, by exact_mod_cast point.dropNonnegative,
    by exact_mod_cast point.sumLeOne⟩

theorem heat_of_rational (point : BranchHeatProjection.Coordinates) (scale : HeatScale) :
    heat scale point.drop = (point.heat scale : ℝ) := by
  simp [heat, BranchHeatProjection.Coordinates.heat]

private theorem allows_cast (tag : Endpoints) (lo hi : ℚ) :
    tag.allows (lo : ℝ) (hi : ℝ) ↔ tag.allows lo hi := by
  cases tag <;> simp [Endpoints.allows]

theorem Transcript.ofRational_fits (r : BranchHeatProjection.Readings n) (scale : HeatScale)
    (p : BranchHeatProjection.Coordinates) (b : ℚ) :
    (ofRational scale r).Fits p.compliance p.drop b ↔ r.Compatible scale p b := by
  have floorEq : floorPower scale p.compliance p.drop = (p.powerFloor scale : ℝ) := by
    simp [floorPower, BranchHeatProjection.Coordinates.powerFloor]
  have riseEq (i : Fin (n + 1)) :
      rise scale p.compliance p.drop (Reading.ofRational (r.record i)) =
        (p.rise scale (r.record i) : ℝ) := by
    simp [rise, denominator, Reading.ofRational, heat_of_rational,
      BranchHeatProjection.Coordinates.rise, BranchHeatProjection.Coordinates.denominator]
  simp only [Transcript.Fits, ofRational, floorEq, Rat.cast_le, BranchHeatProjection.Readings.Compatible,
    BranchHeatProjection.PowerBand.Contains]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  rw [riseEq i, ← Rat.cast_add]
  simp only [Reading.ofRational, allows_cast]

/-- Positive weighted strict residuals cannot sum identically to zero on a fit. -/
theorem positive_combination_excludes {I : Type*} [Fintype I] (r w : I → ℝ) (tag : I → Endpoints)
    (nonnegative : ∀ i, 0 ≤ w i) (strict : ∃ j, 0 < w j ∧ tag j = .openInterval)
    (cancel : ∑ i, w i * r i = 0) : ¬ ∀ i, (tag i).allows (r i) 0 := by
  classical
  intro fit
  obtain ⟨j, positive, htag⟩ := strict
  have hneg : r j < 0 := by simpa only [htag, Endpoints.allows] using fit j
  have below := Finset.sum_lt_sum (fun i _ => mul_nonpos_of_nonneg_of_nonpos
    (nonnegative i) (Endpoints.allows_le (fit i)))
    ⟨j, Finset.mem_univ j, mul_neg_of_pos_of_neg positive hneg⟩
  rw [cancel, Finset.sum_const_zero] at below
  exact lt_irrefl _ below

end Max.BranchHeatRealProjection
