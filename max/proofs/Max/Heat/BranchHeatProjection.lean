import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact quadratic projection for shared-baseline branch heat

After admission, all readings constrain a single baseline. Eliminate it
without introducing a division by an observed power difference. An open
endpoint is information supplied by the acquisition contract.
-/

namespace Max.BranchHeatProjection

set_option autoImplicit false

inductive Endpoints
  | closed
  | openInterval
  deriving DecidableEq

def Endpoints.allows {K : Type*} [LinearOrder K] (endpoints : Endpoints) (a b : K) : Prop :=
  match endpoints with
  | .closed => a ≤ b
  | .openInterval => a < b

def Endpoints.pair (left right : Endpoints) : Endpoints :=
  match left, right with
  | .closed, .closed => .closed
  | _, _ => .openInterval

theorem Endpoints.allows_le {K : Type*} [LinearOrder K] {endpoints : Endpoints} {a b : K}
    (h : endpoints.allows a b) : a ≤ b := by
  cases endpoints
  · exact h
  · exact (show a < b from h).le

theorem Endpoints.allows_of_lt {K : Type*} [LinearOrder K] (endpoints : Endpoints) {a b : K}
    (h : a < b) :
    endpoints.allows a b := by
  cases endpoints
  · exact h.le
  · exact h

private theorem Endpoints.pair_of_between {K : Type*} [LinearOrder K] {l r : Endpoints} {a b c : K}
    (lo : l.allows a b) (hi : r.allows b c) : (l.pair r).allows a c := by
  cases l <;> cases r <;> simp only [allows, pair] at *
  · exact lo.trans hi
  · exact lo.trans_lt hi
  · exact lo.trans_le hi
  · exact lo.trans hi

private theorem Endpoints.pair_left {K : Type*} [LinearOrder K] {l r : Endpoints} {a b : K}
    (h : (l.pair r).allows a b) : l.allows a b := by
  cases l <;> cases r <;> simp only [allows, pair] at *
  · exact h
  · exact h.le
  · exact h
  · exact h

private theorem Endpoints.pair_right {K : Type*} [LinearOrder K] {l r : Endpoints} {a b : K}
    (h : (l.pair r).allows a b) : r.allows a b := by
  cases l <;> cases r <;> simp only [allows, pair] at *
  · exact h
  · exact h
  · exact h.le
  · exact h

/-- A shared baseline exists if every lower bound fits every upper bound. -/
theorem Endpoints.exists_between_iff {K I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype I] [Nonempty I] (lower upper : I → K) (lo hi : I → Endpoints) (floor : K) :
    (∃ b, floor ≤ b ∧ ∀ i, (lo i).allows (lower i) b ∧ (hi i).allows b (upper i)) ↔
      (∀ i j, ((lo i).pair (hi j)).allows (lower i) (upper j)) ∧
        (∀ j, (hi j).allows floor (upper j)) := by
  constructor
  · rintro ⟨b, floorLe, fits⟩
    exact ⟨fun i j => pair_of_between (fits i).1 (fits j).2,
      fun j => pair_right (pair_of_between (l := .closed) floorLe (fits j).2)⟩
  · rintro ⟨pairOK, floorOK⟩
    let lowers := Finset.univ.image lower
    let uppers := Finset.univ.image upper
    have lowerNonempty : lowers.Nonempty := Finset.univ_nonempty.image _
    have upperNonempty : uppers.Nonempty := Finset.univ_nonempty.image _
    obtain ⟨first, _, atMax⟩ := Finset.mem_image.mp (lowers.max'_mem lowerNonempty)
    obtain ⟨last, _, atMin⟩ := Finset.mem_image.mp (uppers.min'_mem upperNonempty)
    let bottom := max floor (lower first)
    have gap : bottom ≤ upper last :=
      max_le (allows_le (floorOK last)) (allows_le (pairOK first last))
    rcases gap.lt_or_eq with separates | touches
    · let b := (bottom + upper last) / 2
      have above : bottom < b := by dsimp [b]; linarith only [separates]
      have below : b < upper last := by dsimp [b]; linarith only [separates]
      refine ⟨b, (le_max_left _ _).trans above.le, fun i => ?_⟩
      have loLe : lower i ≤ lower first := atMax ▸
        lowers.le_max' _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hiLe : upper last ≤ upper i := atMin ▸
        uppers.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      exact ⟨allows_of_lt _ (loLe.trans_lt ((le_max_right _ _).trans_lt above)),
        allows_of_lt _ (below.trans_le hiLe)⟩
    · refine ⟨upper last, (le_max_left _ _).trans gap, fun i => ⟨pair_left (pairOK i last), ?_⟩⟩
      rw [← touches]
      rcases le_total floor (lower first) with h | h
      · rw [show bottom = lower first from max_eq_right h]
        exact pair_right (pairOK first i)
      · rw [show bottom = floor from max_eq_left h]
        exact floorOK i

/-- A singleton is closed. Certification of tight binary64 endpoints belongs to acquisition. -/
structure PowerBand where
  lower : ℚ
  upper : ℚ
  endpoints : Endpoints
  ordered : endpoints.allows lower upper

def PowerBand.Contains (band : PowerBand) (value : ℚ) : Prop :=
  band.endpoints.allows band.lower value ∧ band.endpoints.allows value band.upper

structure Reading where
  change : ℚ
  allowed : -1 < change
  power : PowerBand

/-- The baseline is the sole zero change. Negative changes here are mathematical data. -/
structure Readings (probes : ℕ) where
  record : Fin (probes + 1) → Reading
  baseline : (record 0).change = 0
  edited : ∀ i : Fin probes, (record i.succ).change ≠ 0

/-- The original conductance times the square of the prescribed voltage span. -/
structure HeatScale where
  value : ℚ
  positive : 0 < value

/-- The strict physical domain for normalized compliance and absolute marked drop. -/
structure Coordinates where
  compliance : ℚ
  drop : ℚ
  compliancePositive : 0 < compliance
  dropNonnegative : 0 ≤ drop
  sumLeOne : compliance + drop ≤ 1

theorem Coordinates.compliance_le_one (point : Coordinates) : point.compliance ≤ 1 := by
  linarith only [point.dropNonnegative, point.sumLeOne]

def Coordinates.heat (point : Coordinates) (scale : HeatScale) : ℚ :=
  scale.value * point.drop ^ 2

def Coordinates.powerFloor (point : Coordinates) (scale : HeatScale) : ℚ :=
  scale.value * point.drop * (1 - point.drop) / point.compliance

def Coordinates.denominator (point : Coordinates) (reading : Reading) : ℚ :=
  1 + point.compliance * reading.change

theorem Coordinates.denominator_pos (point : Coordinates) (reading : Reading) :
    0 < point.denominator reading := by
  unfold Coordinates.denominator
  rcases le_total 0 reading.change with positive | negative
  · have := mul_nonneg point.compliancePositive.le positive
    linarith
  · have := mul_le_mul_of_nonpos_right point.compliance_le_one negative
    linarith only [reading.allowed, this]

def Coordinates.rise (point : Coordinates) (scale : HeatScale) (reading : Reading) : ℚ :=
  point.heat scale * reading.change / point.denominator reading

private def lowerAt (point : Coordinates) (scale : HeatScale) (reading : Reading) : ℚ :=
  reading.power.lower - point.rise scale reading

private def upperAt (point : Coordinates) (scale : HeatScale) (reading : Reading) : ℚ :=
  reading.power.upper - point.rise scale reading

def pairResidual (point : Coordinates) (scale : HeatScale) (i j : Reading) : ℚ :=
  (i.power.lower - j.power.upper) * point.denominator i * point.denominator j -
    point.heat scale * (i.change - j.change)

def floorResidual (point : Coordinates) (scale : HeatScale) (j : Reading) : ℚ :=
  scale.value * point.drop * point.denominator j - point.heat scale -
    point.compliance * j.power.upper * point.denominator j

variable {n : ℕ}

def Readings.Compatible (readings : Readings n) (scale : HeatScale) (point : Coordinates)
    (baselinePower : ℚ) : Prop :=
  point.powerFloor scale ≤ baselinePower ∧
  ∀ i, (readings.record i).power.Contains (baselinePower + point.rise scale (readings.record i))

def Readings.Projected (readings : Readings n) (scale : HeatScale) (point : Coordinates) : Prop :=
  (∀ i j, ((readings.record i).power.endpoints.pair (readings.record j).power.endpoints).allows
    (pairResidual point scale (readings.record i) (readings.record j)) 0) ∧
  ∀ j, (readings.record j).power.endpoints.allows (floorResidual point scale (readings.record j)) 0

private theorem contains_iff {point : Coordinates} {scale : HeatScale} {reading : Reading} {b : ℚ} :
    reading.power.Contains (b + point.rise scale reading) ↔
      reading.power.endpoints.allows (lowerAt point scale reading) b ∧
      reading.power.endpoints.allows b (upperAt point scale reading) := by
  cases kind : reading.power.endpoints <;>
    simp only [PowerBand.Contains, kind, Endpoints.allows, lowerAt, upperAt]
  · exact ⟨fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩,
      fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩⟩
  · exact ⟨fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩,
      fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩⟩

theorem Endpoints.residual_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (kind : Endpoints) {a b factor : K} (positive : 0 < factor) :
    kind.allows ((a - b) * factor) 0 ↔ kind.allows a b := by
  cases kind
  · change (a - b) * factor ≤ 0 ↔ a ≤ b
    simpa only [zero_mul, sub_nonpos] using
      (mul_le_mul_iff_left₀ (b := a - b) (c := 0) positive)
  · change (a - b) * factor < 0 ↔ a < b
    simpa only [zero_mul, sub_neg] using
      (mul_lt_mul_iff_left₀ (b := a - b) (c := 0) positive)

private theorem pair_factor (point : Coordinates) (scale : HeatScale) (i j : Reading) :
    (lowerAt point scale i - upperAt point scale j) *
      (point.denominator i * point.denominator j) = pairResidual point scale i j := by
  have iPos := point.denominator_pos i
  have jPos := point.denominator_pos j
  simp only [lowerAt, upperAt, Coordinates.rise, pairResidual]
  field_simp [iPos.ne', jPos.ne']
  unfold Coordinates.denominator
  ring

private theorem floor_factor (point : Coordinates) (scale : HeatScale) (j : Reading) :
    (point.powerFloor scale - upperAt point scale j) *
      (point.compliance * point.denominator j) = floorResidual point scale j := by
  have pos := point.denominator_pos j
  simp only [upperAt, Coordinates.rise, Coordinates.powerFloor, floorResidual]
  field_simp [point.compliancePositive.ne', pos.ne']
  unfold Coordinates.denominator Coordinates.heat
  ring

/-- The two-variable conics exactly eliminate the shared baseline over the rationals. -/
theorem Readings.projected_iff (readings : Readings n) (scale : HeatScale) (point : Coordinates) :
    readings.Projected scale point ↔ ∃ b, readings.Compatible scale point b := by
  have pair {i j : Fin (n + 1)} :
      ((readings.record i).power.endpoints.pair (readings.record j).power.endpoints).allows
        (pairResidual point scale (readings.record i) (readings.record j)) 0 ↔
      ((readings.record i).power.endpoints.pair (readings.record j).power.endpoints).allows
        (lowerAt point scale (readings.record i)) (upperAt point scale (readings.record j)) := by
    rw [← pair_factor]
    exact Endpoints.residual_iff _ (mul_pos (point.denominator_pos _) (point.denominator_pos _))
  have floor {j : Fin (n + 1)} :
      (readings.record j).power.endpoints.allows (floorResidual point scale (readings.record j)) 0 ↔
      (readings.record j).power.endpoints.allows (point.powerFloor scale)
        (upperAt point scale (readings.record j)) := by
    rw [← floor_factor]
    exact Endpoints.residual_iff _ (mul_pos point.compliancePositive (point.denominator_pos _))
  let row := readings.record
  let existsBaseline := Endpoints.exists_between_iff
    (fun i => lowerAt point scale (row i)) (fun i => upperAt point scale (row i))
    (fun i => (row i).power.endpoints) (fun i => (row i).power.endpoints) (point.powerFloor scale)
  constructor
  · intro ⟨pairOK, floorOK⟩
    obtain ⟨b, bFloor, h⟩ := existsBaseline.mpr
      ⟨fun i j => pair.mp (pairOK i j), fun j => floor.mp (floorOK j)⟩
    exact ⟨b, bFloor, fun i => contains_iff.mpr (h i)⟩
  · rintro ⟨b, floorLe, fits⟩
    obtain ⟨hPair, hFloor⟩ := existsBaseline.mp ⟨b, floorLe, fun i => contains_iff.mp (fits i)⟩
    exact ⟨fun i j => pair.mpr (hPair i j), fun j => floor.mpr (hFloor j)⟩

/-- A cutoff combines the increasing probe-gap bound and the decreasing physical cap. -/
def Readings.heatUpperAtCut (readings : Readings n) (scale : HeatScale)
    (i j : Fin (n + 1)) (cut : ℚ) : ℚ :=
  let first := readings.record i
  let second := readings.record j
  max ((second.power.upper - first.power.lower) * (1 + cut * first.change) *
    (1 + cut * second.change) / (second.change - first.change)) (scale.value * (1 - cut) ^ 2)

theorem Readings.heat_le_cut {readings : Readings n} {scale : HeatScale}
    {point : Coordinates} (fits : readings.Projected scale point)
    {i j : Fin (n + 1)} {cut : ℚ}
    (nonnegative : 0 ≤ (readings.record i).change)
    (ordered : (readings.record i).change < (readings.record j).change)
    (gap : (readings.record i).power.lower ≤ (readings.record j).power.upper) :
    point.heat scale ≤ readings.heatUpperAtCut scale i j cut := by
  let first := readings.record i
  let second := readings.record j
  rcases le_total point.compliance cut with low | high
  · have firstLe : point.denominator first ≤ 1 + cut * first.change :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right low nonnegative)
    have secondLe : point.denominator second ≤ 1 + cut * second.change :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right low (nonnegative.trans ordered.le))
    have residual := Endpoints.allows_le (fits.1 i j)
    change (first.power.lower - second.power.upper) * point.denominator first *
      point.denominator second - point.heat scale * (first.change - second.change) ≤ 0 at residual
    have gapBound : point.heat scale * (second.change - first.change) ≤
        (second.power.upper - first.power.lower) * point.denominator first * point.denominator second :=
      by linarith only [residual]
    have firstScaled := mul_le_mul_of_nonneg_left firstLe (sub_nonneg.mpr gap)
    apply le_trans _ (le_max_left _ _)
    apply (le_div_iff₀ (sub_pos.mpr ordered)).mpr
    exact gapBound.trans (mul_le_mul firstScaled secondLe (point.denominator_pos second).le
      (mul_nonneg (sub_nonneg.mpr gap) ((point.denominator_pos first).le.trans firstLe)))
  · have dropLe : point.drop ≤ 1 - cut := by linarith only [point.sumLeOne, high]
    exact (mul_le_mul_of_nonneg_left
      (by simpa only [pow_two] using mul_self_le_mul_self point.dropNonnegative dropLe)
      scale.positive.le).trans (le_max_right _ _)

/-- Verify a two-piece threshold certificate using only ordered products. -/
def Readings.checkCut (readings : Readings n) (scale : HeatScale)
    (i j : Fin (n + 1)) (cut limit : ℚ) : Bool :=
  let first := readings.record i
  let second := readings.record j
  decide (0 ≤ cut ∧ cut ≤ 1 ∧ 0 ≤ limit ∧
    0 ≤ first.change ∧ first.change < second.change ∧ first.power.lower ≤ second.power.upper ∧
    (second.power.upper - first.power.lower) * (1 + cut * first.change) * (1 + cut * second.change) ≤
      limit * (second.change - first.change) ∧ scale.value * (1 - cut) ^ 2 ≤ limit)

theorem Readings.checkCut_sound {readings : Readings n} {scale : HeatScale}
    {point : Coordinates} {i j : Fin (n + 1)} {cut limit : ℚ}
    (checked : readings.checkCut scale i j cut limit = true)
    (projected : readings.Projected scale point) : point.heat scale ≤ limit := by
  simp only [Readings.checkCut, decide_eq_true_eq] at checked
  obtain ⟨_, _, _, nonnegative, ordered, gap, cross, physical⟩ := checked
  refine (Readings.heat_le_cut projected (cut := cut) nonnegative ordered gap).trans ?_
  unfold Readings.heatUpperAtCut
  exact max_le ((div_le_iff₀ (sub_pos.mpr ordered)).mpr cross) physical

end Max.BranchHeatProjection

/-- info: 'Max.BranchHeatProjection.Readings.projected_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProjection.Readings.projected_iff

/-- info: 'Max.BranchHeatProjection.Readings.checkCut_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProjection.Readings.checkCut_sound
