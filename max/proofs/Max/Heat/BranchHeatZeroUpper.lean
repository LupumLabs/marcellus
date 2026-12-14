import Max.Heat.BranchHeatRealDecision

/-! A nonpositive upper reading settles the tagged heat query before edit expansion. -/

namespace Max.BranchHeatZeroUpper

open BranchHeatProjection (Endpoints HeatScale)
open BranchHeatRealProjection (Domain Reading Transcript denominator denominator_pos floorPower heat rise)
open BranchHeatRealDecision (Query Limit)

set_option autoImplicit false

variable {n : ℕ}

/-- The endpoint words used by this route. Conductance ratios do not enter replay. -/
structure Band where
  lower : ℚ
  upper : ℚ
  lowerTag : Endpoints
  upperTag : Endpoints

def Band.ofReading (r : Reading) : Band :=
  ⟨r.lower, r.upper, r.lowerTag, r.upperTag⟩

private def compares (tag : Endpoints) (x y : ℚ) : Bool :=
  match tag with
  | .closed => decide (x ≤ y)
  | .openInterval => decide (x < y)

private theorem compares_correct (tag : Endpoints) (x y : ℚ) :
    compares tag x y = true ↔ tag.allows x y := by
  cases tag <;> simp [compares, Endpoints.allows]

def Band.containsZero (band : Band) : Bool :=
  compares band.lowerTag band.lower 0 && compares band.upperTag 0 band.upper

private theorem Band.containsZero_correct (band : Band) :
    band.containsZero = true ↔
      band.lowerTag.allows band.lower 0 ∧ band.upperTag.allows 0 band.upper := by
  simp only [containsZero, Bool.and_eq_true, compares_correct]

private def queryContainsZero (query : Query) : Bool :=
  match query with
  | .commonFit | .atMost _ => true
  | .above _ => false

private theorem queryContainsZero_correct (query : Query) :
    queryContainsZero query = true ↔ query.allows 0 := by
  cases query with
  | commonFit => simp [queryContainsZero, Query.allows]
  | atMost limit => simp [queryContainsZero, Query.allows, limit.nonnegative]
  | above limit =>
    have nonnegative : 0 ≤ (limit.watts : ℝ) := by exact_mod_cast limit.nonnegative
    simp [queryContainsZero, Query.allows, not_lt_of_ge nonnegative]

-- The flags summarize the visited prefix, with the query seeding `zeroAdmitted`.
private def scan {k : ℕ} (bands : Fin k → Band) (index : ℕ)
    (seenUpper zeroAdmitted : Bool) : Option Bool :=
  if seenUpper && !zeroAdmitted then some false
  else if h : index < k then
    let band := bands ⟨index, h⟩
    scan bands (index + 1) (seenUpper || decide (band.upper ≤ 0))
      (zeroAdmitted && band.containsZero)
  else if seenUpper then some zeroAdmitted else none
termination_by k - index
decreasing_by omega

/-- A successful route returns the exact fit decision. The general route is
needed whenever every upper bound is positive. -/
def replay {k : ℕ} (bands : Fin k → Band) (query : Query) : Option Bool :=
  scan bands 0 false (queryContainsZero query)

private theorem scan_correct {k : ℕ} (bands : Fin k → Band) (index : ℕ)
    (seenUpper zeroAdmitted : Bool) :
    scan bands index seenUpper zeroAdmitted =
      if seenUpper = true ∨ ∃ i : Fin k, index ≤ i.val ∧ (bands i).upper ≤ 0 then
        some (decide (zeroAdmitted = true ∧
          ∀ i : Fin k, index ≤ i.val → (bands i).containsZero = true))
      else none := by
  rw [scan]
  split
  · cases seenUpper <;> cases zeroAdmitted <;> simp_all
  · split
    · rename_i inRange
      rw [scan_correct]
      have atOrAfter (i : Fin k) :
          index ≤ i.val ↔ i = ⟨index, inRange⟩ ∨ index + 1 ≤ i.val := by
        constructor
        · intro inSuffix
          by_cases atIndex : i.val = index
          · exact Or.inl (Fin.ext atIndex)
          · exact Or.inr (by omega)
        · rintro (rfl | later)
          · exact le_rfl
          · omega
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, atOrAfter,
        or_and_right, exists_or, exists_eq_left, or_imp, forall_and, forall_eq, or_assoc, and_assoc]
    · rename_i finished
      have before (i : Fin k) : ¬ index ≤ i.val :=
        Nat.not_le_of_lt (i.isLt.trans_le (Nat.le_of_not_gt finished))
      cases seenUpper <;> cases zeroAdmitted <;> simp [before]
termination_by k - index
decreasing_by omega

private theorem replay_correct {k : ℕ} (bands : Fin k → Band) (query : Query) :
    replay bands query =
      if ∃ i, (bands i).upper ≤ 0 then
        some (decide (queryContainsZero query = true ∧ ∀ i, (bands i).containsZero = true))
      else none := by
  simpa [replay] using scan_correct bands 0 false (queryContainsZero query)

private theorem floor_add_rise (scale : HeatScale) {a z : ℝ} (h : Domain a z) (r : Reading) :
    floorPower scale a z + rise scale a z r =
      (scale.value : ℝ) * z * (denominator a r - z) / (a * denominator a r) := by
  unfold floorPower rise heat
  field_simp [h.positiveCompliance.ne', (denominator_pos h r).ne']
  unfold denominator
  ring

private theorem strict_margin {a z : ℝ} (h : Domain a z) (r : Reading) :
    0 < denominator a r - z := by
  have edit : (-1 : ℝ) < r.change := by exact_mod_cast r.positiveReplacement
  have gap := mul_pos h.positiveCompliance (show 0 < 1 + (r.change : ℝ) by linarith)
  unfold denominator
  nlinarith only [h.cap, gap]

private theorem min_reading_pos (scale : HeatScale) {a z : ℝ}
    (h : Domain a z) (hz : 0 < z) (r : Reading) :
    0 < floorPower scale a z + rise scale a z r := by
  have sc : 0 < (scale.value : ℝ) := by exact_mod_cast scale.positive
  rw [floor_add_rise scale h r]
  exact div_pos (mul_pos (mul_pos sc hz) (strict_margin h r))
    (mul_pos h.positiveCompliance (denominator_pos h r))

private theorem fit_at_zero (t : Transcript n) :
    t.Fits 1 0 0 ↔ ∀ i, (Band.ofReading (t.reading i)).containsZero = true := by
  simp only [Transcript.Fits, floorPower, rise, heat, mul_zero, zero_mul, zero_div, zero_add, le_refl,
    true_and, Band.containsZero_correct, Band.ofReading]
  apply forall_congr'
  intro i
  cases (t.reading i).lowerTag <;> cases (t.reading i).upperTag <;>
    simp [Endpoints.allows]

/-- Even when the qualifying upper bound is open or negative, every surviving
fit has zero drop and zero baseline. -/
theorem forces_zero {t : Transcript n} {a z b : ℝ} (dom : Domain a z)
    (fit : t.Fits a z b) (i : Fin (n + 1)) (upper : (t.reading i).upper ≤ 0) :
    z = 0 ∧ b = 0 := by
  have cap : (b + rise t.scale a z (t.reading i)) ≤ 0 :=
    (Endpoints.allows_le (fit.2 i).2).trans (by exact_mod_cast upper)
  have z0 : z = 0 := by
    by_contra hz
    have pos := min_reading_pos t.scale dom
      (lt_of_le_of_ne dom.nonnegativeDrop (Ne.symm hz)) (t.reading i)
    linarith only [pos, fit.1, cap]
  subst z
  have nonnegative : 0 ≤ b := by simpa [floorPower] using fit.1
  have nonpositive : b ≤ 0 := by simpa [rise, heat] using cap
  exact ⟨rfl, le_antisymm nonpositive nonnegative⟩

private theorem verdict_iff {t : Transcript n} (query : Query) (i : Fin (n + 1))
    (upper : (t.reading i).upper ≤ 0) :
    (∃ a z b, Domain a z ∧ t.Fits a z b ∧ query.allows (heat t.scale z)) ↔
      (∀ j, (Band.ofReading (t.reading j)).containsZero = true) ∧
        queryContainsZero query = true := by
  constructor
  · rintro ⟨a, z, b, dom, fit, queryOK⟩
    obtain ⟨rfl, rfl⟩ := forces_zero dom fit i upper
    have fit' : t.Fits 1 0 0 := by simpa [Transcript.Fits, floorPower, rise, heat] using fit
    refine ⟨(fit_at_zero t).mp fit', (queryContainsZero_correct _).mpr ?_⟩
    simpa [heat] using queryOK
  · intro accepted
    refine ⟨1, 0, 0, ⟨by norm_num, le_rfl, by norm_num⟩, (fit_at_zero t).mpr accepted.1, ?_⟩
    simpa [heat] using (queryContainsZero_correct _).mp accepted.2

/-- The endpoint-only replay is exact for every admitted experiment with the
same endpoints. The caller still supplies the physical experiment binding. -/
theorem replay_sound {t : Transcript n} (query : Query) {answer : Bool}
    (run : replay (Band.ofReading ∘ t.reading) query = some answer) :
    answer = true ↔ ∃ a z b, Domain a z ∧ t.Fits a z b ∧ query.allows (heat t.scale z) := by
  rw [replay_correct] at run
  split at run
  · rename_i present
    obtain ⟨i, upper⟩ := present
    rw [verdict_iff query i upper]
    simp only [← Option.some.inj run, decide_eq_true_eq, Function.comp_apply, and_comm]
  · simp at run

/-- A missing route indicates that no inspected upper endpoint is nonpositive. -/
theorem replay_declines {k : ℕ} (bands : Fin k → Band) (query : Query) :
    replay bands query = none ↔ ∀ i, 0 < (bands i).upper := by
  simp [replay_correct, ite_eq_right_iff, not_exists, not_le]

section Controls

private def closedZero (_ : Fin 1) : Band := ⟨-1, 0, .openInterval, .closed⟩
private def openZero (_ : Fin 1) : Band := ⟨-1, 0, .closed, .openInterval⟩
private def conflicting (i : Fin 2) : Band :=
  if i = 0 then ⟨-1, 0, .closed, .closed⟩ else ⟨0, 1, .openInterval, .closed⟩
private def negativeUpper (_ : Fin 1) : Band := ⟨-2, -1, .closed, .closed⟩
private def positiveUpper (_ : Fin 1) : Band := ⟨-1, 1, .closed, .closed⟩
private def zeroLimit : Limit := ⟨0, le_rfl⟩

theorem closed_zero_contact :
    replay closedZero .commonFit = some true ∧
    replay closedZero (.atMost zeroLimit) = some true ∧
    replay closedZero (.above zeroLimit) = some false := by decide +kernel

theorem strict_zero_contact : replay openZero .commonFit = some false := by decide +kernel

theorem other_lower_tag_excludes : replay conflicting .commonFit = some false := by decide +kernel

theorem negative_upper_excludes : replay negativeUpper .commonFit = some false := by decide +kernel

theorem positive_upper_declines : replay positiveUpper .commonFit = none := by decide +kernel

theorem excluded_zero_without_upper_declines :
    replay positiveUpper (.above zeroLimit) = none := by decide +kernel

private def negativeFirst (i : Fin 1_000_000_000) : Band :=
  if i.val = 0 then ⟨-2, -1, .closed, .closed⟩ else ⟨-1, 1, .closed, .closed⟩

set_option maxHeartbeats 5000 in
theorem decisive_prefix_over_huge_suffix :
    replay negativeFirst .commonFit = some false := by decide +kernel

end Controls

end Max.BranchHeatZeroUpper
