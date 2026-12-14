import Max.Heat.EnclosureArithmetic
import Max.Heat.HeatFold

/-! A marked branch's baseline heat from three certified total watt intervals.
The endpoint traces use the captured additions, products, and quotients.
The response law relates the three solves to one physical circuit. -/

namespace Max.BranchHeatProbeInterval

open Aeneas Aeneas.Std Result Max.CompactBinary64 Max.RootOrder
open Max.EnclosureArithmetic (Contains RoundsCorrectly wordValue_opposite)
open MaxEnclosureArithmeticSource (FloatOps)
open MaxEnclosureArithmeticSource.heat.enclosure (Bounds product_bounds quotient_bounds)

set_option autoImplicit false

/-- The total power changes share the same response and baseline branch level. -/
structure Response (g₀ g₁ g₂ P₀ P₁ P₂ rho U : ℝ) : Prop where
  rhoNonneg : 0 ≤ rho
  levelNonneg : 0 ≤ U
  first : P₁ - P₀ = (g₁ - g₀) * U / (1 + (g₁ - g₀) * rho)
  second : P₂ - P₀ = (g₂ - g₀) * U / (1 + (g₂ - g₀) * rho)

private theorem response_den_pos {t rho : ℝ} (ht : 0 < t) (hρ : 0 ≤ rho) :
    0 < 1 + t * rho := by positivity

variable {g₀ g₁ g₂ P₀ P₁ P₂ rho U : ℝ}

/-- The direct difference cancels the common baseline. -/
theorem Response.direct_difference (model : Response g₀ g₁ g₂ P₀ P₁ P₂ rho U)
    (order₁ : g₀ < g₁) (order₂ : g₁ < g₂) :
    P₂ - P₁ = (g₂ - g₁) * U / ((1 + (g₁ - g₀) * rho) * (1 + (g₂ - g₀) * rho)) := by
  have positive₁ := response_den_pos (sub_pos.mpr order₁) model.rhoNonneg
  have positive₂ := response_den_pos (sub_pos.mpr (order₁.trans order₂)) model.rhoNonneg
  calc
    P₂ - P₁ = (P₂ - P₀) - (P₁ - P₀) := by ring
    _ = _ := by
      rw [model.first, model.second, div_sub_div _ _ positive₂.ne' positive₁.ne',
        mul_comm (1 + (g₂ - g₀) * rho) (1 + (g₁ - g₀) * rho)]
      congr 1
      ring

private theorem Response.equal_of_zero (model : Response g₀ g₁ g₂ P₀ P₁ P₂ rho U)
    (zero : U = 0) : P₀ = P₁ ∧ P₁ = P₂ := by
  have first : P₁ = P₀ := sub_eq_zero.mp (by simpa [zero] using model.first)
  have second : P₂ = P₀ := sub_eq_zero.mp (by simpa [zero] using model.second)
  exact ⟨first.symm, first.trans second.symm⟩

private theorem Response.strict (model : Response g₀ g₁ g₂ P₀ P₁ P₂ rho U)
    (order₁ : g₀ < g₁) (order₂ : g₁ < g₂) (level : 0 < U) : P₀ < P₁ ∧ P₁ < P₂ := by
  have positive₁ := response_den_pos (sub_pos.mpr order₁) model.rhoNonneg
  have positive₂ := response_den_pos (sub_pos.mpr (order₁.trans order₂)) model.rhoNonneg
  constructor <;> apply sub_pos.mp
  · rw [model.first]
    exact div_pos (mul_pos (sub_pos.mpr order₁) level) positive₁
  · rw [model.direct_difference order₁ order₂]
    exact div_pos (mul_pos (sub_pos.mpr order₂) level) (mul_pos positive₁ positive₂)

theorem Response.order (model : Response g₀ g₁ g₂ P₀ P₁ P₂ rho U)
    (order₁ : g₀ < g₁) (order₂ : g₁ < g₂) : P₀ ≤ P₁ ∧ P₁ ≤ P₂ := by
  rcases eq_or_lt_of_le model.levelNonneg with zero | positive
  · obtain ⟨first, second⟩ := model.equal_of_zero zero.symm
    exact ⟨first.le, second.le⟩
  · obtain ⟨first, second⟩ := model.strict order₁ order₂ positive
    exact ⟨first.le, second.le⟩

/-- The factorization used by the interval arithmetic, with positive direct difference. -/
theorem Response.heat_formula (model : Response g₀ g₁ g₂ P₀ P₁ P₂ rho U)
    (order₁ : g₀ < g₁) (order₂ : g₁ < g₂) (apart : P₁ < P₂) :
    (g₀ / (g₁ - g₀) * ((g₂ - g₁) / (g₂ - g₀))) * (P₁ - P₀) * ((P₂ - P₀) / (P₂ - P₁)) =
      g₀ * U := by
  have positive₁ := response_den_pos (sub_pos.mpr order₁) model.rhoNonneg
  have positive₂ := response_den_pos (sub_pos.mpr (order₁.trans order₂)) model.rhoNonneg
  have nonzero : U ≠ 0 := fun zero => apart.ne (model.equal_of_zero zero).2
  rw [model.first, model.second, model.direct_difference order₁ order₂]
  field_simp [sub_ne_zero.mpr order₁.ne', sub_ne_zero.mpr order₂.ne',
    sub_ne_zero.mpr (order₁.trans order₂).ne', positive₁.ne', positive₂.ne', nonzero]

def StrictReverse (base first second : Bounds) : Prop :=
  wordValue first.upper < wordValue base.lower ∨
  wordValue second.upper < wordValue first.lower ∨
  wordValue second.upper < wordValue base.lower

def ReverseTouch (base first second : Bounds) : Prop :=
  wordValue first.upper = wordValue base.lower ∨
  wordValue second.upper = wordValue first.lower ∨
  wordValue second.upper = wordValue base.lower

def CommonIntersection (base first second : Bounds) : Prop :=
  max (max (wordValue base.lower) (wordValue first.lower)) (wordValue second.lower) ≤
    min (min (wordValue base.upper) (wordValue first.upper)) (wordValue second.upper)

def Separated (first second : Bounds) : Prop := wordValue first.upper < wordValue second.lower

variable {p₀ p₁ p₂ : Bounds}

theorem no_strict_reverse (model : Response g₀ g₁ g₂ P₀ P₁ P₂ rho U)
    (order₁ : g₀ < g₁) (order₂ : g₁ < g₂)
    (base : Contains p₀ P₀) (first : Contains p₁ P₁) (second : Contains p₂ P₂) :
    ¬ StrictReverse p₀ p₁ p₂ := by
  obtain ⟨before₁, before₂⟩ := model.order order₁ order₂
  rintro (reverse | reverse | reverse)
  · exact (base.lower_le.trans (before₁.trans first.le_upper)).not_gt reverse
  · exact (first.lower_le.trans (before₂.trans second.le_upper)).not_gt reverse
  · exact (base.lower_le.trans ((before₁.trans before₂).trans second.le_upper)).not_gt reverse

/-- Any reverse endpoint equality forces all three physical totals to coincide.
Their common value then belongs to the intersection of the stored intervals. -/
theorem reverse_touch_sound (model : Response g₀ g₁ g₂ P₀ P₁ P₂ rho U)
    (order₁ : g₀ < g₁) (order₂ : g₁ < g₂)
    (base : Contains p₀ P₀) (first : Contains p₁ P₁) (second : Contains p₂ P₂)
    (touch : ReverseTouch p₀ p₁ p₂) : U = 0 ∧ CommonIntersection p₀ p₁ p₂ := by
  have zero : U = 0 := by
    by_contra nonzero
    obtain ⟨before₁, before₂⟩ := model.strict order₁ order₂
      (lt_of_le_of_ne model.levelNonneg (fun equal => nonzero equal.symm))
    rcases touch with equal | equal | equal
    · exact before₁.not_ge (first.le_upper.trans (equal.le.trans base.lower_le))
    · exact before₂.not_ge (second.le_upper.trans (equal.le.trans first.lower_le))
    · exact (before₁.trans before₂).not_ge (second.le_upper.trans (equal.le.trans base.lower_le))
  obtain ⟨equal₁, equal₂⟩ := model.equal_of_zero zero
  rw [← equal₂, ← equal₁] at second
  rw [← equal₁] at first
  exact ⟨zero, (max_le (max_le base.lower_le first.lower_le) second.lower_le).trans
    (le_min (le_min base.le_upper first.le_upper) second.le_upper)⟩

theorem separated_sound (first : Contains p₁ P₁) (second : Contains p₂ P₂)
    (apart : Separated p₁ p₂) : P₁ < P₂ :=
  first.le_upper.trans_lt (apart.trans_le second.lower_le)

def point (word : U64) : Bounds := ⟨word, word⟩

private theorem point_sound {word : U64} (finite : FiniteWord word) :
    Contains (point word) (wordValue word) := ⟨finite, finite, le_rfl, le_rfl⟩

private def differenceWords (left right : U64) : Slice U64 :=
  (Array.make 2#usize [left, opposite right]).to_slice

private abbrev addBounds := MaxHeatEnclosureSource.heat.enclosure.add_bounds

def DifferenceTrace (available : Max.HeatFold.Allocation) (left right out : Bounds) : Prop :=
  ∃ lo hi,
    addBounds available (differenceWords left.lower right.upper) none = ok (.Ok lo) ∧
    addBounds available (differenceWords left.upper right.lower) none = ok (.Ok hi) ∧
    out = ⟨lo.lower, hi.upper⟩

private theorem subtraction_sound {available : Max.HeatFold.Allocation} {a b : U64} {out : Bounds}
    (ran : addBounds available (differenceWords a b) none = ok (.Ok out)) :
    Contains out (wordValue a - wordValue b) := by
  have bound := Max.HeatFold.add_bounds_sound ran
  change Contains out (wordValue a + (wordValue (opposite b) + 0)) at bound
  simpa only [add_zero, wordValue_opposite, sub_eq_add_neg] using bound

theorem DifferenceTrace.sound {available : Max.HeatFold.Allocation} {left right out : Bounds}
    {x y : ℝ} (trace : DifferenceTrace available left right out)
    (bound₁ : Contains left x) (bound₂ : Contains right y) : Contains out (x - y) := by
  obtain ⟨lo, hi, ran₁, ran₂, rfl⟩ := trace
  have lower := subtraction_sound ran₁
  have upper := subtraction_sound ran₂
  exact ⟨lower.lowerFinite, upper.upperFinite,
    lower.lower_le.trans (sub_le_sub bound₁.lower_le bound₂.le_upper),
    (sub_le_sub bound₁.le_upper bound₂.lower_le).trans upper.le_upper⟩

/-- The lower endpoint is clipped to zero. Decoded equality allows either sign of zero. -/
structure ClipTrace (raw out : Bounds) : Prop where
  lowerFinite : FiniteWord out.lower
  lowerValue : wordValue out.lower = max (wordValue raw.lower) 0
  upperSame : out.upper = raw.upper

theorem ClipTrace.sound {raw out : Bounds} {x : ℝ} (trace : ClipTrace raw out)
    (bound : Contains raw x) (nonnegative : 0 ≤ x) : Contains out x :=
  ⟨trace.lowerFinite, trace.upperSame.symm ▸ bound.upperFinite,
    trace.lowerValue.symm ▸ max_le bound.lower_le nonnegative, trace.upperSame.symm ▸ bound.le_upper⟩

def ProductTrace (float : FloatOps) (left right out : Bounds) : Prop :=
  0 ≤ wordValue left.lower ∧ 0 ≤ wordValue right.lower ∧ ∃ lo hi,
    product_bounds float left.lower right.lower = ok (some lo) ∧
    product_bounds float left.upper right.upper = ok (some hi) ∧
    out = ⟨lo.lower, hi.upper⟩

theorem ProductTrace.sound {float : FloatOps} {left right out : Bounds} {x y : ℝ}
    (trace : ProductTrace float left right out) (correct : RoundsCorrectly float)
    (bound₁ : Contains left x) (bound₂ : Contains right y) : Contains out (x * y) := by
  obtain ⟨nonneg₁, nonneg₂, lo, hi, ran₁, ran₂, rfl⟩ := trace
  have lower := Max.EnclosureArithmetic.product_bounds_sound correct bound₁.lowerFinite bound₂.lowerFinite ran₁
  have upper := Max.EnclosureArithmetic.product_bounds_sound correct bound₁.upperFinite bound₂.upperFinite ran₂
  have xNonneg := nonneg₁.trans bound₁.lower_le
  have yNonneg := nonneg₂.trans bound₂.lower_le
  exact ⟨lower.lowerFinite, upper.upperFinite,
    lower.lower_le.trans (mul_le_mul bound₁.lower_le bound₂.lower_le nonneg₂ xNonneg),
    (mul_le_mul bound₁.le_upper bound₂.le_upper yNonneg (xNonneg.trans bound₁.le_upper)).trans upper.le_upper⟩

def QuotientTrace (float : FloatOps) (num den out : Bounds) : Prop :=
  0 ≤ wordValue num.lower ∧ 0 < wordValue den.lower ∧ ∃ lo hi,
    quotient_bounds float num.lower den.upper = ok (some lo) ∧
    quotient_bounds float num.upper den.lower = ok (some hi) ∧
    out = ⟨lo.lower, hi.upper⟩

theorem QuotientTrace.sound {float : FloatOps} {num den out : Bounds} {x y : ℝ}
    (trace : QuotientTrace float num den out) (correct : RoundsCorrectly float)
    (numerator : Contains num x) (denominator : Contains den y) : Contains out (x / y) := by
  obtain ⟨numLower, denLower, lo, hi, ran₁, ran₂, rfl⟩ := trace
  have xNonneg := numLower.trans numerator.lower_le
  have yPos := denLower.trans_le denominator.lower_le
  have numUpper := xNonneg.trans numerator.le_upper
  have denUpper := yPos.trans_le denominator.le_upper
  have lower := Max.EnclosureArithmetic.quotient_bounds_sound correct numerator.lowerFinite
    denominator.upperFinite numLower denUpper ran₁
  have upper := Max.EnclosureArithmetic.quotient_bounds_sound correct numerator.upperFinite
    denominator.lowerFinite numUpper denLower ran₂
  refine ⟨lower.lowerFinite, upper.upperFinite, ?_, ?_⟩
  · calc
      wordValue lo.lower ≤ wordValue num.lower / wordValue den.upper := lower.lower_le
      _ ≤ x / wordValue den.upper := div_le_div_of_nonneg_right numerator.lower_le denUpper.le
      _ ≤ x / y := (div_le_div_iff₀ denUpper yPos).mpr
        (mul_le_mul_of_nonneg_left denominator.le_upper xNonneg)
  · calc
      x / y ≤ wordValue num.upper / y := div_le_div_of_nonneg_right numerator.le_upper yPos.le
      _ ≤ wordValue num.upper / wordValue den.lower := (div_le_div_iff₀ yPos denLower).mpr
        (mul_le_mul_of_nonneg_left denominator.lower_le numUpper)
      _ ≤ wordValue hi.upper := upper.le_upper

/-- Overlap or forward endpoint equality leaves the direct difference's outward
lower endpoint nonpositive, so a positive-denominator trace cannot use it. -/
theorem no_quotient_without_separation {available : Max.HeatFold.Allocation} {float : FloatOps}
    {difference num out : Bounds} (overlap : ¬ Separated p₁ p₂)
    (trace : DifferenceTrace available p₂ p₁ difference) : ¬ QuotientTrace float num difference out := by
  obtain ⟨lo, hi, ran, _, rfl⟩ := trace
  intro quotient
  have nonpositive := sub_nonpos.mpr (le_of_not_gt overlap)
  exact ((subtraction_sound ran).lower_le.trans nonpositive).not_gt quotient.2.1

/-- The finite arithmetic for the separated arm. Only the two increments are
clipped. The direct difference and all conductance rises retain their bounds. -/
def ArithmeticTrace (available : Max.HeatFold.Allocation) (float : FloatOps)
    (g₀ g₁ g₂ : U64) (p₀ p₁ p₂ out : Bounds) : Prop :=
  ∃ d raw₁ raw₂ delta₁ delta₂ t₁ t₂ rise slope step gain cross ratio : Bounds,
    DifferenceTrace available p₂ p₁ d ∧
    DifferenceTrace available p₁ p₀ raw₁ ∧ ClipTrace raw₁ delta₁ ∧
    DifferenceTrace available p₂ p₀ raw₂ ∧ ClipTrace raw₂ delta₂ ∧
    DifferenceTrace available (point g₁) (point g₀) t₁ ∧
    DifferenceTrace available (point g₂) (point g₀) t₂ ∧
    DifferenceTrace available (point g₂) (point g₁) rise ∧
    QuotientTrace float (point g₀) t₁ slope ∧ QuotientTrace float rise t₂ step ∧
    ProductTrace float slope step gain ∧ ProductTrace float gain delta₁ cross ∧
    QuotientTrace float delta₂ d ratio ∧ ProductTrace float cross ratio out

structure OrderedConductances (g₀ g₁ g₂ : U64) : Prop where
  baseFinite : FiniteWord g₀
  firstFinite : FiniteWord g₁
  secondFinite : FiniteWord g₂
  basePositive : 0 < wordValue g₀
  firstLarger : wordValue g₀ < wordValue g₁
  secondLarger : wordValue g₁ < wordValue g₂

/-- A finite returned interval comes from the zero arm or completed arithmetic.
Failed guards and failed primitive exports supply neither trace. -/
inductive CheckTrace (available : Max.HeatFold.Allocation) (float : FloatOps)
    (g₀ g₁ g₂ : U64) (p₀ p₁ p₂ : Bounds) : Bounds → Prop where
  | zero : ¬ StrictReverse p₀ p₁ p₂ → ReverseTouch p₀ p₁ p₂ → CommonIntersection p₀ p₁ p₂ →
      CheckTrace available float g₀ g₁ g₂ p₀ p₁ p₂ (point 0#u64)
  | separated {out : Bounds} : ¬ StrictReverse p₀ p₁ p₂ → ¬ ReverseTouch p₀ p₁ p₂ → Separated p₁ p₂ →
      ArithmeticTrace available float g₀ g₁ g₂ p₀ p₁ p₂ out → CheckTrace available float g₀ g₁ g₂ p₀ p₁ p₂ out

/-- A successful check contains the baseline marked heat in finite endpoint words. -/
theorem check_sound {available : Max.HeatFold.Allocation} {float : FloatOps}
    {g₀ g₁ g₂ : U64} {out : Bounds} (correct : RoundsCorrectly float)
    (ordered : OrderedConductances g₀ g₁ g₂)
    (base : Contains p₀ P₀) (first : Contains p₁ P₁) (second : Contains p₂ P₂)
    (model : Response (wordValue g₀) (wordValue g₁) (wordValue g₂) P₀ P₁ P₂ rho U)
    (trace : CheckTrace available float g₀ g₁ g₂ p₀ p₁ p₂ out) :
    Contains out (wordValue g₀ * U) := by
  cases trace with
  | zero _ touch _ =>
    have zero := (reverse_touch_sound model ordered.firstLarger ordered.secondLarger base first second touch).1
    simpa only [zero, mul_zero, Max.EnclosureArithmetic.wordValue_zero] using
      point_sound Max.HeatWord.zero_finite
  | separated _ _ apart trace =>
    obtain ⟨d, raw₁, raw₂, delta₁, delta₂, t₁, t₂, rise, slope, step, gain, cross, ratio,
      subD, sub₁, clip₁, sub₂, clip₂, subT₁, subT₂, subRise, divSlope, divStep, mulGain,
      mulCross, divRatio, mulHeat⟩ := trace
    obtain ⟨before₁, before₂⟩ := model.order ordered.firstLarger ordered.secondLarger
    have gbase := point_sound ordered.baseFinite
    have gfirst := point_sound ordered.firstFinite
    have gsecond := point_sound ordered.secondFinite
    have inc₁ := clip₁.sound (sub₁.sound first base) (sub_nonneg.mpr before₁)
    have inc₂ := clip₂.sound (sub₂.sound second base) (sub_nonneg.mpr (before₁.trans before₂))
    have slopeBound := divSlope.sound correct gbase (subT₁.sound gfirst gbase)
    have stepBound := divStep.sound correct (subRise.sound gsecond gfirst) (subT₂.sound gsecond gbase)
    have crossBound := mulCross.sound correct (mulGain.sound correct slopeBound stepBound) inc₁
    have ratioBound := divRatio.sound correct inc₂ (subD.sound second first)
    have heat := mulHeat.sound correct crossBound ratioBound
    rw [model.heat_formula ordered.firstLarger ordered.secondLarger (separated_sound first second apart)] at heat
    exact heat

inductive Verdict where
  | atOrBelow
  | above
  | inconclusive

def classify (bounds : Bounds) (limit : U64) : Verdict :=
  if valueUnits bounds.upper ≤ valueUnits limit then .atOrBelow
  else if valueUnits limit < valueUnits bounds.lower then .above
  else .inconclusive

/-- A closed interval gives all three endpoint comparisons, with equality accepted at the upper endpoint. -/
theorem classify_iff {bounds : Bounds} {limit : U64} {actual : ℝ} (encloses : Contains bounds actual) :
    (classify bounds limit = .atOrBelow ↔ wordValue bounds.upper ≤ wordValue limit) ∧
    (classify bounds limit = .above ↔ wordValue limit < wordValue bounds.lower) ∧
    (classify bounds limit = .inconclusive ↔
      wordValue bounds.lower ≤ wordValue limit ∧ wordValue limit < wordValue bounds.upper) := by
  have ordered := (Max.HeatWord.value_le_iff _ _).mp (encloses.lower_le.trans encloses.le_upper)
  simp only [Max.HeatWord.value_le_iff, Max.HeatWord.value_lt_iff, classify]
  split_ifs <;> simp_all
  omega

/-- The comparisons use the order of finite decoded binary64 words, including equality. -/
theorem threshold_sound {bounds : Bounds} {limit : U64} {actual : ℝ}
    (encloses : Contains bounds actual) :
    match classify bounds limit with
    | .atOrBelow => actual ≤ wordValue limit
    | .above => wordValue limit < actual
    | .inconclusive => wordValue bounds.lower ≤ wordValue limit ∧ wordValue limit < wordValue bounds.upper := by
  obtain ⟨below, above, uncertain⟩ := classify_iff (limit := limit) encloses
  split
  next branch => exact encloses.le_upper.trans (below.mp branch)
  next branch => exact (above.mp branch).trans_le encloses.lower_le
  next branch => exact uncertain.mp branch

theorem exact_dyadic_heat (model : Response (1 / 4) (5 / 4) (9 / 4) (3 / 16) (15 / 32) (9 / 16) rho U) :
    (1 / 4 : ℝ) * U = 9 / 64 := by
  have formula := model.heat_formula (by norm_num) (by norm_num) (by norm_num)
  norm_num at formula
  exact formula.symm

end Max.BranchHeatProbeInterval

/-- info: 'Max.BranchHeatProbeInterval.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProbeInterval.check_sound

/-- info: 'Max.BranchHeatProbeInterval.threshold_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatProbeInterval.threshold_sound
