import Max.Arithmetic.RationalPolynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-! # Exact polynomial checks at a selected real root

A sign-changing bracket certifies an interior root. Each claim supplies a
quotient and remainder. Replay checks sizing limits before checking the identity
over the rationals and bounding the remainder by Horner evaluation on the bracket.
-/

namespace Max.SelectedRoot

set_option autoImplicit false

structure Section where
  poly : RationalPolynomial
  lower : ℚ
  upper : ℚ

structure Reduction where
  quotient : RationalPolynomial
  remainder : RationalPolynomial

/-- Work bound for the untrimmed product of the root polynomial and this quotient. -/
def Reduction.convolutionWork (r : Reduction) (rootLength : ℕ) : ℕ :=
  RationalPolynomial.convolutionWork rootLength r.quotient.length

/-- Inclusive limits for dense replay inputs and intermediate coefficients. A
caller that constructs claims can use `maxDegree` to bound its expansion. -/
structure Limits where
  maxCoefficients : ℕ
  maxCoefficientBits : ℕ
  /-- Maximum claims in a batch. A standalone claim uses one slot. -/
  maxClaims : ℕ
  maxDegree : ℕ
  /-- Total work allowed for dense convolutions in one replay. -/
  maxConvolutionWork : ℕ

/-- Bound the binary widths of the numerator magnitude and denominator. -/
def Limits.allowsRat (limits : Limits) (q : ℚ) : Bool :=
  RationalPolynomial.coefficientFits limits.maxCoefficientBits q

def Limits.allowsPolynomial (limits : Limits) (p : RationalPolynomial) : Bool :=
  (p.drop limits.maxCoefficients).isEmpty && p.all limits.allowsRat

/-- The submitted product has at most `rootLength + r.quotient.length` coefficients
before trimming, including when the quotient has trailing zeros. -/
def Limits.allowsReduction (limits : Limits) (rootLength : ℕ) (r : Reduction) : Bool :=
  limits.allowsPolynomial r.quotient &&
    decide (rootLength + r.quotient.length ≤ limits.maxCoefficients) &&
    limits.allowsPolynomial r.remainder

def Section.withinLimits (s : Section) (limits : Limits) : Bool :=
  limits.allowsRat s.lower && limits.allowsRat s.upper && limits.allowsPolynomial s.poly

private def Limits.allowsClaim (limits : Limits) (rootLength : ℕ) (p : RationalPolynomial)
    (r : Reduction) : Bool :=
  limits.allowsPolynomial p && limits.allowsReduction rootLength r

inductive Relation where
  | eqZero
  | nonneg
  | positive

def Relation.Holds : Relation → ℝ → Prop
  | .eqZero, x => x = 0
  | .nonneg, x => 0 ≤ x
  | .positive, x => 0 < x

noncomputable def value (θ : ℝ) (p : RationalPolynomial) : ℝ :=
  RationalPolynomial.eval p θ

private def Section.checkBracket (s : Section) (limits : Limits) : Bool :=
  decide (s.lower < s.upper) &&
    match RationalPolynomial.evalChecked limits.maxCoefficientBits s.poly s.lower with
    | none => false
    | some left =>
      match RationalPolynomial.evalChecked limits.maxCoefficientBits s.poly s.upper with
      | none => false
      | some right => decide (left < 0 ∧ 0 < right ∨ right < 0 ∧ 0 < left)

/-- Check the input size, then check for opposite nonzero signs at the ordered endpoints. -/
def Section.check (s : Section) (limits : Limits) : Bool :=
  if s.withinLimits limits then s.checkBracket limits else false

private structure Bounds where
  lower : ℚ
  upper : ℚ

private def Bounds.Contains (a : Bounds) (x : ℝ) : Prop :=
  (a.lower : ℝ) ≤ x ∧ x ≤ (a.upper : ℝ)

private def Bounds.hornerStep (a b : Bounds) (c : ℚ) : Bounds :=
  let ll := a.lower * b.lower
  let ul := a.upper * b.lower
  let lu := a.lower * b.upper
  let uu := a.upper * b.upper
  ⟨c + min (min ll ul) (min lu uu), c + max (max ll ul) (max lu uu)⟩

private def enclose (a : Bounds) (p : RationalPolynomial) : Bounds :=
  p.foldr (fun c bounds => a.hornerStep bounds c) ⟨0, 0⟩

private def Bounds.hornerStepChecked (a b : Bounds) (bits : ℕ) (c : ℚ) : Option Bounds := do
  let ll ← RationalPolynomial.checkCoefficient bits (a.lower * b.lower)
  let ul ← RationalPolynomial.checkCoefficient bits (a.upper * b.lower)
  let lu ← RationalPolynomial.checkCoefficient bits (a.lower * b.upper)
  let uu ← RationalPolynomial.checkCoefficient bits (a.upper * b.upper)
  let lower ← RationalPolynomial.checkCoefficient bits (c + min (min ll ul) (min lu uu))
  let upper ← RationalPolynomial.checkCoefficient bits (c + max (max ll ul) (max lu uu))
  pure ⟨lower, upper⟩

private def encloseChecked (bits : ℕ) (a : Bounds) (p : RationalPolynomial) : Option Bounds :=
  p.foldrM (fun c b => a.hornerStepChecked b bits c) ⟨0, 0⟩

private def Section.checkRemainder (s : Section) (limits : Limits) (r : RationalPolynomial)
    (relation : Relation) : Bool :=
  match relation with
  | .eqZero => RationalPolynomial.trim r == []
  | .nonneg =>
    match encloseChecked limits.maxCoefficientBits ⟨s.lower, s.upper⟩ r with
    | none => false
    | some bounds => decide (0 ≤ bounds.lower)
  | .positive =>
    match encloseChecked limits.maxCoefficientBits ⟨s.lower, s.upper⟩ r with
    | none => false
    | some bounds => decide (0 < bounds.lower)

private def Section.restore (s : Section) (limits : Limits) (r : Reduction) :
    Option RationalPolynomial := do
  let product ← RationalPolynomial.mulChecked limits.maxCoefficientBits s.poly r.quotient
  RationalPolynomial.addChecked limits.maxCoefficientBits product r.remainder

private def Section.replayClaim (s : Section) (limits : Limits) (p : RationalPolynomial)
    (relation : Relation) (r : Reduction) : Bool :=
  match s.restore limits r with
  | none => false
  | some restored =>
    (RationalPolynomial.trim p == RationalPolynomial.trim restored) &&
      s.checkRemainder limits r.remainder relation

/-- Check the input size and convolution budget before certifying the requested
relation. The bracket itself is checked by `Section.check`. -/
def Section.checkClaim (s : Section) (limits : Limits) (p : RationalPolynomial)
    (relation : Relation) (r : Reduction) : Bool :=
  if decide (0 < limits.maxClaims) && s.withinLimits limits &&
      (let rootLength := s.poly.length
       limits.allowsClaim rootLength p r &&
         decide (r.convolutionWork rootLength ≤ limits.maxConvolutionWork)) then
    s.replayClaim limits p relation r
  else false

structure Claim where
  poly : RationalPolynomial
  relation : Relation
  reduction : Reduction

/-- Check every input size and the combined convolution work before replaying the batch. -/
def Section.checkAll (s : Section) (limits : Limits) (claims : List Claim) : Bool :=
  if (claims.drop limits.maxClaims).isEmpty && s.withinLimits limits then
    let rootLength := s.poly.length
    if claims.all (fun c => limits.allowsClaim rootLength c.poly c.reduction) &&
        (let work := claims.foldl (fun total c => total + c.reduction.convolutionWork rootLength) 0
         decide (work ≤ limits.maxConvolutionWork)) then
      s.checkBracket limits && claims.all (fun c => s.replayClaim limits c.poly c.relation c.reduction)
    else false
  else false

private theorem mul_between {lo hi x : ℝ} (hx : lo ≤ x ∧ x ≤ hi) (y : ℝ) :
    min (lo * y) (hi * y) ≤ x * y ∧ x * y ≤ max (lo * y) (hi * y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 hy),
      (mul_le_mul_of_nonneg_right hx.2 hy).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 hy),
      (mul_le_mul_of_nonpos_right hx.1 hy).trans (le_max_left _ _)⟩

private theorem Bounds.hornerStep_sound {a b : Bounds} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) (c : ℚ) :
    (a.hornerStep b c).Contains ((c : ℝ) + x * y) := by
  have hb := mul_between hy x
  rw [mul_comm (b.lower : ℝ) x, mul_comm (b.upper : ℝ) x, mul_comm y x] at hb
  have hl := mul_between hx (b.lower : ℝ)
  have hu := mul_between hx (b.upper : ℝ)
  have lower := le_min ((min_le_left _ _).trans hl.1) ((min_le_right _ _).trans hu.1)
  have upper := max_le (hl.2.trans (le_max_left _ _)) (hu.2.trans (le_max_right _ _))
  simp only [Bounds.Contains, hornerStep, Rat.cast_add, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  exact ⟨add_le_add_right (lower.trans hb.1) _, add_le_add_right (hb.2.trans upper) _⟩

private theorem enclose_sound {a : Bounds} {x : ℝ} (hx : a.Contains x)
    (p : RationalPolynomial) : (enclose a p).Contains (value x p) := by
  induction p with
  | nil => simp [enclose, Bounds.Contains, value, RationalPolynomial.eval]
  | cons c p ih => exact Bounds.hornerStep_sound hx ih c

private theorem Bounds.hornerStepChecked_eq {a b out : Bounds} {bits : ℕ} {c : ℚ}
    (h : a.hornerStepChecked b bits c = some out) : out = a.hornerStep b c := by
  obtain ⟨ll, hll, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ul, hul, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨lu, hlu, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨uu, huu, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨lower, hlo, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨upper, hup, eq⟩ := Option.bind_eq_some_iff.mp rest
  rw [← Option.some.inj eq]
  simp only [hornerStep, RationalPolynomial.checkCoefficient_eq hlo,
    RationalPolynomial.checkCoefficient_eq hup, RationalPolynomial.checkCoefficient_eq hll,
    RationalPolynomial.checkCoefficient_eq hul, RationalPolynomial.checkCoefficient_eq hlu,
    RationalPolynomial.checkCoefficient_eq huu]

private theorem encloseChecked_eq {a out : Bounds} {bits : ℕ} {p : RationalPolynomial}
    (h : encloseChecked bits a p = some out) : out = enclose a p := by
  exact RationalPolynomial.foldrM_eq_foldr_of_some _
    (fun _ _ _ ran => Bounds.hornerStepChecked_eq ran) h

private theorem value_ratCast (p : RationalPolynomial) (x : ℚ) :
    value (x : ℝ) p = ((RationalPolynomial.eval p x : ℚ) : ℝ) := by
  induction p with
  | nil => simp [value, RationalPolynomial.eval]
  | cons c p ih =>
    simpa only [value, RationalPolynomial.eval, Rat.cast_id, Rat.cast_add, Rat.cast_mul]
      using congrArg (fun y : ℝ => (c : ℝ) + x * y) ih

private theorem continuous_value (p : RationalPolynomial) : Continuous fun θ : ℝ => value θ p := by
  induction p with
  | nil => exact continuous_const
  | cons c p ih => exact continuous_const.add (continuous_id.mul ih)

private theorem Section.exists_root_of_bracket (s : Section) (limits : Limits)
    (h : s.checkBracket limits = true) :
    ∃ θ : ℝ, θ ∈ Set.Ioo (s.lower : ℝ) (s.upper : ℝ) ∧ value θ s.poly = 0 := by
  simp only [checkBracket, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ordered, ran⟩ := h
  split at ran <;> try contradiction
  rename_i left leftRan
  split at ran <;> try contradiction
  rename_i right rightRan
  have leftValue : value (s.lower : ℝ) s.poly = (left : ℝ) := by
    rw [value_ratCast, ← RationalPolynomial.evalChecked_eq leftRan]
  have rightValue : value (s.upper : ℝ) s.poly = (right : ℝ) := by
    rw [value_ratCast, ← RationalPolynomial.evalChecked_eq rightRan]
  have endpoints : (s.lower : ℝ) ≤ (s.upper : ℝ) := (Rat.cast_lt.mpr ordered).le
  have continuous := (continuous_value s.poly).continuousOn (s := Set.Icc
    (s.lower : ℝ) (s.upper : ℝ))
  rcases of_decide_eq_true ran with ⟨negative, positive⟩ | ⟨negative, positive⟩
  · apply intermediate_value_Ioo endpoints continuous
    rw [leftValue, rightValue]
    exact ⟨Rat.cast_lt_zero.mpr negative, Rat.cast_pos.mpr positive⟩
  · apply intermediate_value_Ioo' endpoints continuous
    rw [leftValue, rightValue]
    exact ⟨Rat.cast_lt_zero.mpr negative, Rat.cast_pos.mpr positive⟩

/-- A checked bracket contains a zero in its interior. -/
theorem Section.exists_root (s : Section) (limits : Limits) (h : s.check limits = true) :
    ∃ θ : ℝ, θ ∈ Set.Ioo (s.lower : ℝ) (s.upper : ℝ) ∧ value θ s.poly = 0 := by
  unfold check at h
  split at h
  · exact s.exists_root_of_bracket limits h
  · contradiction

private theorem Section.checkRemainder_sound (s : Section) (limits : Limits)
    (p : RationalPolynomial) (relation : Relation) (h : s.checkRemainder limits p relation = true)
    {θ : ℝ}
    (hθ : θ ∈ Set.Icc (s.lower : ℝ) (s.upper : ℝ)) : relation.Holds (value θ p) := by
  cases relation with
  | eqZero =>
    have hz : RationalPolynomial.trim p = [] := by simpa only [checkRemainder, beq_iff_eq] using h
    change RationalPolynomial.eval p θ = 0
    rw [← RationalPolynomial.eval_trim p, hz, RationalPolynomial.eval]
  | nonneg =>
    have lower := (enclose_sound (a := ⟨s.lower, s.upper⟩) hθ p).1
    simp only [checkRemainder] at h
    split at h <;> try contradiction
    rename_i bounds ran
    rw [← encloseChecked_eq ran] at lower
    exact (Rat.cast_nonneg.mpr (of_decide_eq_true h)).trans lower
  | positive =>
    have lower := (enclose_sound (a := ⟨s.lower, s.upper⟩) hθ p).1
    simp only [checkRemainder] at h
    split at h <;> try contradiction
    rename_i bounds ran
    rw [← encloseChecked_eq ran] at lower
    exact (Rat.cast_pos.mpr (of_decide_eq_true h)).trans_le lower

private theorem Section.replayClaim_sound (s : Section) (limits : Limits) (p : RationalPolynomial)
    (relation : Relation) (r : Reduction) (h : s.replayClaim limits p relation r = true) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (s.lower : ℝ) (s.upper : ℝ)) (hroot : value θ s.poly = 0) :
    relation.Holds (value θ p) := by
  unfold replayClaim at h
  split at h <;> try contradiction
  rename_i restored ran
  obtain ⟨product, mulRan, addRan⟩ := Option.bind_eq_some_iff.mp ran
  have restoredEq := RationalPolynomial.addChecked_eq addRan
  rw [RationalPolynomial.mulChecked_eq mulRan] at restoredEq
  simp only [Bool.and_eq_true, beq_iff_eq, restoredEq] at h
  obtain ⟨identity, checked⟩ := h
  have same := congrArg (fun q => RationalPolynomial.eval q θ) identity
  change RationalPolynomial.eval s.poly θ = 0 at hroot
  rw [RationalPolynomial.eval_trim, RationalPolynomial.eval_trim, RationalPolynomial.eval_add,
    RationalPolynomial.eval_mul, hroot, zero_mul, zero_add] at same
  change relation.Holds (RationalPolynomial.eval p θ)
  rw [same]
  exact s.checkRemainder_sound limits r.remainder relation checked hθ

/-- Every root in the bracket satisfies each accepted claim. -/
theorem Section.checkClaim_sound (s : Section) (limits : Limits) (p : RationalPolynomial)
    (relation : Relation) (r : Reduction) (h : s.checkClaim limits p relation r = true) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (s.lower : ℝ) (s.upper : ℝ)) (hroot : value θ s.poly = 0) :
    relation.Holds (value θ p) := by
  unfold checkClaim at h
  split at h
  · exact s.replayClaim_sound limits p relation r h hθ hroot
  · contradiction

/-- An accepted batch gives one interior root satisfying all of its claims. -/
theorem Section.checkAll_sound (s : Section) (limits : Limits) (claims : List Claim)
    (h : s.checkAll limits claims = true) :
    ∃ θ : ℝ, θ ∈ Set.Ioo (s.lower : ℝ) (s.upper : ℝ) ∧ value θ s.poly = 0 ∧
      ∀ c ∈ claims, c.relation.Holds (value θ c.poly) := by
  unfold checkAll at h
  split at h
  · dsimp only at h
    split at h
    · simp only [Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨θ, hθ, hroot⟩ := s.exists_root_of_bracket limits h.1
      exact ⟨θ, hθ, hroot, fun c hc =>
        s.replayClaim_sound limits c.poly c.relation c.reduction (h.2 c hc) ⟨hθ.1.le, hθ.2.le⟩ hroot⟩
    · contradiction
  · contradiction

namespace Controls

-- A nonmonic reducible section and a positive remainder.
private def sectionExample : Section := ⟨[0, -4, 0, 2], 7 / 5, 3 / 2⟩

private def limits : Limits := ⟨8, 8, 4, 4, 100⟩

example : sectionExample.checkAll limits [
    ⟨sectionExample.poly, .eqZero, ⟨[1], []⟩⟩,
    ⟨[-1, -3, 0, 2], .positive, ⟨[1], [-1, 1]⟩⟩] = true := by
  decide +kernel

example : sectionExample.checkClaim limits sectionExample.poly .eqZero ⟨[2], []⟩ = false := by
  decide +kernel

example : sectionExample.checkClaim limits sectionExample.poly .nonneg ⟨[1], [0, 0]⟩ = true := by
  decide +kernel

example : sectionExample.checkClaim limits sectionExample.poly .positive ⟨[1], [0, 0]⟩ = false := by
  decide +kernel

example : ({ sectionExample with lower := 3 / 2, upper := 7 / 5 }).check limits = false := by
  decide +kernel

example : (Section.mk [0, 1] 0 1).check limits = false := by decide +kernel

example : (Section.mk [-2, 0, 1] (-3 / 2) (-7 / 5)).checkAll limits [
    ⟨[-1, -1], .positive, ⟨[], [-1, -1]⟩⟩] = true := by
  decide +kernel

example : (Section.mk [0, 1] (-1) 1).checkAll limits [
    ⟨[2, 0, 1], .positive, ⟨[], [2, 0, 1]⟩⟩] = true := by
  decide +kernel

example : (Section.mk [-8, 8] 0 2).check { limits with maxCoefficientBits := 3 } = false := by
  decide +kernel

example : (Section.mk [0, 1] (-1 / 8) 1).check { limits with maxCoefficientBits := 3 } = false := by
  decide +kernel

example : (Section.mk [0, 1] (-1) 1).checkClaim { limits with maxCoefficients := 2 }
    [0, 1] .eqZero ⟨[1, 0], []⟩ = false := by
  decide +kernel

example : (Section.mk [0, 1] (-1) 1).checkClaim ⟨4, 1, 1, 1, 10⟩
    [0, 1] .eqZero ⟨[1, 0], []⟩ = true := by
  decide +kernel

example : sectionExample.checkClaim { limits with maxClaims := 0 }
    sectionExample.poly .eqZero ⟨[1], []⟩ = false := by
  decide +kernel

example : sectionExample.checkAll { limits with maxClaims := 0 } [
    ⟨sectionExample.poly, .eqZero, ⟨[1], []⟩⟩] = false := by
  decide +kernel

private def cubeSection : Section := ⟨[-1, 0, 0, 1], 0, 3⟩

example : cubeSection.withinLimits { limits with maxCoefficientBits := 4 } = true := by
  decide +kernel

example : cubeSection.check { limits with maxCoefficientBits := 4 } = false := by decide +kernel

example : cubeSection.check { limits with maxCoefficientBits := 5 } = true := by decide +kernel

private def intervalSection : Section := ⟨[0, 1], -1 / 2, 1 / 2⟩

private def quotientClaim : Claim := ⟨[0, 1], .eqZero, ⟨[1], []⟩⟩

example : intervalSection.checkClaim { limits with maxConvolutionWork := 5 }
    quotientClaim.poly quotientClaim.relation quotientClaim.reduction = false := by decide +kernel

example : intervalSection.checkClaim { limits with maxConvolutionWork := 6 }
    quotientClaim.poly quotientClaim.relation quotientClaim.reduction = true := by decide +kernel

example : intervalSection.checkAll { limits with maxConvolutionWork := 11 }
    [quotientClaim, quotientClaim] = false := by decide +kernel

example : intervalSection.checkAll { limits with maxConvolutionWork := 12 }
    [quotientClaim, quotientClaim] = true := by decide +kernel

private def intervalRemainder : RationalPolynomial := [2, 0, 0, 1]

example : intervalSection.checkClaim { limits with maxCoefficientBits := 3 }
    intervalRemainder .positive ⟨[], intervalRemainder⟩ = false := by decide +kernel

example : intervalSection.checkClaim { limits with maxCoefficientBits := 5 }
    intervalRemainder .positive ⟨[], intervalRemainder⟩ = true := by decide +kernel

end Controls

end Max.SelectedRoot

/-- info: 'Max.SelectedRoot.Section.checkAll_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SelectedRoot.Section.checkAll_sound
