import Navier.StationaryFaceLimitsSource.Funs
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Soundness of the three captured positive-scale predicates. -/

namespace Navier.StationaryFaceLimitsSource

open Aeneas Aeneas.Std Result Filter
open NavierStationaryFaceLimitsSource.stationary_face_limits
open NavierStationaryFaceLimitsSource.stationary_face_limits.words
open scoped Topology

def HasSign : FacePolynomialSign → ℝ → Prop
  | .Negative, value => value < 0
  | .Zero, value => value = 0
  | .Positive, value => 0 < value

noncomputable def realSign (value : ℝ) : FacePolynomialSign :=
  if 0 < value then .Positive else if value < 0 then .Negative else .Zero

/-- Evaluate the complete coefficient list in ascending power order. -/
def evaluate (coefficients : List ℝ) (ε : ℝ) : ℝ :=
  coefficients.foldr (fun c rest => c + ε * rest) 0

noncomputable def leadingCoefficient (coefficients : List ℝ) : ℝ :=
  coefficients.foldr (fun c rest => if c = 0 then rest else c) 0

def decode (c0 c1 c2 c3 c4 : I128) : List ℝ :=
  [c0.val, c1.val, c2.val, c3.val, c4.val]

private theorem word_zero (word : I128) : word.val = 0 ↔ word = 0#i128 := by
  rw [IScalar.eq_equiv]
  change word.val = 0 ↔ word.val = 0
  rfl

private theorem integer_sign (word : ℤ) :
    (if 0 < word then ok FacePolynomialSign.Positive else
      if word < 0 then ok FacePolynomialSign.Negative else ok FacePolynomialSign.Zero) =
    ok (realSign (word : ℝ)) := by
  unfold realSign
  by_cases pos : 0 < word <;> by_cases neg : word < 0 <;>
    simp [pos, neg]

theorem leading_sign_decodes (c0 c1 c2 c3 c4 : I128) :
    leading_sign c0 c1 c2 c3 c4 = ok (realSign (leadingCoefficient (decode c0 c1 c2 c3 c4))) := by
  by_cases h0 : c0 = 0#i128 <;> by_cases h1 : c1 = 0#i128 <;>
    by_cases h2 : c2 = 0#i128 <;> by_cases h3 : c3 = 0#i128 <;> by_cases h4 : c4 = 0#i128 <;>
      simp [leading_sign, decode, leadingCoefficient, bne_iff_ne, word_zero,
        h0, h1, h2, h3, h4, integer_sign, realSign]

private theorem continuous_evaluate (coefficients : List ℝ) : Continuous (evaluate coefficients) := by
  induction coefficients with
  | nil => exact continuous_const
  | cons a rest ih => exact continuous_const.add (continuous_id.mul ih)

private theorem HasSign.mul_pos {result : FacePolynomialSign} {x scale : ℝ}
    (h : HasSign result x) (pos : 0 < scale) : HasSign result (scale * x) := by
  cases result with
  | Negative => exact mul_neg_of_pos_of_neg pos h
  | Zero => change x = 0 at h; simp [HasSign, h]
  | Positive => exact _root_.mul_pos pos h

theorem HasSign.div_pos {result : FacePolynomialSign} {x scale : ℝ}
    (h : HasSign result x) (pos : 0 < scale) : HasSign result (x / scale) := by
  cases result with
  | Negative => exact div_neg_of_neg_of_pos h pos
  | Zero => change x = 0 at h; simp [HasSign, h]
  | Positive => exact _root_.div_pos h pos

private theorem small_positive_sign (coefficients : List ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      HasSign (realSign (leadingCoefficient coefficients)) (evaluate coefficients ε) := by
  induction coefficients with
  | nil =>
    exact ⟨1, zero_lt_one, fun _ _ _ => by simp [evaluate, leadingCoefficient, realSign, HasSign]⟩
  | cons a rest ih =>
    by_cases zero : a = 0
    · obtain ⟨δ, positive, stable⟩ := ih
      refine ⟨δ, positive, fun ε εpos εsmall => ?_⟩
      simpa [zero, leadingCoefficient, evaluate] using
        (stable ε εpos εsmall).mul_pos εpos
    · have cont : ContinuousAt (evaluate (a :: rest)) 0 :=
        (continuous_evaluate (a :: rest)).continuousAt
      have const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0 := continuous_const.continuousAt
      have ev : ∀ᶠ ε : ℝ in 𝓝 0,
          HasSign (realSign (leadingCoefficient (a :: rest))) (evaluate (a :: rest) ε) := by
        by_cases positive : 0 < a
        · have near := const.eventually_lt cont (by simpa [evaluate] using positive)
          simpa only [leadingCoefficient, List.foldr_cons, if_neg zero, realSign, if_pos positive,
            HasSign] using near
        · have negative : a < 0 := lt_of_le_of_ne (not_lt.mp positive) zero
          have near := cont.eventually_lt const (by simpa [evaluate] using negative)
          simpa only [leadingCoefficient, List.foldr_cons, if_neg zero, realSign, if_neg positive, if_pos negative,
            HasSign] using near
      obtain ⟨δ, positive, stable⟩ := Metric.eventually_nhds_iff.mp ev
      exact ⟨δ, positive, fun ε εpos εsmall => stable
        (by simpa [Real.dist_eq, abs_of_nonneg εpos.le] using εsmall)⟩

/-- The returned sign is valid on a nonempty interval of positive scales. -/
theorem leading_sign_eventually {c0 c1 c2 c3 c4 : I128} {sign : FacePolynomialSign}
    (called : leading_sign c0 c1 c2 c3 c4 = ok sign) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      HasSign sign (evaluate (decode c0 c1 c2 c3 c4) ε) := by
  have signEq : realSign (leadingCoefficient (decode c0 c1 c2 c3 c4)) = sign :=
    Result.ok.inj ((leading_sign_decodes c0 c1 c2 c3 c4).symm.trans called)
  simpa only [signEq] using small_positive_sign (decode c0 c1 c2 c3 c4)

def sideValue : FaceGermSide → ℝ → ℝ
  | .Lower, z => -z
  | .Upper, z => z

theorem open_segment_endpoints {side : FaceGermSide} {duration entry exit : FacePolynomialSign}
    {dt z0 z1 : ℝ} (dur : HasSign duration dt) (start : HasSign entry z0) (finish : HasSign exit z1)
    (called : open_segment side duration entry exit = ok true) :
    0 < dt ∧ 0 ≤ sideValue side z0 ∧ 0 ≤ sideValue side z1 ∧
      (0 < sideValue side z0 ∨ 0 < sideValue side z1) := by
  cases side <;> cases duration <;> cases entry <;> cases exit <;>
    simp_all [open_segment, HasSign, sideValue, le_of_lt]

/-- A checked segment has positive duration and has the stated strict side
throughout its open affine interpolation. -/
theorem open_segment_sound {side : FaceGermSide} {duration entry exit : FacePolynomialSign}
    {dt z0 z1 : ℝ} (dur : HasSign duration dt) (start : HasSign entry z0) (finish : HasSign exit z1)
    (called : open_segment side duration entry exit = ok true) :
    0 < dt ∧ ∀ a : ℝ, 0 < a → a < 1 →
      match side with
      | .Lower => (1 - a) * z0 + a * z1 < 0
      | .Upper => 0 < (1 - a) * z0 + a * z1 := by
  obtain ⟨pos, h0, h1, strict⟩ := open_segment_endpoints dur start finish called
  refine ⟨pos, fun a apos alt => ?_⟩
  have left : 0 < 1 - a := sub_pos.mpr alt
  have sum : 0 < (1 - a) * sideValue side z0 + a * sideValue side z1 := by
    rcases strict with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos left h) (mul_nonneg apos.le h1)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg left.le h0) (mul_pos apos h)
  cases side <;> simp only [sideValue] at sum ⊢
  · linarith
  · exact sum

noncomputable def terminalLabel (deadline lower upper time lateral : ℝ) : StationaryFaceLimitLabel :=
  if deadline < time then .Deadline
  else if lateral < lower then .Low
  else if upper < lateral then .High
  else .Hit

private theorem HasSign.pos_iff {sign : FacePolynomialSign} {x : ℝ} (h : HasSign sign x) :
    0 < x ↔ sign = .Positive := by
  cases sign <;> simp_all [HasSign, not_lt_of_gt]

private theorem HasSign.neg_iff {sign : FacePolynomialSign} {x : ℝ} (h : HasSign sign x) :
    x < 0 ↔ sign = .Negative := by
  cases sign <;> simp_all [HasSign, not_lt_of_gt]

/-- Deadline wins only on strict clock excess. Both gate endpoints are hits. -/
theorem classify_decodes {clock below above : FacePolynomialSign} {deadline lower upper time lateral : ℝ}
    (clockSign : HasSign clock (time - deadline)) (lowerSign : HasSign below (lateral - lower))
    (upperSign : HasSign above (lateral - upper)) :
    classify clock below above = ok (terminalLabel deadline lower upper time lateral) := by
  classical
  have late : deadline < time ↔ clock = .Positive := (sub_pos (a := time) (b := deadline)).symm.trans
    clockSign.pos_iff
  have low : lateral < lower ↔ below = .Negative := (sub_neg (a := lateral) (b := lower)).symm.trans
    lowerSign.neg_iff
  have high : upper < lateral ↔ above = .Positive := (sub_pos (a := lateral) (b := upper)).symm.trans
    upperSign.pos_iff
  simp only [terminalLabel, late, low, high]
  cases clock <;> cases below <;> cases above <;> simp [classify]

end Navier.StationaryFaceLimitsSource
