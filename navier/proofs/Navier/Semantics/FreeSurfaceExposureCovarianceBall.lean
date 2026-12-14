import Navier.Semantics.FreeSurfaceExposureCovarianceEnclosure

/-! The ball enclosure from `v ≤ v_hi` and `t ≤ B²`, its attainment and the H15 decision, and
the retained reconstruction margins of H19. -/

namespace Navier.Semantics.FreeSurfaceExposureCovariance

open Set
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

/-! ### Ball enclosure and H15 -/

def ballLower (V B : ℝ) : ℝ := max 0 (Real.sqrt V - B) ^ 2 - V

def ballUpper (V B : ℝ) : ℝ := (Real.sqrt V + B) ^ 2 - V

/-- S5: with `v ≤ V` and `t ≤ B²`, `ΔV` lies in the ball interval built from `V` at both ends. -/
theorem ball_enclosure {v t m V B : ℝ} (h : Admissible v t m) (hv : v ≤ V) (hB : 0 ≤ B)
    (ht : t ≤ B ^ 2) : 2 * m + t ∈ Icc (ballLower V B) (ballUpper V B) := by
  have hV : 0 ≤ V := h.retained.trans hv
  set a := Real.sqrt V with ha_def
  have ha : 0 ≤ a := Real.sqrt_nonneg V
  have haa : a ^ 2 = V := Real.sq_sqrt hV
  set u := Real.sqrt t with hu_def
  have hu : 0 ≤ u := Real.sqrt_nonneg t
  have huu : u ^ 2 = t := Real.sq_sqrt h.omitted
  have huB : u ≤ B := by
    rw [hu_def, ← Real.sqrt_sq hB]
    exact Real.sqrt_le_sqrt ht
  have hm : |m| ≤ a * u := by
    have hsq : m ^ 2 ≤ (a * u) ^ 2 := by
      rw [mul_pow, haa, huu]
      exact h.cross_sq_le_retained_upper hv
    exact abs_le_of_sq_le_sq' hsq (mul_nonneg ha hu) |> fun h => abs_le.mpr h
  have hm1 := (abs_le.mp hm).1
  have hm2 := (abs_le.mp hm).2
  constructor
  · unfold ballLower
    rw [← ha_def]
    rcases le_total a B with hab | hab
    · rw [max_eq_left (by linarith)]
      nlinarith [sq_nonneg (u - a)]
    · rw [max_eq_right (by linarith)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ B - u) (by linarith : (0 : ℝ) ≤ a - u + (a - B))]
  · unfold ballUpper
    rw [← ha_def]
    nlinarith [mul_le_mul_of_nonneg_left huB ha]

theorem ballLower_nonpos {V B : ℝ} (hV : 0 ≤ V) (hB : 0 ≤ B) : ballLower V B ≤ 0 := by
  unfold ballLower
  have haa := Real.sq_sqrt hV
  have ha := Real.sqrt_nonneg V
  rcases le_total (Real.sqrt V) B with hab | hab
  · rw [max_eq_left (by linarith)]
    linarith
  · rw [max_eq_right (by linarith)]
    nlinarith

theorem ballUpper_nonneg {V B : ℝ} (hV : 0 ≤ V) (hB : 0 ≤ B) : 0 ≤ ballUpper V B := by
  unfold ballUpper
  have haa := Real.sq_sqrt hV
  have ha := Real.sqrt_nonneg V
  nlinarith

theorem ball_symmetric {V B : ℝ} (hV : 0 ≤ V) (hB : 0 ≤ B) : -ballUpper V B ≤ ballLower V B := by
  unfold ballLower ballUpper
  have haa := Real.sq_sqrt hV
  have ha := Real.sqrt_nonneg V
  rcases le_total (Real.sqrt V) B with hab | hab
  · rw [max_eq_left (by linarith)]
    nlinarith
  · rw [max_eq_right (by linarith)]
    nlinarith

/-- H15: the ball baseline never proves a violation. -/
theorem ball_never_violation {V B eps : ℝ} (hV : 0 ≤ V) (hB : 0 ≤ B) :
    verdict (ballLower V B) (ballUpper V B) eps ≠ .violation := by
  intro h
  obtain ⟨⟨_, he⟩, hv⟩ := verdict_violation_iff.mp h
  rcases hv with hv | hv
  · linarith [ballUpper_nonneg hV hB]
  · linarith [ballLower_nonpos hV hB]

/-- H15: square-root-free acceptance test of the ball baseline. -/
theorem ball_accept_iff {V B eps : ℝ} (hV : 0 ≤ V) (hB : 0 ≤ B) (he : 0 ≤ eps) :
    verdict (ballLower V B) (ballUpper V B) eps = .accept ↔
      B ^ 2 ≤ eps ∧ 4 * V * B ^ 2 ≤ (eps - B ^ 2) ^ 2 := by
  have haa := Real.sq_sqrt hV
  have ha := Real.sqrt_nonneg V
  have hupper : ballUpper V B ≤ eps ↔ B ^ 2 ≤ eps ∧ 4 * V * B ^ 2 ≤ (eps - B ^ 2) ^ 2 := by
    unfold ballUpper
    constructor
    · intro hU
      have hAB : 0 ≤ 2 * Real.sqrt V * B := by positivity
      refine ⟨by nlinarith, ?_⟩
      have h2 : 2 * Real.sqrt V * B ≤ eps - B ^ 2 := by nlinarith
      calc 4 * V * B ^ 2 = (2 * Real.sqrt V * B) ^ 2 := by rw [mul_pow, mul_pow, haa]; ring
        _ ≤ (eps - B ^ 2) ^ 2 := pow_le_pow_left₀ hAB h2 2
    · rintro ⟨h1, h2⟩
      have hsq : (2 * Real.sqrt V * B) ^ 2 ≤ (eps - B ^ 2) ^ 2 := by
        rw [mul_pow, mul_pow, haa]; linarith
      have := (abs_le_of_sq_le_sq' hsq (by linarith)).2
      nlinarith
  rw [verdict_accept_iff, ← hupper]
  constructor
  · rintro ⟨_, _, hU⟩
    exact hU
  · intro hU
    exact ⟨⟨(ballLower_nonpos hV hB).trans (ballUpper_nonneg hV hB), he⟩,
      by linarith [ball_symmetric hV hB], hU⟩

/-- Rejects `V < 0`, which no source fits, and a radius `B < 0`, which is malformed and makes
the ball interval unsound; then applies the rule to the ball interval. -/
def ballDecision (V B eps : ℝ) : Verdict :=
  open Classical in
  if V < 0 ∨ B < 0 then .rejected else verdict (ballLower V B) (ballUpper V B) eps

theorem ballDecision_eq {V B eps : ℝ} (hV : 0 ≤ V) (hB : 0 ≤ B) :
    ballDecision V B eps = verdict (ballLower V B) (ballUpper V B) eps := by
  unfold ballDecision
  rw [if_neg (by push Not; exact ⟨hV, hB⟩)]

theorem ballDecision_guard {V B eps : ℝ} (h : ballDecision V B eps ≠ .rejected) : 0 ≤ V ∧ 0 ≤ B := by
  unfold ballDecision at h
  split_ifs at h with h1
  · exact absurd rfl h
  · push Not at h1
    exact h1

theorem ballDecision_accept_sound {V B eps v t m : ℝ} (h : ballDecision V B eps = .accept)
    (src : Admissible v t m) (hv : v ≤ V) (ht : t ≤ B ^ 2) : |2 * m + t| ≤ eps := by
  obtain ⟨hV, hB⟩ := ballDecision_guard (by rw [h]; decide)
  rw [ballDecision_eq hV hB] at h
  exact accept_sound h _ (ball_enclosure src hv hB ht)

theorem ballDecision_ne_violation (V B eps : ℝ) : ballDecision V B eps ≠ .violation := by
  intro h
  obtain ⟨hV, hB⟩ := ballDecision_guard (by rw [h]; decide)
  rw [ballDecision_eq hV hB] at h
  exact ball_never_violation hV hB h

theorem ballDecision_accept_iff {V B eps : ℝ} (hV : 0 ≤ V) (hB : 0 ≤ B) (he : 0 ≤ eps) :
    ballDecision V B eps = .accept ↔ B ^ 2 ≤ eps ∧ 4 * V * B ^ 2 ≤ (eps - B ^ 2) ^ 2 := by
  rw [ballDecision_eq hV hB]
  exact ball_accept_iff hV hB he

/-- With `B ≥ 0` and `eps ≥ 0`, rejection means that no source fits the ball. -/
theorem ballDecision_rejected {V B eps : ℝ} (h : ballDecision V B eps = .rejected) (hB : 0 ≤ B)
    (he : 0 ≤ eps) : ¬ ∃ v t m : ℝ, Admissible v t m ∧ v ≤ V ∧ t ≤ B ^ 2 := by
  rintro ⟨v, t, m, src, hv, _⟩
  have hV : 0 ≤ V := src.retained.trans hv
  rw [ballDecision_eq hV hB] at h
  rcases not_wellFormed_iff.mp (verdict_rejected_iff.mp h) with h1 | h1
  · linarith [ballLower_nonpos hV hB, ballUpper_nonneg hV hB]
  · linarith

section BallAttained

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The upper ball endpoint is attained by `b = (B / ‖a‖) a`. -/
theorem ballUpper_attained (a : F) (ha : a ≠ 0) {B : ℝ} (hB : 0 ≤ B) :
    ‖(B / ‖a‖) • a‖ = B ∧
      ‖a + (B / ‖a‖) • a‖ ^ 2 - ‖a‖ ^ 2 = ballUpper (‖a‖ ^ 2) B := by
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hsum : a + (B / ‖a‖) • a = (1 + B / ‖a‖) • a := by rw [add_smul, one_smul]
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hB hn.le), div_mul_cancel₀ _ hn.ne']
  · rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ballUpper,
      Real.sqrt_sq (norm_nonneg a)]
    field_simp

/-- The lower ball endpoint is attained by `b = -(min B ‖a‖ / ‖a‖) a`. -/
theorem ballLower_attained (a : F) (ha : a ≠ 0) {B : ℝ} (hB : 0 ≤ B) :
    ‖(-(min B ‖a‖ / ‖a‖)) • a‖ ≤ B ∧
      ‖a + (-(min B ‖a‖ / ‖a‖)) • a‖ ^ 2 - ‖a‖ ^ 2 = ballLower (‖a‖ ^ 2) B := by
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hc : 0 ≤ min B ‖a‖ := le_min hB hn.le
  have hsum : a + (-(min B ‖a‖ / ‖a‖)) • a = (1 - min B ‖a‖ / ‖a‖) • a := by
    rw [sub_eq_add_neg, add_smul, one_smul]
  have hcoef : 0 ≤ 1 - min B ‖a‖ / ‖a‖ := by
    rw [sub_nonneg, div_le_one hn]
    exact min_le_right _ _
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg hc hn.le),
      div_mul_cancel₀ _ hn.ne']
    exact min_le_left _ _
  · rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef, ballLower,
      Real.sqrt_sq (norm_nonneg a)]
    have hgap : (1 - min B ‖a‖ / ‖a‖) * ‖a‖ = max 0 (‖a‖ - B) := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hn.ne']
      rcases le_total B ‖a‖ with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]
      · rw [min_eq_right h, max_eq_left (by linarith)]
        ring
    rw [← hgap]

end BallAttained

/-! ### Retained reconstruction margins (H19) -/

section Reconstruction

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem reconstruction_margin (a â b : F) {d B : ℝ} (hd : ‖a - â‖ ≤ d) (hB : ‖b‖ ≤ B) :
    |(2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2) - (2 * ⟪â, b⟫_ℝ + ‖b‖ ^ 2)| ≤ 2 * d * B := by
  have hdiff : (2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2) - (2 * ⟪â, b⟫_ℝ + ‖b‖ ^ 2) = 2 * ⟪a - â, b⟫_ℝ := by
    rw [inner_sub_left]; ring
  rw [hdiff, abs_mul, abs_two]
  have := abs_real_inner_le_norm (a - â) b
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  nlinarith [mul_le_mul hd hB (norm_nonneg b) hd0]

theorem reconstruction_margin_total (a â b : F) {d B : ℝ} (hd : ‖a - â‖ ≤ d) (hB : ‖b‖ ≤ B) :
    |(‖a + b‖ ^ 2 - ‖â‖ ^ 2) - (2 * ⟪â, b⟫_ℝ + ‖b‖ ^ 2)| ≤ 2 * d * B + 2 * ‖â‖ * d + d ^ 2 := by
  set e := a - â
  have ha : a = â + e := by simp [e]
  have hdiff : (‖a + b‖ ^ 2 - ‖â‖ ^ 2) - (2 * ⟪â, b⟫_ℝ + ‖b‖ ^ 2) =
      2 * ⟪e, b⟫_ℝ + 2 * ⟪â, e⟫_ℝ + ‖e‖ ^ 2 := by
    rw [ha, show â + e + b = â + (e + b) by abel, norm_add_sq_real, norm_add_sq_real,
      inner_add_right]
    ring
  rw [hdiff]
  have h1 := abs_real_inner_le_norm e b
  have h2 := abs_real_inner_le_norm â e
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have hb := mul_le_mul hd hB (norm_nonneg b) hd0
  have hâ := mul_le_mul_of_nonneg_left hd (norm_nonneg â)
  have he2 : ‖e‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg e) hd 2
  calc |2 * ⟪e, b⟫_ℝ + 2 * ⟪â, e⟫_ℝ + ‖e‖ ^ 2|
      ≤ |2 * ⟪e, b⟫_ℝ| + |2 * ⟪â, e⟫_ℝ| + |‖e‖ ^ 2| := abs_add_three _ _ _
    _ ≤ 2 * d * B + 2 * ‖â‖ * d + d ^ 2 := by
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg ‖e‖)]
      nlinarith

/-- The first margin is attained when `a - â` is parallel to `b`. -/
theorem reconstruction_margin_attained (â b : F) (hb : b ≠ 0) {d : ℝ} (hd : 0 ≤ d) :
    ‖(â + (d / ‖b‖) • b) - â‖ = d ∧
      (2 * ⟪â + (d / ‖b‖) • b, b⟫_ℝ + ‖b‖ ^ 2) - (2 * ⟪â, b⟫_ℝ + ‖b‖ ^ 2) = 2 * d * ‖b‖ := by
  have hn : 0 < ‖b‖ := norm_pos_iff.mpr hb
  refine ⟨?_, ?_⟩
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hd hn.le),
      div_mul_cancel₀ _ hn.ne']
  · rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
    ring

end Reconstruction

end
end Navier.Semantics.FreeSurfaceExposureCovariance

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.ball_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.ball_enclosure

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.ballLower_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.ballLower_nonpos

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.ballUpper_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.ballUpper_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.ball_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.ball_symmetric

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.ball_never_violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.ball_never_violation

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.ball_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.ball_accept_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.ballDecision_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.ballDecision_eq

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.ballDecision_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.ballDecision_guard

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.ballDecision_accept_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.ballDecision_accept_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.ballDecision_ne_violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.ballDecision_ne_violation

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.ballDecision_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.ballDecision_accept_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.ballDecision_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.ballDecision_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.ballUpper_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.ballUpper_attained

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.ballLower_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.ballLower_attained

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.reconstruction_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.reconstruction_margin

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.reconstruction_margin_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.reconstruction_margin_total

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.reconstruction_margin_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.reconstruction_margin_attained
