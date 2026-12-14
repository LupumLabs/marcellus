import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Probability.Moments.Variance

/-! Centered exposure covariance: the exact change `2 m + t`, its Cauchy-Schwarz
constraint, and the interval decision rule. `v`, `t`, `m` are the squared norms and the
inner product of the centered retained and omitted fields. -/

namespace Navier.Semantics.FreeSurfaceExposureCovariance

open Set
open scoped BigOperators InnerProductSpace

set_option autoImplicit false

noncomputable section

/-! ### Inner-product layer -/

section Inner

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem exposure_change (a b : F) : ‖a + b‖ ^ 2 - ‖a‖ ^ 2 = 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := by
  rw [norm_add_sq_real]
  ring

theorem cross_sq_le (a b : F) : ⟪a, b⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a b) 2

theorem exposure_change_floor (a b : F) : -‖a‖ ^ 2 ≤ 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := by
  rw [← exposure_change]
  nlinarith [sq_nonneg ‖a + b‖]

end Inner

/-- Moment triples of centered fields: `v = ‖a‖²`, `t = ‖b‖²`, `m = ⟪a, b⟫`. -/
structure Admissible (v t m : ℝ) : Prop where
  retained : 0 ≤ v
  omitted : 0 ≤ t
  cauchySchwarz : m ^ 2 ≤ v * t

theorem admissible_of_fields {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (a b : F) : Admissible (‖a‖ ^ 2) (‖b‖ ^ 2) ⟪a, b⟫_ℝ :=
  ⟨sq_nonneg _, sq_nonneg _, cross_sq_le a b⟩

/-- The universal floor `ΔV ≥ -v`, square-root free. -/
theorem Admissible.floor {v t m : ℝ} (h : Admissible v t m) : -v ≤ 2 * m + t := by
  by_contra hlt
  push Not at hlt
  have hv := h.retained
  have ht := h.omitted
  nlinarith [h.cauchySchwarz, sq_nonneg (v - t), mul_self_lt_mul_self (by linarith : 0 ≤ v + t)
    (by linarith : v + t < -2 * m)]

/-! ### Finite weighted probability layer -/

structure Weights (ι : Type*) [Fintype ι] where
  p : ι → ℝ
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

namespace Weights

variable {ι : Type*} [Fintype ι] (w : Weights ι)

def mean (f : ι → ℝ) : ℝ := ∑ i, w.p i * f i

/-- `E[f g] - E f E g`. -/
def cov (f g : ι → ℝ) : ℝ := w.mean (fun i => f i * g i) - w.mean f * w.mean g

/-- `ΔV = 2 m + t` with `m = cov r s` and `t = cov s s`. -/
def change (r s : ι → ℝ) : ℝ := 2 * w.cov r s + w.cov s s

theorem mean_const (c : ℝ) : w.mean (fun _ => c) = c := by
  simp only [mean, ← Finset.sum_mul, w.total, one_mul]

theorem cov_eq_centered (f g : ι → ℝ) :
    w.cov f g = ∑ i, w.p i * ((f i - w.mean f) * (g i - w.mean g)) := by
  have expand : ∀ i, w.p i * ((f i - w.mean f) * (g i - w.mean g)) =
      w.p i * (f i * g i) - w.mean g * (w.p i * f i) - w.mean f * (w.p i * g i) +
        w.mean f * w.mean g * w.p i := fun i => by ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, w.total]
  simp only [cov, mean]
  ring

theorem cov_comm (f g : ι → ℝ) : w.cov f g = w.cov g f := by
  simp only [cov, mul_comm (f _), mul_comm (w.mean f)]

theorem cov_add_left (f g h : ι → ℝ) :
    w.cov (fun i => f i + g i) h = w.cov f h + w.cov g h := by
  simp only [cov, mean, add_mul, Finset.sum_add_distrib, mul_add]
  ring

theorem cov_add_right (f g h : ι → ℝ) :
    w.cov f (fun i => g i + h i) = w.cov f g + w.cov f h := by
  rw [w.cov_comm, cov_add_left, w.cov_comm g, w.cov_comm h]

/-- Centering gives the exposure change: `V(r + s) - V(r) = 2 m + t`. -/
theorem change_eq (r s : ι → ℝ) :
    w.cov (fun i => r i + s i) (fun i => r i + s i) - w.cov r r = w.change r s := by
  rw [cov_add_left, cov_add_right, cov_add_right, w.cov_comm s r, change]
  ring

theorem change_eq_moments (r s : ι → ℝ) :
    w.change r s = 2 * (w.mean (fun i => r i * s i) - w.mean r * w.mean s) +
      (w.mean (fun i => s i ^ 2) - w.mean s ^ 2) := by
  simp only [change, cov, sq]

/-- The centered field `√p (f - E f)` as a Euclidean vector. -/
def centered (f : ι → ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => Real.sqrt (w.p i) * (f i - w.mean f))

theorem inner_centered (f g : ι → ℝ) : ⟪w.centered f, w.centered g⟫_ℝ = w.cov f g := by
  rw [cov_eq_centered, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [centered, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
  have hp := Real.mul_self_sqrt (w.nonneg i)
  calc Real.sqrt (w.p i) * (g i - w.mean g) * (Real.sqrt (w.p i) * (f i - w.mean f))
      = (Real.sqrt (w.p i) * Real.sqrt (w.p i)) * ((f i - w.mean f) * (g i - w.mean g)) := by
        ring
    _ = _ := by rw [hp]

theorem norm_centered_sq (f : ι → ℝ) : ‖w.centered f‖ ^ 2 = w.cov f f := by
  rw [← real_inner_self_eq_norm_sq, inner_centered]

/-- Finite weighted moments are exactly the inner-product layer. -/
theorem admissible (r s : ι → ℝ) : Admissible (w.cov r r) (w.cov s s) (w.cov r s) := by
  have h := admissible_of_fields (w.centered r) (w.centered s)
  rwa [norm_centered_sq, norm_centered_sq, inner_centered] at h

theorem change_eq_fields (r s : ι → ℝ) :
    w.change r s = 2 * ⟪w.centered r, w.centered s⟫_ℝ + ‖w.centered s‖ ^ 2 := by
  rw [inner_centered, norm_centered_sq, change]

end Weights

/-! ### General probability layer -/

section Measure

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {r s : Ω → ℝ}

theorem measure_change (hr : MemLp r 2 μ) (hs : MemLp s 2 μ) :
    Var[r + s; μ] - Var[r; μ] = 2 * (μ[r * s] - μ[r] * μ[s]) + (μ[s ^ 2] - μ[s] ^ 2) := by
  rw [variance_add hr hs, covariance_eq_sub hr hs, variance_eq_sub hs]
  ring

theorem measure_admissible (hr : MemLp r 2 μ) (hs : MemLp s 2 μ) :
    Admissible Var[r; μ] Var[s; μ] cov[r, s; μ] := by
  refine ⟨variance_nonneg _ _, variance_nonneg _ _, ?_⟩
  have quadratic : ∀ x : ℝ, 0 ≤ Var[r; μ] * (x * x) + 2 * cov[r, s; μ] * x + Var[s; μ] := by
    intro x
    have h := variance_nonneg (x • r + s) μ
    rw [variance_add (hr.const_smul x) hs, variance_smul, covariance_smul_left] at h
    linarith
  have hd := discrim_le_zero quadratic
  rw [discrim] at hd
  nlinarith

end Measure

/-! ### Decision rule -/

inductive Verdict
  | rejected
  | accept
  | violation
  | unresolved
  deriving DecidableEq

def WellFormed (L U eps : ℝ) : Prop := L ≤ U ∧ 0 ≤ eps

def AcceptCondition (L U eps : ℝ) : Prop := -eps ≤ L ∧ U ≤ eps

def ViolationCondition (L U eps : ℝ) : Prop := U < -eps ∨ eps < L

/-- Reject `L > U` or `eps < 0`; then non-strict Accept, strict Violation. -/
def verdict (L U eps : ℝ) : Verdict :=
  if U < L ∨ eps < 0 then .rejected
  else if -eps ≤ L ∧ U ≤ eps then .accept
  else if U < -eps ∨ eps < L then .violation
  else .unresolved

theorem not_wellFormed_iff {L U eps : ℝ} : ¬ WellFormed L U eps ↔ U < L ∨ eps < 0 := by
  simp only [WellFormed, not_and_or, not_le]

theorem accept_violation_disjoint {L U eps : ℝ} (hw : WellFormed L U eps)
    (ha : AcceptCondition L U eps) : ¬ ViolationCondition L U eps := by
  obtain ⟨hLU, he⟩ := hw
  obtain ⟨hL, hU⟩ := ha
  rintro (h | h) <;> linarith

theorem wellFormed_of_not_rejected {L U eps : ℝ} (h : ¬ (U < L ∨ eps < 0)) :
    WellFormed L U eps := by
  push Not at h
  exact ⟨h.1, h.2⟩

theorem verdict_rejected_iff {L U eps : ℝ} :
    verdict L U eps = .rejected ↔ ¬ WellFormed L U eps := by
  unfold verdict
  split_ifs with h1 h2 h3
  · exact iff_of_true rfl (not_wellFormed_iff.mpr h1)
  · exact iff_of_false (by decide) fun h => h (wellFormed_of_not_rejected h1)
  · exact iff_of_false (by decide) fun h => h (wellFormed_of_not_rejected h1)
  · exact iff_of_false (by decide) fun h => h (wellFormed_of_not_rejected h1)

theorem verdict_accept_iff {L U eps : ℝ} :
    verdict L U eps = .accept ↔ WellFormed L U eps ∧ AcceptCondition L U eps := by
  unfold verdict
  split_ifs with h1 h2 h3
  · exact iff_of_false (by decide) fun h => not_wellFormed_iff.mpr h1 h.1
  · exact iff_of_true rfl ⟨wellFormed_of_not_rejected h1, h2⟩
  · exact iff_of_false (by decide) fun h => h2 h.2
  · exact iff_of_false (by decide) fun h => h2 h.2

theorem verdict_violation_iff {L U eps : ℝ} :
    verdict L U eps = .violation ↔ WellFormed L U eps ∧ ViolationCondition L U eps := by
  unfold verdict
  split_ifs with h1 h2 h3
  · exact iff_of_false (by decide) fun h => not_wellFormed_iff.mpr h1 h.1
  · exact iff_of_false (by decide) fun h => accept_violation_disjoint h.1 h2 h.2
  · exact iff_of_true rfl ⟨wellFormed_of_not_rejected h1, h3⟩
  · exact iff_of_false (by decide) fun h => h3 h.2

theorem verdict_unresolved_iff {L U eps : ℝ} :
    verdict L U eps = .unresolved ↔
      WellFormed L U eps ∧ ¬ AcceptCondition L U eps ∧ ¬ ViolationCondition L U eps := by
  unfold verdict
  split_ifs with h1 h2 h3
  · exact iff_of_false (by decide) fun h => not_wellFormed_iff.mpr h1 h.1
  · exact iff_of_false (by decide) fun h => h.2.1 h2
  · exact iff_of_false (by decide) fun h => h.2.2 h3
  · exact iff_of_true rfl ⟨wellFormed_of_not_rejected h1, h2, h3⟩

/-- On well-formed input the three outcomes are exhaustive; they are disjoint as values. -/
theorem verdict_exhaustive {L U eps : ℝ} (hw : WellFormed L U eps) :
    verdict L U eps = .accept ∨ verdict L U eps = .violation ∨ verdict L U eps = .unresolved := by
  have hr : verdict L U eps ≠ .rejected := fun h => verdict_rejected_iff.mp h hw
  cases h : verdict L U eps <;> simp_all

theorem accept_sound {L U eps : ℝ} (h : verdict L U eps = .accept) :
    ∀ x ∈ Icc L U, |x| ≤ eps := by
  obtain ⟨_, hL, hU⟩ := verdict_accept_iff.mp h
  intro x hx
  exact abs_le.mpr ⟨hL.trans hx.1, hx.2.trans hU⟩

theorem violation_sound {L U eps : ℝ} (h : verdict L U eps = .violation) :
    ∀ x ∈ Icc L U, eps < |x| := by
  obtain ⟨⟨_, he⟩, hv⟩ := verdict_violation_iff.mp h
  intro x hx
  rcases hv with hv | hv
  · rw [abs_of_neg (by linarith [hx.2])]
    linarith [hx.2]
  · rw [abs_of_pos (by linarith [hx.1])]
    linarith [hx.1]

theorem accept_complete {L U eps : ℝ} (hw : WellFormed L U eps)
    (h : ∀ x ∈ Icc L U, |x| ≤ eps) : verdict L U eps = .accept := by
  refine verdict_accept_iff.mpr ⟨hw, ?_, ?_⟩
  · exact (abs_le.mp (h L ⟨le_rfl, hw.1⟩)).1
  · exact (abs_le.mp (h U ⟨hw.1, le_rfl⟩)).2

theorem violation_complete {L U eps : ℝ} (hw : WellFormed L U eps)
    (h : ∀ x ∈ Icc L U, eps < |x|) : verdict L U eps = .violation := by
  refine verdict_violation_iff.mpr ⟨hw, ?_⟩
  obtain ⟨hLU, he⟩ := hw
  have hL := h L ⟨le_rfl, hLU⟩
  have hU := h U ⟨hLU, le_rfl⟩
  by_cases hpos : eps < L
  · exact Or.inr hpos
  · left
    push Not at hpos
    have hLneg : L < -eps := by
      rcases lt_abs.mp hL with h' | h' <;> linarith
    by_contra hUge
    push Not at hUge
    have hUpos : eps < U := by
      rcases lt_abs.mp hU with h' | h' <;> linarith
    have h0 := h 0 ⟨by linarith, by linarith⟩
    rw [abs_zero] at h0
    linarith

theorem point_verdict {x eps : ℝ} (he : 0 ≤ eps) :
    verdict x x eps = if |x| ≤ eps then .accept else .violation := by
  split_ifs with h
  · exact accept_complete ⟨le_rfl, he⟩ fun y hy => by
      rw [show y = x from le_antisymm hy.2 hy.1]; exact h
  · push Not at h
    exact violation_complete ⟨le_rfl, he⟩ fun y hy => by
      rw [show y = x from le_antisymm hy.2 hy.1]; exact h

/-! ### Rules, soundness, completeness, uniqueness (S10, S11) -/

abbrev Rule := ℝ → ℝ → ℝ → Verdict

def Rule.Sound (R : Rule) : Prop :=
  ∀ L U eps, WellFormed L U eps →
    (R L U eps = .accept → ∀ x ∈ Icc L U, |x| ≤ eps) ∧
    (R L U eps = .violation → ∀ x ∈ Icc L U, eps < |x|)

def Rule.Complete (R : Rule) : Prop :=
  ∀ L U eps, WellFormed L U eps → R L U eps ≠ .rejected ∧
    ((∀ x ∈ Icc L U, |x| ≤ eps) → R L U eps = .accept) ∧
    ((∀ x ∈ Icc L U, eps < |x|) → R L U eps = .violation)

def Rule.DecidesPoints (R : Rule) : Prop :=
  ∀ x eps, 0 ≤ eps → R x x eps = .accept ∨ R x x eps = .violation

theorem verdict_rule_sound : Rule.Sound verdict :=
  fun _ _ _ _ => ⟨accept_sound, violation_sound⟩

theorem verdict_rule_complete : Rule.Complete verdict :=
  fun _ _ _ hw => ⟨fun h => verdict_rejected_iff.mp h hw, accept_complete hw, violation_complete hw⟩

theorem verdict_decides_points : Rule.DecidesPoints verdict := by
  intro x eps he
  rw [point_verdict he]
  split_ifs <;> simp

/-- S11, corrected: the intake rule is the only sound rule that is complete on intervals. -/
theorem sound_complete_rule_unique {R : Rule} (hs : R.Sound) (hc : R.Complete)
    {L U eps : ℝ} (hw : WellFormed L U eps) : R L U eps = verdict L U eps := by
  obtain ⟨hnr, hacc, hvio⟩ := hc L U eps hw
  obtain ⟨sa, sv⟩ := hs L U eps hw
  cases h : R L U eps with
  | rejected => exact absurd h hnr
  | accept => exact (accept_complete hw (sa h)).symm
  | violation => exact (violation_complete hw (sv h)).symm
  | unresolved =>
    symm
    refine verdict_unresolved_iff.mpr ⟨hw, fun ha => ?_, fun hv => ?_⟩
    · have := hacc (accept_sound (verdict_accept_iff.mpr ⟨hw, ha⟩))
      rw [h] at this
      exact Verdict.noConfusion this
    · have := hvio (violation_sound (verdict_violation_iff.mpr ⟨hw, hv⟩))
      rw [h] at this
      exact Verdict.noConfusion this

/-- A sound rule that decides every point interval agrees with the intake rule on points. -/
theorem sound_point_rule_agrees {R : Rule} (hs : R.Sound) (hp : R.DecidesPoints)
    {x eps : ℝ} (he : 0 ≤ eps) : R x x eps = verdict x x eps := by
  obtain ⟨sa, sv⟩ := hs x x eps ⟨le_rfl, he⟩
  rcases hp x eps he with h | h
  · rw [h, accept_complete ⟨le_rfl, he⟩ (sa h)]
  · rw [h, violation_complete ⟨le_rfl, he⟩ (sv h)]

/-- The four strictness variants of the intake thresholds. -/
def acceptRaw : Bool → ℝ → ℝ → ℝ → Prop
  | true, L, U, eps => -eps < L ∧ U < eps
  | false, L, U, eps => -eps ≤ L ∧ U ≤ eps

def violationRaw : Bool → ℝ → ℝ → ℝ → Prop
  | true, L, U, eps => U < -eps ∨ eps < L
  | false, L, U, eps => U ≤ -eps ∨ eps ≤ L

open Classical in
def thresholdRule (strictAccept strictViolation : Bool) : Rule := fun L U eps =>
  if U < L ∨ eps < 0 then .rejected
  else if acceptRaw strictAccept L U eps then .accept
  else if violationRaw strictViolation L U eps then .violation
  else .unresolved

theorem thresholdRule_intake : thresholdRule false true = verdict := by
  funext L U eps
  unfold thresholdRule verdict
  simp only [acceptRaw, violationRaw]
  split_ifs <;> rfl

/-- S11, corrected: among the strictness variants, sound and deciding every point interval
singles out non-strict Accept with strict Violation. -/
theorem thresholdRule_unique (a b : Bool) :
    ((thresholdRule a b).Sound ∧ (thresholdRule a b).DecidesPoints) ↔ (a = false ∧ b = true) := by
  constructor
  · rintro ⟨hs, hp⟩
    cases a <;> cases b
    · exfalso
      have h : thresholdRule false false 1 2 1 = .violation := by
        norm_num [thresholdRule, acceptRaw, violationRaw]
      have := (hs 1 2 1 ⟨by norm_num, by norm_num⟩).2 h 1 ⟨le_rfl, by norm_num⟩
      norm_num at this
    · exact ⟨rfl, rfl⟩
    · exfalso
      have h : thresholdRule true false 1 1 1 = .violation := by
        norm_num [thresholdRule, acceptRaw, violationRaw]
      have := (hs 1 1 1 ⟨le_rfl, zero_le_one⟩).2 h 1 ⟨le_rfl, le_rfl⟩
      norm_num at this
    · exfalso
      have h : thresholdRule true true 1 1 1 = .unresolved := by
        norm_num [thresholdRule, acceptRaw, violationRaw]
      rcases hp 1 1 zero_le_one with h' | h' <;> rw [h] at h' <;> exact Verdict.noConfusion h'
  · rintro ⟨rfl, rfl⟩
    rw [thresholdRule_intake]
    exact ⟨verdict_rule_sound, verdict_decides_points⟩

/-! ### Hull completeness (S10) -/

theorem accept_complete_on_hull {S : Set ℝ} {L U eps : ℝ} (hne : S.Nonempty)
    (hL : IsGLB S L) (hU : IsLUB S U) (he : 0 ≤ eps) (hok : ∀ x ∈ S, |x| ≤ eps) :
    verdict L U eps = .accept := by
  obtain ⟨x, hx⟩ := hne
  refine verdict_accept_iff.mpr ⟨⟨(hL.1 hx).trans (hU.1 hx), he⟩, ?_, ?_⟩
  · exact hL.2 fun y hy => (abs_le.mp (hok y hy)).1
  · exact hU.2 fun y hy => (abs_le.mp (hok y hy)).2

/-- S10, corrected: violation is complete when the consistent values form a closed interval. -/
theorem violation_complete_on_closed_interval {S : Set ℝ} {L U eps : ℝ} (hS : S.OrdConnected)
    (hL : IsLeast S L) (hU : IsGreatest S U) (he : 0 ≤ eps) (hbad : ∀ x ∈ S, eps < |x|) :
    verdict L U eps = .violation :=
  violation_complete ⟨hU.2 hL.1, he⟩ fun x hx => hbad x (hS.out hL.1 hU.1 hx)

end
end Navier.Semantics.FreeSurfaceExposureCovariance

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.exposure_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.exposure_change

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.cross_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.cross_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.exposure_change_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.exposure_change_floor

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.admissible_of_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.admissible_of_fields

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Admissible.floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Admissible.floor

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.mean_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.mean_const

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.cov_eq_centered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.cov_eq_centered

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.cov_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.cov_comm

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.cov_add_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.cov_add_left

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.cov_add_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.cov_add_right

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.change_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.change_eq

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.change_eq_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.change_eq_moments

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.inner_centered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.inner_centered

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.norm_centered_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.norm_centered_sq

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.admissible

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.Weights.change_eq_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.Weights.change_eq_fields

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.measure_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.measure_change

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.measure_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.measure_admissible

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.not_wellFormed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.not_wellFormed_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.accept_violation_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.accept_violation_disjoint

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.wellFormed_of_not_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.wellFormed_of_not_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.verdict_rejected_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.verdict_rejected_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.verdict_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.verdict_accept_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.verdict_violation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.verdict_violation_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.verdict_unresolved_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.verdict_unresolved_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.verdict_exhaustive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.verdict_exhaustive

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.accept_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.accept_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.violation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.violation_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.accept_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.accept_complete

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.violation_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.violation_complete

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.point_verdict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.point_verdict

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.verdict_rule_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.verdict_rule_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.verdict_rule_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.verdict_rule_complete

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.verdict_decides_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.verdict_decides_points

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.sound_complete_rule_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.sound_complete_rule_unique

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.sound_point_rule_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.sound_point_rule_agrees

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.thresholdRule_intake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.thresholdRule_intake

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.thresholdRule_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.thresholdRule_unique

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.accept_complete_on_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.accept_complete_on_hull

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.violation_complete_on_closed_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.violation_complete_on_closed_interval
