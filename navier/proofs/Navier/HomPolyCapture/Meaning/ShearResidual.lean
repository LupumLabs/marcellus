import Navier.HomPolyCapture.LinearWronskianRefinement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Exact residual energies from untrusted polynomial primitives -/

namespace Navier.HomPolyCapture.Meaning.ShearResidual

open Aeneas Aeneas.Std Aeneas.Std.WP Result NavierHomPolyCapture hom_poly.kernel
open Soundness Refinement MulDerivRefinement LinearWronskianRefinement I320ElevateEqualRefinement

set_option autoImplicit false
noncomputable section

def value (p : HomPoly) : ℝ → ℝ :=
  homEval p.degree.val fun k => (i256Val (polyCoeff p k) : ℝ)

structure Channel where
  center : HomPoly
  clock : I256
  rhs : HomPoly
  factor : I256
  primitive : HomPoly
  scale : I256

def Channel.Accepted (c : Channel) : Prop :=
  check_residual_energy_primitive c.center c.clock c.rhs c.factor c.primitive c.scale =
    ok HomStatus.Ok

def Channel.defect (c : Channel) (u : ℝ) : ℝ :=
  i256Val c.clock * deriv (value c.center) u + i256Val c.factor * value c.rhs u

private theorem step_ok (m : Result HomPolyResult) (k : HomPolyResult → Result HomStatus)
    (h : (do
      let r ← m
      let failed ← core.cmp.PartialEq.ne.trait_default
        HomStatus.Insts.CoreCmpPartialEqHomStatus r.status HomStatus.Ok
      if failed then ok r.status else k r) = ok HomStatus.Ok) :
    ∃ r, m = ok r ∧ r.status = HomStatus.Ok ∧ k r = ok HomStatus.Ok := by
  obtain ⟨r, hr, h⟩ := bind_normal _ _ _ h
  refine ⟨r, hr, ?_⟩
  rw [homStatus_ne_ok_spec, bind_tc_ok] at h
  cases hs : r.status <;> simp_all [isHomOk]

variable {c : Channel}

/-- The signed defect uses the derivative of the decoded center at every real time. -/
theorem Channel.Accepted.density (h : c.Accepted) :
    0 < (i256Val c.scale : ℝ) ∧ ∀ u : ℝ, HasDerivAt (value c.primitive)
      ((i256Val c.scale : ℝ) * c.defect u ^ 2) u := by
  unfold Accepted check_residual_energy_primitive at h
  obtain ⟨canonical, hc, _⟩ := spec_imp_exists (i256_is_canonical_spec c.scale)
  rw [hc, bind_tc_ok] at h
  cases canonical <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · cases h
  cases hs : c.scale.negative with
  | true => simp [hs] at h
  | false =>
    obtain ⟨b, hb, hzero⟩ := spec_imp_exists (i256_mag_is_zero_spec c.scale)
    simp only [hs, Bool.false_eq_true, ↓reduceIte, hb, bind_tc_ok] at h
    cases b with
    | true => simp at h
    | false =>
      constructor
      · have hn : 0 < mag4Val c.scale.limbs := Nat.pos_of_ne_zero (by simp_all)
        simp [i256Val, hs, hn]
      obtain ⟨v, hv, ov, h⟩ := step_ok _ _ h
      obtain ⟨r, hr, or', h⟩ := step_ok _ _ h
      obtain ⟨s, hs', os, h⟩ := step_ok _ _ h
      obtain ⟨e, he, oe, h⟩ := step_ok _ _ h
      obtain ⟨d, hd, od, h⟩ := step_ok _ _ h
      intro u
      have vel := (hom_deriv_sound_end_to_end _ _ hv ov).2 u
      have residual := (hom_add_aligned_sound_end_to_end _ _ _ _ _ hr or').2.2.2.2 u
      have square := (hom_mul_sound_end_to_end _ _ _ hs' os).2.2.2 u
      have energy := (hom_add_aligned_sound_end_to_end _ _ _ _ _ he oe).2.2.2.2 u
      have density := (hom_deriv_sound_end_to_end _ _ hd od).2 u
      have zero : i256Val I256_ZERO = 0 := by unfold I256_ZERO; rfl
      rw [hom_equal_sound_end_to_end _ _ h u, energy, zero, Int.cast_zero, zero_mul,
        add_zero, square, residual] at density
      unfold defect value
      rw [vel.deriv, sq]
      exact density

private theorem smooth (p : HomPoly) : ContDiff ℝ 1 (value p) := by
  unfold value homEval
  fun_prop

/-- Match the two decoded weights separately. Changing the sign of the
clock handles a reversed derivative in the same increasing coordinate. -/
theorem Channel.scaled_defect (c : Channel) {a b decode y f : ℝ} (hab : a < b)
    (clock : decode * (i256Val c.clock : ℝ) * (b-a) = y)
    (rhs : decode * (i256Val c.factor : ℝ) = -f) (s : ℝ) :
    deriv (fun t => y * value c.center ((t-a)/(b-a))) s -
        f * value c.rhs ((s-a)/(b-a)) = decode * c.defect ((s-a)/(b-a)) := by
  have localTime := ((hasDerivAt_id' s).sub_const a).div_const (b-a)
  have center := ((smooth c.center).differentiable one_ne_zero ((s-a)/(b-a))).hasDerivAt
  have rate := ((center.comp s localTime).const_mul y).deriv
  simp only [Function.comp_def] at rate
  rw [rate, ← clock, ← neg_eq_iff_eq_neg.mpr rhs]
  unfold defect
  field_simp [(sub_pos.mpr hab).ne']
  ring

theorem Channel.continuous_defect (c : Channel) : Continuous c.defect := by
  exact (continuous_const.mul ((smooth _).continuous_deriv le_rfl)).add
    (continuous_const.mul (smooth _).continuous)

theorem Channel.Accepted.integral (h : c.Accepted) (a b : ℝ) :
    (∫ u in a..b, c.defect u ^ 2) =
      (value c.primitive b - value c.primitive a) / (i256Val c.scale : ℝ) := by
  obtain ⟨pos, rate⟩ := h.density
  rw [eq_div_iff pos.ne', mul_comm, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => rate u)
    ((continuous_const.mul (c.continuous_defect.pow 2)).intervalIntegrable a b)

def Channel.mass (c : Channel) : ℝ :=
  ((i256Val (polyCoeff c.primitive c.primitive.degree.val) : ℝ) -
    i256Val (polyCoeff c.primitive 0)) / (i256Val c.scale : ℝ)

/-- Even an elevated primitive with a nonzero integration constant reads out exactly. -/
theorem Channel.Accepted.unit (h : c.Accepted) :
    (∫ u in (0 : ℝ)..1, c.defect u ^ 2) = c.mass := by
  rw [h.integral]
  unfold Channel.mass value homEval
  congr 2
  · rw [Finset.sum_eq_single c.primitive.degree.val]
    · simp
    · intro k hk ne
      simp only [Finset.mem_range] at hk
      simp [zero_pow (show c.primitive.degree.val - k ≠ 0 by omega)]
    · simp
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ ne
      simp [zero_pow ne]
    · simp

/-- Direct checker statement for the homogeneous kernel ledger. -/
theorem check_residual_energy_primitive_sound (c : Channel)
    (acceptance : check_residual_energy_primitive c.center c.clock c.rhs c.factor
      c.primitive c.scale = ok HomStatus.Ok) :
    0 < (i256Val c.scale : ℝ) ∧ (∫ u in (0 : ℝ)..1, c.defect u ^ 2) = c.mass :=
  ⟨(Channel.Accepted.density acceptance).1, Channel.Accepted.unit acceptance⟩

end
end Navier.HomPolyCapture.Meaning.ShearResidual

/-- info: 'Navier.HomPolyCapture.Meaning.ShearResidual.Channel.Accepted.unit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearResidual.Channel.Accepted.unit

/-- info: 'Navier.HomPolyCapture.Meaning.ShearResidual.Channel.scaled_defect' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearResidual.Channel.scaled_defect
