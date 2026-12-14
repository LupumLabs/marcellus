import Max.Hypotheses.Electrostatics.KernelJetsSymmetryBasic

/-! # The transition for quartic and sextic separation

The meridian restriction is a cubic in squared height. At the critical
latitude, evaluation on the diagonal is a negative combination of two
meridian evaluations. Beyond it the pole supplies a third node.
The determinant of the required moments factors
as the transition quartic times a nonvanishing square.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic
open scoped RealInnerProductSpace

def transition (x : ℝ) := 105*x^4 - 56*x^3 - 10*x^2 - 8*x + 1

private theorem exists_transition :
    ∃ x ∈ Set.Icc (0.10479809:ℝ) 0.10479810, transition x = 0 :=
  intermediate_value_Icc' (by norm_num) (show ContinuousOn transition _ by
    unfold transition; fun_prop) (by norm_num [Set.mem_Icc, transition])

/-- The unique root of the transition polynomial in [1/10, 1/9]. -/
def threshold : ℝ := exists_transition.choose

theorem threshold_bounds : 0.10479809 ≤ threshold ∧ threshold ≤ 0.10479810 :=
  exists_transition.choose_spec.1

theorem threshold_root : transition threshold = 0 := exists_transition.choose_spec.2

theorem transition_decreasing : StrictAntiOn transition (Set.Icc (0:ℝ) (1/9)) := by
  intro x hx y hy h
  have h₂ := pow_le_pow_left₀ hx.1 h.le 2
  have h₃ := pow_le_pow_left₀ hx.1 h.le 3
  have cap : x^2 + y^2 ≤ 2/81 := by
    linarith [pow_le_pow_left₀ hx.1 hx.2 2, pow_le_pow_left₀ hy.1 hy.2 2]
  unfold transition
  nlinarith only [h, h₂, h₃, mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr cap)]

theorem threshold_unique {s : ℝ} (lo : 0 ≤ s) (hi : s ≤ 1/9) (root : transition s = 0) :
    s = threshold :=
  transition_decreasing.injOn ⟨lo, hi⟩
    ⟨by linarith [threshold_bounds.1], by linarith [threshold_bounds.2]⟩
    (root.trans threshold_root.symm)

namespace Critical

/-- Negative four times the diagonal evaluation on meridian powers 1,t,t²,t³. -/
def w₀ (x : ℝ) := 105*x^3 - 210*x^2 + 105*x - 4
def w₁ (x : ℝ) := 84*x^3 - 175*x^2 + 94*x - 7
def w₂ (x : ℝ) := 63*x^3 - 136*x^2 + 75*x - 6
def w₃ (x : ℝ) := 46*x^3 - 105*x^2 + 60*x - 5

theorem determinant (x : ℝ) :
    w₁ x * w₃ x - w₂ x ^ 2 = -(1-x)^2 * transition x := by
  unfold w₁ w₂ w₃ transition
  ring

/-- Location of the interior double contact on the meridian. -/
def contact := w₂ threshold / w₁ threshold

private theorem bounds : 0 < w₁ threshold ∧
    0.4277 ≤ contact ∧ contact ≤ 0.4278 := by
  obtain ⟨lo, hi⟩ := threshold_bounds
  have h₂ := pow_le_pow_left₀ (by norm_num) lo 2
  have h₃ := pow_le_pow_left₀ (by norm_num) lo 3
  have h₂' := pow_le_pow_left₀ (by linarith) hi 2
  have h₃' := pow_le_pow_left₀ (by linarith) hi 3
  have pos : 0 < w₁ threshold := by unfold w₁; linarith
  unfold contact
  rw [le_div_iff₀ pos, div_le_iff₀ pos]
  refine ⟨pos, ?_, ?_⟩ <;> unfold w₁ w₂ <;> linarith

theorem contact_bounds : 0.4277 ≤ contact ∧ contact ≤ 0.4278 := bounds.2

theorem first : w₁ threshold * contact = w₂ threshold :=
  mul_div_cancel₀ _ (by linarith [bounds.1] : w₁ threshold ≠ 0)

theorem second : w₂ threshold * contact = w₃ threshold := by
  have h := determinant threshold
  rw [threshold_root, mul_zero] at h
  apply mul_left_cancel₀ (show w₁ threshold ≠ 0 by linarith [bounds.1])
  rw [mul_left_comm, first]
  nlinarith only [h]

def axis (A B C D t : ℝ) :=
  symFour A B t ((1-t)^2) + symSix C D t ((1-t)^2)

def diagonal (A B C D t : ℝ) :=
  symFour A B t (-((1-t)^2)) + symSix C D t (-((1-t)^2))

/-- Interpolate the meridian cubic at 0, u and 1. Its cubic remainder
drops out when u matches the two consecutive moment differences. -/
private theorem extrapolate (A B C D x u : ℝ)
    (matchMoments : w₂ x - w₃ x = u*(w₁ x-w₂ x)) :
    4*u*(1-u)*diagonal A B C D x +
      (1-u)*(u*(w₀ x-w₁ x)-(w₁ x-w₂ x))*axis A B C D 0 +
      (w₁ x-w₂ x)*axis A B C D u +
      u*(w₂ x-u*w₁ x)*axis A B C D 1 = 0 := by
  unfold diagonal axis symFour symSix w₀ w₁ w₂ w₃ at *
  linear_combination u*(1-u)*(231*C/16 + 11*D)*matchMoments

theorem incompatible {A B C D x : ℝ} (lo : threshold ≤ x) (hi : x ≤ 1/9)
    (mer : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 < axis A B C D t)
    (diag : 0 < diagonal A B C D x) : False := by
  have low : 0.104 ≤ x := by linarith [threshold_bounds.1]
  have pos : 0 < x := by linarith
  have small : 0 < 1-x := by linarith
  have cap := pow_le_pow_left₀ pos.le hi 2
  have h₂ : 0 < w₂ x - w₃ x := by
    rw [show w₂ x - w₃ x = (1-x)*(14*x-17*x^2-1) by unfold w₂ w₃; ring]
    exact mul_pos small (by linarith)
  have h₁ : w₂ x - w₃ x < w₁ x - w₂ x := by
    rw [← sub_pos, show w₁ x - w₂ x - (w₂ x - w₃ x) = 4*x*(1-x)^2 by
      unfold w₁ w₂ w₃; ring]
    positivity
  have den := h₂.trans h₁
  let u := (w₂ x - w₃ x)/(w₁ x - w₂ x)
  have hu : 0 < u := div_pos h₂ den
  have hu' : u < 1 := (div_lt_one den).mpr h₁
  have eq : w₂ x - w₃ x = u*(w₁ x-w₂ x) := (div_mul_cancel₀ _ den.ne').symm
  have atZero : 0 < u*(w₀ x-w₁ x)-(w₁ x-w₂ x) := by
    apply pos_of_mul_pos_left _ den.le
    rw [sub_mul, mul_right_comm, ← eq]
    have id : (w₂ x - w₃ x)*(w₀ x-w₁ x) - (w₁ x-w₂ x)*(w₁ x-w₂ x) =
        4*(1-x)^4*(14*x-21*x^2-1) := by unfold w₀ w₁ w₂ w₃; ring
    rw [id]
    exact mul_pos (by positivity) (by linarith)
  have atPole : 0 ≤ w₂ x-u*w₁ x := by
    have neg : transition x ≤ 0 := (transition_decreasing.antitoneOn
      ⟨by linarith [threshold_bounds.1], by linarith [threshold_bounds.2]⟩
      ⟨pos.le,hi⟩ lo).trans_eq threshold_root
    apply nonneg_of_mul_nonneg_left _ den
    rw [sub_mul, mul_right_comm u, ← eq]
    linarith only [determinant x, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1-x)) neg]
  have a := mer 0 le_rfl zero_le_one
  have b := mer u hu.le hu'.le
  have c := mer 1 zero_le_one le_rfl
  have v := sub_pos.mpr hu'
  have h := extrapolate A B C D x u eq
  exact (show 0 < 4*u*(1-u)*diagonal A B C D x +
      (1-u)*(u*(w₀ x-w₁ x)-(w₁ x-w₂ x))*axis A B C D 0 +
      (w₁ x-w₂ x)*axis A B C D u + u*(w₂ x-u*w₁ x)*axis A B C D 1 by positivity).ne h.symm

end Critical

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
