import Navier.Analysis.ShearQuartic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Local rise of the optimized quartic

Differentiate the signed numerator twice. A small box at the peak bounds
the first derivative. One wider box bounds its variation by the mean
value theorem.
-/

namespace Navier.Shear.Nonlinear

open Real Set Polynomial

set_option autoImplicit false

private def powerTerm (m : Term) : Term :=
  { m with degree := m.degree - 1, num := m.num * m.degree }

private def decayTerm (m : Term) : Term :=
  { m with num := m.num * m.decay }

private structure Signed where
  pos : List Term
  neg : List Term

private def Signed.diff (s : Signed) : Signed :=
  ⟨s.pos.map powerTerm ++ s.neg.map decayTerm, s.neg.map powerTerm ++ s.pos.map decayTerm⟩

private def terms : Signed := ⟨positiveTerms, negativeTerms⟩

noncomputable section

private def Signed.value (s : Signed) (t : ℝ) :=
  eval s.pos (exp (-t)) t - eval s.neg (exp (-t)) t

private theorem term_deriv (m : Term) (t : ℝ) :
    HasDerivAt (fun u => m.eval (exp (-u)) u)
      ((powerTerm m).eval (exp (-t)) t - (decayTerm m).eval (exp (-t)) t) t := by
  have hx := (hasDerivAt_id' t).neg.exp.pow m.decay
  have hc := hx.const_mul ((m.num : ℝ) / m.den.val)
  convert! hc.mul ((hasDerivAt_id' t).pow m.degree) using 1
  simp only [Term.eval, powerTerm, decayTerm, Nat.cast_mul, Pi.pow_apply, Pi.neg_apply]
  cases m.decay <;> simp only [Nat.cast_zero, Nat.cast_succ, Nat.add_sub_cancel, pow_succ] <;> ring

private theorem list_deriv (ms : List Term) (t : ℝ) :
    HasDerivAt (fun u => eval ms (exp (-u)) u)
      (eval (ms.map powerTerm) (exp (-t)) t - eval (ms.map decayTerm) (exp (-t)) t) t := by
  induction ms with
  | nil => simpa [eval] using hasDerivAt_const t (0 : ℝ)
  | cons m ms ih =>
    simp only [eval, List.map_cons, List.sum_cons, add_sub_add_comm] at ih ⊢
    exact (term_deriv m t).add ih

private theorem Signed.deriv (s : Signed) (t : ℝ) :
    HasDerivAt s.value (s.diff.value t) t := by
  convert! (list_deriv s.pos t).sub (list_deriv s.neg t) using 1
  simp only [value, diff, eval, List.map_append, List.sum_append]
  ring

variable {T t : ℝ}

private theorem Signed.box (s : Signed) (x y X Y B : ℕ)
    (hx : exp (-t) ∈ Icc (x / 10^9 : ℝ) (X / 10^9))
    (hy : t ∈ Icc (y / 10^9 : ℝ) (Y / 10^9))
    (hi : floorSum s.pos X Y + s.pos.length ≤ floorSum s.neg x y + B * 10^10)
    (lo : floorSum s.neg X Y + s.neg.length ≤ floorSum s.pos x y + B * 10^10) :
    |s.value t| ≤ B := by
  have bounds := enclose_box hx hy
  have h₁ := (Nat.cast_le (α := ℝ)).mpr hi
  have h₂ := (Nat.cast_le (α := ℝ)).mpr lo
  push_cast at h₁ h₂
  rw [value, abs_le]
  exact ⟨by linarith only [h₂, (bounds s.pos).1, (bounds s.neg).2],
    by linarith only [h₁, (bounds s.pos).2, (bounds s.neg).1]⟩

/-- Keep the signs of both derivative contributions, including the
time powers. The peak coordinate and time have different precisions. -/
theorem LinearPeak.numerator_slope (p : LinearPeak T) :
    -deriv numerator T * 10^10 ∈ Icc (17657942482 : ℝ) 17657942867 := by
  have box := enclose_box_at 14 (t := T) (x := 52293663821004) (X := 52293663821005)
    (y := 64829497290000) (Y := 64829497291000)
    (by constructor <;> norm_num <;> linarith [p.coordinate.1, p.coordinate.2])
    (by constructor <;> norm_num <;> linarith [p.time.1, p.time.2])
  let s := terms.diff
  have lower : floorSum s.pos 52293663821005 64829497291000 14 + s.pos.length +
      17657942482 ≤ floorSum s.neg 52293663821004 64829497290000 14 := by decide +kernel
  have upper : floorSum s.neg 52293663821005 64829497291000 14 + s.neg.length ≤
      floorSum s.pos 52293663821004 64829497290000 14 + 17657942867 := by decide +kernel
  have lo := (Nat.cast_le (α := ℝ)).mpr lower
  have hi := (Nat.cast_le (α := ℝ)).mpr upper
  push_cast at lo hi
  rw [show deriv numerator T = s.value T from (terms.deriv T).deriv, Signed.value]
  exact ⟨by linarith only [lo, (box s.pos).2, (box s.neg).1],
    by linarith only [hi, (box s.pos).1, (box s.neg).2]⟩

theorem numerator_hasDerivAt (t : ℝ) : HasDerivAt numerator (deriv numerator t) t :=
  (terms.deriv t).differentiableAt.hasDerivAt

private theorem slope (p : LinearPeak T) : |terms.diff.value T| ≤ 2 := by
  have h := p.numerator_slope
  rw [show deriv numerator T = terms.diff.value T from (terms.deriv T).deriv] at h
  exact abs_le.mpr ⟨by linarith only [h.2], by linarith only [h.1]⟩

private theorem curvature (p : LinearPeak T) (near : |t - T| ≤ 1 / 40) :
    |terms.diff.diff.value t| ≤ 32000 := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (t - T)) (exp_pos (-t)).le
  rw [← exp_add, show -t + (t - T) = -T by ring] at h
  have e := mul_le_mul_of_nonneg_left (abs_le.mp near).1 (exp_pos (-t)).le
  exact terms.diff.diff.box 0 0 537000000 675000000 32000
    (by constructor <;> norm_num <;> linarith only [h, e, p.coordinate.2, exp_pos (-t)])
    (by constructor <;> norm_num <;> linarith [p.time.1, p.time.2, abs_le.mp near])
    (by decide +kernel) (by decide +kernel)

private theorem Signed.increment (s : Signed) {L : ℝ}
    (bound : ∀ u, |u - T| ≤ |t - T| → |s.diff.value u| ≤ L) :
    |s.value t - s.value T| ≤ L * |t - T| := by
  have h := (convex_closedBall T |t - T|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := s.diff.value) (C := L) (fun u _ => (s.deriv u).hasDerivWithinAt)
    (fun u hu => by rw [Real.norm_eq_abs]; exact bound u (by simpa [Real.dist_eq] using hu))
    (Metric.mem_closedBall_self (abs_nonneg _))
    (show t ∈ Metric.closedBall T |t - T| by simp [Real.dist_eq])
  simpa only [Real.norm_eq_abs] using h

private theorem numerator_rise (p : LinearPeak T) (near : |t - T| ≤ 1 / 40) :
    numerator t - numerator T ≤ (2 + 32000 * |t - T|) * |t - T| := by
  refine (le_abs_self _).trans (terms.increment (t := t) (T := T) ?_)
  intro u hu
  have h := terms.diff.increment (t := u) (T := T)
    (fun _ hv => curvature p (hv.trans (hu.trans near)))
  linarith only [h, hu, slope p, abs_sub_abs_le_abs_sub (terms.diff.value u) (terms.diff.value T)]

/-- Near the peak the quadratic part of the rise can be absorbed by the
linear energy gap after scaling by the squared amplitude. -/
theorem LinearPeak.wide_rise (p : LinearPeak T) (ht : t ∈ Icc (0 : ℝ) 1)
    (near : |t - T| ≤ 1 / 40) :
    quartic t - quartic T ≤ 4 * |t - T| + 52000 * |t - T|^2 := by
  have pos : 0 < G t := by linarith [(gain_range ht).1]
  have peak : 0 < G T := pos.trans_le (p.max ht)
  have neg : quartic T ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (by linarith only [p.numerator_bound]) peak.le
  have eq : quartic T * G T = numerator T := div_mul_cancel₀ _ peak.ne'
  apply le_of_mul_le_mul_right _ pos
  rw [sub_mul, show quartic t * G t = numerator t from div_mul_cancel₀ _ pos.ne']
  linarith only [eq, numerator_rise p near, abs_nonneg (t - T), sq_nonneg |t - T|,
    mul_le_mul_of_nonpos_left (p.max ht) neg, mul_le_mul_of_nonneg_right (gain_range ht).1
      (show 0 ≤ 4 * |t - T| + 52000 * |t - T|^2 by positivity)]

theorem LinearPeak.local_rise (p : LinearPeak T) (ht : t ∈ Icc (0 : ℝ) 1)
    (near : |t - T| ≤ 1 / 50) :
    quartic t - quartic T ≤ 10 * |t - T| + 100000 * |t - T|^2 := by
  linarith only [p.wide_rise ht (by linarith only [near]), abs_nonneg (t-T), sq_nonneg |t-T|]

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.wide_rise' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.wide_rise

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.local_rise' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.local_rise

/-- info: 'Navier.Shear.Nonlinear.LinearPeak.numerator_slope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LinearPeak.numerator_slope
