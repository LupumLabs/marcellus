import Navier.Analysis.ShearColumnPassive
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
#. A two-mode obstruction to closing the column line

A skew transport between a slow and a fast mode obeys the exact energy
balance and the projected growth bound, even with 2 reduced to 1.091.
Allowing the skew rate to vary freely under this bound already defeats
the proposed line at spend four without any scalar launch. This is a
counterexample in a relaxation. No transverse velocity is constructed.
-/

namespace Navier.Shear.Nonlinear.Column.TwoMode

open Set Real

set_option autoImplicit false
noncomputable section

private def rad (t : ℝ) := 1 + 2 * 1.14^2 * (t + 1 - exp t)

def slow (t : ℝ) := 1.14 * (1 - exp (-t))
def fast (t : ℝ) := exp (-t) * √(rad t)
def rate (t : ℝ) := 1.14 / √(rad t)

private def total (t : ℝ) := slow t ^ 2 + fast t ^ 2
private def source (t : ℝ) := 3 * 1.14 * (1 - exp (-t))^2

variable {T t : ℝ}

private theorem chord (y z : ℝ) (hz : z ∈ Icc 0 1) :
    exp (z * y) ≤ 1 - z + z * exp y := by
  have h := convexOn_exp.2 (mem_univ 0) (mem_univ y)
    (sub_nonneg.mpr hz.2) hz.1 (sub_add_cancel 1 z)
  simpa only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] using h

/-- The radicand has enough room to absorb the roll decay. -/
private theorem rad_bound (peak : LinearPeak T) (ht : t ∈ Icc 0 T) :
    exp (-t)^2 ≤ rad t := by
  have pos : 0 < T := by linarith only [peak.time.1]
  have cap : exp T ≤ 1.913 := by
    apply le_of_mul_le_mul_left _ (exp_pos (-T))
    rw [← exp_add, neg_add_cancel, exp_zero]
    linarith only [peak.coordinate.1]
  have endpt : exp (-T)^2 ≤ rad T := by
    unfold rad
    linarith only [pow_le_pow_left₀ (exp_pos _).le peak.coordinate.2.le 2, peak.time.1, cap]
  let z := t / T
  have hz : z ∈ Icc 0 1 := ⟨div_nonneg ht.1 pos.le, (div_le_one pos).mpr ht.2⟩
  have eq : z * T = t := div_mul_cancel₀ _ pos.ne'
  have a := chord T z hz
  have b := chord (-T + -T) z hz
  rw [eq] at a
  rw [mul_add, mul_neg, eq, exp_add, exp_add, ← sq, ← sq] at b
  have term := mul_le_mul_of_nonneg_left endpt hz.1
  unfold rad at term ⊢
  linarith only [a, b, term, eq]

/-- The two coupling coefficients are exactly opposite. -/
theorem equations (peak : LinearPeak T) (ht : t ∈ Icc 0 T) :
    HasDerivAt slow (rate t * fast t) t ∧
    HasDerivAt fast (-fast t - rate t * slow t) t ∧
    0 ≤ rate t ∧ rate t ≤ 1.091 * exp (-T) * 2 * exp t := by
  have decay : HasDerivAt (fun s => exp (-s)) (-exp (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.exp
  have h := rad_bound peak ht
  have pos : 0 < rad t := (by positivity : 0 < exp (-t)^2).trans_le h
  have hs := sqrt_pos.mpr pos
  have inv : exp (-t) * exp t = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have dr : HasDerivAt rad (2 * 1.14^2 * (1 - exp t)) t :=
    ((((hasDerivAt_id' t).add_const 1).sub (hasDerivAt_exp t)).const_mul
      (2 * 1.14^2)).const_add 1
  refine ⟨((decay.const_sub 1).const_mul 1.14).congr_deriv ?_,
    (decay.mul (dr.sqrt pos.ne')).congr_deriv ?_, ?_, ?_⟩
  · unfold rate fast
    field_simp
  · unfold rate fast slow
    field_simp
    linarith only [inv]
  · unfold rate
    positivity
  · unfold rate
    rw [div_le_iff₀ hs]
    have bound := mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le h)
      (show 0 ≤ 1.091 * exp (-T) * 2 * exp t by positivity)
    refine le_trans ?_ bound
    rw [mul_assoc, mul_comm (exp t), inv, mul_one]
    linarith only [peak.coordinate.1]

/-- No extra dissipation is needed to make this model work. -/
theorem dissipation (peak : LinearPeak T) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => slow s ^ 2 + fast s ^ 2) (-2 * fast t ^ 2) t := by
  obtain ⟨a,b,_⟩ := equations peak ht
  refine ((a.fun_pow 2).add (b.fun_pow 2)).congr_deriv ?_
  norm_num
  ring

/-- The scalar launch space here records only the final passive norm. -/
def response (T : ℝ) : Response ℝ where
  spend := 4
  roll := 2
  forced := 3 * 1.14 * (1 - exp (-T)^2)
  passive := exp (-T) * √(total T)
  nonneg := by norm_num
  budget := by norm_num

def path (peak : LinearPeak T) : PassivePath (response T) T where
  E := total
  L := slow
  W := source
  energy := by unfold total slow fast rad; fun_prop
  low := by unfold slow; fun_prop
  source := by unfold source; fun_prop
  initial := by norm_num [total, slow, fast, rad, source]
  projection := fun t _ => le_add_of_nonneg_right (sq_nonneg _)
  rates := by
    intro t ht
    have mem := Ico_subset_Icc_self ht
    obtain ⟨dl, _, _, cap⟩ := equations peak mem
    have decay : HasDerivAt (fun s => exp (-s)) (-exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    refine ⟨_, _, _, fast t, (dissipation peak mem).hasDerivWithinAt, dl.hasDerivWithinAt,
      (((decay.const_sub 1).fun_pow 2).const_mul (3 * 1.14)).hasDerivWithinAt, le_rfl, ?_, ?_⟩
    · have nonneg : 0 ≤ fast t := by unfold fast; positivity
      apply mul_le_mul_of_nonneg_right _ nonneg
      change rate t ≤ 2 * exp (-T) * 2 * exp t
      linarith only [cap, mul_pos (exp_pos (-T)) (exp_pos t)]
    · unfold slow
      norm_num
      linarith
  passive := by
    have h : 0 ≤ total T := by unfold total; positivity
    simp only [response, norm_mul, Real.norm_eq_abs, mul_pow, sq_abs, sq_sqrt h]
  forced := by
    simp only [response, source, slow]
    linarith

/-- Even with the exact energy identity, a smaller transport constant,
and zero scalar input, the proposed price cannot follow from these data. -/
theorem violates (peak : LinearPeak T) :
    Nonempty (PassivePath (response T) T) ∧
    (response T).energy 0 = 4 ∧ 2.484 < (response T).amplitude 0 ∧
    ¬(response T).Supports 1.68 0.192 := by
  have price : 2.484 < (response T).amplitude 0 := by
    simp only [Response.amplitude, inner_zero_right, add_zero, response]
    linarith only [pow_le_pow_left₀ (exp_pos _).le peak.coordinate.2.le 2]
  have spend : (response T).energy 0 = 4 := by norm_num [Response.energy, response]
  refine ⟨⟨path peak⟩, spend, price, fun h => ?_⟩
  have bound := h 0
  rw [spend] at bound
  linarith only [price, bound]

end
end Navier.Shear.Nonlinear.Column.TwoMode

/-- info: 'Navier.Shear.Nonlinear.Column.TwoMode.equations' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.TwoMode.equations

/-- info: 'Navier.Shear.Nonlinear.Column.TwoMode.dissipation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.TwoMode.dissipation

/-- info: 'Navier.Shear.Nonlinear.Column.TwoMode.path' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.TwoMode.path

/-- info: 'Navier.Shear.Nonlinear.Column.TwoMode.violates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.TwoMode.violates
