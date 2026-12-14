import Navier.Analysis.ShearColumnLadder

/-! # Back transfer from the slow coefficient and the second sideband -/

namespace Navier.Shear.Nonlinear.Column.LadderPath

open Real Set

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] {c : Response H} {T k t u : ℝ}

theorem radius_mono (hu : 0 ≤ u) (ht : u ≤ t) : radius u ≤ radius t := by
  apply neg_le_neg_iff.mp
  apply dec (f := fun s => -radius s) ht
  intro s hs
  have := hu.trans hs.1
  exact ⟨_, (radius_d s).neg, neg_nonpos.mpr (by positivity)⟩

private theorem primitive_nn (ht : 0 ≤ t) : 0 ≤ primitive t := by
  apply compare (f := fun _ => 0) (right_mem_Icc.mpr ht) (by norm_num [primitive])
  intro s hs
  have h : 0 ≤ radius s := by simpa [radius] using radius_mono le_rfl hs.1
  exact ⟨_, _, hasDerivAt_const s 0, primitive_d s, by positivity⟩

private theorem x_bounds (p : LadderPath c T k) (ht : t ∈ Icc 0 T) :
    exp (-t) - 3.17*k^2*radius t ≤ p.x t ∧
    exp (-t) - 1.42 * (3.17*k^2*radius t) ≤ p.x t - p.v t := by
  have e := p.err_modes ht
  have a := p.error_bound ht
  have b : 0 ≤ p.err t := le_trans (by positivity) e
  have d : exp (-t) - p.x t + p.v t ≤ 1.42*√(p.err t) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt b]
    linarith only [e, b, sq_nonneg (p.x t - exp (-t) + p.v t)]
  have f : exp (-t) - p.x t ≤ √(p.err t) :=
    le_sqrt_of_sq_le (by linarith only [e, sq_nonneg (p.v t)])
  constructor <;> linarith only [a, d, f]

theorem y_lower (p : LadderPath c T k) (ht : t ∈ Icc 0 T) :
    k*t - 3.17*k^3 * primitive t ≤ p.y t := by
  apply compare (f := fun s => k*s - 3.17*k^3 * primitive s) ht
    (by norm_num [primitive, p.initial.2.1])
  intro s hs
  have := p.nonneg
  refine ⟨_, _, ((hasDerivAt_id' s).const_mul k).sub
    ((primitive_d s).const_mul (3.17*k^3)), p.dy s hs, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left (p.x_bounds hs).1
    (show 0 ≤ k*exp s by positivity), congrArg (fun z => k*z) (cancel s)]

private theorem z_lower (p : LadderPath c T k) (ht : t ∈ Icc 0 T) :
    k * side t - 1.42 * 3.17*k^3 * primitive t ≤ p.z t := by
  have := p.nonneg
  apply le_of_mul_le_mul_left _ (show 0 < exp t ^ 4 by positivity)
  apply compare (f := fun s => exp s ^ 4 * (k*side s - 1.42*3.17*k^3 * primitive s))
    (g := fun s => exp s ^ 4 * p.z s) ht (by norm_num [primitive, side, p.initial.2.2.1])
  intro s hs
  have d := (hasDerivAt_exp s).fun_pow 4
  refine ⟨_, _, d.mul (((side_d s).const_mul k).sub
    ((primitive_d s).const_mul (1.42*3.17*k^3))), d.mul (p.dz s hs), ?_⟩
  norm_num
  have h := primitive_nn hs.1
  linarith only [mul_le_mul_of_nonneg_left (p.x_bounds hs).2
    (show 0 ≤ k*exp s^5 by positivity), congrArg (fun z => k*exp s^4*z) (cancel s),
    (show 0 ≤ k^3*exp s^4*primitive s by positivity)]

def loss (s : ℝ) := s * exp s ^ 2 - 3 * exp s ^ 2 / 8 + 1/4 + exp (-s)^2 / 8
def refund (s : ℝ) := s * exp s ^ 4 / 8 - 7 * exp s ^ 4 / 32 +
  exp s ^ 3 / 3 - exp s ^ 2 / 8 + 1/96

private theorem loss_d (s : ℝ) : HasDerivAt loss (exp s ^ 2 * (2*s + side s)) s := by
  have d := (hasDerivAt_exp s).fun_pow 2
  refine (((((hasDerivAt_id' s).mul d).sub ((d.const_mul 3).div_const 8)).add_const (1/4)).add
    (((decay s).fun_pow 2).div_const 8)).congr_deriv ?_
  norm_num [side]
  linarith only [congrArg (fun z => z^2 * exp (-s)^2) (cancel s)]

private theorem refund_d (s : ℝ) : HasDerivAt refund (exp s ^ 2 * primitive s) s := by
  have e := hasDerivAt_exp s
  have d := e.fun_pow 4
  refine (((((((hasDerivAt_id' s).mul d).div_const 8).sub
    ((d.const_mul 7).div_const 32)).add ((e.fun_pow 3).div_const 3)).sub
    ((e.fun_pow 2).div_const 8)).add_const (1/96)).congr_deriv ?_
  norm_num [primitive]
  ring

/-- The leading loss charges the j = 2 sideband as well as the slow row.
The fourth-order remainder covers all further returns. -/
theorem x_upper (p : LadderPath c T k) (ht : t ∈ Icc 0 T) :
    exp t * p.x t ≤ 1 - k^2 * loss t + 3.42*3.17*k^4 * refund t := by
  apply compare (f := fun s => exp s * p.x s)
    (g := fun s => 1 - k^2 * loss s + 3.42*3.17*k^4 * refund s) ht
    (by norm_num [loss, refund, p.initial.1])
  intro s hs
  have := p.nonneg
  refine ⟨_, _, (hasDerivAt_exp s).mul (p.dx s hs),
    (((loss_d s).const_mul (k^2)).const_sub 1).add
      ((refund_d s).const_mul (3.42*3.17*k^4)), ?_⟩
  have h : 0 ≤ k * exp s ^ 2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left (p.y_lower hs) h,
    mul_le_mul_of_nonneg_left (p.z_lower hs) h]

def cost (s : ℝ) :=
  s*exp s - 11*exp s/8 + 5/3 - exp (-s)/4 - exp (-s)^3/24
def rest (s : ℝ) :=
  s*exp s^3/24 - 25*exp s^3/288 + exp s^2/6 - exp s/8 + 1/18 - exp (-s)/96

private theorem cost_d (s : ℝ) : HasDerivAt cost (exp (-s) * loss s) s := by
  have e := hasDerivAt_exp s
  have d := decay s
  refine ((((((hasDerivAt_id' s).mul e).sub ((e.const_mul 11).div_const 8)).add_const
    (5/3)).sub (d.div_const 4)).sub ((d.fun_pow 3).div_const 24)).congr_deriv ?_
  norm_num [loss]
  linarith only [congrArg (fun z => z * exp s * (s - 3/8)) (cancel s)]

private theorem rest_d (s : ℝ) : HasDerivAt rest (exp (-s) * refund s) s := by
  have e := hasDerivAt_exp s
  have d := e.fun_pow 3
  refine ((((((((hasDerivAt_id' s).mul d).div_const 24).sub
    ((d.const_mul 25).div_const 288)).add ((e.fun_pow 2).div_const 6)).sub
    (e.div_const 8)).add_const (1/18)).sub ((decay s).div_const 96)).congr_deriv ?_
  norm_num [refund]
  linarith only [congrArg (fun z => z * (s * exp s^3 / 8 - 7 * exp s^3 / 32 +
    exp s^2 / 3 - exp s / 8)) (cancel s)]

/-- Source and terminal copy together, valid up to the first sign change. -/
theorem fifth (p : LadderPath c T k) (ht : 0 ≤ T) (sign : ∀ t ∈ Icc 0 T, 0 ≤ p.y t) :
    c.forced ≤ 6*k*(1 - exp (-T) - k^2 * cost T + 3.42*3.17*k^4 * rest T) := by
  refine p.forced.trans ?_
  rw [abs_of_nonneg (sign T (right_mem_Icc.mpr ht))]
  apply compare (f := fun s => p.W s + 6 * exp (-s) * p.y s)
    (g := fun s => 6*k*(1 - exp (-s) - k^2 * cost s + 3.42*3.17*k^4 * rest s))
    (right_mem_Icc.mpr ht) (by norm_num [cost, rest, p.initial.2.2.2.2, p.initial.2.1])
  intro s hs
  obtain ⟨w,hw,h⟩ := p.dw s hs
  rw [abs_of_nonneg (sign s hs)] at h
  refine ⟨_, _, hw.add (((decay s).const_mul 6).mul (p.dy s hs)),
    ((((decay s).const_sub 1).sub ((cost_d s).const_mul (k^2))).add
      ((rest_d s).const_mul (3.42*3.17*k^4))).const_mul (6*k), ?_⟩
  have := p.nonneg
  linarith only [h, mul_le_mul_of_nonneg_left (p.x_upper hs)
    (show 0 ≤ 6*k*exp (-s) by positivity)]

end
end Navier.Shear.Nonlinear.Column.LadderPath

/-- info: 'Navier.Shear.Nonlinear.Column.LadderPath.fifth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LadderPath.fifth
