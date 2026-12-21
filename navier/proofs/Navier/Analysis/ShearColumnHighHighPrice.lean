import Navier.Analysis.ShearColumnHighHigh
import Navier.Analysis.ShearColumnLaunchTail

/-!
# A lower bound for the price difference across a launch cutoff

Use the two heat waves H and the exact low response M as the trial
velocity. Keep the rest of the velocity, both orders of scalar transport
and reoptimization of the scalar. The theorem is conditional on the
energy and detector tests in Estimates. This file does not construct
a continuum solution or prove its energy identities.
-/

namespace Navier.Shear.Nonlinear.Column.HighHigh

open Real Set LaunchTail
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Each time integral runs over [0,T]. Heat and grad bound the integrals
of ‖H‖ and ‖∇H‖∞. The residual includes the k-l term and both orders
mixing H with M. Remainder is a uniform energy norm bound on B-H-M.
Velocity and directional bound the integrals of ‖B‖ and ‖B_y+B_z‖.
Scalar bounds the uniform norm of u minus the free scalar at fixed
launch. The free scalar amplitude is at most 0.72 on this time box.
The last two tests pair with the free detector and estimate the reverse
solution by energy. These are analytic inputs, with no modal truncation. -/
structure Estimates (c : Response E) (free : E) (n T A C : ℝ) where
  heat : ℝ
  grad : ℝ
  remainder : ℝ
  velocity : ℝ
  directional : ℝ
  scalar : ℝ
  spend : c.spend = 2*A^2 + C^2*(1+(1-n⁻¹)^2)
  heat_le : heat ≤ (0.71*A+1.42*C)*n⁻¹^2
  grad_le : grad ≤ (2*A+2.84*C)*n⁻¹
  energy : remainder ≤ exp (grad + T*A*C*n⁻¹^2) *
    (A*C*n⁻¹^3/3 + grad*A*C*n⁻¹^2/2 + heat*A*C*n⁻¹^2)
  velocity_le : velocity ≤ heat + T*(A*C*n⁻¹^2/2 + remainder)
  directional_le : directional ≤ C*n⁻¹^3 + T*(A*C*n⁻¹^2/2 + 1.42*remainder)
  scalar_le : scalar ≤ 12*velocity + 1.44*directional
  work : |frozen c free - A*C*reading n T| ≤ 12*T*remainder + 2*directional*scalar
  reverse : ‖c.passive-free‖ ≤ 2*directional

variable {c : Response E} {free : E} {n T A C : ℝ}

private theorem small_inv (hn : 16 ≤ n) : n⁻¹ ∈ Icc (0:ℝ) (1/16) := by
  have pos : 0 < n := by linarith
  exact ⟨by positivity, by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hn⟩

private theorem stability (e : Estimates c free n T A C)
    (hn : 16 ≤ n) (peak : LinearPeak T) (ha : A ∈ Icc (0:ℝ) 1) (hc : C ∈ Icc (0:ℝ) 1) :
    e.remainder ≤ 5*A*C*n⁻¹^3 := by
  obtain ⟨x,y⟩ := small_inv hn
  obtain ⟨a,b⟩ := ha
  obtain ⟨d,f⟩ := hc
  have t : T ≤ 0.65 := by linarith only [peak.time.2]
  have g : e.grad ≤ 4.84*n⁻¹ :=
    e.grad_le.trans (mul_le_mul_of_nonneg_right (by linarith only [b,f]) x)
  have h : e.heat ≤ 2.13*n⁻¹^2 :=
    e.heat_le.trans (mul_le_mul_of_nonneg_right (by linarith only [b,f]) (sq_nonneg _))
  have h' : e.heat ≤ 0.14*n⁻¹ := by linarith only [h,mul_le_mul_of_nonneg_right y x,x]
  have s : T*A*C*n⁻¹^2 ≤ 0.65 * (1/16)^2 := by
    have tac : T*A*C ≤ 0.65 := by
      nlinarith only [mul_le_mul_of_nonneg_left b peak.mem.1,
        mul_le_mul_of_nonneg_left f (mul_nonneg peak.mem.1 a),t]
    exact mul_le_mul tac (pow_le_pow_left₀ x y 2) (sq_nonneg _) (by norm_num)
  have bound : exp (e.grad + T*A*C*n⁻¹^2) ≤ 1.45 := by
    apply le_of_mul_le_mul_left _ (exp_pos (-(e.grad + T*A*C*n⁻¹^2)))
    rw [← exp_add, neg_add_cancel, exp_zero]
    linarith only [s,g,y,add_one_le_exp (-(e.grad + T*A*C*n⁻¹^2))]
  have r : A*C*n⁻¹^3/3 + e.grad*A*C*n⁻¹^2/2 + e.heat*A*C*n⁻¹^2 ≤
      2.9*A*C*n⁻¹^3 := by
    linarith only [mul_le_mul_of_nonneg_right g (show 0 ≤ A*C*n⁻¹^2 by positivity),
      mul_le_mul_of_nonneg_right h' (show 0 ≤ A*C*n⁻¹^2 by positivity),
      show 0 ≤ A*C*n⁻¹^3 by positivity]
  refine e.energy.trans ((mul_le_mul_of_nonneg_left r (exp_pos _).le).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right bound (show 0 ≤ A*C*n⁻¹^3 by positivity),
    show 0 ≤ A*C*n⁻¹^3 by positivity]

private theorem paths (e : Estimates c free n T A C)
    (hn : 16 ≤ n) (peak : LinearPeak T) (ha : A ∈ Icc (0:ℝ) 1) (hc : C ∈ Icc (0:ℝ) 1) :
    e.directional ≤ (C*n⁻¹+A*C)*n⁻¹^2 ∧ e.scalar ≤ 14*(A+2*C)*n⁻¹^2 := by
  have r := stability e hn peak ha hc
  obtain ⟨x,y⟩ := small_inv hn
  obtain ⟨a,b⟩ := ha
  obtain ⟨d,_⟩ := hc
  have t : T ≤ 0.65 := by linarith only [peak.time.2]
  have z : 0 ≤ A*C*n⁻¹^2 := by positivity
  have m := mul_le_mul_of_nonneg_right y z
  have u : T*(A*C*n⁻¹^2/2 + 1.42*e.remainder) ≤ 0.62*A*C*n⁻¹^2 := by
    refine (mul_le_mul_of_nonneg_left (show A*C*n⁻¹^2/2 + 1.42*e.remainder ≤
      0.95*A*C*n⁻¹^2 by linarith only [r,m,z]) peak.mem.1).trans ?_
    linarith only [mul_le_mul_of_nonneg_right t z,z]
  have v : T*(A*C*n⁻¹^2/2 + e.remainder) ≤ 0.54*A*C*n⁻¹^2 := by
    refine (mul_le_mul_of_nonneg_left (show A*C*n⁻¹^2/2 + e.remainder ≤
      0.82*A*C*n⁻¹^2 by linarith only [r,m,z]) peak.mem.1).trans ?_
    linarith only [mul_le_mul_of_nonneg_right t z,z]
  have p : e.directional ≤ (C*n⁻¹+A*C)*n⁻¹^2 := by
    linarith only [e.directional_le,u,z]
  exact ⟨p, by linarith only [e.scalar_le, e.velocity_le, v, p, e.heat_le,
    mul_le_mul_of_nonneg_right b (show 0 ≤ C*n⁻¹^2 by positivity),
    mul_le_mul_of_nonneg_right y (show 0 ≤ C*n⁻¹^2 by positivity),
    show 0 ≤ A*n⁻¹^2 by positivity, show 0 ≤ C*n⁻¹^2 by positivity]⟩

def error (n A C : ℝ) :=
  39*A*C*n⁻¹^3 + 28*(A+2*C)*(C*n⁻¹+A*C)*n⁻¹^4

/-- The adjustment is nonnegative. Its upper bound requires the reverse test. -/
theorem comparison (e : Estimates c free n T A C)
    (hn : 16 ≤ n) (peak : LinearPeak T) (ha : A ∈ Icc (0:ℝ) 1) (hc : C ∈ Icc (0:ℝ) 1) :
    let change := value c - ‖free‖^2 / 0.768 - A*C*reading n T
    (-error n A C) ≤ change ∧ change ≤ error n A C + 6*(C*n⁻¹+A*C)^2*n⁻¹^4 := by
  obtain ⟨p,q⟩ := paths e hn peak ha hc
  have r := stability e hn peak ha hc
  have t : T ≤ 0.65 := by linarith only [peak.time.2]
  have d : 0 ≤ 2*e.directional := (norm_nonneg _).trans e.reverse
  have x := (small_inv hn).1
  have a := ha.1
  have b := hc.1
  have w : |frozen c free - A*C*reading n T| ≤ error n A C := by
    unfold error
    linarith only [e.work, mul_le_mul_of_nonneg_left r peak.mem.1,
      mul_le_mul_of_nonneg_right t (show 0 ≤ A*C*n⁻¹^3 by positivity),
      mul_le_mul_of_nonneg_right p (show 0 ≤ 14*(A+2*C)*n⁻¹^2 by positivity),
      mul_le_mul_of_nonneg_left q d]
  have adj := pow_le_pow_left₀ (norm_nonneg _) (e.reverse.trans
    (mul_le_mul_of_nonneg_left p (by norm_num))) 2
  dsimp only
  rw [reoptimize, show (0.768:ℝ) = 96/125 by norm_num, div_div_eq_mul_div]
  constructor
  · linarith only [(abs_le.mp w).1, sq_nonneg ‖c.passive-free‖]
  linarith only [(abs_le.mp w).2, adj, sq_nonneg ‖c.passive-free‖]

private theorem small {n : ℝ} (hn : 512 ≤ n) :
    n⁻¹ ∈ Icc (0:ℝ) (1/512) := by
  have pos : 0 < n := by linarith
  exact ⟨by positivity, by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hn⟩

private theorem bracket (hn : 512 ≤ n) (peak : LinearPeak T) :
    0.74*n⁻¹^2 ≤ reading n T ∧ reading n T ≤ 0.75*n⁻¹^2 := by
  have nz : n ≠ 0 := by linarith
  obtain ⟨a,b⟩ := reading_bounds (by linarith : 16 ≤ n) peak
  rw [inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  rw [mul_comm]
  exact ⟨a,b⟩

/-- With both waves omitted, the optimized value before deducting
transverse spend gains order 1/n². The transverse price costs more. -/
theorem omitted (e : Estimates c free n T C C)
    (hn : 512 ≤ n) (peak : LinearPeak T) (hc : C ∈ Icc (0:ℝ) 1) :
    let base := ‖free‖^2 / 0.768
    base + 0.66*C^2*n⁻¹^2 ≤ value c ∧ value c ≤ base + 0.83*C^2*n⁻¹^2 ∧
      price c ≤ base - 0.57*C^2 := by
  obtain ⟨lo,hi⟩ := comparison e (by linarith) peak hc hc
  obtain ⟨x,y⟩ := small hn
  obtain ⟨a,b⟩ := hc
  have sm : C*n⁻¹+C*C ≤ 2*C := by
    linarith only [a,mul_le_mul_of_nonneg_left y a,mul_le_mul_of_nonneg_left b a]
  have q : error n C C + 6*(C*n⁻¹+C*C)^2*n⁻¹^4 ≤ 0.08*C^2*n⁻¹^2 := by
    unfold error
    linarith only [mul_le_mul_of_nonneg_right sm (show 0 ≤ C*n⁻¹^4 by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) sm 2) (show 0 ≤ n⁻¹^4 by positivity),
      mul_le_mul_of_nonneg_right y (show 0 ≤ C^2*n⁻¹^2 by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ x y 2) (show 0 ≤ C^2*n⁻¹^2 by positivity),
      show 0 ≤ C^2*n⁻¹^2 by positivity]
  obtain ⟨l,h⟩ := bracket hn peak
  have upper : value c ≤ ‖free‖^2/0.768 + 0.83*C^2*n⁻¹^2 := by
    linarith only [hi,q,mul_le_mul_of_nonneg_left h (sq_nonneg C)]
  refine ⟨?_,upper,?_⟩
  · linarith only [lo,q,mul_le_mul_of_nonneg_left l (sq_nonneg C),
      show 0 ≤ (C*n⁻¹+C*C)^2*n⁻¹^4 by positivity]
  rw [price,e.spend]
  linarith only [upper, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x y 2) (sq_nonneg C),
    sq_nonneg C, show 0 ≤ C^2*(1-n⁻¹)^2 by positivity]

/-- Keep the l wave and add the k wave at amplitude C/n². The core
assumption uses the spectral gap on the detector cosets of a single
wave. It makes no claim about other resolved launches. -/
theorem across {core : Response E} (e : Estimates c free n T (C*n⁻¹^2) C)
    (hn : 512 ≤ n) (peak : LinearPeak T) (hc : C ∈ Icc (0:ℝ) 1)
    (spend : core.spend = C^2*(1+(1-n⁻¹)^2))
    (forced : core.forced = 0) (passive : ‖core.passive‖ ≤ ‖free‖) :
    price core + 0.17*C^2*n⁻¹^4 ≤ price c := by
  obtain ⟨x,y⟩ := small hn
  obtain ⟨a,b⟩ := hc
  have z := pow_le_pow_left₀ x y 2
  have ha : C*n⁻¹^2 ∈ Icc (0:ℝ) 1 := by
    refine ⟨by positivity,?_⟩
    linarith only [mul_le_mul b z (sq_nonneg _) (by norm_num)]
  have lo := (comparison e (by linarith) peak ha ⟨a,b⟩).1
  have sm : C*n⁻¹+C*n⁻¹^2*C ≤ (1/512+(1/512)^2)*C := by
    linarith only [mul_le_mul_of_nonneg_left y a,mul_le_mul_of_nonneg_left z a,
      mul_le_mul_of_nonneg_left b (show 0 ≤ C*n⁻¹^2 by positivity)]
  have u : C*n⁻¹^2+2*C ≤ ((1/512)^2+2)*C := by
    linarith only [mul_le_mul_of_nonneg_left z a]
  have q : error n (C*n⁻¹^2) C ≤ 0.186*C^2*n⁻¹^4 := by
    unfold error
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul u sm (by positivity) (by positivity))
      (show 0 ≤ n⁻¹^4 by positivity), mul_le_mul_of_nonneg_right y
      (show 0 ≤ C^2*n⁻¹^4 by positivity), show 0 ≤ C^2*n⁻¹^4 by positivity]
  rw [price,price,e.spend,spend,value,forced]
  have pass : ‖core.passive‖^2/0.768 ≤ ‖free‖^2/0.768 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) passive 2) (by norm_num)
  linarith only [lo,q,pass,
    mul_le_mul_of_nonneg_left (bracket hn peak).1 (show 0 ≤ C^2*n⁻¹^2 by positivity)]

end
end Navier.Shear.Nonlinear.Column.HighHigh

/-- info: 'Navier.Shear.Nonlinear.Column.HighHigh.comparison' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.HighHigh.comparison

/-- info: 'Navier.Shear.Nonlinear.Column.HighHigh.omitted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.HighHigh.omitted

/-- info: 'Navier.Shear.Nonlinear.Column.HighHigh.across' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.HighHigh.across
