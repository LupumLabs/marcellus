import Navier.Analysis.ShearColumnChallengerPairs
import Navier.Analysis.ShearColumnReductionDrift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Simultaneously translating both coordinates and adding both means

Translate the initial pattern by (−Tc,−Td) and add the mean (c,d).
At readout the pattern returns to its original frame. This is a different
family from the one used for global drift elimination. For an odd detector
extract cos(Td) from the whole forced reading. Its sign and size now enter
the estimate, while the error has no launch atom.
-/

namespace Navier.Shear.Nonlinear.Column.Reduction

open Real Set MeasureTheory

set_option autoImplicit false
noncomputable section

variable {T R s d : ℝ} {p : Trace T R}

private theorem cosine (p : Trace T R) (hs : s ∈ Icc 0 T) (odd : p.n s 0 = 0) (x : ℝ) :
    p.m s x = cos x * p.m s 0 := by
  let f := fun t => p.m s t * cos (x-t) + p.n s t * sin (x-t)
  have h (t : ℝ) : HasDerivAt f 0 t := by
    have b := (hasDerivAt_id' t).const_sub x
    refine (((p.phase s hs t).mul b.cos).add ((p.phaseN s hs t).mul b.sin)).congr_deriv ?_
    ring
  have e := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) x 0
  simpa [f,odd,mul_comm] using e

private theorem difference (hs : s ∈ Icc 0 T) (d : ℝ) :
    |cos ((s-T)*d) - cos (T*d)| ≤ s*(2*T-s)*d^2/2 := by
  rw [cos_sub_cos,abs_mul,abs_mul]
  have v := mul_le_mul (abs_sin_le_abs (x := ((s-T)*d+T*d)/2))
    (abs_sin_le_abs (x := ((s-T)*d-T*d)/2)) (abs_nonneg _) (abs_nonneg _)
  rw [← abs_mul (((s-T)*d+T*d)/2),show ((s-T)*d+T*d)/2 * (((s-T)*d-T*d)/2) =
      -(s*(2*T-s)*d^2/4) by ring,abs_neg,
    abs_of_nonneg (by have := hs.1; have : 0 ≤ 2*T-s := by linarith only [hs.1,hs.2]
                      positivity : 0 ≤ s*(2*T-s)*d^2/4)] at v
  norm_num
  linarith only [v]

private def correction (T d s : ℝ) := s*(2*T-s)*d^2/2 * (2.1*(T-s))

private theorem integrated (T d : ℝ) :
    (∫ s in (0:ℝ)..T, correction T d s) = 2.1*d^2*T^4/8 := by
  let F := fun s => 2.1*d^2*(s*(2*T-s))^2/8
  have h (s : ℝ) : HasDerivAt F (correction T d s) s := by
    have b := hasDerivAt_id' s
    refine ((((b.mul (b.const_sub (2*T))).pow 2).const_mul (2.1*d^2)).div_const 8).congr_deriv ?_
    unfold correction
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    ((show Continuous (correction T d) by unfold correction; fun_prop).intervalIntegrable _ _)]
  unfold F
  ring

private theorem signed (p : Trace T R) (peak : LinearPeak T) (small : R ≤ 2)
    (odd : ∀ s ∈ Icc 0 T, p.n s 0 = 0) (d : ℝ) :
    forced p (fun s => (s-T)*d) ≤ cos (T*d) * forced p (fun _ => 0) +
      6*(2.1*d^2*T^4/8) := by
  have cap : 2*R*exp (-T) ≤ 2.1 := by
    linarith only [mul_le_mul_of_nonneg_right small (exp_pos (-T)).le,peak.coordinate.2]
  have i : IntervalIntegrable (fun s => p.m s ((s-T)*d)) volume 0 T :=
    (p.cont _ (by fun_prop)).intervalIntegrable_of_Icc peak.mem.1
  have j : IntervalIntegrable (fun s => p.m s 0) volume 0 T :=
    (p.cont _ continuous_const).intervalIntegrable_of_Icc peak.mem.1
  have h := intervalIntegral.integral_mono_on peak.mem.1 (i.sub (j.const_mul (cos (T*d))))
    ((show Continuous (correction T d) by unfold correction; fun_prop).intervalIntegrable _ _)
  have b := h (by
    intro s hs
    change p.m s ((s-T)*d) - cos (T*d)*p.m s 0 ≤ correction T d s
    rw [cosine p hs (odd s hs) ((s-T)*d),← sub_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have u : |p.m s 0| ≤ 2.1*(T-s) := (p.bound cap hs 0).trans
      (by linarith only [add_one_le_exp (s-T)])
    exact mul_le_mul (difference hs d) u (abs_nonneg _) ((abs_nonneg _).trans (difference hs d)))
  rw [intervalIntegral.integral_sub i (j.const_mul _),intervalIntegral.integral_const_mul,
    integrated] at b
  unfold forced
  have start : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,peak.mem.1⟩
  rw [cosine p start (odd 0 start) ((0-T)*d),zero_sub,neg_mul,cos_neg]
  linarith only [b]

/-- Recentered price with an unchanged passive prize. -/
def orbitPrice (p : Trace T R) (A c d : ℝ) :=
  forced p (fun s => (s-T)*d) + A - 0.192*R^2 - 0.096*(c^2+d^2)

theorem orbit_loss (p : Trace T R) (peak : LinearPeak T) (small : R ≤ 2)
    (odd : ∀ s ∈ Icc 0 T, p.n s 0 = 0) (base : 1.97 ≤ forced p (fun _ => 0))
    (near : |T*d| ≤ 1) (A c : ℝ) :
    orbitPrice p A c d + 0.096*c^2 + 0.18*d^2 ≤ orbitPrice p A 0 0 := by
  have e := (abs_le.mp (cos_bound near)).2
  have b := pow_le_pow_of_le_one (abs_nonneg _) near (by decide : 2 ≤ (4:ℕ))
  rw [sq_abs] at b
  have t : (0.648:ℝ)^2 ≤ T^2 := pow_le_pow_left₀ (by norm_num)
    (by linarith only [peak.time.1]) _
  have lo : 0.447*0.648^2*d^2 ≤ 1-cos (T*d) := by
    linarith only [e,b,mul_le_mul_of_nonneg_right t (sq_nonneg d),sq_nonneg d]
  have hi : T^4 ≤ (0.649:ℝ)^4 := pow_le_pow_left₀ peak.mem.1
    (by linarith only [peak.time.2]) _
  unfold orbitPrice
  simp only [mul_zero]
  linarith only [mul_le_mul lo base (by norm_num) (sub_nonneg.mpr (cos_le_one _)),
    signed p peak small odd d,mul_le_mul_of_nonneg_left hi (sq_nonneg d),sq_nonneg d]

open Challenger

def translated (v : List (ℤ × ℤ × ℤ)) (x y : ℝ) :=
  (v.map (fun e => (e.2.2:ℝ)^2 * (2-2*cos (e.1*x+e.2.1*y)))).sum

/-- Squared launch distance by Parseval, including both means. -/
def distanceSq (T c d : ℝ) := translated pairs (T*c) (T*d) / 10^16 + (c^2+d^2)/2

private theorem cost (v : List (ℤ × ℤ × ℤ)) (x y : ℝ) :
    translated v x y ≤ 1.1 * (second v Prod.fst : ℝ)*x^2 +
      11 * (second v (fun e => e.2.1) : ℝ)*y^2 := by
  induction v with
  | nil => simp [translated,second]
  | cons e l ih =>
    have row : 2-2*cos (e.1*x+e.2.1*y) ≤ 1.1*(e.1*x)^2 + 11*(e.2.1*y)^2 := by
      linarith only [one_sub_sq_div_two_le_cos (x := e.1*x+e.2.1*y),
        sq_nonneg (e.1*x-10*e.2.1*y)]
    simp only [translated,second,List.map_cons,List.sum_cons, Int.cast_add, Int.cast_pow,
      Int.cast_mul] at ih ⊢
    linarith only [ih,mul_le_mul_of_nonneg_left row (sq_nonneg (e.2.2:ℝ))]

theorem distance (peak : LinearPeak T) (c d : ℝ) :
    0.037 * distanceSq T c d ≤ 0.096*c^2 + 0.18*d^2 := by
  have h := cost pairs (T*c) (T*d)
  rw [moments.2.2.1,moments.2.2.2] at h
  norm_num at h
  have hi : T^2 ≤ (0.649:ℝ)^2 := pow_le_pow_left₀ peak.mem.1
    (by linarith only [peak.time.2]) _
  unfold distanceSq
  linarith only [h,mul_le_mul_of_nonneg_right hi (sq_nonneg c),
    mul_le_mul_of_nonneg_right hi (sq_nonneg d),sq_nonneg c,sq_nonneg d]

/-- The center only needs its spend, a coarse lower price and the passive
contraction. The orbit identification requires the original 61-pair launch. -/
theorem challenger (p : Trace T R) (peak : LinearPeak T)
    (spend : R^2 = 3.3997531320670501)
    (odd : ∀ s ∈ Icc 0 T, p.n s 0 = 0) {A : ℝ}
    (passive : A ≤ exp (-T)^2/0.768) (win : 1.677 ≤ orbitPrice p A 0 0)
    (near : |T*d| ≤ 1) (c : ℝ) :
    orbitPrice p A c d + 0.037 * distanceSq T c d ≤ orbitPrice p A 0 0 := by
  have small : R ≤ 2 := by linarith only [spend,sq_nonneg (R-2)]
  have base : 1.97 ≤ forced p (fun _ => 0) := by
    simp only [orbitPrice,mul_zero] at win
    norm_num only [div_eq_mul_inv] at passive
    linarith only [win,spend,passive,pow_le_pow_left₀ (exp_pos (-T)).le peak.coordinate.2.le 2]
  linarith only [orbit_loss p peak small odd base near A c,distance peak c d]

end
end Navier.Shear.Nonlinear.Column.Reduction

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.orbit_loss' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.orbit_loss

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.distance

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.challenger' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.challenger
