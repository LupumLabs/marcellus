import Navier.Analysis.ShearColumnReduction

/-!
# A strictly concave vertical drift problem

Translate a mean-free launch by ((0.13−T)d−Tc, −0.13d), then add
the mean (c,d). Translation by a means evaluating the old field at
the argument minus a. In the frame moving with the translated pattern
the terminal detector stays fixed. The background phase at time s
is (s−0.13)d. Thus c only costs energy. In d the forced response varies
but its quadratic remainder is smaller than the drift penalty.

These are statements about scalar tests. Identifying them with a flow
requires Galilean covariance, scalar duality and the tests of Trace.
-/

namespace Navier.Shear.Nonlinear.Column.Reduction

open Real Set MeasureTheory

set_option autoImplicit false
noncomputable section

variable {T R D s : ℝ} {p : Trace T R}

/-- The launch displacement and constant advection cancel at the detector.
The initial displacement can be undone for every pair of means. -/
theorem frame (T c d : ℝ) :
    ((0.13-T)*d-T*c + T*c) + (-0.13*d + T*d) = 0 ∧
    ∀ s : ℝ, -0.13*d + s*d = (s-0.13)*d := by
  exact ⟨by ring, fun _ => by ring⟩

private theorem upper {f g j : ℝ → ℝ} {M : ℝ}
    (df : ∀ t, HasDerivAt f (g t) t) (dg : ∀ t, HasDerivAt g (j t) t)
    (b : ∀ t, j t ≤ M) (x y : ℝ) :
    f y - f x - (y-x)*g x ≤ M * (y-x)^2 / 2 := by
  let F := fun t => f t - M*t^2/2
  let G := fun t => g t - M*t
  have d (t : ℝ) : HasDerivAt F (G t) t := by
    refine ((df t).sub ((((hasDerivAt_id' t).pow 2).const_mul M).div_const 2)).congr_deriv ?_
    simp [G]
    ring
  have e (t : ℝ) : HasDerivAt G (j t-M) t := by
    exact ((dg t).sub ((hasDerivAt_id' t).const_mul M)).congr_deriv (by simp)
  have mono : Antitone G := antitone_of_hasDerivAt_nonpos e (fun t => sub_nonpos.mpr (b t))
  have c : Continuous F := continuous_iff_continuousAt.mpr (fun t => (d t).continuousAt)
  rcases lt_trichotomy x y with lt|rfl|gt
  · obtain ⟨z,hz,w⟩ := exists_hasDerivAt_eq_slope F G lt c.continuousOn (fun t _ => d t)
    have a := mul_le_mul_of_nonneg_right (mono hz.1.le) (sub_nonneg.mpr lt.le)
    rw [(eq_div_iff (sub_ne_zero.mpr lt.ne')).mp w] at a
    unfold G F at a
    linarith only [a]
  · simp
  obtain ⟨z,hz,w⟩ := exists_hasDerivAt_eq_slope F G gt c.continuousOn (fun t _ => d t)
  have a := mul_le_mul_of_nonneg_right (mono hz.2.le) (sub_nonneg.mpr gt.le)
  rw [(eq_div_iff (sub_ne_zero.mpr gt.ne')).mp w] at a
  unfold G F at a
  linarith only [a]

private def reading (p : Trace T R) (x s : ℝ) := p.m s ((s-0.13)*x)
def quadrature (p : Trace T R) (x s : ℝ) := (s-0.13) * p.n s ((s-0.13)*x)

private theorem phase_error (cap : 2*R*exp (-T) ≤ D) (p : Trace T R)
    (hs : s ∈ Icc 0 T) (x y : ℝ) :
    |reading p y s - reading p x s - (y-x)*quadrature p x s| ≤
      weight T D s * ((y-x)^2/2) := by
  have df := p.phase s hs
  have dg := p.phaseN s hs
  have u := upper df dg (fun t => (neg_le_abs _).trans (p.envelope cap hs t))
    ((s-0.13)*x) ((s-0.13)*y)
  have l := upper (f := -p.m s) (g := -p.n s) (j := p.m s) (fun t => (df t).neg)
    (fun t => by simpa using (dg t).neg) (fun t => (le_abs_self _).trans (p.envelope cap hs t))
    ((s-0.13)*x) ((s-0.13)*y)
  simp only [Pi.neg_apply] at l
  unfold reading quadrature weight
  rw [abs_le]
  constructor <;> linarith only [u,l]

/-- Price with a fixed passive prize A and the complete launch charge. -/
def price (p : Trace T R) (A c d : ℝ) :=
  forced p (fun s => (s-0.13)*d) + A - 0.192*R^2 - 0.096*(c^2+d^2)

/-- A single quadrature moment evaluated on the same reverse trajectory. -/
def slope (p : Trace T R) (d : ℝ) :=
  6 * (quadrature p d 0 + ∫ s in (0:ℝ)..T, quadrature p d s) - 0.192*d

private theorem remainder (p : Trace T R) (peak : LinearPeak T)
    (cap : 2*R*exp (-T) ≤ D) (A c x y : ℝ) :
    |price p A c y - price p A c x - (y-x)*slope p x + 0.096*(y-x)^2| ≤
      moment T D * ((y-x)^2/2) := by
  let b := fun s => reading p y s - reading p x s - (y-x)*quadrature p x s
  have i (z : ℝ) : IntervalIntegrable (reading p z) volume 0 T :=
    (p.cont (fun s => (s-0.13)*z) (by fun_prop)).intervalIntegrable_of_Icc peak.mem.1
  have j : IntervalIntegrable (quadrature p x) volume 0 T :=
    ((show Continuous (fun s : ℝ => s-0.13) by fun_prop).continuousOn.mul
      (p.contN (fun s => (s-0.13)*x) (by fun_prop))).intervalIntegrable_of_Icc peak.mem.1
  have k : IntervalIntegrable b volume 0 T := ((i y).sub (i x)).sub (j.const_mul _)
  have h := (intervalIntegral.abs_integral_le_integral_abs (f := b) (μ := volume) peak.mem.1).trans
    (intervalIntegral.integral_mono_on peak.mem.1 k.abs
      (((weight_cont T D).intervalIntegrable _ _).mul_const ((y-x)^2/2))
      (fun _ hs => phase_error cap p hs x y))
  rw [intervalIntegral.integral_mul_const] at h
  have eq : price p A c y - price p A c x - (y-x)*slope p x + 0.096*(y-x)^2 =
      6 * (b 0 + ∫ s in (0:ℝ)..T, b s) := by
    unfold b
    rw [intervalIntegral.integral_sub ((i y).sub (i x)) (j.const_mul _),
      intervalIntegral.integral_sub (i y) (i x), intervalIntegral.integral_const_mul]
    unfold price forced slope reading
    ring
  rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 6)]
  unfold moment
  linarith only [h,abs_add_le (b 0) (∫ s in (0:ℝ)..T, b s),
    show |b 0| ≤ weight T D 0 * ((y-x)^2/2) from phase_error cap p ⟨le_rfl,peak.mem.1⟩ x y]

/-- Full price curvature on every drift line of a competitive shape.
The coefficients multiply the squared displacement, with no extra half. -/
theorem window (p : Trace T R) (peak : LinearPeak T) (small : R ≤ 4.68)
    (A c x y : ℝ) :
    price p A c y - price p A c x - (y-x)*slope p x ∈
      Icc (-0.1905*(y-x)^2) (-0.0015*(y-x)^2) := by
  have cap : 2*R*exp (-T) ≤ 4.9 := by
    linarith only [mul_le_mul_of_nonneg_right small (exp_pos (-T)).le,peak.coordinate.2]
  have a := abs_le.mp ((remainder p peak cap A c x y).trans
    (mul_le_mul_of_nonneg_right (global_moment peak) (by positivity)))
  constructor <;> linarith only [a.1,a.2]

/-- After the diagonal spend test, one inexact drift evaluation suffices. -/
theorem core (p : Trace T R) (peak : LinearPeak T) (budget : R^2 ≤ 14.45)
    (A c x y : ℝ) :
    price p A c y + 0.096*c^2 ≤ price p A 0 x + slope p x^2 / 0.0344 := by
  have small : R ≤ 3.81 := by linarith only [budget,sq_nonneg (R-3.81)]
  have cap : 2*R*exp (-T) ≤ 4 := by
    linarith only [mul_le_mul_of_nonneg_right small (exp_pos (-T)).le,peak.coordinate.2]
  have h := (abs_le.mp ((remainder p peak cap A c x y).trans
    (mul_le_mul_of_nonneg_right (core_moment peak) (by positivity)))).2
  unfold price at h ⊢
  norm_num only [div_eq_mul_inv]
  linarith only [h,sq_nonneg (slope p x-0.0172*(y-x))]

/-- The stronger comparison around the challenger still allows arbitrary
mean-free shapes and any two means. -/
theorem local_window (p : Trace T R) (peak : LinearPeak T) (small : R ≤ 2)
    (A c x y : ℝ) :
    price p A c y - price p A c x - (y-x)*slope p x ∈
      Icc (-0.169*(y-x)^2) (-0.023*(y-x)^2) := by
  have cap : 2*R*exp (-T) ≤ 2.1 := by
    linarith only [mul_le_mul_of_nonneg_right small (exp_pos (-T)).le,peak.coordinate.2]
  have a := abs_le.mp ((remainder p peak cap A c x y).trans
    (mul_le_mul_of_nonneg_right (local_moment peak) (by positivity)))
  constructor <;> linarith only [a.1,a.2]

theorem price_deriv (p : Trace T R) (peak : LinearPeak T) (small : R ≤ 4.68)
    (A c x : ℝ) : HasDerivAt (price p A c) (slope p x) x := by
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero (fun _ => by positivity) (g := fun y => ‖y-x‖) ?_ ?_
  · intro y
    rw [smul_eq_mul]
    by_cases eq : y = x
    · simp [eq]
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr eq)), ← sq,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_le]
    have b := window p peak small A c x y
    constructor <;> linarith only [b.1,b.2,sq_nonneg (y-x)]
  · simpa using (continuousAt_id.sub (continuousAt_const (y := x)) |>.norm :
      ContinuousAt (fun y => ‖y-x‖) x).tendsto

theorem slope_bounds (p : Trace T R) (peak : LinearPeak T) (small : R ≤ 4.68)
    {x y : ℝ} (h : x ≤ y) :
    slope p x - slope p y ∈ Icc (0.003*(y-x)) (0.381*(y-x)) := by
  rcases h.eq_or_lt with rfl|lt
  · simp
  have a := window p peak small 0 0 x y
  have b := window p peak small 0 0 y x
  constructor <;> apply le_of_mul_le_mul_right _ (sub_pos.mpr lt) <;>
    linarith only [a.1,a.2,b.1,b.2]

private theorem slope_cont (p : Trace T R) (peak : LinearPeak T) (small : R ≤ 4.68) :
    Continuous (slope p) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  rw [abs_le]
  rcases le_total x y with h|h
  · have w := slope_bounds p peak small h
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> linarith only [w.1,w.2,h]
  have w := slope_bounds p peak small h
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  constructor <;> linarith only [w.1,w.2,h]

/-- Every shape that can attain 1.677 admits one optimal drift pair.
The same slope root works for every passive prize. -/
theorem best (p : Trace T R) (peak : LinearPeak T) (small : R ≤ 4.68) :
    ∃! d : ℝ, slope p d = 0 ∧ ∀ A c y,
      price p A c y + 0.096*c^2 + 0.0015*(y-d)^2 ≤ price p A 0 d := by
  let r := 334 * |slope p 0|
  have pos : 0 ≤ r := by unfold r; positivity
  have hi : slope p r ≤ 0 := by
    have b := (slope_bounds p peak small pos).1
    unfold r at b
    linarith only [b,le_abs_self (slope p 0),abs_nonneg (slope p 0)]
  have lo : 0 ≤ slope p (-r) := by
    have b := (slope_bounds p peak small (neg_nonpos.mpr pos)).1
    unfold r at b
    linarith only [b,neg_le_abs (slope p 0),abs_nonneg (slope p 0)]
  obtain ⟨d,_,root⟩ := intermediate_value_Icc' ((neg_nonpos.mpr pos).trans pos)
    (slope_cont p peak small).continuousOn (show (0:ℝ) ∈ Icc (slope p r) (slope p (-r)) from ⟨hi,lo⟩)
  refine ⟨d,⟨root,?_⟩,?_⟩
  · intro A c y
    have h := (window p peak small A c d y).2
    rw [root] at h
    unfold price at h ⊢
    linarith only [h]
  intro y h
  rcases le_total y d with le|le
  · linarith only [root,h.1,le,(slope_bounds p peak small le).1]
  linarith only [root,h.1,le,(slope_bounds p peak small le).1]

/-- One slope at any trial drift pays for all remaining drift choices.
The first alternative discards uncompetitive shapes without a launch cap. -/
theorem eliminate (p : Trace T R) (peak : LinearPeak T) {A : ℝ}
    (passive : A ≤ exp (-T)^2/0.768) (c d x : ℝ) :
    price p A c d < 1.677 ∨
    (R < 4.68 ∧ price p A c d + 0.096*c^2 ≤ price p A 0 x + slope p x ^ 2 / 0.006) := by
  by_cases low : price p A c d < 1.677
  · exact Or.inl low
  have radius := p.competitive peak (x := fun s => (s-0.13)*d) (by fun_prop) (by
    unfold price at low
    linarith only [low,passive,sq_nonneg c,sq_nonneg d])
  refine Or.inr ⟨radius,?_⟩
  have h := (window p peak radius.le A c x d).2
  unfold price at h ⊢
  norm_num only [div_eq_mul_inv]
  linarith only [h,sq_nonneg (slope p x - 0.003*(d-x))]

theorem local_eliminate (p : Trace T R) (peak : LinearPeak T) (small : R ≤ 2)
    (A c d x : ℝ) :
    price p A c d + 0.096*c^2 ≤ price p A 0 x + slope p x ^ 2 / 0.092 := by
  have h := (local_window p peak small A c x d).2
  unfold price at h ⊢
  norm_num only [div_eq_mul_inv]
  linarith only [h,sq_nonneg (slope p x - 0.046*(d-x))]

/-- At an inversion-symmetric launch the detector is odd and the cosine
moment vanishes. This is a two-mean comparison with linked translations. -/
theorem parity (p : Trace T R) (peak : LinearPeak T) (small : R ≤ 2)
    (odd : ∀ s ∈ Icc 0 T, p.n s 0 = 0) (A c d : ℝ) :
    price p A c d + 0.096*c^2 + 0.023*d^2 ≤ price p A 0 0 := by
  have z (s : ℝ) (hs : s ∈ Icc 0 T) : quadrature p 0 s = 0 := by
    simp [quadrature,odd s hs]
  have e : slope p 0 = 0 := by
    have a : EqOn (quadrature p 0) (fun _ => 0) (uIcc 0 T) := by
      rw [uIcc_of_le peak.mem.1]
      exact fun s h => z s h
    rw [slope,intervalIntegral.integral_congr a,z 0 ⟨le_rfl,peak.mem.1⟩]
    simp
  have h := (local_window p peak small A c 0 d).2
  rw [e] at h
  unfold price at h ⊢
  linarith only [h]

end
end Navier.Shear.Nonlinear.Column.Reduction

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.frame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.frame

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.window

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.local_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.local_window

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.price_deriv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.price_deriv

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.slope_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.slope_bounds

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.best' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.best

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.eliminate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.eliminate

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.local_eliminate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.local_eliminate

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.parity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.parity

/-- info: 'Navier.Shear.Nonlinear.Column.Reduction.core' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reduction.core
