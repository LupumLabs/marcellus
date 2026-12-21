import Navier.Analysis.ShearColumnNeighborhoodPath
import Navier.Analysis.ShearColumnNeighborhoodScalar
import Navier.Analysis.ShearColumnNeighborhoodStress

/-!
# A competitive neighborhood of the cosine roll

All work uses one reference, including when the resolved launch changes.
Both low and high velocity perturbations evolve nonlinearly. The low
part includes both constant components. No band is discarded in time.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood

open Real Set MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {T w r D : ℝ}

/-- P is squared velocity error and A its integral. The last term in
the relative energy test restores the mean excluded by Poincaré. -/
structure Relative (T w r : ℝ) (P A : ℝ → ℝ) : Prop where
  power : ContinuousOn P (Icc 0 T)
  path : ContinuousOn A (Icc 0 T)
  start : P 0 = w^2 + r^2 ∧ A 0 = 0
  test : ∀ s ∈ Ioo 0 T, 0 ≤ P s ∧ ∃ p, HasDerivAt P p s ∧ HasDerivAt A (P s) s ∧
    p ≤ (10/3 * exp (-s) - 2) * P s + 2*w^2

private theorem decreasing {f : ℝ → ℝ} (c : ContinuousOn f (Icc 0 T))
    (row : ∀ s ∈ Ioo 0 T, ∃ d, HasDerivAt f d s ∧ d ≤ 0) :
    AntitoneOn f (Icc 0 T) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) c
  · rw [interior_Icc]
    exact fun s h => (row s h).choose_spec.1.differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro s h
  rw [(row s h).choose_spec.1.deriv]
  exact (row s h).choose_spec.2

theorem Relative.bound {P A : ℝ → ℝ} (h : Relative T w r P A) (peak : LinearPeak T) :
    A T ≤ 2.4*w^2 + 1.04*r^2 := by
  let g := fun s : ℝ => 4/3*s-s^2
  have ht : T ≤ 0.65 := by linarith only [peak.time.2]
  have gh (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ g s ∧ g s ≤ 4/9 := by
    unfold g
    constructor
    · nlinarith only [hs.1, mul_le_mul_of_nonneg_right (hs.2.trans ht) hs.1]
    linarith only [sq_nonneg (s-2/3)]
  have mono : AntitoneOn (fun s => P s * exp (-g s) - 2*w^2*s) (Icc 0 T) := by
    apply decreasing ((h.power.mul (by unfold g; fun_prop)).sub (by fun_prop))
    intro s hs
    obtain ⟨pos,p,hp,_,row⟩ := h.test s hs
    have ds := hasDerivAt_id' s
    have dg : HasDerivAt g (4/3-2*s) s := by
      unfold g
      refine ((ds.const_mul (4/3)).sub (ds.fun_pow 2)).congr_deriv ?_
      ring
    refine ⟨_,(hp.mul dg.neg.exp).sub (ds.const_mul (2*w^2)),?_⟩
    have decay : exp (-s) ≤ 1-3/5*s := by
      rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      have top : s ≤ 2/3 := by linarith only [hs.2,ht]
      linarith only [mul_le_mul_of_nonneg_right (add_one_le_exp s)
        (show 0 ≤ 1-3/5*s by linarith only [top]),mul_le_mul_of_nonneg_left top hs.1.le]
    have hg := (gh s (Ioo_subset_Icc_self hs)).1
    have rate : p - (4/3-2*s)*P s ≤ 2*w^2 := by
      linarith only [row,mul_le_mul_of_nonneg_right decay pos]
    simp only [Pi.neg_apply]
    linarith only [mul_le_mul_of_nonneg_right rate (exp_pos (-g s)).le,
      mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr hg)) (sq_nonneg w)]
  have decay : exp (4/9) ≤ 1.6 := by
    have b := (abs_le.mp (exp_bound (x := 4/9) (n := 6) (by norm_num) (by decide))).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at b
    linarith only [b]
  let c := 1.6*(2.3*w^2 + r^2)
  have path : AntitoneOn (fun s => A s - c*s) (Icc 0 T) := by
    apply decreasing (h.path.sub (by fun_prop))
    intro s hs
    obtain ⟨_,_,_,d,_⟩ := h.test s hs
    refine ⟨_,d.sub ((hasDerivAt_id' s).const_mul c),?_⟩
    have b := mono (left_mem_Icc.mpr peak.mem.1) (Ioo_subset_Icc_self hs) hs.1.le
    have start : g 0 = 0 := by simp [g]
    simp only [h.start.1,start,neg_zero,exp_zero,mul_one,mul_zero,sub_zero,
      exp_neg,← div_eq_mul_inv] at b
    have a : P s / exp (g s) ≤ 2.3*w^2 + r^2 := by
      linarith only [b,mul_le_mul_of_nonneg_left (hs.2.le.trans ht) (sq_nonneg w)]
    have limit := (exp_le_exp.mpr (gh s (Ioo_subset_Icc_self hs)).2).trans decay
    unfold c
    linarith only [(div_le_iff₀ (exp_pos _)).mp a,
      mul_le_mul_of_nonneg_left limit (show 0 ≤ 2.3*w^2 + r^2 by positivity)]
  have last := path (left_mem_Icc.mpr peak.mem.1) (right_mem_Icc.mpr peak.mem.1) peak.mem.1
  simp only [h.start.2,mul_zero,sub_zero] at last
  unfold c at last
  linarith only [last,mul_le_mul_of_nonneg_left ht (sq_nonneg w),
    mul_le_mul_of_nonneg_left ht (sq_nonneg r),sq_nonneg w]

/-- Propagate the detector error into the optimal scalar launch before
bounding the second residual. The center uses weight five. -/
theorem scalar_errors {ep eU : ℝ}
    (reverse : ep ≤ 13*0.000000016)
    (forward : eU ≤ 13*(0.000000020 + ep/0.384)) :
    ep ≤ 0.000000208 ∧ eU ≤ 0.00000731 ∧ 20.012 + eU + 5*ep ≤ 20.013 := by
  norm_num only [div_eq_mul_inv] at forward
  refine ⟨by linarith only [reverse],?_,?_⟩ <;> linarith only [reverse,forward]

theorem corrected_price {trial actual obs p q : ℝ}
    (cost : actual - trial = obs - (p^2 - q^2)/0.768)
    (reading : obs ≤ 0.00000731) (delta : |p-q| ≤ 0.000000208)
    (size : |p+q| ≤ 1.047) (cap : trial ≤ 1.55724) : actual ≤ 1.55725 := by
  have prize := (abs_le.mp (show |p^2-q^2| ≤ 0.000000208*1.047 by
    rw [sq_sub_sq,abs_mul,mul_comm]
    exact mul_le_mul delta size (abs_nonneg _) (by norm_num))).1
  norm_num only [div_eq_mul_inv] at cost
  linarith only [cost,prize,reading,cap]

theorem curl_budget (peak : LinearPeak T) :
    curlError T 0.000000007 33 4.1 0.00000731 0.000000208 ≤ 0.00006 := by
  unfold curlError load
  linarith only [peak.time.2]

theorem centered {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {U p approx d : Ω → ℝ}
    (field : ∀ᵐ x ∂μ, |approx x| ≤ 20.012 ∧
      |U x - 5*p x - approx x| ≤ 0.00000731 + 5*0.000000208)
    (mass : MeasureTheory.Integrable (fun x => d x ^ 2) μ)
    (work : MeasureTheory.Integrable (fun x => ((U x-5*p x)*d x)^2) μ) :
    (∫ x, ((U x-5*p x)*d x)^2 ∂μ) ≤ 20.013^2 * ∫ x, d x ^ 2 ∂μ := by
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_mono_ae work (mass.const_mul _)
  filter_upwards [field] with x h
  have b : |U x-5*p x| ≤ 20.013 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp h.1).1,(abs_le.mp h.1).2,(abs_le.mp h.2).1,(abs_le.mp h.2).2]
  rw [mul_pow, ← sq_abs (U x-5*p x)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) b 2) (sq_nonneg _)

variable {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {full core : Response H}

/-- The first variation includes the derivative of the velocity price.
w and r are the low and high launch norms, respectively. -/
structure Work (full core : Response H) (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (w r D : ℝ) where
  total : W
  detector : W
  gradient : W
  first : ℝ
  stress : ℝ
  balance : frozen full core.passive - core.forced - 0.192*(full.spend-core.spend) =
    first - 0.192*(w^2+r^2) + stress + ⟪total,gradient⟫_ℝ
  reverse : ‖full.passive-core.passive‖^2 + 2*‖gradient‖^2 ≤ -2*⟪detector,gradient⟫_ℝ
  energy : 0 ≤ D

variable (e : Work full core W w r D)

theorem Work.upper (center : ‖e.total - (5:ℝ) • e.detector‖^2 ≤ 20.013^2*D)
    (stress : |e.stress| ≤ 3.082*D) :
    price full ≤ price core + e.first - 0.192*(w^2+r^2) + 23.11*D := by
  have scalar := joint_work (U := e.total) e.reverse (by norm_num : (2:ℝ)/0.768 ≤ 5)
  have fix := reoptimize full core.passive
  unfold price value
  unfold value at fix
  linarith only [scalar,fix,e.balance,center,(abs_le.mp stress).2,e.energy]

theorem Work.neighborhood (peak : LinearPeak T) {P A : ℝ → ℝ}
    (path : Relative T w r P A) (endpt : A T = D)
    (base : price core ≤ 1.55725)
    (linear : e.first ≤ 0.346*w + 0.00001*r)
    (center : ‖e.total - (5:ℝ) • e.detector‖^2 ≤ 20.013^2*D)
    (stress : |e.stress| ≤ 3.082*D)
    (low : w ∈ Icc (0:ℝ) 0.02) (high : r ∈ Icc (0:ℝ) 0.06) :
    price full ≤ 1.673 := by
  linarith only [e.upper center stress,base,linear,path.bound peak,endpt,low.2,high.2,
    pow_le_pow_left₀ low.1 low.2 2,pow_le_pow_left₀ high.1 high.2 2]

/-- A tilted real (1,2) wave with amplitude 1/500. The lower estimate
retains the sign of the derivative and discards only a positive prize. -/
theorem Work.tilt (peak : LinearPeak T) {P A : ℝ → ℝ}
    (path : Relative T 0 w P A) (endpt : A T = D)
    (size : w = 0.002) (pure : r = 0) (linear : 0.1563*w ≤ e.first)
    (total : ‖e.total‖^2 ≤ 225*D) (detector : ‖e.detector‖^2 ≤ 4*D)
    (stress : |e.stress| ≤ 3.082*D)
    :
    price core + 0.00017 ≤ price full := by
  have y : ‖e.gradient‖^2 ≤ 4*D := by
    have h := (abs_le.mp (abs_real_inner_le_norm e.detector e.gradient)).1
    linarith only [e.reverse,h,sq_nonneg ‖full.passive-core.passive‖,
      sq_nonneg (‖e.detector‖-‖e.gradient‖),detector]
  have bound := (abs_le.mp (abs_real_inner_le_norm e.total e.gradient)).1
  have transport : -30*D ≤ ⟪e.total,e.gradient⟫_ℝ := by
    linarith only [bound,sq_nonneg (2*‖e.total‖ - 15*‖e.gradient‖),total,y]
  have fix := reoptimize full core.passive
  unfold price value
  unfold value at fix
  subst w r
  norm_num only [div_eq_mul_inv] at fix ⊢
  linarith only [fix,e.balance,path.bound peak,endpt,linear,transport,(abs_le.mp stress).1,
    sq_nonneg ‖full.passive-core.passive‖]

/-- For mean-free perturbations at cutoff eighteen the weighted path
test extends the tail radius. The negative price pays for the tail
outside a tiny interval around zero. -/
theorem Work.wide {P E F A : ℝ → ℝ}
    (path : NeighborhoodPath.Tests T P E F A)
    (launch : NeighborhoodPath.Launch P E F 18 w r) (endpt : A T = D)
    (base : price core ≤ 1.55725)
    (linear : e.first ≤ 0.346*w + 0.00001*r)
    (center : ‖e.total - (5:ℝ) • e.detector‖^2 ≤ 20.013^2*D)
    (stress : |e.stress| ≤ 3.082*D)
    (low : w ∈ Icc (0:ℝ) 0.0001) (high : r ∈ Icc (0:ℝ) 0.104) :
    price full ≤ 1.55730 - 0.099*r^2 := by
  have small : NeighborhoodPath.initial .wide 18 w r < 0.000049 := by
    norm_num [NeighborhoodPath.initial,NeighborhoodPath.Regime.wide]
    linarith only [pow_le_pow_left₀ low.1 low.2 2,pow_le_pow_left₀ high.1 high.2 2]
  have vel := NeighborhoodPath.wide path launch (.inr (.inr (.inr rfl))) small
  norm_num [NeighborhoodPath.wideGain] at vel
  linarith only [e.upper center stress,base,linear,vel,endpt,low.2,high.2,
    pow_le_pow_left₀ low.1 low.2 2,sq_nonneg r]

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Relative.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Relative.bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.scalar_errors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.scalar_errors

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.corrected_price' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.corrected_price

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.curl_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.curl_budget

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.centered' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.centered

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Work.upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Work.upper

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Work.neighborhood' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Work.neighborhood

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Work.tilt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Work.tilt

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Work.wide' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Neighborhood.Work.wide
