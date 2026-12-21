import Navier.Analysis.ShearColumnLaunchWork
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Vertical heat and scalar trajectory defects at the shear core

In the vertical first harmonic the transport by a vertical shear is a
purely imaginary potential. The forced sector has damping one and
source of modulus twelve. The optimal launch also contains the initial
detector divided by 0.384.

For the shear of amplitude 10/3, the two nearest-neighbor coefficients
in either time direction have modulus (5/3) exp(-s). A change in the
weight of the constant horizontal mode improves defect propagation.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar

open Real Set MeasureTheory

set_option autoImplicit false
noncomputable section

variable {T s t : ℝ}

/-- Maximum principle inputs for the two first-harmonic fields. The
forward comparison pays for the reverse trace at launch. -/
theorem vertical (peak : LinearPeak T) (ht : t ∈ Icc 0 T)
    {U p : ℝ} (forward : |U| ≤ 12 + exp (-t) * (2 * exp (-T) / 0.384))
    (reverse : |p| ≤ 2 * exp (t-T)) :
    (U - 6.715*p)^2 / (4*6.715) ≤ 26.849 := by
  have early : exp (-t) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
  have late : exp (t-T) ≤ 1 := exp_le_one_iff.mpr (sub_nonpos.mpr ht.2)
  have prod : exp (-t) * exp (t-T) = exp (-T) := by
    rw [← exp_add, show -t + (t-T) = -T by ring]
  have curve : exp (-t) + exp (t-T) ≤ 1 + exp (-T) := by
    linarith only [prod, mul_nonneg (sub_nonneg.mpr early) (sub_nonneg.mpr late)]
  have q : exp (-T) ≤ 0.522937 := by linarith only [peak.coordinate.2]
  have top : |U - 6.715*p| ≤ 26.8544 := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6.715)]
    norm_num only [div_eq_mul_inv] at forward
    linarith only [mul_le_mul_of_nonneg_left q (exp_pos (-t)).le,curve,q,late,forward,reverse]
  rw [← sq_abs, div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (abs_nonneg _) top 2]

/-- An opposite-sign example at the terminal endpoint. Vertical heat
alone cannot give a constant of 25, even after changing the weight. -/
theorem vertical_obstruction (peak : LinearPeak T) {a : ℝ} (ha : 0 < a) :
    ∃ U p : ℝ, |U| ≤ 12 + exp (-T) * (2 * exp (-T) / 0.384) ∧
      |p| ≤ 2 * exp (T-T) ∧ 26.848 < (U-a*p)^2 / (4*a) := by
  refine ⟨13.4242, -2, ?_, by norm_num, ?_⟩
  · norm_num
    nlinarith only [peak.coordinate.1]
  rw [lt_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (13.4242-2*a),ha]

/-- The velocity magnitude is measured in the energy normalization.
The same comparison applies to any nonnegative space-time measure. -/
theorem integrated {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U p d time : Ω → ℝ} (peak : LinearPeak T)
    (slab : ∀ x, time x ∈ Icc 0 T)
    (forward : ∀ x, |U x| ≤ 12 + exp (-time x) * (2 * exp (-T) / 0.384))
    (reverse : ∀ x, |p x| ≤ 2 * exp (time x-T))
    (mass : Integrable (fun x => d x ^ 2) μ)
    (work : Integrable (fun x => ((U x-6.715*p x)*d x)^2) μ) :
    (∫ x, ((U x-6.715*p x)*d x)^2 ∂μ) / (4*6.715) ≤
      26.849 * ∫ x, d x ^ 2 ∂μ := by
  rw [← integral_div, ← integral_const_mul]
  apply integral_mono (work.div_const _) (mass.const_mul _)
  intro x
  simp only [mul_pow]
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (vertical peak (slab x) (forward x) (reverse x)) (sq_nonneg _)

def weight (j : ℤ) : ℝ := 1 + |(j : ℝ)|

def raised (j : ℤ) : ℝ := max 2 (weight j)

theorem compare (j : ℤ) : weight j ≤ raised j ∧ raised j ≤ 2 * weight j := by
  have h : 1 ≤ weight j := by unfold weight; linarith only [abs_nonneg (j:ℝ)]
  exact ⟨le_max_right _ _,max_le (by linarith only [h]) (by linarith only [h])⟩

/-- Column sums with the requested weight and with a raised zero mode.
Both signs of the imaginary multiplier give the same inequalities. -/
def column (w : ℤ → ℝ) (j : ℤ) (s : ℝ) :=
  (5/3) * exp (-s) * (w (j-1) + w (j+1)) - (1 + (j:ℝ)^2) * w j

theorem standard_column (j : ℤ) (s : ℝ) :
    column weight j s ≤ (20/3 * exp (-s) - 1) * weight j := by
  have shifts : weight (j-1) + weight (j+1) ≤ 4 * weight j := by
    simp only [weight, Int.cast_add, Int.cast_sub, Int.cast_one]
    linarith only [abs_nonneg (j:ℝ), abs_sub (j:ℝ) 1,abs_add_le (j:ℝ) 1,
      abs_of_pos (by norm_num : (0:ℝ)<1)]
  unfold column
  linarith only [mul_le_mul_of_nonneg_left shifts (exp_pos (-s)).le,
    mul_nonneg (sq_nonneg (j:ℝ)) (by unfold weight; positivity : 0 ≤ weight j)]

theorem raised_column (j : ℤ) (hs : 0 ≤ s) :
    column raised j s ≤ (10/3 * exp (-s) - 1) * raised j := by
  have shifts : raised (j-1) + raised (j+1) ≤ 2 * raised j + (if |j| = 1 then 1 else 0) := by
    have eq (k : ℤ) : raised k = ((max 2 (1 + |k|) : ℤ):ℝ) := by
      simp [raised,weight]
    rw [eq,eq,eq]
    split <;> norm_cast <;> simp only [abs_eq_max_neg] at * <;> omega
  have h := mul_le_mul_of_nonneg_left shifts (exp_pos (-s)).le
  have hw : 2 ≤ raised j := le_max_left _ _
  unfold column
  split at h
  · rename_i hj
    have sq : (j : ℝ)^2 = 1 := by
      rw [← sq_abs, ← Int.cast_abs,hj]
      norm_num
    rw [sq]
    linarith only [h,hw,exp_le_one_iff.mpr (neg_nonpos.mpr hs)]
  linarith only [h,mul_nonneg (sq_nonneg (j:ℝ)) (by linarith only [hw] : 0 ≤ raised j)]

/-- Integrated logarithmic growth between the earlier and later
physical time. Both time directions traverse the same interval. -/
def growth (b s t : ℝ) := b * (exp (-s) - exp (-t)) - (t-s)

private theorem segment {b : ℝ} (hs : 0 ≤ s) (h : s ≤ t)
    (ht : t ≤ T) (hb : 1 ≤ b * exp (-T)) :
    growth b s t ≤ growth b 0 T := by
  have pos : 0 ≤ b := nonneg_of_mul_nonneg_left (by linarith only [hb]) (exp_pos _)
  have aux {u v : ℝ} (h : u ≤ v) (hv : v ≤ T) :
      v-u ≤ b * (exp (-u) - exp (-v)) := by
    have rate := hb.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hv)) pos)
    have tangent := mul_le_mul_of_nonneg_left (add_one_le_exp (v-u)) (exp_pos (-v)).le
    rw [← exp_add, show -v+(v-u) = -u by ring] at tangent
    linarith only [mul_le_mul_of_nonneg_left tangent pos,
      mul_le_mul_of_nonneg_right rate (sub_nonneg.mpr h)]
  unfold growth
  linarith only [aux hs (h.trans ht),aux ht le_rfl]

theorem standard_gain (peak : LinearPeak T) (hs : 0 ≤ s) (h : s ≤ t) (ht : t ≤ T) :
    exp (growth (20/3) s t) ≤ 13 := by
  have top := segment hs h ht (b := 20/3) (by linarith only [peak.coordinate.1])
  have small : exp 0.85 ≤ 2.35 := by
    have a := (abs_le.mp (exp_bound (x := 0.85) (n := 6) (by norm_num) (by decide))).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at a
    linarith only [a]
  have cap : growth (20/3) s t ≤ 3 * 0.85 := by
    simp only [growth, neg_zero, exp_zero] at top ⊢
    linarith only [top,peak.time.1,peak.coordinate.1]
  apply (exp_le_exp.mpr cap).trans
  rw [show (3 : ℝ) * 0.85 = (3:ℕ) * (0.85 : ℝ) by norm_num,exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le small 3).trans (by norm_num)

theorem raised_gain (peak : LinearPeak T) (hs : 0 ≤ s) (h : s ≤ t) (ht : t ≤ T) :
    2 * exp (growth (10/3) s t) ≤ 5.14 := by
  have top := segment hs h ht (b := 10/3) (by linarith only [peak.coordinate.1])
  have cap : growth (10/3) s t ≤ 0.942 := by
    simp only [growth, neg_zero, exp_zero] at top ⊢
    linarith only [top,peak.time.1,peak.coordinate.1]
  have a := (abs_le.mp (exp_bound (x := 0.942) (n := 7) (by norm_num) (by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at a
  linarith only [a,exp_le_exp.mpr cap]

variable {E D : ℝ → ℝ}

/-- E is the weighted error norm and D the accumulated norm of the
residual. A right derivative suffices at a mesh knot or a zero of an
individual Fourier coefficient. -/
def Tested (E D g : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ s ∈ Ico 0 t, ∃ e d, HasDerivWithinAt E e (Ici s) s ∧
    HasDerivWithinAt D d (Ici s) s ∧ 0 ≤ d ∧ e ≤ g s * E s + d

private theorem propagate {g G : ℝ → ℝ} (ht : 0 ≤ t)
    (ce : ContinuousOn E (Icc 0 t)) (cd : ContinuousOn D (Icc 0 t))
    (start : D 0 = 0) (test : Tested E D g t)
    (base : G 0 = 0) (rate : ∀ s, HasDerivAt G (g s) s)
    (pos : ∀ s ∈ Icc 0 t, 0 ≤ g s) :
    E t ≤ exp (G t) * (E 0 + D t) := by
  have cg : ContinuousOn G (Icc 0 t) := fun s _ => (rate s).continuousAt.continuousWithinAt
  have incr : MonotoneOn G (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cg
    · exact fun s _ => (rate s).differentiableAt.differentiableWithinAt
    intro s hs
    rw [(rate s).deriv]
    exact pos s (interior_subset hs)
  let f := fun s => E s * exp (-G s)
  have slope (s : ℝ) (hs : s ∈ Ico 0 t) :
      ∃ v d, HasDerivWithinAt f v (Ici s) s ∧ HasDerivWithinAt D d (Ici s) s ∧ v ≤ d := by
    obtain ⟨e,d,he,hd,hp,h⟩ := test s hs
    refine ⟨_,d,he.mul (rate s).neg.exp.hasDerivWithinAt,hd,?_⟩
    have p := incr (left_mem_Icc.mpr ht) (Ico_subset_Icc_self hs) hs.1
    rw [base] at p
    have cap := exp_le_one_iff.mpr (neg_nonpos.mpr p)
    simp only [Pi.neg_apply]
    linarith only [mul_le_mul_of_nonneg_right h (exp_pos (-G s)).le,
      mul_le_mul_of_nonneg_left cap hp]
  choose! v d hv hd bound using slope
  have endpt : f t ≤ D t + E 0 :=
    image_le_of_deriv_right_le_deriv_boundary
      (show ContinuousOn f (Icc 0 t) from ce.mul (continuous_exp.comp_continuousOn cg.neg))
      hv (B := fun s => D s + E 0) (B' := d)
      (by simp [f,start,base]) (cd.add continuousOn_const)
      (fun s hs => (hd s hs).add_const _) bound (right_mem_Icc.mpr ht)
  rw [show f t = E t / exp (G t) by simp [f,exp_neg,div_eq_mul_inv],
    div_le_iff₀ (exp_pos _)] at endpt
  linarith only [endpt]

theorem forward (peak : LinearPeak T) (ht : t ∈ Icc 0 T)
    (ce : ContinuousOn E (Icc 0 t)) (cd : ContinuousOn D (Icc 0 t))
    (start : D 0 = 0) (he : 0 ≤ E 0) (hd : 0 ≤ D t)
    (test : Tested E D (fun s => 20/3 * exp (-s) - 1) t) :
    E t ≤ 13 * (E 0 + D t) := by
  refine (propagate (G := growth (20/3) 0) ht.1 ce cd start test
    (by simp [growth]) ?_ ?_).trans (mul_le_mul_of_nonneg_right
      (standard_gain peak le_rfl ht.1 ht.2) (add_nonneg he hd))
  · intro s
    have h := (hasDerivAt_id' s).neg.exp
    refine (((h.const_sub (exp (-0))).const_mul (20/3)).sub
      ((hasDerivAt_id' s).sub_const 0)).congr_deriv ?_
    simp
  intro s hs
  linarith only [peak.coordinate.1, exp_le_exp.mpr (neg_le_neg (hs.2.trans ht.2))]

theorem reverse (peak : LinearPeak T) (ht : t ∈ Icc 0 T)
    (ce : ContinuousOn E (Icc 0 t)) (cd : ContinuousOn D (Icc 0 t))
    (start : D 0 = 0) (he : 0 ≤ E 0) (hd : 0 ≤ D t)
    (test : Tested E D (fun s => 20/3 * exp (s-T) - 1) t) :
    E t ≤ 13 * (E 0 + D t) := by
  refine (propagate (G := fun s => growth (20/3) (T-s) T) ht.1 ce cd start test
    (by simp [growth]) ?_ ?_).trans (mul_le_mul_of_nonneg_right
      (standard_gain peak (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1) le_rfl) (add_nonneg he hd))
  · intro s
    have h := (hasDerivAt_id' s).const_sub T
    refine (((h.neg.exp.sub_const (exp (-T))).const_mul (20/3)).sub
      (h.const_sub T)).congr_deriv ?_
    simp
  intro s hs
  linarith only [peak.coordinate.1, exp_le_exp.mpr (show -T ≤ s-T by linarith only [hs.1])]

end
end Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar.vertical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar.vertical

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar.vertical_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar.vertical_obstruction

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar.integrated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar.integrated

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar.compare' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar.compare

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar.standard_column' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar.standard_column

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar.raised_column' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar.raised_column

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar.standard_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar.standard_gain

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar.raised_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar.raised_gain

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar.forward' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar.forward

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar.reverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.NeighborhoodScalar.reverse
