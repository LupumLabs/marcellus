import Navier.Analysis.PeakHeight
import Navier.Analysis.ReducedCurvature
import Mathlib.Analysis.Calculus.MeanValue

/-!
# One measured orbit on the cell

Keep the metric and trial fixed. The center residual transfers the cap to
the trial complement. A norm neighborhood of that center then suffices for
two-sided derivatives even at the ends of the cell.
-/

namespace Navier.Analysis.MeasuredOrbit

open Filter Topology Set ReducedCurvature
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : ℝ → E →L[ℝ] E} {u z : E} {t : ℝ}

abbrev center : ℝ := 0.27609
abbrev cell : Set ℝ := Icc 0.27608 0.27610

def ray (M : ℝ → E →L[ℝ] E) (u : E) (t : ℝ) := ⟪u, M t u⟫_ℝ

/-- The stress ceilings also cover the original ledger. Every action includes
all outgoing modes. The correction need not be orthogonal to the trial. -/
structure CenterActions (M : ℝ → E →L[ℝ] E) (u z : E) : Prop where
  unit : ‖u‖ = 1
  value : ray M u center ∈ Icc 1.0322029145478 1.0322029145480
  residual : ‖M center u - ray M u center • u‖ ≤ 0.0000001
  slope : |⟪u, deriv M center u⟫_ℝ| ≤ 0.000006
  first : ‖deriv M center u‖ ≤ 0.353
  second : ‖deriv (deriv M) center u‖ ≤ 2.175
  fixed : ⟪u, deriv (deriv M) center u⟫_ℝ ∈ Icc (-1.875) (-1.8749)
  size : ‖z‖ ≤ 1.432
  energy : trialEnergy (forcing (deriv M center) u) z (shift (ray M u center) (M center) z) ≤ 0.36
  solve : ‖forcing (deriv M center) u - shift (ray M u center) (M center) z‖ ≤ 0.0000001

/-- Add the hyperplane count and cell bounds required for transport. -/
structure Measurements (M : ℝ → E →L[ℝ] E) (u z : E) : Prop extends CenterActions M u z where
  cap : ∃ w : E, ∀ x : E, ⟪w, x⟫_ℝ = 0 → ⟪x, M center x⟫_ℝ ≤ 0.966 * ‖x‖ ^ 2
  speed : ∀ t ∈ cell, ‖deriv M t‖ ≤ 4.213
  accel : ∀ t ∈ cell, ‖deriv (deriv M) t‖ ≤ 233
  jerk : ∀ t ∈ cell, ‖deriv (deriv (deriv M)) t‖ ≤ 12900

structure Family (M : ℝ → E →L[ℝ] E) : Prop where
  sym : ∀ t, (M t).toLinearMap.IsSymmetric
  diff : Differentiable ℝ M
  diff₂ : Differentiable ℝ (deriv M)
  diff₃ : Differentiable ℝ (deriv (deriv M))

private theorem drift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {b : ℝ} (d : ∀ s, HasDerivAt f (g s) s)
    (cap : ∀ s ∈ cell, ‖g s‖ ≤ b) (ht : t ∈ cell) : ‖f t - f center‖ ≤ b * 0.00001 := by
  have hc : center ∈ cell := by norm_num [center, cell]
  refine ((convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (d s).hasDerivWithinAt) cap hc ht).trans ?_
  apply mul_le_mul_of_nonneg_left _ ((norm_nonneg _).trans (cap center hc))
  rw [Real.norm_eq_abs, abs_le]
  unfold center
  constructor <;> linarith only [ht.1, ht.2]

/-- Change the normal of a certified hyperplane to an approximate eigenvector.
Only the squared residual pays for the enlargement of the cap. -/
theorem transfer_cap {T : E →L[ℝ] E} {w : E} {c a : ℝ}
    (sym : T.toLinearMap.IsSymmetric)
    (cap : ∀ x : E, ⟪w, x⟫_ℝ = 0 → ⟪x, T x⟫_ℝ ≤ c * ‖x‖ ^ 2)
    (unit : ‖u‖ = 1) (value : ⟪u, T u⟫_ℝ = a) (gap : c < a)
    (x : E) (hx : ⟪u, x⟫_ℝ = 0) :
    ⟪x, T x⟫_ℝ ≤ (c + ‖T u - a • u‖ ^ 2 / (a - c)) * ‖x‖ ^ 2 := by
  have eq : ⟪u, T u - c • u⟫_ℝ = a - c := by
    rw [inner_sub_right, real_inner_smul_right, value, real_inner_self_eq_norm_sq, unit,
      one_pow, mul_one]
  have h := trial_height_rank_one sym cap ((sub_pos.mpr gap).trans_eq eq.symm) x
  have cs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x (T u - a • u)) 2
  rw [sq_abs, mul_pow] at cs
  rw [eq] at h
  simp only [inner_sub_right, real_inner_smul_right, real_inner_comm u x, hx,
    mul_zero, sub_zero] at h cs
  rw [add_mul, ← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr gap), mul_comm
    (‖T u - a • u‖ ^ 2)]
  exact h.trans cs

namespace Measurements

variable (m : Measurements M u z) (f : Family M)

include m f

theorem operator_drift (ht : t ∈ cell) : ‖M t - M center‖ ≤ 0.00004213 :=
  (drift (fun s => (f.diff s).hasDerivAt) m.speed ht).trans (by norm_num)

theorem second_drift (ht : t ∈ cell) :
    ‖deriv (deriv M) t - deriv (deriv M) center‖ ≤ 0.129 :=
  (drift (fun s => (f.diff₃ s).hasDerivAt) m.jerk ht).trans (by norm_num)

omit f in
private theorem action_drift {S T : E →L[ℝ] E} {b : ℝ} (h : ‖S - T‖ ≤ b) :
    ‖S u - T u‖ ≤ b := by
  simpa only [sub_apply, m.unit, mul_one] using (S - T).le_of_opNorm_le h u

theorem second_action (ht : t ∈ cell) : ‖deriv (deriv M) t u‖ ≤ 2.304 :=
  (norm_le_norm_sub_add _ _).trans ((add_le_add (action_drift m (m.second_drift f ht))
    m.second).trans (by norm_num))

theorem first_drift (ht : t ∈ cell) : ‖deriv M t u - deriv M center u‖ ≤ 0.00002304 := by
  exact (drift (f := fun s => deriv M s u) (g := fun s => deriv (deriv M) s u)
    (fun s => ((f.diff₂ s).hasDerivAt.clm_apply (hasDerivAt_const s u)).congr_deriv
      (by simp)) (fun _ => m.second_action f) ht).trans (by norm_num)

theorem action (ht : t ∈ cell) : ‖deriv M t u‖ ≤ 0.353024 := by
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add (m.first_drift f ht) m.first).trans
    (by norm_num))

theorem slope_drift (ht : t ∈ cell) : |⟪u, deriv M t u⟫_ℝ| ≤ 0.00003 := by
  have h := abs_real_inner_le_norm u (deriv M t u - deriv M center u)
  rw [inner_sub_right, m.unit, one_mul] at h
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (h.trans (m.first_drift f ht)), abs_le.mp m.slope]

theorem ray_drift (ht : t ∈ cell) : |ray M u t - ray M u center| ≤ 0.0000000003 := by
  rw [← Real.norm_eq_abs]
  refine (drift (f := ray M u) (g := fun s => ⟪u, deriv M s u⟫_ℝ)
    (b := 0.00003) ?_ (fun s hs => by simpa only [Real.norm_eq_abs] using m.slope_drift f hs) ht).trans
      (by norm_num)
  intro s
  have du := hasDerivAt_const (𝕜 := ℝ) s u
  exact (du.inner ℝ ((f.diff s).hasDerivAt.clm_apply du)).congr_deriv (by simp)

theorem residual_drift (ht : t ∈ cell) : ‖M t u - ray M u t • u‖ ≤ 0.000003631 := by
  have a : ‖M t u - M center u‖ ≤ 0.353024 * 0.00001 :=
    drift (f := fun s => M s u) (g := fun s => deriv M s u)
      (fun s => ((f.diff s).hasDerivAt.clm_apply (hasDerivAt_const s u)).congr_deriv
        (by simp)) (fun _ => m.action f) ht
  have h := norm_sub_le (M t u - M center u) ((ray M u t - ray M u center) • u)
  rw [norm_smul, Real.norm_eq_abs, m.unit, mul_one, sub_smul, sub_sub_sub_comm] at h
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add (h.trans (add_le_add a
    (m.ray_drift f ht))) m.residual).trans (by norm_num))

/-- One count at the center pays for a slightly relaxed cap on an open
neighborhood. The trial is also the sign convention there. -/
theorem neighborhood (ht : t ∈ cell) :
    ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ M s ∧ (M s).toLinearMap.IsSymmetric ∧
      (∀ x : E, ⟪u, x⟫_ℝ = 0 → ⟪x, M s x⟫_ℝ ≤ 0.9661 * ‖x‖ ^ 2) ∧
      0.9661 < ray M u s := by
  obtain ⟨w, cap⟩ := m.cap
  have close : ∀ᶠ s in 𝓝 t, ‖M s - M center‖ < 0.00005 :=
    ((f.diff t).continuousAt.sub continuousAt_const).norm.eventually
      (gt_mem_nhds ((m.operator_drift f ht).trans_lt (by norm_num)))
  filter_upwards [close] with s hs
  have diff (x : E) : |⟪x, M s x⟫_ℝ - ⟪x, M center x⟫_ℝ| ≤ 0.00005 * ‖x‖ ^ 2 := by
    rw [← inner_sub_right, ← sub_apply]
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      ((M s - M center).le_of_opNorm_le hs.le x) (norm_nonneg x)).trans_eq (by ring))
  refine ⟨f.diff s, f.sym s, ?_, ?_⟩
  · intro x hx
    have gap : 0.966 < ray M u center := by linarith only [m.value.1]
    have bound := transfer_cap (a := ray M u center) (f.sym center) cap m.unit rfl gap x hx
    have small : ‖M center u - ray M u center • u‖ ^ 2 / (ray M u center - 0.966) ≤ 0.000001 := by
      rw [div_le_iff₀ (sub_pos.mpr gap)]
      linarith only [pow_le_pow_left₀ (norm_nonneg _) m.residual 2, m.value.1]
    linarith only [bound, (abs_le.mp (diff x)).2, sq_nonneg ‖x‖,
      mul_le_mul_of_nonneg_right small (sq_nonneg ‖x‖)]
  · have h := (abs_le.mp (diff u)).1
    rw [m.unit] at h
    unfold ray
    linarith only [h, show 1.0322029145478 ≤ ⟪u, M center u⟫_ℝ from m.value.1]

end Measurements
end
end Navier.Analysis.MeasuredOrbit

/-- info: 'Navier.Analysis.MeasuredOrbit.transfer_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.MeasuredOrbit.transfer_cap

/-- info: 'Navier.Analysis.MeasuredOrbit.Measurements.operator_drift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.MeasuredOrbit.Measurements.operator_drift

/-- info: 'Navier.Analysis.MeasuredOrbit.Measurements.second_drift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.MeasuredOrbit.Measurements.second_drift

/-- info: 'Navier.Analysis.MeasuredOrbit.Measurements.second_action' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.MeasuredOrbit.Measurements.second_action

/-- info: 'Navier.Analysis.MeasuredOrbit.Measurements.first_drift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.MeasuredOrbit.Measurements.first_drift

/-- info: 'Navier.Analysis.MeasuredOrbit.Measurements.action' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.MeasuredOrbit.Measurements.action

/-- info: 'Navier.Analysis.MeasuredOrbit.Measurements.slope_drift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.MeasuredOrbit.Measurements.slope_drift

/-- info: 'Navier.Analysis.MeasuredOrbit.Measurements.ray_drift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.MeasuredOrbit.Measurements.ray_drift

/-- info: 'Navier.Analysis.MeasuredOrbit.Measurements.residual_drift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.MeasuredOrbit.Measurements.residual_drift

/-- info: 'Navier.Analysis.MeasuredOrbit.Measurements.neighborhood' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.MeasuredOrbit.Measurements.neighborhood
