import Navier.Analysis.ShearColumnPhaseObstructionPoly

/-!
# A certified two-quadrature solution on all integer rows

The real and imaginary errors are measured after division by exp(6t).
The transformed diagonal 6+j² dominates the row sum 5.18. The spare
0.82+j² pays for the polynomial defect at each row separately.
-/

namespace Navier.Shear.Nonlinear.Column.PhaseObstruction

open Real Set Poly
open scoped BoundedContinuousFunction NNReal

set_option autoImplicit false
noncomputable section

variable {T t : ℝ}

structure Path (T : ℝ) where
  q : ℤ → Bool → ℝ → ℝ
  start : ∀ j d, q j d 0 = seed j d
  row : ∀ j d t, t ∈ Icc 0 T → HasDerivAt (q j d)
    (-(j:ℝ)^2 * q j d t + drive T t (fun i e => q i e t) j d) t

def Close (p : Path T) := ∀ j d t, t ∈ Icc 0 T →
  |p.q j d t - trial T j d t| ≤ 0.00002 * exp (6*t)

theorem drive_le {q : ℤ → Bool → ℝ} {M : ℝ} (h : t ∈ Icc 0 T)
    (hq : ∀ i e, |q i e| ≤ M) (j : ℤ) (d : Bool) :
    |drive T t q j d| ≤ 5.18 * M := by
  have e := exp_le_one_iff.mpr (sub_nonpos.mpr h.2)
  have a (i k : ℤ) : |q i d - q k d| ≤ M + M := (abs_sub _ _).trans (add_le_add (hq _ _) (hq _ _))
  have b := (abs_add_le (q (j+2) (!d)) (q (j-2) (!d))).trans (add_le_add (hq _ _) (hq _ _))
  unfold drive
  refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (le_of_eq
    (show 1.65*(M+M) + (0.38*(M+M) + 0.56*(M+M)) = 5.18*M by ring)))
  · rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (by norm_num : (0:ℝ) < 1.65)]
    exact mul_le_mul (mul_le_of_le_one_right (by norm_num) e) (a _ _) (abs_nonneg _) (by norm_num)
  rw [abs_mul, abs_pow, abs_of_pos (exp_pos _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (exp_pos _).le e)).trans
    ((abs_add_le _ _).trans (add_le_add ?_ ?_))
  · rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 0.38)]
    exact mul_le_mul_of_nonneg_left (a _ _) (by norm_num)
  rw [abs_mul, show |(if d then -0.56 else 0.56 : ℝ)| = 0.56 by split <;> norm_num]
  exact mul_le_mul_of_nonneg_left b (by norm_num)

private abbrev Space (T : ℝ) := (ℤ × Bool) →ᵇ Icc (0 : ℝ) T →ᵇ ℝ

private def ev (ht : 0 ≤ T) (f : Space T) (s : ℝ) (i : ℤ) (e : Bool) :=
  f (i,e) (projIcc 0 T ht s)

private theorem ev_le (ht : 0 ≤ T) (f : Space T) (s : ℝ) (i : ℤ) (e : Bool) :
    |ev ht f s i e| ≤ ‖f‖ := ((f (i,e)).norm_coe_le_norm _).trans (f.norm_coe_le_norm _)

private def src (ht : 0 ≤ T) (f : Space T) (j : ℤ) (d : Bool) (s : ℝ) :=
  drive T s (ev ht f s) j d - exp (-(6*s)) * defect T j d s

private def rate (j : ℤ) := 6 + (j:ℝ)^2

private def step (ht : 0 ≤ T) (f : Space T) (j : ℤ) (d : Bool) (s : ℝ) :=
  exp (-(rate j * s)) * ((seed j d - trial T j d 0) +
    ∫ r in (0:ℝ)..s, exp (rate j * r) * src ht f j d r)

private theorem step_zero (ht : 0 ≤ T) (f : Space T) (j : ℤ) (d : Bool) :
    step ht f j d 0 = seed j d - trial T j d 0 := by simp [step]

private theorem step_d (ht : 0 ≤ T) (f : Space T) (j : ℤ) (d : Bool) (s : ℝ) :
    HasDerivAt (step ht f j d) (-rate j * step ht f j d s + src ht f j d s) s := by
  have e (i : ℤ) (b : Bool) : Continuous fun r => ev ht f r i b :=
    (f (i,b)).continuous.comp continuous_projIcc
  have v (p : P) : Continuous (val p) := continuous_iff_continuousAt.mpr
    fun x => (val_d p x).continuousAt
  have hc : Continuous fun r => exp (rate j * r) * src ht f j d r := by
    unfold src defect speed drive trial clock
    fun_prop
  have di := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine ((((hasDerivAt_id' s).const_mul (rate j)).neg.exp).mul
    (di.const_add (seed j d - trial T j d 0))).congr_deriv ?_
  unfold step
  have h : exp (-(rate j * s)) * exp (rate j * s) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  simp only [Pi.neg_apply]
  linarith only [congrArg (fun z => z * src ht f j d s) h]

private theorem step_bound (peak : LinearPeak T) (f : Space T) (j : ℤ) (d : Bool)
    (h : t ∈ Icc 0 T) :
    |step peak.mem.1 f j d t| ≤ 0.00002 + 0.9 * max (‖f‖ - 0.00002) 0 := by
  let B := 0.00002 + 0.9 * max (‖f‖ - 0.00002) 0
  have hi : |step peak.mem.1 f j d 0| ≤ B := by
    rw [step_zero, abs_sub_comm]
    exact (initial peak j d).trans (le_add_of_nonneg_right (by positivity))
  have hc (s : ℝ) (hs : s ∈ Icc 0 T) : |src peak.mem.1 f j d s| ≤ rate j * B := by
    have e := exp_le_one_iff.mpr (show -(6*s) ≤ 0 by linarith only [hs.1])
    unfold src
    refine (abs_sub _ _).trans ((add_le_add (d := 0.00002 * (0.82 + (j:ℝ)^2))
      (drive_le hs (ev_le peak.mem.1 f s) j d) ?_).trans ?_)
    · rw [abs_mul, abs_of_pos (exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) e).trans (defect_cap peak hs j d)
    unfold B rate
    have m := le_max_right (‖f‖ - 0.00002) 0
    linarith only [m, le_max_left (‖f‖ - 0.00002) 0, mul_nonneg (sq_nonneg (j:ℝ)) m]
  rw [abs_le] at hi ⊢
  constructor
  · refine Interference.below (D := rate j) (x := fun _ => -B) h hi.1
      (fun s hs => ⟨_, _, hasDerivAt_const _ _, step_d peak.mem.1 f j d s, ?_⟩)
    linarith only [(abs_le.mp (hc s hs)).1]
  refine Interference.below (D := rate j) (y := fun _ => B) h hi.2
    (fun s hs => ⟨_, _, step_d peak.mem.1 f j d s, hasDerivAt_const _ _, ?_⟩)
  linarith only [(abs_le.mp (hc s hs)).2]

private theorem step_dist (ht : 0 ≤ T) (f g : Space T) (j : ℤ) (d : Bool) (h : t ∈ Icc 0 T) :
    |step ht f j d t - step ht g j d t| ≤ 0.9 * ‖f-g‖ := by
  refine Interference.barrier (x := fun s => step ht f j d s - step ht g j d s)
    (g := fun s => src ht f j d s - src ht g j d s) (D := rate j)
    (fun s _ => ((step_d ht f j d s).sub (step_d ht g j d s)).congr_deriv (by ring))
    (fun s hs => ?_) (by simp [step_zero]) (by positivity) h
  have eq : src ht f j d s - src ht g j d s = drive T s (ev ht (f-g) s) j d := by
    simp only [src, drive, ev, BoundedContinuousFunction.sub_apply]
    ring
  rw [eq]
  refine (drive_le hs (ev_le ht (f-g) s) j d).trans ?_
  unfold rate
  linarith only [norm_nonneg (f-g), mul_nonneg (sq_nonneg (j:ℝ)) (norm_nonneg (f-g))]

private def update (peak : LinearPeak T) (f : Space T) : Space T :=
  let B := 0.00002 + 0.9 * max (‖f‖ - 0.00002) 0
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun j => BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : Icc (0 : ℝ) T => step peak.mem.1 f j.1 j.2 t)
      ((continuous_iff_continuousAt.mpr fun t =>
        (step_d peak.mem.1 f j.1 j.2 t).continuousAt).comp continuous_subtype_val)
      B (fun t => step_bound peak f _ _ t.property))
    B (fun j => (BoundedContinuousFunction.norm_le (by unfold B; positivity)).mpr
      fun t => step_bound peak f _ _ t.property)

private theorem contraction (peak : LinearPeak T) :
    ContractingWith (⟨0.9, by norm_num⟩ : ℝ≥0) (update peak) := by
  refine ⟨show (0.9:ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  change dist (update peak f) (update peak g) ≤ (0.9:ℝ) * dist f g
  rw [_root_.dist_eq_norm, _root_.dist_eq_norm]
  change ‖update peak f - update peak g‖ ≤ 0.9 * ‖f-g‖
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun j =>
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t => ?_
  exact step_dist peak.mem.1 f g _ _ t.property

private def recover (ht : 0 ≤ T) (f : Space T) (j : ℤ) (d : Bool) (s : ℝ) :=
  trial T j d s + exp (6*s) * step ht f j d s

private theorem recover_row (ht : 0 ≤ T) (f : Space T) (j : ℤ) (d : Bool) (s : ℝ)
    (he : ∀ i e, ev ht f s i e = step ht f i e s) :
    HasDerivAt (recover ht f j d) (-(j:ℝ)^2 * recover ht f j d s +
      drive T s (fun i e => recover ht f i e s) j d) s := by
  refine ((trial_d T j d s).add ((((hasDerivAt_id' s).const_mul 6).exp).mul
    (step_d ht f j d s))).congr_deriv ?_
  have cancel : exp (6*s) * (exp (-(6*s)) * defect T j d s) = defect T j d s := by
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  rw [src, mul_add, mul_sub, cancel]
  simp only [rate, defect, drive, recover, he]
  ring

theorem path_exists (peak : LinearPeak T) : ∃ p : Path T, Close p := by
  let f := (contraction peak).fixedPoint (update peak)
  have fix : update peak f = f := (contraction peak).fixedPoint_isFixedPt
  have eq (s : ℝ) (hs : s ∈ Icc 0 T) (i : ℤ) (e : Bool) :
      ev peak.mem.1 f s i e = step peak.mem.1 f i e s := by
    rw [ev, projIcc_of_mem _ hs]
    exact (congrArg (fun g : Space T => g (i,e) ⟨s,hs⟩) fix).symm
  have cap : ‖f‖ ≤ 0.00002 := by
    have hu : ‖update peak f‖ ≤ 0.00002 + 0.9 * max (‖f‖ - 0.00002) 0 :=
      (BoundedContinuousFunction.norm_le (by positivity)).mpr fun j =>
      (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t =>
      step_bound peak f _ _ t.property
    rw [fix] at hu
    by_contra! h
    rw [max_eq_left (sub_nonneg.mpr h.le)] at hu
    linarith only [hu,h]
  refine ⟨⟨recover peak.mem.1 f, by simp [recover, step_zero],
    fun j d s hs => recover_row _ _ _ _ _ (eq s hs)⟩, ?_⟩
  intro j d s hs
  change |trial T j d s + exp (6*s) * step peak.mem.1 f j d s - trial T j d s| ≤ _
  rw [add_sub_cancel_left, abs_mul, abs_of_pos (exp_pos _), ← eq s hs, mul_comm]
  exact mul_le_mul_of_nonneg_right ((ev_le _ f s j d).trans cap) (exp_pos _).le

end
end Navier.Shear.Nonlinear.Column.PhaseObstruction

/-- info: 'Navier.Shear.Nonlinear.Column.PhaseObstruction.path_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.PhaseObstruction.path_exists
