import Navier.Analysis.ShearColumnPhaseObstructionMoments
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rotating the two quadratures

The phase α + d t restores a constant vertical drift d. In the gauge
−i iʲ, false is the real coordinate, true the imaginary coordinate.
The cosine second harmonic contributes −i c to both shifts by two.
Rotation preserves every modal mass, including all omitted trial rows.
-/

namespace Navier.Shear.Nonlinear.Column.PhaseObstruction

open Real Set MeasureTheory Poly

set_option autoImplicit false
noncomputable section

variable {T t r a : ℝ} {p : Path T}

def sign (b : Bool) : ℝ := if b then 1 else -1

def rot (p : Path T) (α d : ℝ) (j : ℤ) (b : Bool) (t : ℝ) :=
  cos (α+d*t) * p.q j b t + sin (α+d*t) * sign b * p.q j (!b) t

theorem drift_row (p : Path T) (α d : ℝ) (j : ℤ) (b : Bool) (ht : t ∈ Icc 0 T) :
    HasDerivAt (rot p α d j b)
      (-(j:ℝ)^2 * rot p α d j b t + drive T t (fun i e => rot p α d i e t) j b +
        d * sign b * rot p α d j (!b) t) t := by
  have arg := ((hasDerivAt_id' t).const_mul d).const_add α
  refine ((arg.cos.mul (p.row j b t ht)).add
    ((arg.sin.mul_const (sign b)).mul (p.row j (!b) t ht))).congr_deriv ?_
  cases b <;> norm_num [drive, rot, sign] <;> ring

def modal (p : Path T) (α d : ℝ) (t : ℝ) (j : ℤ) :=
  rot p α d j false t ^ 2 + rot p α d j true t ^ 2

theorem modal_eq (p : Path T) (α d t : ℝ) (j : ℤ) :
    modal p α d t j = p.q j false t ^ 2 + p.q j true t ^ 2 := by
  norm_num [modal,rot,sign]
  linear_combination (p.q j false t ^ 2 + p.q j true t ^ 2) * sin_sq_add_cos_sq (α+d*t)

private theorem q_bound (peak : LinearPeak T) (hp : Close p)
    (h : t ∈ Icc 0 T) (j : ℤ) (b : Bool) : |p.q j b t| ≤ 2 := by
  have c := (cap (data j b) (clock_cap peak h)).trans ((Nat.cast_le (α := ℝ)).mpr (data_bound j b))
  have z := error peak hp h j b
  unfold trial at z
  push_cast at c
  rw [abs_le] at c z ⊢
  constructor <;> linarith only [c,z]

private theorem center_bound (peak : LinearPeak T) (hp : Close p)
    (h : t ∈ Icc 0 T) (b : Bool) : |source p b t| ≤ 6 := by
  have bnd : size (data 0 b) ≤ 900000000000 := by cases b <;> decide +kernel
  have c := (cap _ (clock_cap peak h)).trans ((Nat.cast_le (α := ℝ)).mpr bnd)
  have z := error peak hp h 0 b
  unfold trial at z
  push_cast at c
  rw [abs_le] at c z
  have y : |p.q 0 b t| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [c,z]
  rw [source, abs_mul, abs_of_pos (by positivity : 0 < 6 * exp (-t))]
  exact (mul_le_of_le_one_right (by positivity) y).trans (mul_le_of_le_one_right (by norm_num)
    (exp_le_one_iff.mpr (neg_nonpos.mpr h.1)))

private theorem tail_bound (peak : LinearPeak T) (hp : Close p)
    (h : t ∈ Icc 0 T) (j : ℤ) (b : Bool) (hj : j ≠ 0) (hs : j ≠ 1) :
    |p.q j b t| ≤ 11 / (j:ℝ)^2 := by
  refine Interference.barrier (g := fun s => drive T s (fun i e => p.q i e s) j b)
    (D := (j:ℝ)^2) (p.row j b) (fun s h' => ?_) (by simp [p.start, seed, hs]) (by positivity) h
  rw [mul_div_cancel₀ _ (by positivity : (j:ℝ)^2 ≠ 0)]
  exact (drive_le h' (q_bound peak hp h') j b).trans (by norm_num)

theorem mass_summable (peak : LinearPeak T) (hp : Close p)
    (h : t ∈ Icc 0 T) (α d : ℝ) : Summable (modal p α d t) := by
  have inv : Summable (fun j : ℤ => 1 / (j:ℝ)^2) := Real.summable_one_div_int_pow.mpr (by norm_num)
  have pt (i : ℤ) : Summable (fun j => if j = i then (8:ℝ) else 0) := (hasSum_ite_eq i (8:ℝ)).summable
  refine ((pt 0).add ((pt 1).add (inv.mul_left 44))).of_nonneg_of_le
    (fun j => by unfold modal; positivity) (fun j => ?_)
  rw [modal_eq]
  have c (b : Bool) : p.q j b t ^ 2 ≤ 4 := by
    simpa only [sq_abs, show (2:ℝ)^2 = 4 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) (q_bound peak hp h j b) 2
  by_cases hj : j = 0
  · norm_num [hj] at c ⊢
    linarith only [c]
  by_cases hs : j = 1
  · norm_num [hs] at c ⊢
    linarith only [c]
  rw [if_neg hj, if_neg hs, zero_add, zero_add]
  have a (b : Bool) := mul_le_mul (q_bound peak hp h j b) (tail_bound peak hp h j b hj hs)
    (abs_nonneg _) (by norm_num)
  simp only [← sq, sq_abs] at a
  simp only [div_eq_mul_inv] at a ⊢
  linarith only [a false,a true]

def reading (p : Path T) (α d : ℝ) (b : Bool) (s : ℝ) :=
  cos (α+d*s) * source p b s + sin (α+d*s) * sign b * source p (!b) s

def observed (p : Path T) (α d : ℝ) (b : Bool) :=
  reading p α d b T + ∫ s in (0:ℝ)..T, reading p α d b s

theorem reading_eq (p : Path T) (α d : ℝ) (b : Bool) (s : ℝ) :
    reading p α d b s = 6 * exp (-s) * rot p α d 0 b s := by
  unfold reading source rot
  ring

theorem observed_zero (p : Path T) (b : Bool) : observed p 0 0 b = full p b := by
  simp [observed,reading,full]

private theorem trig {x : ℝ} (h : |x| ≤ 1) : |cos x - 1| ≤ x^2 ∧ |sin x - x| ≤ x^2 := by
  have c := pow_le_pow_of_le_one (abs_nonneg x) h (by decide : 2 ≤ (4:ℕ))
  have s := pow_le_pow_of_le_one (abs_nonneg x) h (by decide : 2 ≤ (3:ℕ))
  have u : |x^3| ≤ x^2 := by rwa [abs_pow, ← sq_abs x]
  rw [sq_abs] at c
  rw [abs_le,abs_le]
  exact ⟨by constructor <;> linarith only [abs_le.mp (cos_bound h),c,sq_nonneg x],
    by constructor <;> linarith only [abs_le.mp (sin_bound h),c,abs_le.mp u,sq_nonneg x]⟩

private def linear (p : Path T) (r a : ℝ) (b : Bool) (s : ℝ) :=
  source p b s + r * sign b * ((T-s)*source p (!b) s + (a-T)*source p (!b) s)

private theorem remainder (peak : LinearPeak T) (hp : Close p)
    (hr : r ∈ Icc (0:ℝ) 0.00005) (ha : a ∈ Icc 0 T) (b : Bool) (h : t ∈ Icc 0 T) :
    |reading p (r*a) (-r) b t - linear p r a b t| ≤ 5.1*r^2 := by
  let x := r*a + -r*t
  have lo : |a-t| ≤ 0.65 := by
    rw [abs_le]
    constructor <;> linarith only [ha.1,ha.2,h.1,h.2,peak.time.2]
  have hi : |x| ≤ 0.65*r := by
    rw [show x = (a-t)*r by unfold x; ring, abs_mul, abs_of_nonneg hr.1]
    exact mul_le_mul_of_nonneg_right lo hr.1
  have w := trig (hi.trans (show 0.65*r ≤ 1 by linarith only [hr.2]))
  have sq := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at sq
  rw [show reading p (r*a) (-r) b t - linear p r a b t =
      (cos x - 1) * source p b t + (sin x - x) * sign b * source p (!b) t by
        unfold reading linear x; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, show |sign b| = 1 by cases b <;> norm_num [sign], mul_one]
  linarith only [sq, sq_nonneg r,
    mul_le_mul w.1 (center_bound peak hp h b) (abs_nonneg _) (sq_nonneg _),
    mul_le_mul w.2 (center_bound peak hp h (!b)) (abs_nonneg _) (sq_nonneg _)]

private theorem linear_total (ht : 0 ≤ T) (p : Path T) (r a : ℝ) (b : Bool) :
    linear p r a b T + (∫ s in (0:ℝ)..T, linear p r a b s) =
      full p b + r * sign b * (moment p (!b) + (a-T)*full p (!b)) := by
  have i (e : Bool) := (source_c p e).intervalIntegrable_of_Icc ht (μ := volume)
  have j : ContinuousOn (fun s => (T-s)*source p (!b) s) (Icc 0 T) :=
    (continuousOn_const.sub (continuousOn_id' _)).mul (source_c p _)
  have k := j.intervalIntegrable_of_Icc ht (μ := volume)
  unfold linear full moment
  rw [intervalIntegral.integral_add (i b)
    ((k.add ((i (!b)).const_mul (a-T))).const_mul (r*sign b)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add k ((i (!b)).const_mul (a-T)),
    intervalIntegral.integral_const_mul]
  ring

theorem variation (peak : LinearPeak T) (hp : Close p)
    (hr : r ∈ Icc (0:ℝ) 0.00005) (ha : a ∈ Icc 0 T) (b : Bool) :
    |observed p (r*a) (-r) b -
      (full p b + r * sign b * (moment p (!b) + (a-T)*full p (!b)))| ≤ 9*r^2 := by
  have c := source_c p
  have l : ContinuousOn (linear p r a b) (Icc 0 T) := by unfold linear; fun_prop
  have u : ContinuousOn (reading p (r*a) (-r) b) (Icc 0 T) := by unfold reading; fun_prop
  have n := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := T)
    (f := fun t => reading p (r*a) (-r) b t - linear p r a b t) (C := 5.1*r^2) (by
      intro t h
      rw [uIoc_of_le peak.mem.1] at h
      exact remainder peak hp hr ha b (Ioc_subset_Icc_self h))
  rw [intervalIntegral.integral_sub (u.intervalIntegrable_of_Icc peak.mem.1)
    (l.intervalIntegrable_of_Icc peak.mem.1),Real.norm_eq_abs,sub_zero,
    abs_of_nonneg peak.mem.1] at n
  rw [observed, ← linear_total peak.mem.1, add_sub_add_comm]
  refine (abs_add_le _ _).trans ?_
  linarith only [remainder peak hp hr ha b (right_mem_Icc.mpr peak.mem.1), n,
    mul_le_mul_of_nonneg_right peak.time.2.le (sq_nonneg r), sq_nonneg r]

end
end Navier.Shear.Nonlinear.Column.PhaseObstruction

/-- info: 'Navier.Shear.Nonlinear.Column.PhaseObstruction.drift_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.PhaseObstruction.drift_row

/-- info: 'Navier.Shear.Nonlinear.Column.PhaseObstruction.variation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.PhaseObstruction.variation
