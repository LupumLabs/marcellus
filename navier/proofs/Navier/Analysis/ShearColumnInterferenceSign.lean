import Navier.Analysis.ShearColumnInterferenceExist

/-!
# A strict sign ambiguity on the entire observation slab

On every 0 < T ≤ 2/3 the two parallel shears with signed amplitudes
(1/10, ±1/10) have opposite forced readings. The bound is one-sided:
a single intermediate row (-3) dominates all adverse effects, leaving
the favorable first-order contribution at row 8 unused. The center
estimates apply to the infinite equations with no exterior truncation.
-/

namespace Navier.Shear.Nonlinear.Column.Interference

open Real Set
set_option autoImplicit false
noncomputable section

variable {T t : ℝ}

private def rise (s : ℝ) := 1 - exp (-16*s)

private theorem rise_d (s : ℝ) : HasDerivAt rise (16 * (1-rise s)) s := by
  refine ((((hasDerivAt_id' s).const_mul (-16)).exp).const_sub 1).congr_deriv ?_
  unfold rise
  ring

private theorem rise_nn (hs : 0 ≤ t) : 0 ≤ rise t :=
  sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))

private theorem rise_le (t : ℝ) : rise t ≤ 1 := sub_le_self _ (exp_pos _).le

private theorem free_lower (h : t ≤ 2/3) : 4/9 ≤ exp (-t) := by
  have a : 2/3 ≤ exp (-t/2) := by linarith only [h, add_one_le_exp (-t/2)]
  have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/3) a 2
  rw [sq (exp _), ← exp_add, show -t/2 + -t/2 = -t by ring] at b
  linarith only [b]

private theorem pert (p : Normal T) (j : ℤ) (h : t ∈ Icc 0 T) :
    |10 * drive T (fun i => p.u i t) j t - exp (-t) * initialDrive j| ≤ 0.026 := by
  have cap := transport_bound (fun i => p.cap i t h) h j
  rw [abs_le] at cap ⊢
  unfold drive
  constructor <;> linarith only [cap]

private theorem incoming (p : Normal T) (hT : T ≤ 2/3) (h : t ∈ Icc 0 T) :
    0.00165 * rise t ≤ p.u (-3) t := by
  refine below (D := 25) (x := fun s => 0.00165 * rise s) h
    (by norm_num [rise, p.start]) (fun s hs => ⟨_, _, (rise_d s).const_mul _, p.row _ s hs, ?_⟩)
  have cap := (abs_le.mp (pert p (-3) hs)).1
  norm_num [initialDrive, seed] at cap
  norm_num [damp, weight]
  linarith only [cap, free_lower (hs.2.trans hT), rise_le s]

private theorem upper (p : Normal T) (j : ℤ) (hj : initialDrive j ≤ 0) (h : t ∈ Icc 0 T) :
    p.u j t ≤ 0.000163 * rise t := by
  refine below (D := damp j) (y := fun s => 0.000163 * rise s) h
    (by norm_num [rise, p.start]) (fun s hs => ⟨_, _, p.row _ s hs, (rise_d s).const_mul _, ?_⟩)
  linarith only [(abs_le.mp (pert p j hs)).2,
    mul_nonpos_of_nonneg_of_nonpos (exp_pos (-s)).le hj,
    mul_le_mul_of_nonneg_right (damp_ge j) (rise_nn hs.1)]

private theorem lower (p : Normal T) (j : ℤ) (hj : 0 ≤ initialDrive j) (h : t ∈ Icc 0 T) :
    -(0.000163 * rise t) ≤ p.u j t := by
  refine below (D := damp j) (x := fun s => -(0.000163 * rise s)) h
    (by norm_num [rise, p.start]) (fun s hs => ⟨_, _, ((rise_d s).const_mul _).neg, p.row _ s hs, ?_⟩)
  linarith only [(abs_le.mp (pert p j hs)).1, mul_nonneg (exp_pos (-s)).le hj,
    mul_le_mul_of_nonneg_right (damp_ge j) (rise_nn hs.1)]

private theorem four (p : Normal T) (hT : T ≤ 2/3) (h : t ∈ Icc 0 T) :
    drive T (fun i => p.u i t) 4 t - drive T (fun i => p.u i t) (-4) t ≤
      -(0.00005 * heat T 16 t * rise t) := by
  have aux : p.u 8 t - p.u 0 t - (p.u 0 t - p.u (-8) t) +
      (p.u 11 t - p.u (-3) t) - (p.u 3 t - p.u (-11) t) ≤ -0.0005 * rise t := by
    linarith only [rise_nn h.1, incoming p hT h,
      upper p 8 (by norm_num [initialDrive, seed]) h,
      upper p (-8) (by norm_num [initialDrive, seed]) h,
      lower p 0 (by norm_num [initialDrive, seed]) h,
      upper p 11 (by norm_num [initialDrive, seed]) h,
      upper p (-11) (by norm_num [initialDrive, seed]) h,
      lower p 3 (by norm_num [initialDrive, seed]) h]
  norm_num [drive, jump, initialDrive, seed]
  linarith only [mul_le_mul_of_nonneg_left aux (heat_pos T 16 t).le]

private theorem seven (p : Normal T) (hT : T ≤ 2/3) (h : t ∈ Icc 0 T) :
    drive T (fun i => p.u i t) 7 t - drive T (fun i => p.u i t) (-7) t ≤
      -(0.00005 * heat T 16 t * rise t) := by
  have aux : p.u 11 t - p.u 3 t - (p.u (-3) t - p.u (-11) t) ≤ -0.001161 * rise t := by
    linarith only [incoming p hT h,
      upper p 11 (by norm_num [initialDrive, seed]) h,
      upper p (-11) (by norm_num [initialDrive, seed]) h,
      lower p 3 (by norm_num [initialDrive, seed]) h]
  have rest : p.u 14 t - p.u 0 t - (p.u 0 t - p.u (-14) t) ≤ 0.000652 * rise t := by
    linarith only [upper p 14 (by norm_num [initialDrive, seed]) h,
      upper p (-14) (by norm_num [initialDrive, seed]) h,
      lower p 0 (by norm_num [initialDrive, seed]) h]
  have slow : heat T 82 t ≤ heat T 16 t := exp_le_exp.mpr (by linarith only [h.2])
  norm_num [drive, jump, initialDrive, seed]
  linarith only [mul_le_mul_of_nonneg_left aux (heat_pos T 16 t).le,
    mul_le_mul_of_nonneg_left rest (heat_pos T 82 t).le,
    mul_le_mul_of_nonneg_right slow (rise_nn h.1), mul_nonneg (heat_pos T 16 t).le (rise_nn h.1)]

private theorem side (p : Normal T) (h : t ∈ Icc 0 T) (j : ℤ)
    (dj : damp j = 65) (dn : damp (-j) = 65)
    (src : ∀ s ∈ Icc 0 T, drive T (fun i => p.u i s) j s -
      drive T (fun i => p.u i s) (-j) s ≤ -(0.00005 * heat T 16 s * rise s)) :
    p.u j t - p.u (-j) t ≤ -(0.0000004 * heat T 16 t * rise t ^ 2) := by
  refine below (D := 65) (x := fun s => p.u j s - p.u (-j) s)
    (y := fun s => -(0.0000004 * heat T 16 s * rise s ^ 2)) h
    (by simp [rise, p.start]) (fun s hs => ⟨_, _, (p.row _ s hs).sub (p.row _ s hs),
      (((heat_d T 16 s).const_mul _).mul ((rise_d s).fun_pow 2)).neg, ?_⟩)
  rw [dj, dn]
  norm_num
  have sq := pow_le_of_le_one (rise_nn hs.1) (rise_le s) (by decide : (2:ℕ) ≠ 0)
  linarith only [src s hs, mul_nonneg (heat_pos T 16 s).le (rise_nn hs.1),
    mul_le_mul_of_nonneg_left sq (heat_pos T 16 s).le]

private theorem center_drive (p : Normal T) (hT : T ≤ 2/3) (h : t ∈ Icc 0 T) :
    drive T (fun i => p.u i t) 0 t ≤ -(0.00000008 * heat T 32 t * rise t ^ 2) := by
  have fa := side p h 4 (by norm_num [damp, weight]) (by norm_num [damp, weight])
    (fun _ => four p hT)
  have se := side p h 7 (by norm_num [damp, weight]) (by norm_num [damp, weight])
    (fun _ => seven p hT)
  have sq : heat T 32 t = heat T 16 t * heat T 16 t := by
    unfold heat
    rw [← exp_add]
    congr 1
    ring
  rw [sq]
  norm_num [drive, jump, initialDrive, seed]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add fa se) (heat_pos T 16 t).le]

private theorem center_aux (p : Normal T) (hT : T ≤ 2/3) (h : t ∈ Icc 0 T) :
    p.u 0 t ≤ -(0.0000000006 * heat T 32 t * rise t ^ 3) := by
  refine below (D := 49) (y := fun s => -(0.0000000006 * heat T 32 s * rise s ^ 3)) h
    (by simp [rise, p.start]) (fun s hs => ⟨_, _, p.row _ s hs,
      (((heat_d T 32 s).const_mul _).mul ((rise_d s).fun_pow 3)).neg, ?_⟩)
  norm_num [damp, weight]
  have cube := mul_le_mul_of_nonneg_left (rise_le s) (sq_nonneg (rise s))
  linarith only [center_drive p hT hs, mul_nonneg (heat_pos T 32 s).le (sq_nonneg (rise s)),
    mul_le_mul_of_nonneg_left cube (heat_pos T 32 s).le]

/-- The signed center estimate keeps all paths in the reverse equation. -/
theorem center (p : Normal T) (hT : T ≤ 2/3) (h : t ∈ Icc 0 T) :
    p.path.q 0 t ≤ -(0.0000000006 * heat T 81 t * (1 - exp (-16*t)) ^ 3) := by
  have eq : heat T 81 t = heat T 49 t * heat T 32 t := by
    unfold heat
    rw [← exp_add]
    congr 1
    ring
  rw [eq]
  change p.coeff 0 t ≤ _
  norm_num [Normal.coeff, weight, seed]
  have cap := mul_le_mul_of_nonneg_left (center_aux p hT h) (heat_pos T 49 t).le
  simp only [rise, neg_mul] at cap
  linarith only [cap]

/-- The center form of the signed forcing, after integration by parts. -/
def Path.forced {a b : ℝ} (p : Path T a b) :=
  6 * exp (-T) * p.q 0 T + ∫ s in (0:ℝ)..T, 6 * exp (-s) * p.q 0 s

theorem Path.flip_forced {a b : ℝ} (p : Path T a b) : p.flip.forced = -p.forced := by
  have eq (s : ℝ) : p.flip.q 0 s = -p.q 0 s := by norm_num [Path.flip, phase]
  simp only [Path.forced, eq, mul_neg, intervalIntegral.integral_neg]
  ring

theorem negative_forced (p : Normal T) (lo : 1/2 ≤ T) (hi : T ≤ 2/3) :
    p.path.forced ≤ -0.000000001 := by
  have ht : 0 ≤ T := by linarith
  have small : exp (-16*T) ≤ 1/9 := by
    have hh : 9 ≤ exp (16*T) := by linarith only [lo, add_one_le_exp (16*T)]
    rw [neg_mul, exp_neg, one_div]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hh
  have last := center p hi (right_mem_Icc.mpr ht)
  rw [show heat T 81 T = 1 by simp [heat]] at last
  have cube := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8/9)
    (show 8/9 ≤ 1 - exp (-16*T) by linarith only [small]) 3
  have terminal : p.path.q 0 T ≤ -0.00000000042 := by linarith only [cube, last]
  have integ : (∫ s in (0:ℝ)..T, 6 * exp (-s) * p.path.q 0 s) ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht]
    apply MeasureTheory.integral_nonpos_of_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' := Ioc_subset_Icc_self hs
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ((center p hi hs').trans ?_)
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) (heat_pos _ _ _).le)
      (pow_nonneg (rise_nn hs'.1) _))
  unfold Path.forced
  linarith only [integ, mul_le_mul_of_nonneg_left terminal (exp_pos (-T)).le, free_lower hi]


/-- The pair has the same spend 1/50, the same modal energies, and the
same entire family of diagonally propagated two-sample Gramians. Even
the sign of the forced part of the reading is different. -/
theorem ambiguity (lo : 1/2 ≤ T) (hi : T ≤ 2/3) :
    ∃ (p : Path T (1/10) (1/10)) (r : Path T (1/10) (-(1/10))),
      (∀ s t : ℝ, ∀ w q : ℤ → ℝ,
        gram (heat T 16 t/10) (heat T 49 t/10) (heat T 16 s/10) (heat T 49 s/10) w q =
        gram (heat T 16 t/10) (-(heat T 49 t/10)) (heat T 16 s/10) (-(heat T 49 s/10)) w q) ∧
      (∀ t j, p.q j t ^ 2 = r.q j t ^ 2) ∧
      (∀ t, p.q 0 t = -r.q 0 t) ∧
      p.forced ≤ -0.000000001 ∧ 0.000000001 ≤ r.forced := by
  obtain ⟨p⟩ := normal_exists (show 0 ≤ T by linarith)
  refine ⟨p.path, p.path.flip, fun _ _ _ _ => (gram_flip _ _ _ _ _ _).symm,
    fun t j => (p.path.same_mass t j).symm, fun t => ?_, negative_forced p lo hi, ?_⟩
  · norm_num [Path.flip, phase]
  rw [Path.flip_forced]
  linarith only [negative_forced p lo hi]

end
end Navier.Shear.Nonlinear.Column.Interference

/-- info: 'Navier.Shear.Nonlinear.Column.Interference.ambiguity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Interference.ambiguity
