import Navier.Analysis.ShearFourierEmbedBase
import Navier.Analysis.ShearFourierPlane

/-!
# Energy identities for the plane embedding

The signed atoms sum in the full energy norm. The plane embedding
preserves all real inner products of the normalized readouts, even
between distinct times.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set Real
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

private theorem lift_atom (k : K) (z : Vec) :
    lift (atom k z) = (1 / 2 : ℝ) •
      ((lp.single 2 (0, k) ((√2)⁻¹ • proj k z) : FullEnergy) +
       lp.single 2 (0, -k) ((√2)⁻¹ • reflect (proj k z))) := by
  apply lp.ext
  funext l
  simp only [lift_apply, atom_apply, lp.coeFn_smul, lp.coeFn_add, lp.coeFn_single,
    Pi.smul_apply, Pi.add_apply, Pi.single_apply]
  rw [smul_comm (√2)⁻¹]
  split_ifs <;> simp [smul_add]

/-- A form-domain input is already real and solenoidal, so the average
and projection in the atom disappear from its energy pairing. -/
theorem atom_inner (x : Form) (k : K) (z : Vec) :
    ⟪lift x, lift (atom k z)⟫_ℝ = ⟪x.val (0, k), z⟫_ℝ / 2 := by
  have hr : x.val (0, -k) = reflect (x.val (0, k)) := by
    rw [form_real]
    simp
  have hp : ⟪x.val (0, k), proj k z⟫_ℝ = ⟪x.val (0, k), z⟫_ℝ := by
    rw [real_inner_vec, real_inner_vec, ← proj_inner, form_proj]
  rw [lift_atom, real_inner_smul_right, inner_add_right, lp.inner_single_right,
    lp.inner_single_right, lift_apply, lift_apply, hr]
  simp only [real_inner_smul_left, real_inner_smul_right, reflect_inner, hp]
  rw [← mul_assoc, ← sq, inv_pow, sq_sqrt (by norm_num)]
  ring

variable {T : ℝ}

theorem lift_insert_plane (s : Icc (0 : ℝ) T) (y : Trajectory T) (k : K) :
    lift (insert s y) (0, k) = readout s y.val k := by
  simp [lift_apply, insert_apply, readout_apply]

theorem lift_insert_off (s : Icc (0 : ℝ) T) (y : Trajectory T) (l : Wave) (hl : l.1 ≠ 0) :
    lift (insert s y) l = 0 := by simp [lift_apply, insert_apply, hl]

/-- Average the unconditional expansion into single modes with the same
expansion indexed by negative frequencies. -/
theorem insert_sum (s : Icc (0 : ℝ) T) (y : Trajectory T) :
    HasSum (fun k => lift (atom k (coeff k y.val s))) (lift (insert s y)) := by
  let G (l : Wave) : FullEnergy := lp.single 2 l (lift (insert s y) l)
  have hs : HasSum (fun k : K => G (0, k)) (lift (insert s y)) := by
    apply plane_sum G (lp.hasSum_single (by norm_num) _)
    intro l hl
    simp [G, lift_insert_off s y l hl]
  have hn : HasSum (fun k : K => G (0, -k)) (lift (insert s y)) :=
    (Equiv.neg K).hasSum_iff.mpr hs
  have h := (hs.add hn).const_smul (1 / 2 : ℝ)
  rw [← two_smul ℝ, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_smul] at h
  refine h.congr_fun fun k => ?_
  have hy : Hermitian y.val := y.property.1
  have ht : Transverse y.val := y.property.2
  simp only [G, lift_atom, ht.coeff_apply, hy.coeff_apply, lift_insert_plane, readout_apply,
    one_div]

theorem insert_inner_time (s t : Icc (0 : ℝ) T) (x y : Trajectory T) :
    ⟪lift (insert s x), lift (insert t y)⟫_ℝ = ⟪readout s x.val, readout t y.val⟫_ℝ := by
  have h := plane_sum (fun l => ⟪lift (insert s x) l, lift (insert t y) l⟫_ℝ)
    (lp.hasSum_inner _ _) fun l hl => by rw [lift_insert_off s x l hl, inner_zero_left]
  simp only [lift_insert_plane] at h
  exact h.unique (lp.hasSum_inner _ _)

theorem insert_inner (s : Icc (0 : ℝ) T) (x y : Trajectory T) :
    ⟪lift (insert s x), lift (insert s y)⟫_ℝ = ⟪readout s x.val, readout s y.val⟫_ℝ :=
  insert_inner_time s s x y

theorem insert_norm (s : Icc (0 : ℝ) T) (y : Trajectory T) :
    ‖lift (insert s y)‖ = ‖readout s y.val‖ := by
  have h := insert_inner s y y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem insert_continuous (y : Trajectory T) : Continuous fun s => lift (insert s y) := by
  rw [continuous_iff_continuous_dist]
  have hdist (s t : Icc (0 : ℝ) T) : dist (lift (insert s y)) (lift (insert t y)) =
      dist (readout s y.val) (readout t y.val) := by
    rw [dist_eq_norm, dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real, norm_sub_sq_real, insert_norm, insert_norm, insert_inner_time]
  simp_rw [hdist]
  exact continuous_iff_continuous_dist.mp (readout_continuous y.val)

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.atom_inner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.atom_inner

/-- info: 'Navier.Shear.Nonlinear.Fourier.insert_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.insert_sum

/-- info: 'Navier.Shear.Nonlinear.Fourier.insert_inner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.insert_inner

/-- info: 'Navier.Shear.Nonlinear.Fourier.insert_norm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.insert_norm

/-- info: 'Navier.Shear.Nonlinear.Fourier.insert_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.insert_continuous
