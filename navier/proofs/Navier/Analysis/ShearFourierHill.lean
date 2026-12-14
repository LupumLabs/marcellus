import Navier.Analysis.ShearFourierForms
import Navier.Analysis.ShearObservable

/-!
# Identification with the projected three-dimensional Hill rate

Real and imaginary parts belong separately to the Hill form domain.
The pressure correction disappears against the solenoidal test at each
frequency. Summing both real pairings recovers the complex formulation
with exactly the kinetic energy normalization.
-/

namespace Navier.Shear.Nonlinear.Fourier

open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

private def part (p : ℂ →ₗ[ℝ] ℝ) (z : Vec) : Mode := ⟨p (z 0), p (z 1), p (z 2)⟩

private theorem split_mass (z : Vec) :
    (part Complex.reLm z).mass + (part Complex.imLm z).mass = ‖z‖^2 := by
  simp [part, Mode.mass, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem split_inner (z w : Vec) :
    Hill.pair (part Complex.reLm z) (part Complex.reLm w) +
    Hill.pair (part Complex.imLm z) (part Complex.imLm w) = ⟪z,w⟫_ℝ := by
  simp [Hill.pair, part, PiLp.inner_apply, Fin.sum_univ_three]
  ring

private theorem part_dot (p : ℂ →ₗ[ℝ] ℝ) (x : Form) (k : Wave) :
    (part p (x.val k)).dot k = 0 := by
  have h : (k.1 : ℝ) • x.val k 0 + (k.2.1 : ℝ) • x.val k 1 +
      (k.2.2 : ℝ) • x.val k 2 = 0 := by
    simpa [waveFreq, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_two,
      RCLike.inner_apply, Complex.real_smul, mul_comm] using form_div x k
  simpa only [part, Mode.dot, map_add, map_smul, smul_eq_mul, map_zero] using congrArg p h

private theorem part_mem (p : ℂ →ₗ[ℝ] ℝ) (x : Form)
    (h : ∀ z : Vec, (part p z).mass ≤ ‖z‖^2) :
    Hill.FormDomain (fun k => part p (x.val k)) := by
  refine ⟨?_, part_dot p x, ?_⟩
  · refine ((form_energy x).add (form_diss x)).of_nonneg_of_le ?_ ?_
    · intro k
      apply mul_nonneg (add_nonneg zero_le_one (weight_nonneg _))
      unfold Mode.mass
      positivity
    · intro k
      rw [Hill.cost, ← one_add_mul]
      exact mul_le_mul_of_nonneg_left (h _) (add_nonneg zero_le_one (weight_nonneg _))
  · change p (x.val 0 2) = 0
    simp [form_mean]

private def raw (f : Wave → Mode) (k : Wave) : Mode :=
  let a := 6 * (k.1 : ℝ)
  let l := f (k - (0,0,1))
  let r := f (k + (0,0,1))
  ⟨-weight k * (f k).u - a * (l.u - r.u) - 6 * (l.w + r.w),
   -weight k * (f k).v - a * (l.v - r.v),
   -weight k * (f k).w - a * (l.w - r.w)⟩

private theorem raw_part (p : ℂ →ₗ[ℝ] ℝ) (x : Form) (k : Wave) :
    part p (linearRate x.val k) = raw (fun l => part p (x.val l)) k := by
  simp only [linearRate, raw, part, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
    Fin.reduceEq, ↓reduceIte, map_sub, map_add, map_smul, map_zero, smul_eq_mul, mul_zero, sub_zero]

private theorem raw_pair (f : Wave → Mode) (k : Wave) (hk : (f k).dot k = 0) :
    Hill.rate f k = Hill.pair (f k) (raw f k) := by
  obtain ⟨a,b,n⟩ := k
  let l := f (a,b,n-1)
  let r := f (a,b,n+1)
  let z : Mode := ⟨12 / 2 * a * (l.u - r.u) + 12 / 2 * (l.w + r.w),
    12 / 2 * a * (l.v - r.v), 12 / 2 * a * (l.w - r.w)⟩
  have orth : Hill.pair (f (a,b,n)) (project (a,b,n) z) = Hill.pair (f (a,b,n)) z := by
    unfold Hill.pair project
    unfold Mode.dot at hk
    linear_combination -(z.dot (a,b,n) / weight (a,b,n)) * hk
  have he : Hill.rate f (a,b,n) =
      -weight (a,b,n) * (f (a,b,n)).mass - Hill.pair (f (a,b,n)) (project (a,b,n) z) := by
    simp only [Hill.rate, rhs, Hill.pair, Mode.mass, z, l, r]
    ring
  rw [he, orth]
  simp [Hill.pair, raw, Mode.mass, z, l, r]
  ring

private theorem part_rate (p : ℂ →ₗ[ℝ] ℝ) (x : Form) (k : Wave) :
    Hill.rate (fun l => part p (x.val l)) k =
      Hill.pair (part p (x.val k)) (part p (linearRate x.val k)) := by
  rw [raw_pair _ _ (part_dot p x k), raw_part]

theorem fourier_forms : forms.Fourier := by
  intro x
  have h (p : ℂ →ₗ[ℝ] ℝ) (z : Vec) : 0 ≤ (part p z).mass := by
    unfold Mode.mass
    positivity
  have hr := part_mem Complex.reLm x fun z =>
    (le_add_of_nonneg_right (h Complex.imLm z)).trans_eq (split_mass z)
  have hi := part_mem Complex.imLm x fun z =>
    (le_add_of_nonneg_left (h Complex.reLm z)).trans_eq (split_mass z)
  refine ⟨_, _, hr, hi, ?_, ?_⟩
  · change _ = 2 * ‖lift x‖^2
    rw [← hr.mass.tsum_add hi.mass, lift_sq, e3]
    simp only [split_mass]
    ring
  · change _ = 2 * diffusion x x
    rw [← hr.rate_sum.tsum_add hi.rate_sum, diffusion_self]
    simp only [part_rate, split_inner]
    exact (linearRate_sum x.val (form_energy x) (form_diss x)).tsum_eq

theorem hill_bound (x : Form) : forms.L x x ≤ 2877/1000 * ‖forms.lift x‖^2 :=
  fourier_forms.growth x

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.fourier_forms' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.fourier_forms

/-- info: 'Navier.Shear.Nonlinear.Fourier.hill_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.hill_bound
