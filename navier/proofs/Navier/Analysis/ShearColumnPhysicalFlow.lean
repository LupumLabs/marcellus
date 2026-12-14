import Navier.Analysis.ShearColumnPhysical

/-!
# From the physical two-roll equation to the infinite Fourier system

The first vertical sector closes because the velocity is independent
of z. No support assumption is made on the initial disturbance.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical

open Complex AddCircle MeasureTheory Set
open scoped Real ComplexConjugate

set_option autoImplicit false
noncomputable section

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- The z component, independent of z. The y component vanishes. -/
def profile (a b s : ℝ) : Line :=
  (-↑(a * Real.exp (-s)) : ℂ) • (fourier 1 + fourier (-1)) +
    (-I * ↑(b * Real.exp (-4*s))) • (fourier 2 - fourier (-2))

/-- The z derivative of the base shear. -/
def gradient : Line := (6 : ℂ) • (fourier 1 + fourier (-1))

theorem profile_mode (a b s : ℝ) (j : ℤ) :
    mode j (profile a b s) = (velocity a b s).z (j,0) := by
  change _ = (a : ℂ) * ((if ((j,0) : Pair.Index) = (1,0) then -↑(Real.exp (-s)) else 0) +
      (if ((j,0) : Pair.Index) = -(1,0) then conj (-↑(Real.exp (-s)) : ℂ) else 0)) +
    (b : ℂ) * ((if ((j,0) : Pair.Index) = (2,0) then -I * ↑(Real.exp (-4*s)) else 0) +
      (if ((j,0) : Pair.Index) = -(2,0) then conj (-I * ↑(Real.exp (-4*s))) else 0))
  simp only [profile, map_add, map_sub, map_smul, smul_eq_mul, mode_wave, Prod.ext_iff,
    Prod.fst_neg, Prod.snd_neg, neg_zero, and_true, map_mul, map_neg, conj_ofReal, conj_I]
  push_cast
  split_ifs <;> ring

theorem gradient_mode : mode 1 gradient = 6 := by
  norm_num [gradient, map_smul, mode_wave]

theorem profile_transport (a b s : ℝ) (j : ℤ) (f : Line) :
    mode j (profile a b s * (I • f)) = advection a b s (series f) j := by
  simp only [profile, mul_smul_comm, add_mul, sub_mul, smul_mul_assoc, map_smul,
    map_add, map_sub, mode_shift, smul_eq_mul, sub_neg_eq_add]
  unfold advection
  change _ = I * ((-↑(a * Real.exp (-s))) * (mode (j-1) f + mode (j+1) f) +
    (-I * ↑(b * Real.exp (-4*s))) * (mode (j-2) f - mode (j+2) f))
  ring

/-- Time derivatives use the uniform norm. The y derivatives are
uniform in z and all displayed spatial derivatives are continuous. -/
structure Solution (a b T : ℝ) (u : ℝ → Scalar) : Prop where
  state : ContinuousOn u (Icc 0 T)
  real : ∀ s ∈ Icc 0 T, IsReal (u s)
  pde : ∀ s ∈ Ioo 0 T, ∃ dt dy dyy dz dzz : Scalar,
    HasDerivAt u dt s ∧ Spatial (u s) dy ∧ Spatial dy dyy ∧
    (∀ y, Spatial (u s y) (dz y)) ∧ (∀ y, Spatial (dz y) (dzz y)) ∧
    ∀ y, dt y = dyy y + dzz y - profile a b s y • (dz y + gradient)

private theorem projected_pde {u dt dy dyy dz dzz : Scalar} {a b s : ℝ}
    (hy : Spatial u dy) (hyy : Spatial dy dyy)
    (hz : ∀ y, Spatial (u y) (dz y)) (hzz : ∀ y, Spatial (dz y) (dzz y))
    (eqn : ∀ y, dt y = dyy y + dzz y - profile a b s y • (dz y + gradient)) (j : ℤ) :
    project dt j = -((j : ℂ)^2 + 1) * project u j - advection a b s (project u) j -
      6 * (velocity a b s).z (j,0) := by
  have e : vertical dt = vertical dyy + (-vertical u) -
      (profile a b s * (I • vertical u) + (6 : ℂ) • profile a b s) := by
    ext y
    simp only [vertical_eq, eqn, map_sub, map_add, map_smul, smul_eq_mul,
      ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.neg_apply,
      ContinuousMap.mul_apply, ContinuousMap.smul_apply, gradient_mode,
      mode_derivative (hzz y), mode_derivative (hz y), Int.cast_one, mul_one]
    ring_nf
    simp [I_sq]
    ring
  rw [project_eq, e, map_sub, map_add, map_neg, map_add, map_smul, smul_eq_mul,
    profile_transport, profile_mode, mode_derivative (vertical_derivative hyy),
    mode_derivative (vertical_derivative hy), project_eq]
  change _ = _ - advection a b s (series (vertical u)) j - _
  ring_nf
  simp [I_sq]

theorem Solution.evolution {a b T : ℝ} {u : ℝ → Scalar} (sol : Solution a b T u) :
    Evolution a b T (fun s => project (u s)) where
  state := project.continuous.comp_continuousOn sol.state
  row := by
    intro s hs
    obtain ⟨dt,dy,dyy,dz,dzz,ht,hy,hyy,hz,hzz,eqn⟩ := sol.pde s hs
    exact ⟨project dt, (project.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s ht,
      projected_pde hy hyy hz hzz eqn⟩

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical.Solution.evolution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Physical.Solution.evolution
