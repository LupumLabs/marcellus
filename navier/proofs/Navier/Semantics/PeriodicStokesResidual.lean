import Navier.Semantics.StokesWellPosed

/-!
Direct pressure residuals for finite Stokes operators whose viscosity commutes
with divergence. The commutation premise is supplied by the concrete periodic
layout separately. These exact identities do not enclose native arithmetic.
-/

namespace Navier.Semantics.PeriodicStokesResidual

open Finset TransientStokes StokesWellPosed

noncomputable section

variable {cells faces links walls : ℕ}

def laplacianMap (p : CartesianProjection.Model cells faces) :
    (Fin cells → ℝ) →ₗ[ℝ] (Fin cells → ℝ) :=
  -(divergenceMap p).comp (gradientMap p)

theorem laplacianMap_apply (p : CartesianProjection.Model cells faces)
    (q : Fin cells → ℝ) : laplacianMap p q = p.laplacian q := by
  rfl

def scalarHelmholtz (a : (Fin cells → ℝ) →ₗ[ℝ] (Fin cells → ℝ)) (k : ℝ) :
    (Fin cells → ℝ) →ₗ[ℝ] (Fin cells → ℝ) :=
  LinearMap.id - k • a

/-- The complete momentum residual scaled by the timestep. -/
def scaledMomentum (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces) (k : ℝ)
    (old u force : Fin faces → ℝ) (q : Fin cells → ℝ) : Fin faces → ℝ :=
  u - old - k • m.generator u + k • p.gradient q - k • force

/-- This pass depends only on pressure, the old velocity and endpoint forcing. -/
def directPressureResidual (p : CartesianProjection.Model cells faces) (k : ℝ)
    (old force : Fin faces → ℝ) (q : Fin cells → ℝ) : Fin cells → ℝ :=
  k • laplacianMap p q + p.divergence old + k • p.divergence force

theorem scaledMomentum_eq_timestep_residual (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces) (k : ℝ) (hk : k ≠ 0)
    (old u force : Fin faces → ℝ) (q : Fin cells → ℝ) :
    scaledMomentum m p k old u force q = k • momentumResidual m p k old u force q := by
  funext i
  simp only [scaledMomentum, momentumResidual, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, ← m.rhs_eq_generator]
  field_simp
  ring

/-- Cancellation is retained before taking separate residual norms. -/
theorem directPressureResidual_identity (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces)
    (a : (Fin cells → ℝ) →ₗ[ℝ] (Fin cells → ℝ))
    (commutes : ∀ u, p.divergence (m.generator u) = a (p.divergence u))
    (k : ℝ) (old u force : Fin faces → ℝ) (q : Fin cells → ℝ) :
    directPressureResidual p k old force q =
      scalarHelmholtz a k (p.divergence u) -
        p.divergence (scaledMomentum m p k old u force q) := by
  change k • laplacianMap p q + divergenceMap p old + k • divergenceMap p force =
    scalarHelmholtz a k (divergenceMap p u) -
      divergenceMap p (u - old - k • m.generator u + k • p.gradient q - k • force)
  rw [map_sub, map_add, map_sub, map_sub, map_smul, map_smul, map_smul]
  change k • (-p.divergence (p.gradient q)) + p.divergence old + k • p.divergence force =
    (p.divergence u - k • a (p.divergence u)) -
      ((p.divergence u - p.divergence old - k • p.divergence (m.generator u)) +
        k • p.divergence (p.gradient q) - k • p.divergence force)
  rw [commutes]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

theorem directPressureResidual_exact (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces)
    (a : (Fin cells → ℝ) →ₗ[ℝ] (Fin cells → ℝ))
    (commutes : ∀ u, p.divergence (m.generator u) = a (p.divergence u))
    (k : ℝ) (hk : k ≠ 0) (old exact force : Fin faces → ℝ) (q : Fin cells → ℝ)
    (momentum : momentumResidual m p k old exact force q = 0)
    (closed : p.divergence exact = 0) : directPressureResidual p k old force q = 0 := by
  rw [directPressureResidual_identity m p a commutes k old exact force q,
    scaledMomentum_eq_timestep_residual m p k hk, momentum, smul_zero, closed]
  change scalarHelmholtz a k 0 - divergenceMap p 0 = 0
  rw [map_zero, map_zero, sub_self]

theorem directPressureResidual_sub (p : CartesianProjection.Model cells faces) (k : ℝ)
    (old force : Fin faces → ℝ) (q exact : Fin cells → ℝ) :
    directPressureResidual p k old force q - directPressureResidual p k old force exact =
      k • laplacianMap p (q - exact) := by
  rw [map_sub, smul_sub]
  unfold directPressureResidual
  abel

theorem directPressureResidual_error (m : ChannelViscosity.Model faces links walls)
    (p : CartesianProjection.Model cells faces)
    (a : (Fin cells → ℝ) →ₗ[ℝ] (Fin cells → ℝ))
    (commutes : ∀ u, p.divergence (m.generator u) = a (p.divergence u))
    (k : ℝ) (hk : k ≠ 0) (old exact force : Fin faces → ℝ)
    (q exactPressure : Fin cells → ℝ)
    (momentum : momentumResidual m p k old exact force exactPressure = 0)
    (closed : p.divergence exact = 0) :
    directPressureResidual p k old force q = k • laplacianMap p (q - exactPressure) := by
  have difference := directPressureResidual_sub p k old force q exactPressure
  rw [directPressureResidual_exact m p a commutes k hk old exact force exactPressure
    momentum closed, sub_zero] at difference
  exact difference

theorem laplacian_zero_gradient_zero (p : CartesianProjection.Model cells faces)
    (q : Fin cells → ℝ) (zero : p.laplacian q = 0) : p.gradient q = 0 := by
  have energy := p.laplacian_energy q
  simp only [zero, Pi.zero_apply, mul_zero, sum_const_zero] at energy
  apply (dot_self_eq_zero (p.gradient q)).mp
  simpa only [dot, pow_two] using energy.symm

theorem directPressureResidual_zero_iff_pressure_exact
    (m : ChannelViscosity.Model faces links walls) (p : CartesianProjection.Model cells faces)
    (kernel : GradientConstantsOnly p) (anchor : Fin cells)
    (a : (Fin cells → ℝ) →ₗ[ℝ] (Fin cells → ℝ))
    (commutes : ∀ u, p.divergence (m.generator u) = a (p.divergence u))
    (k : ℝ) (hk : k ≠ 0) (old exact force : Fin faces → ℝ)
    (q exactPressure : Fin cells → ℝ)
    (momentum : momentumResidual m p k old exact force exactPressure = 0)
    (closed : p.divergence exact = 0)
    (anchored : q anchor = 0) (exactAnchored : exactPressure anchor = 0) :
    directPressureResidual p k old force q = 0 ↔ q = exactPressure := by
  rw [directPressureResidual_error m p a commutes k hk old exact force q exactPressure
    momentum closed]
  constructor
  · intro zero
    have laplacian_zero : p.laplacian (q - exactPressure) = 0 := by
      funext i
      have row := congrArg (fun v : Fin cells → ℝ => v i) zero
      change k * p.laplacian (q - exactPressure) i = 0 at row
      exact (mul_eq_zero.mp row).resolve_left hk
    have gradient_zero := laplacian_zero_gradient_zero p (q - exactPressure) laplacian_zero
    exact sub_eq_zero.mp (anchored_gradient_zero p kernel anchor (q - exactPressure) gradient_zero
      (by simp only [Pi.sub_apply, anchored, exactAnchored, sub_self]))
  · intro same
    rw [same, sub_self, map_zero, smul_zero]

end
end Navier.Semantics.PeriodicStokesResidual

/-- info: 'Navier.Semantics.PeriodicStokesResidual.laplacianMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PeriodicStokesResidual.laplacianMap_apply

/-- info: 'Navier.Semantics.PeriodicStokesResidual.scaledMomentum_eq_timestep_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PeriodicStokesResidual.scaledMomentum_eq_timestep_residual

/-- info: 'Navier.Semantics.PeriodicStokesResidual.directPressureResidual_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PeriodicStokesResidual.directPressureResidual_identity

/-- info: 'Navier.Semantics.PeriodicStokesResidual.directPressureResidual_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PeriodicStokesResidual.directPressureResidual_exact

/-- info: 'Navier.Semantics.PeriodicStokesResidual.directPressureResidual_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PeriodicStokesResidual.directPressureResidual_sub

/-- info: 'Navier.Semantics.PeriodicStokesResidual.directPressureResidual_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PeriodicStokesResidual.directPressureResidual_error

/-- info: 'Navier.Semantics.PeriodicStokesResidual.laplacian_zero_gradient_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PeriodicStokesResidual.laplacian_zero_gradient_zero

/-- info: 'Navier.Semantics.PeriodicStokesResidual.directPressureResidual_zero_iff_pressure_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PeriodicStokesResidual.directPressureResidual_zero_iff_pressure_exact
