import Navier.FreeSurfaceResponseCurl.NonlinearWetStage.Contraction
import Navier.FreeSurfaceResponseCurl.WetVolume.Matrix

/-! Physical weak Cartesian convection and the native residual norm for the local check. -/

namespace Navier.FreeSurfaceResponseCurl.NonlinearWetStage

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open ReciprocalGraph (Coordinates EnergyState Metric coupled inverseTableau rowMap rowMap_apply mean_sum)
open Transport (SlabScalar SlabVelocity SmoothVelocity packed gradient_smooth)
open Stretching (cartesianGradient)
open GraphKinetic (columnIntegral columnMean columnIntegral_continuous normalizedMean_const_mul depth_continuous)
open scoped BigOperators RealInnerProductSpace ContDiff NNReal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

section EnergyCoordinates

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "Z" => EnergyState V H

/-- Both inputs use the inverse velocity factor. The weak force is mapped
with the adjoint inverse factor, as in the native mass-dual budget. -/
def energyBilinear (s : Metric V H) (Q : V →ₗ[ℝ] V →ₗ[ℝ] V) : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun u v => s.dual (Q (s.velocity.symm u) (s.velocity.symm v)))
    (fun _ _ _ => by simp [map_add, LinearMap.add_apply])
    (fun _ _ _ => by simp [map_smul, LinearMap.smul_apply])
    (fun _ _ _ => by simp [map_add])
    (fun _ _ _ => by simp [map_smul])

omit [CompleteSpace H] in
@[simp] theorem energyBilinear_apply (s : Metric V H) (Q : V →ₗ[ℝ] V →ₗ[ℝ] V) (u v : V) :
    energyBilinear s Q u v = s.dual (Q (s.velocity.symm u) (s.velocity.symm v)) := rfl

omit [CompleteSpace H] in
/-- This is the matrix action `S_v^(-T) J_raw S_v^(-1)` in kinetic coordinates. -/
theorem jacobian_energy_action (s : Metric V H) (Q : V →ₗ[ℝ] V →ₗ[ℝ] V) (c h : V) :
    jacobian (energyBilinear s Q) (s.velocity c) h =
      s.dual (jacobian Q c (s.velocity.symm h)) := by
  simp [map_add]

omit [CompleteSpace V] [CompleteSpace H] in
private theorem state_tableau (s : Metric V H) (c : Fin 2 → Z) (old : Z) (j : Fin 2) :
    s.state (inverseTableau (fun i => c i - old) j) =
      inverseTableau (fun i => s.state (c i) - s.state old) j := by
  unfold inverseTableau
  split_ifs <;> (apply WithLp.ofLp_injective 2; apply Prod.ext) <;> simp [Metric.state, map_add, map_smul, map_sub]

private theorem weak_residual_riesz (s : Metric V H) (K : V →L[ℝ] V) (B : V →L[ℝ] H)
    (D : ℝ) (old : Z) (f : Fin 2 → V) (c : Fin 2 → Z) (j : Fin 2) :
    s.riesz (s.rawResidual K B D old f c j) =
      inverseTableau (fun i => s.state (c i) - s.state old) j +
        D • coupled (s.viscous K) (s.flux B) (s.state (c j)) - D • velocityLoad (s.dual (f j)) := by
  have massDual (v : V) : s.dual (s.mass v) = s.velocity v := by
    apply ext_inner_left ℝ
    intro u
    simp [Metric.dual, Metric.mass, ContinuousLinearMap.adjoint_inner_right]
  have pressureDual (h : H) : (s.flux B).adjoint (s.height h) = s.dual (B.adjoint (s.stiffness h)) := by
    simp [Metric.flux, Metric.dual, Metric.stiffness, ContinuousLinearMap.adjoint_comp]
  rw [← state_tableau]
  unfold Metric.rawResidual
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp only [Metric.riesz, Metric.state, coupled, velocityLoad, WithLp.ofLp_fst,
      WithLp.add_fst, WithLp.sub_fst, WithLp.smul_fst, WithLp.toLp_fst, WithLp.toLp_snd,
      map_add, map_sub, map_smul, pressureDual, massDual, Metric.viscous,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    module
  · simp [Metric.riesz, Metric.state, coupled, velocityLoad, Metric.flux, map_sub]
    abel

/-- The Jacobian inputs and the nonlinear center defect use the mass-dual
velocity metric and the stiffness height metric. The wind here is corrected
by the convection of the candidate itself. -/
theorem wet_residual_sq (s : Metric V H) (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ) (old : Z)
    (wind : Fin 2 → V) (Q : V →ₗ[ℝ] V →ₗ[ℝ] V) (c : Fin 2 → Z) :
    stageNorm (residual (s.viscous K) (s.flux B) D (s.state old)
      (fun j => velocityLoad (s.dual (wind j))) (energyBilinear s Q) (fun j => s.state (c j))) ^ 2 =
      s.budget K B D old (fun j => wind j - Q (c j).fst (c j).fst) c := by
  let f : Fin 2 → V := fun j => wind j - Q (c j).fst (c j).fst
  have contact (j : Fin 2) :
      residual (s.viscous K) (s.flux B) D (s.state old)
        (fun i => velocityLoad (s.dual (wind i))) (energyBilinear s Q) (fun i => s.state (c i)) j =
        s.riesz (s.rawResidual K B D old f c j) := by
    rw [raw_residual_row, weak_residual_riesz]
    congr 1
    congr 1
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [f, velocityLoad, Metric.state, map_sub]
  rw [stageNorm_sq, Fin.sum_univ_two]
  simp only [contact, Metric.riesz_norm_square, Metric.budget, f]

omit [CompleteSpace H] in
private theorem energy_effective_load (s : Metric V H) (Q : V →ₗ[ℝ] V →ₗ[ℝ] V) (f : V) (z : Z) :
    (velocityLoad (s.dual (f - Q (s.unscale z).fst (s.unscale z).fst)) : Z) =
      velocityLoad (s.dual f) - velocityLoad (energyBilinear s Q z.fst z.fst) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [Metric.unscale, velocityLoad, map_sub]

/-- The exact scaled nonlinear solution denotes the native raw momentum and
height rows with each stage's own convection on the frozen graph. -/
theorem nonlinear_raw_zero (s : Metric V H) (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ) (old : Z)
    (wind : Fin 2 → V) (Q : V →ₗ[ℝ] V →ₗ[ℝ] V) (x : Fin 2 → Z)
    (solves : NonlinearStages (s.viscous K) (s.flux B) D (s.state old)
      (fun j => velocityLoad (s.dual (wind j))) (energyBilinear s Q) x) :
    ∀ j, s.rawResidual K B D old
      (fun k => wind k - Q (s.unscale (x k)).fst (s.unscale (x k)).fst)
      (fun k => s.unscale (x k)) j = 0 := by
  let corrected : Fin 2 → V := fun k => wind k - Q (s.unscale (x k)).fst (s.unscale (x k)).fst
  have matchLoad (k : Fin 2) : WithLp.toLp 2 (s.dual (corrected k), (0 : H)) =
      velocityLoad (s.dual (wind k)) - velocityLoad (energyBilinear s Q (x k).fst (x k).fst) :=
    energy_effective_load s Q (wind k) (x k)
  apply s.raw_zero_of_exact_stages K B D old corrected x
  simpa only [matchLoad, NonlinearStages] using solves

/-- The raw nonlinear equations and their energy-scaled form have precisely
the same roots on the matched wet metric. -/
theorem nonlinear_iff_raw_zero (s : Metric V H) (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ) (old : Z)
    (wind : Fin 2 → V) (Q : V →ₗ[ℝ] V →ₗ[ℝ] V) (x : Fin 2 → Z) :
    NonlinearStages (s.viscous K) (s.flux B) D (s.state old)
      (fun j => velocityLoad (s.dual (wind j))) (energyBilinear s Q) x ↔
    ∀ j, s.rawResidual K B D old
      (fun k => wind k - Q (s.unscale (x k)).fst (s.unscale (x k)).fst)
      (fun k => s.unscale (x k)) j = 0 := by
  constructor
  · exact nonlinear_raw_zero s K B D old wind Q x
  intro raw j
  have contact := weak_residual_riesz s K B D old
    (fun k => wind k - Q (s.unscale (x k)).fst (s.unscale (x k)).fst) (fun k => s.unscale (x k)) j
  rw [raw j, show s.riesz (0 : Z) = 0 by simp [Metric.riesz], Metric.state_unscale,
    energy_effective_load] at contact
  simp_rw [Metric.state_unscale] at contact
  exact sub_eq_zero.mp contact.symm

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ H]

/-- The wet-budget version of the local certificate. The candidate and wind
are in raw coordinates. The returned stage pair is in energy coordinates. -/
theorem certify_wet_local_step (s : Metric V H) (K : V →L[ℝ] V) (viscous : ∀ v, 0 ≤ inner ℝ v (K v))
    (B : V →L[ℝ] H) {D : ℝ} (duration : 0 < D) (old : Z) (wind : Fin 2 → V)
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] V) (c : Fin 2 → Z) {r β A : ℝ} (J : Fin 2 → ℝ) {k : ℝ≥0}
    (radius : 0 ≤ r) (beta_nonnegative : 0 ≤ β)
    (defect : s.budget K B D old (fun j => wind j - Q (c j).fst (c j).fst) c ≤ β ^ 2)
    (A_nonnegative : 0 ≤ A) (quadratic : ∀ u v, ‖energyBilinear s Q u v‖ ≤ A * ‖u‖ * ‖v‖)
    (J_bound : ∀ j v, ‖jacobian (energyBilinear s Q) (s.state (c j)).fst v‖ ≤ J j * ‖v‖)
    (gain : ∀ j, D * (J j + 2 * A * (r / weightRoot j)) ≤ (k : ℝ))
    (contracting : k < 1) (invariant : β ≤ (1 - (k : ℝ)) * r) :
    let cEnergy := fun j => s.state (c j)
    let rawSolves := fun x : Fin 2 → Z => ∀ j, s.rawResidual K B D old
      (fun l => wind l - Q (s.unscale (x l)).fst (s.unscale (x l)).fst) (fun l => s.unscale (x l)) j = 0
    ∃ x, rawSolves x ∧ stageNorm (x - cEnergy) ≤ r ∧ stageNorm (x - cEnergy) ≤ β / (1 - (k : ℝ)) ∧
      ‖x 1 - cEnergy 1‖ ≤ 2 * (β / (1 - (k : ℝ))) ∧
      (∀ observer : H, |inner ℝ observer (x 1 - cEnergy 1).snd| ≤ 2 * ‖observer‖ * (β / (1 - (k : ℝ)))) ∧
      (∀ y, stageNorm (y - cEnergy) ≤ r → rawSolves y → y = x) ∧
      (∀ y : Fin 2 → Z, stageNorm ((fun j => s.state (y j)) - cEnergy) ≤ r → ∀ {βFinal : ℝ},
        0 ≤ βFinal → s.budget K B D old (fun j => wind j - Q (y j).fst (y j).fst) y ≤ βFinal ^ 2 →
        stageNorm ((fun j => s.state (y j)) - x) ≤ βFinal / (1 - (k : ℝ)) ∧
        ‖s.state (y 1) - x 1‖ ≤ 2 * (βFinal / (1 - (k : ℝ))) ∧
        ∀ observer : H, |inner ℝ observer (s.state (y 1) - x 1).snd| ≤ 2 * ‖observer‖ * (βFinal / (1 - (k : ℝ)))) := by
  have beta : stageNorm (residual (s.viscous K) (s.flux B) D (s.state old)
      (fun j => velocityLoad (s.dual (wind j))) (energyBilinear s Q) (fun j => s.state (c j))) ≤ β := by
    apply (sq_le_sq₀ (norm_nonneg _) beta_nonnegative).1
    exact (wet_residual_sq s K B D old wind Q c).trans_le defect
  obtain ⟨x, solved, inBall, error, endpoint, observer, unique, posterior⟩ :=
    certify_local_step (s.viscous K) (s.viscous_nonneg K viscous) (s.flux B) duration (s.state old)
      (fun j => velocityLoad (s.dual (wind j))) (energyBilinear s Q) (fun j => s.state (c j))
      J radius beta A_nonnegative quadratic J_bound gain contracting invariant
  refine ⟨x, (nonlinear_iff_raw_zero s K B D old wind Q x).mp solved, inBall, error, endpoint, observer, ?_, ?_⟩
  · exact fun y hy dy => unique y hy ((nonlinear_iff_raw_zero s K B D old wind Q y).mpr dy)
  · intro y inSameBall βFinal nonnegative measured
    exact posterior _ inSameBall ((sq_le_sq₀ (norm_nonneg _) nonnegative).1
      ((wet_residual_sq s K B D old wind Q y).trans_le measured))

end EnergyCoordinates

section FiniteRows

variable {ν : Type} [Fintype ν]
local notation "V" => Coordinates ν

/-- Exactly one coefficient of the physical weak convection tensor on the
frozen graph, in the test, advecting, and differentiated order. -/
def convectiveDensity (p : Parameters) (basis : ν → SlabVelocity) (n a b : ν) : SlabScalar :=
  fun z x => p.physical.1.density * ∑ i, basis n z x i *
    (∑ j, basis a z x j * cartesianGradient (basis b) z x i j)

def wetTensor (p : Parameters) (eta : Horizontal → ℝ) (basis : ν → SlabVelocity) : ν → ν → ν → ℝ :=
  fun n a b => columnMean p eta (convectiveDensity p basis n a b)

/-- Matrix-free contraction of the finite weak rows in the two velocities. -/
def weakBilinear (T : ν → ν → ν → ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] V := by
  let eval (x y : V) : V := WithLp.toLp 2 (fun n => ∑ a, ∑ b, x a * y b * T n a b)
  apply LinearMap.mk₂ ℝ eval
  · intro a b c
    apply PiLp.ext
    intro n
    simp [eval, add_mul, Finset.sum_add_distrib]
  · intro t x y
    apply PiLp.ext
    intro n
    simp [eval, smul_eq_mul, mul_assoc, Finset.mul_sum]
  · intro a b c
    apply PiLp.ext
    intro n
    simp [eval, mul_add, add_mul, Finset.sum_add_distrib]
  · intro t x y
    apply PiLp.ext
    intro n
    simp only [eval, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

@[simp] theorem weakBilinear_apply (T : ν → ν → ν → ℝ) (x y : V) (n : ν) :
    weakBilinear T x y n = ∑ a, ∑ b, x a * y b * T n a b := rfl

private theorem mean_const_mul (p : Parameters) (eta : Horizontal → ℝ) (c : ℝ) (f : SlabScalar) :
    columnMean p eta (fun z x => c * f z x) = c * columnMean p eta f := by
  change normalizedMean p (fun x => ∫ z in -p.physical.1.depth..eta x, c * f z x) =
    c * normalizedMean p (columnIntegral p eta f)
  simp_rw [intervalIntegral.integral_const_mul]
  exact normalizedMean_const_mul p c (columnIntegral p eta f)

private theorem mean_terms {κ : Type} [Fintype κ] (p : Parameters) {eta : Horizontal → ℝ}
    (heta : Continuous eta) (f : κ → SlabScalar) (smooth : ∀ i, Continuous (packed (f i))) :
    columnMean p eta (fun z x => ∑ i, f i z x) = ∑ i, columnMean p eta (f i) := by
  have each (x : Horizontal) : columnIntegral p eta (fun z y => ∑ i, f i z y) x =
      ∑ i, columnIntegral p eta (f i) x :=
    intervalIntegral.integral_finsetSum fun i _ => (depth_continuous (smooth i) x).intervalIntegrable _ _
  unfold columnMean
  rw [funext each]
  exact mean_sum p (fun i => columnIntegral p eta (f i)) fun i => columnIntegral_continuous p heta (smooth i)

/-- The same tensor evaluates mixed directions and the original physical
quadratic weak force, using the existing Cartesian gradient synthesis. -/
theorem weakBilinear_physical (p : Parameters) {eta : Horizontal → ℝ} (heta : Continuous eta)
    (basis : ν → SlabVelocity) (smooth : ∀ n, SmoothVelocity (basis n)) (u v : V) (n : ν) :
    weakBilinear (wetTensor p eta basis) u v n = columnMean p eta (fun z x =>
      p.physical.1.density * ∑ i, basis n z x i * (∑ j, WetVolume.velocity basis u z x j *
        cartesianGradient (WetVolume.velocity basis v) z x i j)) := by
  let d := convectiveDensity p basis n
  have smoothDensity (a b : ν) : Continuous (packed (d a b)) := by
    apply Continuous.const_mul
    exact continuous_finsetSum _ fun i _ => (smooth n i).continuous.mul
      (continuous_finsetSum _ fun j _ => (smooth a j).continuous.mul (gradient_smooth (smooth b) i j).continuous)
  have mix (z : ℝ) (x : Horizontal) (i : Fin 3) :
      ∑ j, WetVolume.velocity basis u z x j * cartesianGradient (WetVolume.velocity basis v) z x i j =
      ∑ a, ∑ b, u a * v b * (∑ j, basis a z x j * cartesianGradient (basis b) z x i j) := by
    calc
      _ = ∑ j, ∑ a, ∑ b, (u a * basis a z x j) * (v b * cartesianGradient (basis b) z x i j) := by
        simp only [WetVolume.velocity, WetVolume.gradient_velocity basis smooth]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
      _ = ∑ a, ∑ b, ∑ j, (u a * basis a z x j) * (v b * cartesianGradient (basis b) z x i j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have collect (z : ℝ) (x : Horizontal) :
      p.physical.1.density * (∑ i, basis n z x i * (∑ j, WetVolume.velocity basis u z x j *
        cartesianGradient (WetVolume.velocity basis v) z x i j)) = ∑ a, ∑ b, (u a * v b) * d a b z x := by
    simp_rw [mix z x]
    simp only [d, convectiveDensity, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [weakBilinear_apply]
  simp_rw [collect]
  have inner (a : ν) := mean_terms p heta (fun b z x => (u a * v b) * d a b z x)
    (fun b => (smoothDensity a b).const_mul (u a * v b))
  rw [mean_terms p heta (fun a z x => ∑ b, (u a * v b) * d a b z x)
    (fun a => continuous_finsetSum _ fun b _ => (smoothDensity a b).const_mul (u a * v b))]
  simp_rw [inner, mean_const_mul]
  rfl

/-- Contracting a weak row against physical test coefficients produces one
wet-column integral of the Cartesian test velocity against advection. -/
theorem weakBilinear_pair (p : Parameters) {eta : Horizontal → ℝ} (heta : Continuous eta)
    (basis : ν → SlabVelocity) (smooth : ∀ n, SmoothVelocity (basis n)) (test a b : V) :
    inner ℝ test (weakBilinear (wetTensor p eta basis) a b) = columnMean p eta (fun z x =>
      p.physical.1.density * ∑ i, WetVolume.velocity basis test z x i *
        (∑ j, WetVolume.velocity basis a z x j * cartesianGradient (WetVolume.velocity basis b) z x i j)) := by
  let f : ν → SlabScalar := fun n z x => p.physical.1.density * ∑ i, basis n z x i *
    (∑ j, WetVolume.velocity basis a z x j * cartesianGradient (WetVolume.velocity basis b) z x i j)
  have continuous (n : ν) : Continuous (packed (f n)) := by
    apply Continuous.const_mul
    exact continuous_finsetSum _ fun i _ => (smooth n i).continuous.mul
      (continuous_finsetSum _ fun j _ => ((WetVolume.velocity_smooth basis smooth a j).continuous).mul
        (gradient_smooth (WetVolume.velocity_smooth basis smooth b) i j).continuous)
  have collect (z : ℝ) (x : Horizontal) : p.physical.1.density * (∑ i, WetVolume.velocity basis test z x i *
      (∑ j, WetVolume.velocity basis a z x j * cartesianGradient (WetVolume.velocity basis b) z x i j)) =
      ∑ n, test n * f n z x := by
    let A (i : Fin 3) := ∑ j, WetVolume.velocity basis a z x j * cartesianGradient (WetVolume.velocity basis b) z x i j
    change p.physical.1.density * (∑ i, (∑ n, test n * basis n z x i) * A i) =
      ∑ n, test n * (p.physical.1.density * ∑ i, basis n z x i * A i)
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  simp_rw [collect, mean_terms p heta (fun n z x => test n * f n z x) (fun n => (continuous n).const_mul _),
    mean_const_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_comm, weakBilinear_physical p heta basis smooth]

end FiniteRows
end
end Navier.FreeSurfaceResponseCurl.NonlinearWetStage
