import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Physical

/-! Fixed-slab weak equations and mechanical endpoint accounting with the
physically assembled frozen-graph coupling. -/

namespace Navier.FreeSurfaceResponseCurl.ReciprocalGraph

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open FreeSurfaceModeFamily (Frequency)
open Projection (Order RealRate activeVelocity)
open Transport (SlabVelocity)
open GraphWindImpulse (massPair slabKineticEnergy)
open scoped BigOperators ContDiff

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

abbrev State (ι : Type) := RealRate × Heights ι
abbrev Wind := Horizontal → Fin 3 → ℝ

def strain (v : SlabVelocity) (z : ℝ) (x : Horizontal) (i j : Fin 3) : ℝ :=
  Stretching.cartesianGradient v z x i j + Stretching.cartesianGradient v z x j i

def viscousPair (p : Parameters) (u v : SlabVelocity) : ℝ :=
  GraphKinetic.columnMean p 0 (fun z x =>
    p.physical.1.viscosity / 2 * ∑ i : Fin 3, ∑ j : Fin 3, strain u z x i j * strain v z x i j)

theorem viscousPair_self (p : Parameters) (u : SlabVelocity) :
    viscousPair p u u = GraphKinetic.dissipation p u 0 := by
  unfold viscousPair GraphKinetic.dissipation
  congr 1
  funext z x
  simp only [GraphKinetic.dissipationDensity, strain, pow_two]

theorem viscousPair_self_nonneg (p : Parameters) (u : SlabVelocity) : 0 ≤ viscousPair p u u := by
  rw [viscousPair_self]
  exact GraphKinetic.dissipation_nonneg p u (fun _ => neg_nonpos.mpr p.physical.2.depth.le)

def windWork (p : Parameters) (τ : Wind) (v : SlabVelocity) : ℝ :=
  GraphMechanical.airWork .exact p v 0 τ

def statePair (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι) (order : Order)
    (a b : State ι) : ℝ :=
  massPair p (activeVelocity p order a.1) (activeVelocity p order b.1) +
    potentialPair p band a.2 b.2

def energy (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι) (order : Order)
    (a : State ι) : ℝ :=
  statePair p band order a a / 2

theorem energy_eq_physical (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι) (order : Order)
    (a : State ι) :
    energy p band order a = slabKineticEnergy p (activeVelocity p order a.1) + potential p band a.2 := by
  unfold energy statePair slabKineticEnergy potential
  ring

/-- The gravity and slope energies on the source catalogue both use the
period's normalized horizontal area and physical metre derivatives. -/
theorem potential_sourceBand_physical (p : Parameters) (a : Heights (Fin 3)) :
    let phases := fun m => WithLp.toLp 2 (a m)
    potential p responseBand a =
      (p.physical.1.density * p.physical.1.gravity *
          normalizedMean p (fun x => physicalHeight p phases x ^ 2) +
        p.physical.1.surfaceTension *
          (normalizedMean p (fun x => physicalSlope p phases ![1, 0] x ^ 2) +
            normalizedMean p (fun x => physicalSlope p phases ![0, 1] x ^ 2))) / 2 := by
  dsimp only
  simp only [potential, potentialPair, stiffness, physicalHeight_mean_square, physicalSlope_mean_square,
    PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs,
    Parameters.waveSquare, FreeSurfaceModeFamily.waveSquare, directionFactor, angle,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ph _ => by ring

theorem stiffness_pos (p : Parameters) (k : Frequency) : 0 < stiffness p k := by
  unfold stiffness
  rw [← p.waveNumber_sq]
  exact add_pos_of_pos_of_nonneg (mul_pos p.physical.2.density p.physical.2.gravity)
    (mul_nonneg p.physical.2.surfaceTension.le (sq_nonneg _))

theorem energy_nonneg (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι) (order : Order)
    (a : State ι) : 0 ≤ energy p band order a := by
  rw [energy_eq_physical]
  apply add_nonneg (GraphWindImpulse.slabKineticEnergy_nonneg _ _)
  unfold potential potentialPair
  exact div_nonneg (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun ph _ =>
    by rw [mul_assoc]; exact mul_nonneg (stiffness_pos p _).le (mul_self_nonneg _)) (by norm_num)

private theorem statePair_symm (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    (order : Order) (a b : State ι) :
    statePair p band order a b = statePair p band order b a := by
  unfold statePair potentialPair
  rw [GraphWindImpulse.massPair_comm]
  congr 1
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ph _ => by ring

private theorem statePair_add_scaled (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    (order : Order) (a b c : State ι) (s : ℝ) :
    statePair p band order a (b + s • c) =
      statePair p band order a b + s * statePair p band order a c := by
  have m := GraphWindImpulse.massPair_add_scaled_right p order a.1 b.1 c.1 s
  have μ : (b + s • c).1 = fun σ k ph j => b.1 σ k ph j + s * c.1 σ k ph j := rfl
  have η : (b + s • c).2 = fun k ph => b.2 k ph + s * c.2 k ph := rfl
  have h : potentialPair p band a.2 (b + s • c).2 =
      potentialPair p band a.2 b.2 + s * potentialPair p band a.2 c.2 := by
    simp only [η, potentialPair, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ph _ => by ring
  unfold statePair
  rw [μ, m, h]
  ring

private theorem statePair_add_right (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    (order : Order) (a b c : State ι) :
    statePair p band order a (b + c) = statePair p band order a b + statePair p band order a c := by
  simpa only [one_smul, one_mul] using statePair_add_scaled p band order a b c 1

private theorem statePair_sub_right (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    (order : Order) (a b c : State ι) :
    statePair p band order a (b - c) = statePair p band order a b - statePair p band order a c := by
  simpa only [sub_eq_add_neg, neg_one_smul, neg_one_mul] using statePair_add_scaled p band order a b c (-1)

private theorem statePair_scale_right (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    (order : Order) (a b : State ι) (s : ℝ) :
    statePair p band order a (s • b) = s * statePair p band order a b := by
  have zero : statePair p band order a 0 = 0 := by
    have add := statePair_add_right p band order a 0 0
    rw [zero_add] at add
    linarith only [add]
  simpa only [zero_add, zero] using statePair_add_scaled p band order a 0 b s

private theorem statePair_sub_left (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    (order : Order) (a b c : State ι) :
    statePair p band order (a - b) c = statePair p band order a c - statePair p band order b c := by
  rw [statePair_symm p band order (a - b), statePair_sub_right,
    statePair_symm p band order c a, statePair_symm p band order c b]

private theorem statePair_scale_left (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι)
    (order : Order) (a b : State ι) (s : ℝ) :
    statePair p band order (s • a) b = s * statePair p band order a b := by
  rw [statePair_symm p band order (s • a), statePair_scale_right, statePair_symm p band order b a]

/-- Stage kinematics uses the graph and the momentum row uses a stated
restoring geometry. Both loads act on the full Cartesian Galerkin test. -/
def StageEquations (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι) (order : Order)
    (ζ restoreGeometry : Horizontal → ℝ) (τ : Wind) (a da : State ι) : Prop :=
  da.2 = projectedFlux p band ζ (activeVelocity p order a.1) ∧
    ∀ test : RealRate,
      massPair p (activeVelocity p order test) (activeVelocity p order da.1) =
        windWork p τ (activeVelocity p order test) -
          viscousPair p (activeVelocity p order a.1) (activeVelocity p order test) +
          restoringWork p band restoreGeometry a.2 (activeVelocity p order test)

theorem stage_matched_power (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι) (order : Order)
    {ζ : Horizontal → ℝ} (smooth : ContDiff ℝ ∞ ζ) (τ : Wind) (a da : State ι)
    (solves : StageEquations p band order ζ ζ τ a da) :
    statePair p band order a da =
      windWork p τ (activeVelocity p order a.1) -
        viscousPair p (activeVelocity p order a.1) (activeVelocity p order a.1) := by
  dsimp [statePair]
  rw [solves.2 a.1, solves.1, add_assoc,
    matched_restoring_cancels p band smooth a.2 (Projection.activeVelocity_smooth _ _ _), add_zero]

theorem stage_lid_power (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι) (order : Order)
    {ζ : Horizontal → ℝ} (smooth : ContDiff ℝ ∞ ζ) (τ : Wind) (a da : State ι)
    (solves : StageEquations p band order ζ 0 τ a da) :
    statePair p band order a da =
      windWork p τ (activeVelocity p order a.1) -
        viscousPair p (activeVelocity p order a.1) (activeVelocity p order a.1) +
        mismatch p band ζ a.2 (activeVelocity p order a.1) := by
  dsimp [statePair]
  rw [solves.2 a.1, solves.1, add_assoc,
    flat_restoring_defect p band smooth a.2 (Projection.activeVelocity_smooth _ _ _)]

private theorem euler_pairing (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι) (order : Order)
    (old next : State ι) :
    statePair p band order next (next - old) =
      energy p band order next - energy p band order old + energy p band order (next - old) := by
  simp only [energy, statePair_sub_left, statePair_sub_right]
  rw [statePair_symm p band order old next]
  ring

def radauNumerator {ι : Type} (old : State ι) (stage : Fin 2 → State ι) (j : Fin 2) : State ι :=
  if j = 0 then (3 : ℝ) • stage 0 + stage 1 - (4 : ℝ) • old
  else (-9 : ℝ) • stage 0 + (5 : ℝ) • stage 1 + (4 : ℝ) • old

def radauDefect {ι : Type} (old : State ι) (stage : Fin 2 → State ι) : State ι :=
  (3 : ℝ) • stage 0 - stage 1 - (2 : ℝ) • old

private theorem radau_pairing (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι) (order : Order)
    (old : State ι) (stage : Fin 2 → State ι) :
    Temporal.weighted (fun j => statePair p band order (stage j) (radauNumerator old stage j)) / 2 =
      energy p band order (stage 1) - energy p band order old +
        energy p band order (radauDefect old stage) / 4 := by
  simp only [Temporal.weighted, radauNumerator, radauDefect, if_true,
    if_neg (show (1 : Fin 2) ≠ 0 by decide), energy, statePair_add_right,
    statePair_sub_right, statePair_sub_left, statePair_scale_right, statePair_scale_left]
  rw [statePair_symm p band order old (stage 0), statePair_symm p band order old (stage 1),
    statePair_symm p band order (stage 1) (stage 0)]
  ring

/-- Backward Euler with the matched graph coupling has only imposed wind,
nonnegative viscosity, and the positive implicit-step loss. -/
theorem matched_euler_energy (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι) (order : Order)
    {ζ : Horizontal → ℝ} (smooth : ContDiff ℝ ∞ ζ) (D : ℝ) (dt : 0 < D)
    (τ : Wind) (old next : State ι)
    (solves : StageEquations p band order ζ ζ τ next (D⁻¹ • (next - old))) :
    energy p band order next + energy p band order (next - old) +
        D * viscousPair p (activeVelocity p order next.1) (activeVelocity p order next.1) =
      energy p band order old + D * windWork p τ (activeVelocity p order next.1) := by
  have power := stage_matched_power p band order smooth τ next _ solves
  rw [statePair_scale_right, ← div_eq_inv_mul, euler_pairing] at power
  have account := (div_eq_iff dt.ne').mp power
  linarith only [account]

/-- The two Radau IIA stages use the same frozen graph and exact physical
transpose. The endpoint account retains the coupled temporal defect. -/
theorem matched_radau_energy (p : Parameters) {ι : Type} [Fintype ι] (band : Band ι) (order : Order)
    {ζ : Horizontal → ℝ} (smooth : ContDiff ℝ ∞ ζ) (D : ℝ) (dt : 0 < D)
    (τ : Fin 2 → Wind) (old : State ι) (stage : Fin 2 → State ι)
    (solves : ∀ j, StageEquations p band order ζ ζ (τ j) (stage j)
       ((2 * D)⁻¹ • radauNumerator old stage j)) :
    let v := fun j => activeVelocity p order (stage j).1
    energy p band order (stage 1) + energy p band order (radauDefect old stage) / 4 +
        D * Temporal.weighted (fun j => viscousPair p (v j) (v j)) =
      energy p band order old + D * Temporal.weighted (fun j => windWork p (τ j) (v j)) := by
  let v := fun j => activeVelocity p order (stage j).1
  have works (j : Fin 2) :
      statePair p band order (stage j) (radauNumerator old stage j) =
      (windWork p (τ j) (v j) - viscousPair p (v j) (v j)) * (2 * D) := by
    have power := stage_matched_power p band order smooth (τ j) (stage j) _ (solves j)
    rw [statePair_scale_right, ← div_eq_inv_mul] at power
    exact (div_eq_iff (by positivity : 2 * D ≠ 0)).mp power
  have pairing := radau_pairing p band order old stage
  simp only [Temporal.weighted, works] at pairing
  change energy p band order (stage 1) + _ + D * Temporal.weighted (fun j => viscousPair p (v j) (v j)) =
    energy p band order old + D * Temporal.weighted (fun j => windWork p (τ j) (v j))
  unfold Temporal.weighted
  linarith only [pairing]

end
end Navier.FreeSurfaceResponseCurl.ReciprocalGraph
