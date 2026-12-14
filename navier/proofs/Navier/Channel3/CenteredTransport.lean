import Navier.Channel3.CenteredFlux

/-! Exact centered transport on the source-selected channel dual boundaries.
Normal cuts retain v^2/4; no continuum or native arithmetic is identified. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open NavierGrid3Source.cartesian.channel3.advection_layout (ChannelSide3)
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.CenteredTransport

open FaceTable CenteredSelectors CenteredFlux
noncomputable section

def speed (grid : ChannelLayout3) (u : Faces grid → ℝ) : InteriorKernel grid :=
  fun _minus _plus first second => (u first + u second) / 2

def flux (grid : ChannelLayout3) (u : Faces grid → ℝ) : InteriorKernel grid :=
  fun minus plus first second => (u first + u second) / 2 * ((u minus + u plus) / 2)

def cutSpeed (grid : ChannelLayout3) (u : Faces grid → ℝ) : CutKernel grid := fun face => u face / 2
def cutFlux (grid : ChannelLayout3) (u : Faces grid → ℝ) : CutKernel grid := fun face => u face ^ 2 / 4

def convection (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) : Faces grid → ℝ :=
  CenteredFlux.gather grid admitted c (flux grid u) (cutFlux grid u)

def dualDivergence (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) : Faces grid → ℝ :=
  CenteredFlux.gather grid admitted c (speed grid u) (cutSpeed grid u)

def interiorPairing (grid : ChannelLayout3) (test : Faces grid → ℝ)
    (kernel : InteriorKernel grid) : Boundary grid → ℝ
  | .interior minus plus first second => (test minus - test plus) * kernel minus plus first second
  | _ => 0

def cutPairing (grid : ChannelLayout3) (test : Faces grid → ℝ)
    (kernel : CutKernel grid) : Boundary grid → ℝ
  | .normalCut _ face => test face * kernel face
  | _ => 0

theorem interior_pairing (grid : ChannelLayout3) (test : Faces grid → ℝ)
    (kernel : InteriorKernel grid) (boundary : Boundary grid) :
    (∑ face, test face * interiorContribution grid kernel face boundary) =
      interiorPairing grid test kernel boundary := by
  classical
  cases boundary with
  | interior minus plus first second =>
    simp only [interiorContribution, interiorPairing, mul_sub, sum_sub_distrib,
      mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ring
  | normalCut tag stored => simp only [interiorContribution, interiorPairing, mul_zero, sum_const_zero]
  | closedWall tag => simp only [interiorContribution, interiorPairing, mul_zero, sum_const_zero]

theorem cut_pairing (grid : ChannelLayout3) (test : Faces grid → ℝ)
    (kernel : CutKernel grid) (boundary : Boundary grid) :
    (∑ face, test face * cutContribution grid kernel face boundary) = cutPairing grid test kernel boundary := by
  classical
  cases boundary with
  | interior minus plus first second => simp only [cutContribution, cutPairing, mul_zero, sum_const_zero]
  | normalCut tag stored =>
    simp only [cutContribution, cutPairing, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  | closedWall tag => simp only [cutContribution, cutPairing, mul_zero, sum_const_zero]

theorem weighted_sum (grid : ChannelLayout3) (test value : Faces grid → ℝ) (coefficient : ℝ) :
    (∑ face, test face * (coefficient * value face)) = coefficient * ∑ face, test face * value face := by
  rw [mul_sum]
  apply sum_congr rfl
  intro face _
  ring

theorem cut_scatter_pairing (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (test : Faces grid → ℝ) (kernel : CutKernel grid) (forward : Bool) :
    (∑ face, test face * ∑ origin, cutContribution grid kernel face (selected grid admitted origin .Y forward)) =
      ∑ origin, cutPairing grid test kernel (selected grid admitted origin .Y forward) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro origin _
  exact cut_pairing grid test kernel _

/-- Pairing a shared scatter exposes each interior difference and each
separately queried normal cut once. The test field is independent of the flux. -/
theorem scatter_pairing (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (interior : InteriorKernel grid) (cut : CutKernel grid) (test : Faces grid → ℝ) :
    (∑ face, test face * CenteredFlux.scatter grid admitted c interior cut face) =
      (∑ direction : Fin 3, ∑ origin, (c (SourceBridge.axisOf direction) : ℝ) *
        interiorPairing grid test interior (selected grid admitted origin (SourceBridge.axisOf direction) true)) +
      (c .Y : ℝ) * (∑ origin, cutPairing grid test cut (selected grid admitted origin .Y true)) -
      (c .Y : ℝ) * (∑ origin, cutPairing grid test cut (selected grid admitted origin .Y false)) := by
  have edges : (∑ face, test face * (∑ direction : Fin 3, ∑ origin,
      (c (SourceBridge.axisOf direction) : ℝ) * interiorContribution grid interior face
        (selected grid admitted origin (SourceBridge.axisOf direction) true))) =
      ∑ direction : Fin 3, ∑ origin, (c (SourceBridge.axisOf direction) : ℝ) *
        interiorPairing grid test interior (selected grid admitted origin (SourceBridge.axisOf direction) true) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro direction _
    rw [sum_comm]
    apply sum_congr rfl
    intro origin _
    rw [weighted_sum, interior_pairing]
  simp only [CenteredFlux.scatter, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [edges, weighted_sum, weighted_sum, cut_scatter_pairing, cut_scatter_pairing]

theorem interior_energy (grid : ChannelLayout3) (u : Faces grid → ℝ) (boundary : Boundary grid) :
    2 * interiorPairing grid u (flux grid u) boundary =
      interiorPairing grid (fun face => u face ^ 2) (speed grid u) boundary := by
  cases boundary with
  | interior minus plus first second => simp only [interiorPairing, flux, speed]; ring
  | normalCut tag stored => simp only [interiorPairing, mul_zero]
  | closedWall tag => simp only [interiorPairing, mul_zero]

theorem cut_energy (grid : ChannelLayout3) (u : Faces grid → ℝ) (boundary : Boundary grid) :
    2 * cutPairing grid u (cutFlux grid u) boundary =
      cutPairing grid (fun face => u face ^ 2) (cutSpeed grid u) boundary := by
  cases boundary with
  | interior minus plus first second => simp only [cutPairing, mul_zero]
  | normalCut tag stored => simp only [cutPairing, cutFlux, cutSpeed]; ring
  | closedWall tag => simp only [cutPairing, mul_zero]

theorem scatter_energy_work (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    2 * (∑ face, u face * CenteredFlux.scatter grid admitted c (flux grid u) (cutFlux grid u) face) =
      ∑ face, u face ^ 2 * CenteredFlux.scatter grid admitted c (speed grid u) (cutSpeed grid u) face := by
  have edges : 2 * (∑ direction : Fin 3, ∑ origin, (c (SourceBridge.axisOf direction) : ℝ) *
      interiorPairing grid u (flux grid u) (selected grid admitted origin (SourceBridge.axisOf direction) true)) =
      ∑ direction : Fin 3, ∑ origin, (c (SourceBridge.axisOf direction) : ℝ) *
        interiorPairing grid (fun face => u face ^ 2) (speed grid u)
          (selected grid admitted origin (SourceBridge.axisOf direction) true) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro direction _
    rw [mul_sum]
    apply sum_congr rfl
    intro origin _
    calc
      _ = (c (SourceBridge.axisOf direction) : ℝ) *
          (2 * interiorPairing grid u (flux grid u) (selected grid admitted origin (SourceBridge.axisOf direction) true)) := by ring
      _ = _ := by rw [interior_energy]
  have cuts (forward : Bool) :
      2 * (∑ origin, cutPairing grid u (cutFlux grid u) (selected grid admitted origin .Y forward)) =
        ∑ origin, cutPairing grid (fun face => u face ^ 2) (cutSpeed grid u) (selected grid admitted origin .Y forward) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro origin _
    exact cut_energy grid u _
  rw [scatter_pairing, scatter_pairing]
  calc
    _ = 2 * (∑ direction : Fin 3, ∑ origin, (c (SourceBridge.axisOf direction) : ℝ) *
        interiorPairing grid u (flux grid u) (selected grid admitted origin (SourceBridge.axisOf direction) true)) +
        (c .Y : ℝ) * (2 * ∑ origin, cutPairing grid u (cutFlux grid u) (selected grid admitted origin .Y true)) -
        (c .Y : ℝ) * (2 * ∑ origin, cutPairing grid u (cutFlux grid u) (selected grid admitted origin .Y false)) := by ring
    _ = _ := by rw [edges, cuts true, cuts false]

/-- Arbitrary-candidate pairing for the actual independently queried row.
The signed dual divergence is retained and will be identified with cell D. -/
theorem energy_work (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    2 * (∑ face, u face * convection grid admitted c u face) =
      ∑ face, u face ^ 2 * dualDivergence grid admitted c u face := by
  simpa only [convection, dualDivergence, CenteredFlux.gather_eq_scatter] using
    scatter_energy_work grid admitted c u

theorem cut_flux_nonnegative (grid : ChannelLayout3) (u : Faces grid → ℝ) (face : Faces grid) :
    0 ≤ cutFlux grid u face := div_nonneg (sq_nonneg _) (by norm_num)

end
end Navier.Channel3.CenteredTransport
