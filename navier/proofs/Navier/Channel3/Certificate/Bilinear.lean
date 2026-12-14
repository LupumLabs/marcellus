import Navier.Channel3.CenteredDivergence

/-! Bilinear centered transport on the actual compact source carrier.
The pairing is counted; volume weighting is explicit. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate

open FaceTable CenteredSelectors CenteredFlux CenteredTransport
noncomputable section

def pair (grid : ChannelLayout3) (v w : Faces grid → ℝ) : ℝ := ∑ face, v face * w face

def work (grid : ChannelLayout3) (volume : ℝ) (v w : Faces grid → ℝ) : ℝ := volume * pair grid v w

def kernel (grid : ChannelLayout3) (v w : Faces grid → ℝ) : InteriorKernel grid :=
  fun minus plus first second => (v first + v second) / 2 * ((w minus + w plus) / 2)

def cut (grid : ChannelLayout3) (v w : Faces grid → ℝ) : CutKernel grid :=
  fun face => v face / 2 * (w face / 2)

def B (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v w : Faces grid → ℝ) : Faces grid → ℝ :=
  CenteredFlux.gather grid admitted c (kernel grid v w) (cut grid v w)

theorem self_eq (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    B grid admitted c u u = convection grid admitted c u := by
  have cuts : cut grid u u = cutFlux grid u := by
    funext face
    simp only [cut, cutFlux]
    ring
  exact congrArg (fun selectedCut => CenteredFlux.gather grid admitted c (flux grid u) selectedCut) cuts

theorem add_left (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v z w : Faces grid → ℝ) :
    B grid admitted c (v + z) w = B grid admitted c v w + B grid admitted c z w := by
  have local_add (boundary : Boundary grid) :
      boundaryValue grid (kernel grid (v + z) w) (cut grid (v + z) w) boundary =
        boundaryValue grid (kernel grid v w) (cut grid v w) boundary +
          boundaryValue grid (kernel grid z w) (cut grid z w) boundary := by
    cases boundary <;> simp only [boundaryValue, interiorValue, cutValue, kernel, cut, Pi.add_apply] <;> ring
  funext face
  simp only [B, CenteredFlux.gather, local_add, Pi.add_apply, ← sum_add_distrib]
  apply sum_congr rfl
  intro direction _
  ring

theorem add_right (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v w z : Faces grid → ℝ) :
    B grid admitted c v (w + z) = B grid admitted c v w + B grid admitted c v z := by
  have local_add (boundary : Boundary grid) :
      boundaryValue grid (kernel grid v (w + z)) (cut grid v (w + z)) boundary =
        boundaryValue grid (kernel grid v w) (cut grid v w) boundary +
          boundaryValue grid (kernel grid v z) (cut grid v z) boundary := by
    cases boundary <;> simp only [boundaryValue, interiorValue, cutValue, kernel, cut, Pi.add_apply] <;> ring
  funext face
  simp only [B, CenteredFlux.gather, local_add, Pi.add_apply, ← sum_add_distrib]
  apply sum_congr rfl
  intro direction _
  ring

theorem smul_left (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (scalar : ℝ) (v w : Faces grid → ℝ) :
    B grid admitted c (scalar • v) w = scalar • B grid admitted c v w := by
  have local_scale (boundary : Boundary grid) :
      boundaryValue grid (kernel grid (scalar • v) w) (cut grid (scalar • v) w) boundary =
        scalar * boundaryValue grid (kernel grid v w) (cut grid v w) boundary := by
    cases boundary <;> simp only [boundaryValue, interiorValue, cutValue, kernel, cut, Pi.smul_apply, smul_eq_mul] <;> ring
  funext face
  simp only [B, CenteredFlux.gather, local_scale, Pi.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro direction _
  ring

theorem smul_right (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (scalar : ℝ) (v w : Faces grid → ℝ) :
    B grid admitted c v (scalar • w) = scalar • B grid admitted c v w := by
  have local_scale (boundary : Boundary grid) :
      boundaryValue grid (kernel grid v (scalar • w)) (cut grid v (scalar • w)) boundary =
        scalar * boundaryValue grid (kernel grid v w) (cut grid v w) boundary := by
    cases boundary <;> simp only [boundaryValue, interiorValue, cutValue, kernel, cut, Pi.smul_apply, smul_eq_mul] <;> ring
  funext face
  simp only [B, CenteredFlux.gather, local_scale, Pi.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro direction _
  ring

theorem interior_polarized (grid : ChannelLayout3) (v w z : Faces grid → ℝ) (boundary : Boundary grid) :
    interiorPairing grid w (kernel grid v z) boundary + interiorPairing grid z (kernel grid v w) boundary =
      interiorPairing grid (fun face => w face * z face) (speed grid v) boundary := by
  cases boundary <;> simp only [interiorPairing, kernel, speed] <;> ring

theorem cut_polarized (grid : ChannelLayout3) (v w z : Faces grid → ℝ) (boundary : Boundary grid) :
    cutPairing grid w (cut grid v z) boundary + cutPairing grid z (cut grid v w) boundary =
      cutPairing grid (fun face => w face * z face) (cutSpeed grid v) boundary := by
  cases boundary <;> simp only [cutPairing, cut, cutSpeed] <;> ring

theorem scatter_polarized (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v w z : Faces grid → ℝ) :
    (∑ face, w face * CenteredFlux.scatter grid admitted c (kernel grid v z) (cut grid v z) face) +
      (∑ face, z face * CenteredFlux.scatter grid admitted c (kernel grid v w) (cut grid v w) face) =
        ∑ face, (w face * z face) * CenteredFlux.scatter grid admitted c (speed grid v) (cutSpeed grid v) face := by
  have edges :
      (∑ direction : Fin 3, ∑ origin, (c (SourceBridge.axisOf direction) : ℝ) *
        interiorPairing grid w (kernel grid v z) (selected grid admitted origin (SourceBridge.axisOf direction) true)) +
      (∑ direction : Fin 3, ∑ origin, (c (SourceBridge.axisOf direction) : ℝ) *
        interiorPairing grid z (kernel grid v w) (selected grid admitted origin (SourceBridge.axisOf direction) true)) =
      ∑ direction : Fin 3, ∑ origin, (c (SourceBridge.axisOf direction) : ℝ) *
        interiorPairing grid (fun face => w face * z face) (speed grid v)
          (selected grid admitted origin (SourceBridge.axisOf direction) true) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro direction _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro origin _
    rw [← mul_add, interior_polarized]
  have cuts (forward : Bool) :
      (∑ origin, cutPairing grid w (cut grid v z) (selected grid admitted origin .Y forward)) +
      (∑ origin, cutPairing grid z (cut grid v w) (selected grid admitted origin .Y forward)) =
      ∑ origin, cutPairing grid (fun face => w face * z face) (cutSpeed grid v) (selected grid admitted origin .Y forward) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro origin _
    exact cut_polarized grid v w z _
  rw [scatter_pairing, scatter_pairing, scatter_pairing]
  calc
    _ = ((∑ direction : Fin 3, ∑ origin, (c (SourceBridge.axisOf direction) : ℝ) *
        interiorPairing grid w (kernel grid v z) (selected grid admitted origin (SourceBridge.axisOf direction) true)) +
      (∑ direction : Fin 3, ∑ origin, (c (SourceBridge.axisOf direction) : ℝ) *
        interiorPairing grid z (kernel grid v w) (selected grid admitted origin (SourceBridge.axisOf direction) true))) +
      (c .Y : ℝ) * ((∑ origin, cutPairing grid w (cut grid v z) (selected grid admitted origin .Y true)) +
        (∑ origin, cutPairing grid z (cut grid v w) (selected grid admitted origin .Y true))) -
      (c .Y : ℝ) * ((∑ origin, cutPairing grid w (cut grid v z) (selected grid admitted origin .Y false)) +
        (∑ origin, cutPairing grid z (cut grid v w) (selected grid admitted origin .Y false))) := by ring
    _ = _ := by rw [edges, cuts true, cuts false]

/-- Arbitrary advector and test fields, with the signed dual divergence kept. -/
theorem polarized (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v w z : Faces grid → ℝ) :
    pair grid w (B grid admitted c v z) + pair grid z (B grid admitted c v w) =
      ∑ face, w face * z face * dualDivergence grid admitted c v face := by
  simpa only [pair, B, dualDivergence, CenteredFlux.gather_eq_scatter] using
    scatter_polarized grid admitted c v w z

theorem self_work (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v w : Faces grid → ℝ) :
    pair grid w (B grid admitted c v w) = 1 / 2 * ∑ face, w face ^ 2 * dualDivergence grid admitted c v face := by
  have identity := polarized grid admitted c v w w
  simp only [← pow_two] at identity
  linarith

theorem weighted_polarized (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume : ℝ) (v w z : Faces grid → ℝ) :
    work grid volume w (B grid admitted c v z) + work grid volume z (B grid admitted c v w) =
      volume * ∑ face, w face * z face * dualDivergence grid admitted c v face := by
  simp only [work, ← mul_add, polarized]

theorem weighted_self_work (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume : ℝ) (v w : Faces grid → ℝ) :
    work grid volume w (B grid admitted c v w) = volume / 2 * ∑ face, w face ^ 2 * dualDivergence grid admitted c v face := by
  rw [work, self_work]
  ring

theorem quadratic_increment (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x e : Faces grid → ℝ) :
    convection grid admitted c (x + e) = convection grid admitted c x +
      B grid admitted c x e + B grid admitted c e x + convection grid admitted c e := by
  rw [← self_eq, add_left, add_right, add_right, self_eq, self_eq]
  abel

end
end Navier.Channel3.Certificate
