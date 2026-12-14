import Navier.Channel3.Certificate.Bilinear
import Navier.Channel3.CenteredMomentum

/-! Counted candidate strain and exact increment identities.
Declared volume enters only explicitly weighted corollaries. -/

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

def linearPart (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x e : Faces grid → ℝ) : Faces grid → ℝ :=
  B grid admitted c x e + B grid admitted c e x

def H (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x e : Faces grid → ℝ) : ℝ := -pair grid x (convection grid admitted c e)

def uniformTangential (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (first last : ℝ) : Faces grid → ℝ :=
  Viscosity.constant grid admitted (fun axis => match axis with | .X => first | .Y => 0 | .Z => last)

theorem H_uniform_tangential (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (first last : ℝ) (e : Faces grid → ℝ) :
    H grid admitted c (uniformTangential grid admitted first last) e = 0 := by
  have first_zero : pair grid (CenteredMomentum.basis grid admitted .X) (convection grid admitted c e) = 0 := by
    rw [pair, ← CenteredMomentum.component_pairing, CenteredMomentum.component_momentum]
    simp only [reduceCtorEq, ↓reduceIte]
  have last_zero : pair grid (CenteredMomentum.basis grid admitted .Z) (convection grid admitted c e) = 0 := by
    rw [pair, ← CenteredMomentum.component_pairing, CenteredMomentum.component_momentum]
    simp only [reduceCtorEq, ↓reduceIte]
  have value (face : Faces grid) : uniformTangential grid admitted first last face =
      first * CenteredMomentum.basis grid admitted .X face + last * CenteredMomentum.basis grid admitted .Z face := by
    cases component : axis grid admitted face <;>
      simp [uniformTangential, Viscosity.constant, CenteredMomentum.basis, component]
  have expanded : pair grid (uniformTangential grid admitted first last) (convection grid admitted c e) =
      first * pair grid (CenteredMomentum.basis grid admitted .X) (convection grid admitted c e) +
        last * pair grid (CenteredMomentum.basis grid admitted .Z) (convection grid admitted c e) := by
    simp only [pair, value, add_mul, mul_assoc, sum_add_distrib, mul_sum]
  rw [H, expanded, first_zero, last_zero]
  ring

def edgeForm (grid : ChannelLayout3) (x e : Faces grid → ℝ) : Boundary grid → ℝ
  | .interior minus plus first second => (x plus - x minus) * flux grid e minus plus first second
  | _ => 0

def cutForm (grid : ChannelLayout3) (x e : Faces grid → ℝ) : Boundary grid → ℝ
  | .normalCut _ face => x face * cutFlux grid e face
  | _ => 0

theorem edge_form_eq (grid : ChannelLayout3) (x e : Faces grid → ℝ) (boundary : Boundary grid) :
    edgeForm grid x e boundary = -interiorPairing grid x (flux grid e) boundary := by
  cases boundary <;> simp only [edgeForm, interiorPairing] <;> ring

theorem cut_form_eq (grid : ChannelLayout3) (x e : Faces grid → ℝ) (boundary : Boundary grid) :
    cutForm grid x e boundary = cutPairing grid x (cutFlux grid e) boundary := by
  cases boundary <;> rfl

/-- Candidate differences on actual positive links, plus separate signed cuts. -/
theorem H_source (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x e : Faces grid → ℝ) :
    H grid admitted c x e =
      (∑ direction : Fin 3, ∑ origin, (c (SourceBridge.axisOf direction) : ℝ) *
        edgeForm grid x e (selected grid admitted origin (SourceBridge.axisOf direction) true)) +
      (c .Y : ℝ) * (∑ origin, cutForm grid x e (selected grid admitted origin .Y false)) -
      (c .Y : ℝ) * (∑ origin, cutForm grid x e (selected grid admitted origin .Y true)) := by
  simp only [H, pair, convection, CenteredFlux.gather_eq_scatter]
  rw [scatter_pairing]
  simp only [edge_form_eq, cut_form_eq, mul_neg, sum_neg_distrib]
  ring

theorem linear_part_add (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x e z : Faces grid → ℝ) :
    linearPart grid admitted c x (e + z) = linearPart grid admitted c x e + linearPart grid admitted c x z := by
  simp only [linearPart, add_left, add_right]
  abel

theorem linear_part_smul (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (scalar : ℝ) (x e : Faces grid → ℝ) :
    linearPart grid admitted c x (scalar • e) = scalar • linearPart grid admitted c x e := by
  simp only [linearPart, smul_left, smul_right, smul_add]

theorem exact_increment (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x e : Faces grid → ℝ) :
    convection grid admitted c (x + e) = convection grid admitted c x +
      linearPart grid admitted c x e + convection grid admitted c e := by
  rw [quadratic_increment]
  simp only [linearPart]
  abel

theorem H_add_candidate (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x y e : Faces grid → ℝ) :
    H grid admitted c (x + y) e = H grid admitted c x e + H grid admitted c y e := by
  simp only [H, pair, Pi.add_apply, add_mul, sum_add_distrib]
  ring

theorem H_smul_direction (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (scalar : ℝ) (x e : Faces grid → ℝ) :
    H grid admitted c x (scalar • e) = scalar ^ 2 * H grid admitted c x e := by
  have scaled : convection grid admitted c (scalar • e) = scalar ^ 2 • convection grid admitted c e := by
    rw [← self_eq, smul_left, smul_right, self_eq]
    funext face
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [H, scaled]
  simp only [H, pair, Pi.smul_apply, smul_eq_mul]
  rw [mul_neg, mul_sum]
  congr 1
  apply sum_congr rfl
  intro face _
  ring

/-- Only the direction is solenoidal. The candidate divergence stays visible. -/
theorem strain (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x e : Faces grid → ℝ)
    (closed : ∀ cell, (FaceTable.model grid admitted c).divergence e cell = 0) :
    pair grid e (linearPart grid admitted c x e) = H grid admitted c x e +
      1 / 2 * ∑ face, e face ^ 2 * dualDivergence grid admitted c x face := by
  have dual_zero := CenteredDivergence.dual_divergence_zero grid admitted c e closed
  have cross := polarized grid admitted c e x e
  rw [self_eq, dual_zero] at cross
  simp only [Pi.zero_apply, mul_zero, sum_const_zero] at cross
  have diagonal := self_work grid admitted c x e
  have split : pair grid e (linearPart grid admitted c x e) =
      pair grid e (B grid admitted c x e) + pair grid e (B grid admitted c e x) := by
    simp only [pair, linearPart, Pi.add_apply, mul_add, sum_add_distrib]
  rw [split, H]
  linarith

theorem weighted_strain (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume : ℝ) (x e : Faces grid → ℝ)
    (closed : ∀ cell, (FaceTable.model grid admitted c).divergence e cell = 0) :
    work grid volume e (linearPart grid admitted c x e) = volume * H grid admitted c x e +
      volume / 2 * ∑ face, e face ^ 2 * dualDivergence grid admitted c x face := by
  rw [work, strain grid admitted c x e closed]
  ring

theorem skew_solenoidal (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v w z : Faces grid → ℝ)
    (closed : ∀ cell, (FaceTable.model grid admitted c).divergence v cell = 0) :
    pair grid w (B grid admitted c v z) = -pair grid z (B grid admitted c v w) := by
  have identity := polarized grid admitted c v w z
  rw [CenteredDivergence.dual_divergence_zero grid admitted c v closed] at identity
  simp only [Pi.zero_apply, mul_zero, sum_const_zero] at identity
  linarith

theorem self_solenoidal (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (v w : Faces grid → ℝ)
    (closed : ∀ cell, (FaceTable.model grid admitted c).divergence v cell = 0) :
    pair grid w (B grid admitted c v w) = 0 := by
  have identity := skew_solenoidal grid admitted c v w w closed
  linarith

theorem strain_solenoidal (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x e : Faces grid → ℝ)
    (direction_closed : ∀ cell, (FaceTable.model grid admitted c).divergence e cell = 0)
    (candidate_closed : ∀ cell, (FaceTable.model grid admitted c).divergence x cell = 0) :
    pair grid e (linearPart grid admitted c x e) = H grid admitted c x e := by
  rw [strain grid admitted c x e direction_closed,
    CenteredDivergence.dual_divergence_zero grid admitted c x candidate_closed]
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero]

/-- Direct reuse of source-query viscous work; rates remain independent of c. -/
theorem viscous_strain (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (x e : Faces grid → ℝ)
    (closed : ∀ cell, (FaceTable.model grid admitted c).divergence e cell = 0) :
    pair grid e (-Gather.gather grid admitted rate e + linearPart grid admitted c x e) =
      (Viscosity.model grid admitted rate).dissipation e + H grid admitted c x e +
        1 / 2 * ∑ face, e face ^ 2 * dualDivergence grid admitted c x face := by
  have viscous := Gather.work grid admitted rate e
  have nonlinear := strain grid admitted c x e closed
  have split : pair grid e (-Gather.gather grid admitted rate e + linearPart grid admitted c x e) =
      -pair grid e (Gather.gather grid admitted rate e) + pair grid e (linearPart grid admitted c x e) := by
    simp only [pair, Pi.add_apply, Pi.neg_apply, mul_add, mul_neg, sum_add_distrib, sum_neg_distrib]
  rw [split, nonlinear]
  change -(∑ face, e face * Gather.gather grid admitted rate e face) + _ = _
  rw [viscous]
  ring

end
end Navier.Channel3.Certificate
