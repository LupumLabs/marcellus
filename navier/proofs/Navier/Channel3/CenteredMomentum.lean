import Navier.Channel3.CenteredDivergence

/-! Separate represented normal-cut momentum transfers. They are not physical
wall traction, and their coefficient is the actual independent volume*c_y. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open NavierGrid3Source.cartesian.channel3.advection_layout (ChannelSide3)
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.CenteredMomentum

open FaceTable CenteredSelectors CenteredFlux CenteredTransport
noncomputable section
local instance : DecidableEq Axis3 := Classical.decEq _

def forward : ChannelSide3 → Bool | .Lower => false | .Upper => true

theorem side_forward (tag : ChannelSide3) : side (forward tag) = tag := by cases tag <;> rfl

def taggedCut (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (tag : ChannelSide3) (face : Faces grid) : ℝ :=
  match selected grid admitted face .Y (forward tag) with
  | .normalCut actual stored =>
    match actual, tag with
    | .Lower, .Lower | .Upper, .Upper => cutFlux grid u stored
    | _, _ => 0
  | _ => 0

def cutTrace (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (tag : ChannelSide3) : ℝ := ∑ face, taggedCut grid admitted u tag face

theorem tagged_cut_value (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (tag : ChannelSide3) (face : Faces grid) :
    taggedCut grid admitted u tag face = cutValue grid (cutFlux grid u)
      (selected grid admitted face .Y (forward tag)) := by
  unfold taggedCut
  cases query : selected grid admitted face .Y (forward tag) with
  | interior minus plus first second => rfl
  | normalCut actual stored =>
    have same := (selected_cut_meaning grid admitted face stored .Y (forward tag) actual query).1
    rw [side_forward] at same
    subst actual
    cases tag <;> rfl
  | closedWall actual => rfl

theorem cut_trace_eq (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (tag : ChannelSide3) :
    cutTrace grid admitted u tag = ∑ face,
      cutValue grid (cutFlux grid u) (selected grid admitted face .Y (forward tag)) := by
  simp only [cutTrace, tagged_cut_value]

theorem cut_trace_nonnegative (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (tag : ChannelSide3) : 0 ≤ cutTrace grid admitted u tag := by
  rw [cut_trace_eq]
  apply sum_nonneg
  intro face _
  cases selected grid admitted face .Y (forward tag) with
  | interior minus plus first second => exact le_rfl
  | normalCut actual stored => exact cut_flux_nonnegative grid u stored
  | closedWall actual => exact le_rfl

def componentSum (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (value : Faces grid → ℝ) (component : Axis3) : ℝ :=
  ∑ face, if axis grid admitted face = component then value face else 0

def basis (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (component : Axis3) (face : Faces grid) : ℝ := if axis grid admitted face = component then 1 else 0

theorem component_pairing (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (value : Faces grid → ℝ) (component : Axis3) :
    componentSum grid admitted value component = ∑ face, basis grid admitted component face * value face := by
  simp only [componentSum, basis, ite_mul, one_mul, zero_mul]

theorem interior_basis (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (component : Axis3) (origin : Faces grid) (direction : Axis3) :
    interiorPairing grid (basis grid admitted component) (flux grid u) (selected grid admitted origin direction true) = 0 := by
  cases query : selected grid admitted origin direction true with
  | interior minus plus first second =>
    have components := selected_components grid admitted origin minus plus first second direction true query
    have same : axis grid admitted minus = axis grid admitted plus := components.1.trans components.2.1.symm
    simp only [interiorPairing, basis, same, sub_self, zero_mul]
  | normalCut tag stored => rfl
  | closedWall tag => rfl

theorem cut_basis (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (component : Axis3) (origin : Faces grid) (forward : Bool) :
    cutPairing grid (basis grid admitted component) (cutFlux grid u) (selected grid admitted origin .Y forward) =
      if component = .Y then cutValue grid (cutFlux grid u) (selected grid admitted origin .Y forward) else 0 := by
  cases query : selected grid admitted origin .Y forward with
  | interior minus plus first second => simp only [cutPairing, cutValue, ite_self]
  | normalCut tag stored =>
    obtain ⟨_, same_face, _, normal, _⟩ := selected_cut_meaning grid admitted origin stored .Y forward tag query
    have stored_normal : axis grid admitted stored = .Y := by simpa only [same_face] using normal
    simp only [cutPairing, cutValue, basis, stored_normal, eq_comm, ite_mul, one_mul, zero_mul]
  | closedWall tag => simp only [cutPairing, cutValue, ite_self]

/-- Interior exchange cancels componentwise. Only Y retains the two separately
tagged represented transfers; exact divergence-free fields do not erase them. -/
theorem component_momentum (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Axis3) :
    componentSum grid admitted (convection grid admitted c u) component =
      if component = .Y then (c .Y : ℝ) * (cutTrace grid admitted u .Upper - cutTrace grid admitted u .Lower) else 0 := by
  rw [component_pairing]
  simp only [convection, CenteredFlux.gather_eq_scatter]
  rw [scatter_pairing]
  by_cases normal : component = .Y
  · subst component
    simp only [interior_basis, cut_basis, ↓reduceIte, mul_zero, sum_const_zero, zero_add]
    rw [cut_trace_eq, cut_trace_eq]
    change (c .Y : ℝ) * (∑ origin, cutValue grid (cutFlux grid u) (selected grid admitted origin .Y true)) -
      (c .Y : ℝ) * (∑ origin, cutValue grid (cutFlux grid u) (selected grid admitted origin .Y false)) =
      (c .Y : ℝ) * ((∑ origin, cutValue grid (cutFlux grid u) (selected grid admitted origin .Y true)) -
        (∑ origin, cutValue grid (cutFlux grid u) (selected grid admitted origin .Y false)))
    ring
  · simp only [interior_basis, cut_basis, normal, ↓reduceIte, mul_zero, sum_const_zero, zero_add, sub_zero]

def reaction (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume : ℝ) (u : Faces grid → ℝ) : ChannelSide3 → ℝ
  | .Lower => volume * (c .Y : ℝ) * cutTrace grid admitted u .Lower
  | .Upper => -(volume * (c .Y : ℝ) * cutTrace grid admitted u .Upper)

def representedOutward (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume : ℝ) (u : Faces grid → ℝ) (tag : ChannelSide3) : ℝ :=
  -reaction grid admitted c volume u tag

theorem reaction_account (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume : ℝ) (u : Faces grid → ℝ) (component : Axis3) :
    -volume * componentSum grid admitted (convection grid admitted c u) component =
      if component = .Y then reaction grid admitted c volume u .Lower + reaction grid admitted c volume u .Upper else 0 := by
  rw [component_momentum]
  by_cases normal : component = .Y <;> simp only [normal, ↓reduceIte, reaction] <;> ring

theorem lower_reaction_nonnegative (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume : ℝ) (nonnegative : 0 ≤ volume) (u : Faces grid → ℝ) :
    0 ≤ reaction grid admitted c volume u .Lower :=
  mul_nonneg (mul_nonneg nonnegative (c .Y).coe_nonneg) (cut_trace_nonnegative grid admitted u .Lower)

theorem upper_reaction_nonpositive (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (volume : ℝ) (nonnegative : 0 ≤ volume) (u : Faces grid → ℝ) :
    reaction grid admitted c volume u .Upper ≤ 0 :=
  neg_nonpos.mpr (mul_nonneg (mul_nonneg nonnegative (c .Y).coe_nonneg) (cut_trace_nonnegative grid admitted u .Upper))

end
end Navier.Channel3.CenteredMomentum
