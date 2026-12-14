import Navier.Grid3.CenteredVorticityPhaseLedger
import Navier.Grid3.Coordinates

/-! Exact integer evaluation of the unit-spacing stencils on the admitted
periodic grid. The source coordinates and face ordinals determine the stencils. -/

namespace Navier.Grid3.VortexStretching

open Aeneas Aeneas.Std Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable MomentumTransport PeriodicCurlHodge Navier.StretchingSource
open VorticityPhaseLedger (curlField curlField_component meanPair)
open Navier.Semantics.TransientStokes (dot)
open scoped NNReal

set_option autoImplicit false
set_option warningAsError true

/-- Signed spatial convection work at a single velocity field. -/
noncomputable def centeredAdvectionWork (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (spacing : Axis3 → ℝ≥0) (u : Faces grid → ℝ) : ℝ :=
  let κ := curlField grid admitted spacing
  let convection := CenteredMomentumTransport.transport grid admitted spacing u
  Neg.neg (meanPair grid (κ u) (κ convection))

theorem phase_advection_eq (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (spacing rate : Axis3 → ℝ≥0) (dt : ℝ) (previous committed external residual : Faces grid → ℝ) :
    (CenteredVorticityPhaseLedger.phaseRates grid admitted spacing rate dt
      previous committed external residual).advection =
      centeredAdvectionWork grid admitted spacing committed := rfl

namespace IntegerStencil

abbrev Point := Coordinates.Product
abbrev SamplesOver (grid : Layout3) (R : Type) := Fin 3 → Point grid → R
abbrev Samples (grid : Layout3) := SamplesOver grid ℤ

def rotate (n : ℕ) (positive : Bool) : Equiv.Perm (Fin n) :=
  if positive then finRotate n else (finRotate n).symm

def move {grid : Layout3} (direction : Fin 3) (positive : Bool) (p : Point grid) : Point grid :=
  match direction.val with
  | 0 => (rotate (nx grid) positive p.1, p.2)
  | 1 => (p.1, rotate (ny grid) positive p.2.1, p.2.2)
  | _ => (p.1, p.2.1, rotate (nz grid) positive p.2.2)

variable {R : Type} [CommRing R]

def fwd {grid : Layout3} (v : SamplesOver grid R) (i j : Fin 3) (p : Point grid) : R :=
  v i (move j true p) - v i p

/-- Four times the corresponding common-cell velocity gradient. -/
def gradient4 {grid : Layout3} (v : SamplesOver grid R) (i j : Fin 3) (p : Point grid) : R :=
  if i = j then 4 * (v i p - v i (move i false p))
  else fwd v i j p + fwd v i j (move j false p) + fwd v i j (move i false p) +
       fwd v i j (move j false (move i false p))

def curl4 {grid : Layout3} (v : SamplesOver grid R) (i : Fin 3) (p : Point grid) : R :=
  match i.val with
  | 0 => gradient4 v 2 1 p - gradient4 v 1 2 p
  | 1 => gradient4 v 0 2 p - gradient4 v 2 0 p
  | _ => gradient4 v 1 0 p - gradient4 v 0 1 p

def flux4 {grid : Layout3} (v : SamplesOver grid R) (i j : Fin 3) (p : Point grid) : R :=
  (v j p + v j (move i true p)) * (v i p + v i (move j true p))

/-- Four times the spatially centered, oriented flux divergence. -/
def convection4 {grid : Layout3} (v : SamplesOver grid R) (i : Fin 3) (p : Point grid) : R :=
  ∑ j : Fin 3, (flux4 v i j p - flux4 v i j (move j false p))

/-- The two scalar numerators have the common denominator 64 times the cell count. -/
def stretchNumerator {grid : Layout3} (v : SamplesOver grid R) : R :=
  ∑ x : Fin (nx grid), ∑ y : Fin (ny grid), ∑ z : Fin (nz grid), ∑ i : Fin 3, ∑ j : Fin 3,
    let p := (x, y, z)
    curl4 v i p * gradient4 v i j p * curl4 v j p

def advectionNumerator {grid : Layout3} (v : SamplesOver grid R) : R :=
  -(∑ i : Fin 3, ∑ x : Fin (nx grid), ∑ y : Fin (ny grid), ∑ z : Fin (nz grid),
    let p := (x, y, z)
    curl4 v i p * curl4 (convection4 v) i p)

noncomputable section

def unitSpacing : Axis3 → ℝ≥0 := fun _ => 1

variable (grid : Layout3) (admitted : AdmittedIntegerLayout grid)

abbrev cellAt (p : Point grid) : Cells grid := Coordinates.flatten grid admitted p

private theorem shift_forward_at (i : Fin 3) (p : Point grid) :
    shift grid admitted i true (cellAt grid admitted p) =
      cellAt grid admitted (move i true p) := by
  rw [shift, Coordinates.neighbor_flatten]
  congr 1
  fin_cases i <;> rfl

theorem shift_at (i : Fin 3) (positive : Bool) (p : Point grid) :
    shift grid admitted i positive (cellAt grid admitted p) =
      cellAt grid admitted (move i positive p) := by
  cases positive
  · have inverse : move i true (move i false p) = p := by
      rcases p with ⟨x, y, z⟩
      fin_cases i <;> simp only [move, rotate, ↓reduceIte, Bool.false_eq_true,
        Equiv.apply_symm_apply]
    have forwards := shift_forward_at grid admitted i (move i false p)
    rw [inverse] at forwards
    rw [← forwards, shift_backward_forward]
  · exact shift_forward_at grid admitted i p

variable (toReal : R →+* ℝ)

def embed (v : SamplesOver grid R) : Faces grid → ℝ :=
  fun face => let (i, cell) := FaceTable.decode grid admitted face
    toReal (v i (Coordinates.decode grid admitted cell))

theorem embed_at (v : SamplesOver grid R) (i : Fin 3) (p : Point grid) :
    faceValue grid admitted (embed grid admitted toReal v) i (cellAt grid admitted p) =
      (toReal (v i p)) := by
  simp only [faceValue, embed, decode_encode, Coordinates.decode_flatten]

theorem gradient_at (v : SamplesOver grid R) (i j : Fin 3) (p : Point grid) :
    VortexStretching.centeredGradient grid admitted unitSpacing (embed grid admitted toReal v) i j
        (cellAt grid admitted p) = (toReal (gradient4 v i j p)) / 4 := by
  by_cases same : i = j
  · subst j
    rw [VortexStretching.centeredGradient_diagonal]
    simp only [backward, unitSpacing, NNReal.coe_one, one_mul, shift_at, embed_at, gradient4]
    simp only [if_true, map_mul, map_ofNat, map_sub]
    ring
  · rw [VortexStretching.centeredGradient_off_diagonal _ _ _ _ _ _ _ same]
    simp only [VortexStretching.edgeAverage, pairEdgeAnchors, forward, unitSpacing, NNReal.coe_one,
      one_mul, shift_at, embed_at, gradient4, if_neg same, fwd, map_add, map_sub]

theorem curl_at (v : SamplesOver grid R) (i : Fin 3) (p : Point grid) :
    VortexStretching.centeredCurl grid admitted unitSpacing (embed grid admitted toReal v) i
        (cellAt grid admitted p) = (toReal (curl4 v i p)) / 4 := by
  fin_cases i <;>
    simp only [VortexStretching.centeredCurl, curl4, gradient_at, map_sub] <;> ring

theorem convection_at (v : SamplesOver grid R) (i : Fin 3) (p : Point grid) :
    CenteredMomentumTransport.convection grid admitted unitSpacing (embed grid admitted toReal v) i
        (cellAt grid admitted p) = (toReal (convection4 v i p)) / 4 := by
  simp only [CenteredMomentumTransport.convection, fluxDivergence, unitSpacing, NNReal.coe_one, one_mul,
    CenteredMomentumTransport.flux, CenteredMomentumTransport.centered, speed, shift_at, embed_at,
    convection4, flux4, map_sum, map_sub, map_mul, map_add, sum_div]
  apply sum_congr rfl
  intro j _
  ring

theorem transport_eq (v : SamplesOver grid R) :
    CenteredMomentumTransport.transport grid admitted unitSpacing (embed grid admitted toReal v) =
      (1 / 4 : ℝ) • embed grid admitted toReal (convection4 v) := by
  funext face
  obtain ⟨⟨i, cell⟩, rfl⟩ := (FaceTable.equivalence grid admitted).symm.surjective face
  obtain ⟨p, rfl⟩ := (Coordinates.equivalence grid admitted).symm.surjective cell
  change CenteredMomentumTransport.transport grid admitted unitSpacing (embed grid admitted toReal v)
      (FaceTable.encode grid admitted (i, cellAt grid admitted p)) =
    (1 / 4 : ℝ) * faceValue grid admitted (embed grid admitted toReal (convection4 v)) i (cellAt grid admitted p)
  rw [CenteredMomentumTransport.transport_encode, convection_at, embed_at]
  ring

theorem stretch_embed_eq (v : SamplesOver grid R) :
    VortexStretching.mean grid admitted unitSpacing (embed grid admitted toReal v) =
      (toReal (stretchNumerator v)) / 64 / (grid.cells.val : ℝ) := by
  have density_at (p : Point grid) :
      VortexStretching.density grid admitted unitSpacing (embed grid admitted toReal v)
        (cellAt grid admitted p) =
          toReal (∑ i : Fin 3, ∑ j : Fin 3, curl4 v i p * gradient4 v i j p * curl4 v j p) / 64 := by
    simp only [VortexStretching.density, VortexStretching.contraction, curl_at, gradient_at,
      map_sum, map_mul, sum_div]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [VortexStretching.mean, Coordinates.cell_sum grid admitted]
  simp only [density_at, stretchNumerator, map_sum, sum_div]

theorem advection_embed_eq (v : SamplesOver grid R) :
    centeredAdvectionWork grid admitted unitSpacing (embed grid admitted toReal v) =
      (toReal (advectionNumerator v)) / 64 / (grid.cells.val : ℝ) := by
  let κ := curlField grid admitted unitSpacing
  have pairing_at (i : Fin 3) (p : Point grid) :
      κ (embed grid admitted toReal v) (FaceTable.encode grid admitted (i, cellAt grid admitted p)) *
        ((1 / 4 : ℝ) • κ (embed grid admitted toReal (convection4 v)))
          (FaceTable.encode grid admitted (i, cellAt grid admitted p)) =
      toReal (curl4 v i p * curl4 (convection4 v) i p) / 64 := by
    change faceValue grid admitted (κ (embed grid admitted toReal v)) i (cellAt grid admitted p) *
      ((1 / 4 : ℝ) *
        faceValue grid admitted (κ (embed grid admitted toReal (convection4 v))) i (cellAt grid admitted p)) = _
    simp only [κ, curlField_component, curl_at, map_mul]
    ring
  change -meanPair grid (κ (embed grid admitted toReal v))
    (κ (CenteredMomentumTransport.transport grid admitted unitSpacing (embed grid admitted toReal v))) = _
  rw [transport_eq, map_smul]
  simp only [meanPair, dot, Stencils.face_sum grid admitted]
  simp_rw [Coordinates.cell_sum grid admitted]
  simp only [pairing_at, advectionNumerator, map_neg, map_sum, sum_div, neg_div]

theorem divergence_of_trace_embed (v : SamplesOver grid R)
    (closed : ∀ p : Point grid, (∑ i : Fin 3, gradient4 v i i p) = 0) :
    MomentumTransport.divergence grid admitted unitSpacing (embed grid admitted toReal v) = 0 := by
  funext cell
  obtain ⟨p, rfl⟩ := (Coordinates.equivalence grid admitted).symm.surjective cell
  change MomentumTransport.divergence grid admitted unitSpacing (embed grid admitted toReal v)
    (cellAt grid admitted p) = 0
  rw [← VortexStretching.trace_eq_divergence]
  simp_rw [gradient_at]
  rw [← sum_div, ← map_sum, closed]
  norm_num

def field (v : Samples grid) : Faces grid → ℝ :=
  embed grid admitted (Int.castRingHom ℝ) v

theorem field_at (v : Samples grid) (i : Fin 3) (p : Point grid) :
    faceValue grid admitted (field grid admitted v) i (cellAt grid admitted p) = (v i p : ℝ) :=
  embed_at grid admitted (Int.castRingHom ℝ) v i p

theorem stretch_eq (v : Samples grid) :
    mean grid admitted unitSpacing (field grid admitted v) =
      ((stretchNumerator v : ℤ) : ℝ) / 64 / (grid.cells.val : ℝ) :=
  stretch_embed_eq grid admitted (Int.castRingHom ℝ) v

theorem advection_eq (v : Samples grid) :
    centeredAdvectionWork grid admitted unitSpacing (field grid admitted v) =
      ((advectionNumerator v : ℤ) : ℝ) / 64 / (grid.cells.val : ℝ) :=
  advection_embed_eq grid admitted (Int.castRingHom ℝ) v

theorem divergence_of_trace (v : Samples grid)
    (closed : ∀ p : Point grid, (∑ i : Fin 3, gradient4 v i i p) = 0) :
    MomentumTransport.divergence grid admitted unitSpacing (field grid admitted v) = 0 :=
  divergence_of_trace_embed grid admitted (Int.castRingHom ℝ) v closed

end

end IntegerStencil

end Navier.Grid3.VortexStretching
