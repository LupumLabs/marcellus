import Navier.Semantics.FreeSurfaceExposureMomentsWindow
import Navier.FreeSurfaceResponse.CatalogueObservation.Spectral

/-! The retained and omitted `directionSlope` of the three-mode catalogue
are the `field` of the masked index sets; their four raw window moments are finite sums over mode
pairs of mask-free entries. -/

namespace Navier.Semantics.FreeSurfaceExposureMoments

open MeasureTheory Set FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
  FreeSurfaceFiniteFootprint
open scoped BigOperators

set_option autoImplicit false

noncomputable section

section Spectral

open Navier.FreeSurfaceResponse

/-- Catalogue wavevectors. -/
def κ (i : Fin 3) : Wavevector := (responseBand.frequency i).wavevector

def retained (mask : CatalogueObservation.Mask) : Finset (Fin 3) :=
  Finset.univ.filter fun i => mask i = true

def dropped (mask : CatalogueObservation.Mask) : Finset (Fin 3) :=
  Finset.univ.filter fun i => mask i = false

theorem slope_zero (k : Wavevector) (d x : Horizontal) :
    FreeSurfaceHorizontalRealization.slope k 0 d x = 0 := by
  simp [FreeSurfaceHorizontalRealization.slope]

theorem phases_retain (mask : CatalogueObservation.Mask) (a : CatalogueObservation.Coefficients)
    (i : Fin 3) :
    CatalogueObservation.phases (CatalogueObservation.retain mask a) i =
      if mask i = true then CatalogueObservation.phases a i else 0 := by
  ext j
  by_cases h : mask i = true <;>
    simp [CatalogueObservation.phases, CatalogueObservation.retain, h]

theorem phases_omitted (mask : CatalogueObservation.Mask) (a : CatalogueObservation.Coefficients)
    (i : Fin 3) :
    CatalogueObservation.phases (CatalogueObservation.omitted mask a) i =
      if mask i = false then CatalogueObservation.phases a i else 0 := by
  ext j
  by_cases h : mask i = false <;>
    simp [CatalogueObservation.phases, CatalogueObservation.omitted, h]

theorem directionSlope_retain (k0 : ℝ) (mask : CatalogueObservation.Mask)
    (a : CatalogueObservation.Coefficients) (d x : Horizontal) :
    CatalogueObservation.directionSlope k0 (CatalogueObservation.retain mask a) d x =
      k0 * field κ (CatalogueObservation.phases a) d (retained mask) x := by
  simp only [CatalogueObservation.directionSlope, bandSlope, field, retained, phases_retain]
  rw [Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · exact slope_zero _ _ _

theorem directionSlope_omitted (k0 : ℝ) (mask : CatalogueObservation.Mask)
    (a : CatalogueObservation.Coefficients) (d x : Horizontal) :
    CatalogueObservation.directionSlope k0 (CatalogueObservation.omitted mask a) d x =
      k0 * field κ (CatalogueObservation.phases a) d (dropped mask) x := by
  simp only [CatalogueObservation.directionSlope, bandSlope, field, dropped, phases_omitted]
  rw [Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · exact slope_zero _ _ _

/-- (b) The four raw moments on a centred rectangle, with `r` the retained and `s` the omitted
`directionSlope`. The mask selects the index sets; `pairMoment` and the centre slopes are
mask-free. -/
theorem raw_moments (c w : Horizontal) (hw : ∀ i, 0 < w i) (k0 : ℝ)
    (mask : CatalogueObservation.Mask) (a : CatalogueObservation.Coefficients) (d : Horizontal) :
    let R := centred c w hw
    let p := CatalogueObservation.phases a
    let r := CatalogueObservation.directionSlope k0 (CatalogueObservation.retain mask a) d
    let s := CatalogueObservation.directionSlope k0 (CatalogueObservation.omitted mask a) d
    R.mean r = k0 * ∑ i ∈ retained mask, windowFactor (κ i) w * slope (κ i) (p i) d c ∧
      R.mean s = k0 * ∑ i ∈ dropped mask, windowFactor (κ i) w * slope (κ i) (p i) d c ∧
      R.mean (fun x => r x * s x) = k0 ^ 2 * ∑ i ∈ retained mask, ∑ j ∈ dropped mask,
        pairMoment c w (κ i) (κ j) (p i) (p j) d ∧
      R.mean (fun x => s x ^ 2) = k0 ^ 2 * ∑ i ∈ dropped mask, ∑ j ∈ dropped mask,
        pairMoment c w (κ i) (κ j) (p i) (p j) d := by
  intro R p r s
  have hr : r = k0 • field κ p d (retained mask) := by
    funext x
    exact directionSlope_retain k0 mask a d x
  have hs : s = k0 • field κ p d (dropped mask) := by
    funext x
    exact directionSlope_omitted k0 mask a d x
  have hrs : (fun x => r x * s x) = (k0 ^ 2) • fun x =>
      field κ p d (retained mask) x * field κ p d (dropped mask) x := by
    funext x
    simp only [hr, hs, Pi.smul_apply, smul_eq_mul]
    ring
  have hss : (fun x => s x ^ 2) = (k0 ^ 2) • fun x =>
      field κ p d (dropped mask) x * field κ p d (dropped mask) x := by
    funext x
    simp only [hs, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hr, R.mean_smul, mean_field_centred]
  · rw [hs, R.mean_smul, mean_field_centred]
  · rw [hrs, R.mean_smul, mean_field_mul_centred]
  · rw [hss, R.mean_smul, mean_field_mul_centred]

/-- `E[r^2]` on a centred rectangle, for the retained-variance bound. -/
theorem retained_square (c w : Horizontal) (hw : ∀ i, 0 < w i) (k0 : ℝ)
    (mask : CatalogueObservation.Mask) (a : CatalogueObservation.Coefficients) (d : Horizontal) :
    (centred c w hw).mean (fun x =>
        CatalogueObservation.directionSlope k0 (CatalogueObservation.retain mask a) d x ^ 2) =
      k0 ^ 2 * ∑ i ∈ retained mask, ∑ j ∈ retained mask,
        pairMoment c w (κ i) (κ j) (CatalogueObservation.phases a i)
          (CatalogueObservation.phases a j) d := by
  have e : (fun x =>
      CatalogueObservation.directionSlope k0 (CatalogueObservation.retain mask a) d x ^ 2) =
      (k0 ^ 2) • fun x => field κ (CatalogueObservation.phases a) d (retained mask) x *
        field κ (CatalogueObservation.phases a) d (retained mask) x := by
    funext x
    simp only [directionSlope_retain, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, Rectangle.mean_smul, mean_field_mul_centred]

end Spectral

end
end Navier.Semantics.FreeSurfaceExposureMoments

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.slope_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.slope_zero

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.phases_retain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.phases_retain

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.phases_omitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.phases_omitted

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.directionSlope_retain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.directionSlope_retain

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.directionSlope_omitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.directionSlope_omitted

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.raw_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.raw_moments

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.retained_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.retained_square
