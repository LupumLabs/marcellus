import Navier.XPatchPressureLaplacianCapture.Stencil
import Navier.PeriodicPatchTractionSource.Term
import Navier.Grid3.XPatchPressure

open Aeneas Aeneas.Std Result
open NavierStokes3DyadicProductCapture
  (NormalizedEndpoints Contains multiply_enclosure_outward sum_enclosure_outward subtract_root_outward)
open NavierStokes3DyadicShiftCapture (value negate_encloses negate_preserves_normalization)
open NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.dyadic (Enclosure)
open Navier.PeriodicPatchTractionSource.Term (corners_lower corners_upper)

namespace Navier.XPatchPressureScanCapture

set_option autoImplicit false
set_option warningAsError true

abbrev Enclosure := NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.dyadic.Enclosure

def ContainsReal (x : Enclosure) (z : ℝ) : Prop :=
  (value x.lo : ℝ) ≤ z ∧ z ≤ (value x.hi : ℝ)

def RepresentsReal (x : Enclosure) (z : ℝ) : Prop :=
  NormalizedEndpoints x ∧ ContainsReal x z

def SumUpper (x : Enclosure) (total : ℝ) : Prop :=
  NormalizedEndpoints x ∧ value x.lo ≤ value x.hi ∧ total ≤ (value x.hi : ℝ)

theorem contains_cast {x : Enclosure} {q : ℚ} (inside : Contains x q) : ContainsReal x (q : ℝ) :=
  ⟨by exact_mod_cast inside.1, by exact_mod_cast inside.2⟩

theorem represents_cast {x : Enclosure} {q : ℚ}
    (represented : Navier.XPatchPressureLaplacianCapture.Represents x q) : RepresentsReal x (q : ℝ) :=
  ⟨represented.1, contains_cast represented.2⟩

theorem ordered_of_contains {x : Enclosure} {r : ℝ} (inside : ContainsReal x r) :
    value x.lo ≤ value x.hi := by
  exact_mod_cast le_trans inside.1 inside.2

private theorem contains_lower {x : Enclosure} (ordered : value x.lo ≤ value x.hi) :
    Contains x (value x.lo) := ⟨le_rfl, ordered⟩

private theorem contains_upper {x : Enclosure} (ordered : value x.lo ≤ value x.hi) :
    Contains x (value x.hi) := ⟨ordered, le_rfl⟩

/-- Extend the captured rational multiplication theorem to real inputs using
its exact four endpoint products. -/
theorem multiply_real {x y out : Enclosure} {r s : ℝ} (xr : RepresentsReal x r)
    (ys : RepresentsReal y s)
    (called : NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.dyadic.Enclosure.multiply x y =
      ok (.Ok out)) : RepresentsReal out (r * s) := by
  have xo := ordered_of_contains xr.2
  have yo := ordered_of_contains ys.2
  have ac := multiply_enclosure_outward xr.1 ys.1 (contains_lower xo) (contains_lower yo) called
  have ad := multiply_enclosure_outward xr.1 ys.1 (contains_lower xo) (contains_upper yo) called
  have bc := multiply_enclosure_outward xr.1 ys.1 (contains_upper xo) (contains_lower yo) called
  have bd := multiply_enclosure_outward xr.1 ys.1 (contains_upper xo) (contains_upper yo) called
  have ca := contains_cast ac.2
  have da := contains_cast ad.2
  have cb := contains_cast bc.2
  have db := contains_cast bd.2
  simp only [ContainsReal, Rat.cast_mul] at ca da cb db
  exact ⟨ac.1, corners_lower _ _ _ _ _ _ _ xr.2.1 xr.2.2 ys.2.1 ys.2.2 ca.1 da.1 cb.1 db.1,
    corners_upper _ _ _ _ _ _ _ xr.2.1 xr.2.2 ys.2.1 ys.2.2 ca.2 da.2 cb.2 db.2⟩

theorem subtract_real {x y out : Enclosure} {r s : ℝ} (xr : RepresentsReal x r)
    (ys : RepresentsReal y s)
    (called : NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.dyadic.Enclosure.subtract x y =
      ok (.Ok out)) : RepresentsReal out (r - s) := by
  have xo := ordered_of_contains xr.2
  have yo := ordered_of_contains ys.2
  have lower := subtract_root_outward xr.1 ys.1 (contains_lower xo) (contains_upper yo) called
  have upper := subtract_root_outward xr.1 ys.1 (contains_upper xo) (contains_lower yo) called
  have loCast := contains_cast lower.2
  have hiCast := contains_cast upper.2
  simp only [ContainsReal, Rat.cast_sub] at loCast hiCast
  exact ⟨lower.1, loCast.1.trans (sub_le_sub xr.2.1 ys.2.2),
    (sub_le_sub xr.2.2 ys.2.1).trans hiCast.2⟩

theorem negate_real {x out : Enclosure} {r : ℝ} (xr : RepresentsReal x r)
    (called : NavierStokes3DyadicShiftCapture.cartesian.stokes3.certificate.dyadic.capture_roots.negate_enclosure x =
      ok out) : RepresentsReal out (-r) := by
  have xo := ordered_of_contains xr.2
  obtain ⟨low, lowCall, lo, _⟩ :=
    negate_encloses x xr.1.1 xr.1.2 (contains_upper xo).1 (contains_upper xo).2
  obtain ⟨high, highCall, _, hi⟩ :=
    negate_encloses x xr.1.1 xr.1.2 (contains_lower xo).1 (contains_lower xo).2
  have lowSame : low = out := Result.ok.inj (lowCall.symm.trans called)
  have highSame : high = out := Result.ok.inj (highCall.symm.trans called)
  subst low high
  have loCast : (value out.lo : ℝ) ≤ -(value x.hi : ℝ) := by exact_mod_cast lo
  have hiCast : -(value x.lo : ℝ) ≤ (value out.hi : ℝ) := by exact_mod_cast hi
  exact ⟨negate_preserves_normalization called xr.1.1 xr.1.2,
    loCast.trans (neg_le_neg xr.2.2), (neg_le_neg xr.2.1).trans hiCast⟩

/-- The square totals carry a normalized upper bound through each emitted sum. -/
theorem sum_upper {x y out : Enclosure} {r s : ℝ} (xr : SumUpper x r) (ys : SumUpper y s)
    (called : NavierXPatchPressureLaplacianCapture.cartesian.stokes3.certificate.dyadic.Enclosure.sum x y =
      ok (.Ok out)) : SumUpper out (r + s) := by
  have closed := sum_enclosure_outward xr.1 ys.1 (contains_upper xr.2.1) (contains_upper ys.2.1) called
  have outOrder := le_trans closed.2.1 closed.2.2
  have hiCast := contains_cast closed.2
  simp only [ContainsReal, Rat.cast_add] at hiCast
  exact ⟨closed.1, outOrder, (add_le_add xr.2.2 ys.2.2).trans hiCast.2⟩

open Navier.Grid3
open Navier.Grid3.FaceTable (Cells)
open NavierGrid3Source.cartesian.grid3.layout (Layout3)
open Navier.Semantics.PressureBounds (centered mean)

theorem centered_weight {grid : Layout3} (admitted : AdmittedIntegerLayout grid)
    (words : XPatchPressure.Words) (cell : Cells grid) :
    centered (XPatchPressure.signedRow admitted words) cell =
      -XPatchPressure.orientation words * XPatchPressure.lengthProduct words *
        (let xyz := Coordinates.decode grid admitted cell
         XPatchPressure.point (nx grid) words.plane.value xyz.1 *
         XPatchPressure.integral (ny grid) words.startY.value words.spanY.value xyz.2.1 *
         XPatchPressure.integral (nz grid) words.startZ.value words.spanZ.value xyz.2.2 -
           words.spanY.value * words.spanZ.value / grid.cells.val) := by
  have total :
      (∑ i, XPatchPressure.signedRow admitted words i) =
        -XPatchPressure.orientation words * XPatchPressure.area words := by
    simp only [XPatchPressure.signedRow, ← Finset.mul_sum, XPatchPressure.rawWeight_sum]
  unfold centered mean
  rw [total]
  simp only [XPatchPressure.signedRow, XPatchPressure.rawWeight, XPatchPressure.area]
  ring

end Navier.XPatchPressureScanCapture

/-- info: 'Navier.XPatchPressureScanCapture.multiply_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureScanCapture.multiply_real

/-- info: 'Navier.XPatchPressureScanCapture.centered_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureScanCapture.centered_weight
