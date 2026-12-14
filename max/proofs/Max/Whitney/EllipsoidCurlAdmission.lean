import Max.Whitney.WorkCurlCondensationComposition
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.Linarith

/-! Exact upper evidence and projection for one ellipsoidal work frame. The
frame's last coordinate carries its center. Source containment is a premise
when the conclusion is used for an original field. -/

namespace Max.EllipsoidCurlAdmission

set_option autoImplicit false

open LinearMap (BilinForm)
open WorkCurlCondensation (StationarySection)

variable {R V W Z S : Type*} [Field R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup Z] [Module R Z] [AddCommGroup S] [Module R S]

/-- Homogeneous pencil for an affine field lift and one ellipsoid constraint. -/
def upperPencil (D : BilinForm R Z) (E : BilinForm R V) (lift : Z × R →ₗ[R] V)
    (budget multiplier : R) : BilinForm R (Z × R) :=
  let parameter := LinearMap.fst R Z R
  let homogeneous := LinearMap.snd R Z R
  multiplier • D.compl₁₂ parameter parameter +
    (budget - multiplier) • (LinearMap.mul R R).compl₁₂ homogeneous homogeneous -
    E.compl₁₂ lift lift

@[simp] theorem upperPencil_apply (D : BilinForm R Z) (E : BilinForm R V)
    (lift : Z × R →ₗ[R] V) (budget multiplier : R) (z : Z) :
    upperPencil D E lift budget multiplier (z, 1) (z, 1) =
      budget - E (lift (z, 1)) (lift (z, 1)) - multiplier * (1 - D z z) := by
  change multiplier * D z z + (budget - multiplier) * (1 * 1) -
    E (lift (z, 1)) (lift (z, 1)) = _
  ring

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- One affine feasibility identity gives full reachability. The checked
pencil supplies a field within budget at every enclosed original work datum. -/
theorem admits_of_upperPencil {D : BilinForm R Z} {E : BilinForm R V}
    {T : V →ₗ[R] W} {frame : Z × R →ₗ[R] W} {lift : Z × R →ₗ[R] V}
    {budget multiplier : R} (work : T.comp lift = frame) (sign : 0 ≤ multiplier)
    (upper : (upperPencil D E lift budget multiplier).IsNonneg)
    {original : W} {z : Z} (inside : D z z ≤ 1) (boundOriginal : frame (z, 1) = original) :
    ∃ v, T v = original ∧ E v v ≤ budget := by
  refine ⟨lift (z, 1), (LinearMap.congr_fun work (z, 1)).trans boundOriginal, ?_⟩
  have pencil := upper.nonneg (z, 1)
  rw [upperPencil_apply] at pencil
  have slack := mul_nonneg sign (sub_nonneg.mpr inside)
  linarith only [pencil, slack]

/-- An attaining parameter activates the ellipsoid when the multiplier
is positive. Its homogeneous coordinates are in the pencil kernel. -/
theorem active_kernel_of_upperPencil {D : BilinForm R Z} {E : BilinForm R V}
    {lift : Z × R →ₗ[R] V} {budget multiplier : R}
    (positive : 0 < multiplier) (upper : (upperPencil D E lift budget multiplier).IsPosSemidef)
    {z : Z} (inside : D z z ≤ 1) (attained : E (lift (z, 1)) (lift (z, 1)) = budget) :
    D z z = 1 ∧ (z, 1) ∈ LinearMap.ker (upperPencil D E lift budget multiplier) := by
  have pencil := upper.isNonneg.nonneg (z, 1)
  rw [upperPencil_apply, attained, sub_self, zero_sub, neg_nonneg] at pencil
  have slack := mul_nonneg positive.le (sub_nonneg.mpr inside)
  have zero := le_antisymm pencil slack
  have active := (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left positive.ne')).symm
  have diagonal : upperPencil D E lift budget multiplier (z, 1) (z, 1) = 0 := by
    simp only [upperPencil_apply, attained, active, sub_self, mul_zero]
  exact ⟨active, ((upperPencil D E lift budget multiplier).apply_apply_same_eq_zero_iff
    upper.isNonneg.nonneg (LinearMap.BilinForm.isSymm_iff.mp upper.isSymm)).mp diagonal⟩

/-- A checked equilibrium frame makes the energy of the affine lift optimal,
including directions invisible to curl or to the work rows. -/
theorem affine_energy_le {E : BilinForm R V} {T : V →ₗ[R] W}
    {frame : Z × R →ₗ[R] W} {lift : Z × R →ₗ[R] V}
    {dual : Z × R →ₗ[R] (W →ₗ[R] R)} (positive : E.IsPosSemidef)
    (work : T.comp lift = frame)
    (equilibrium : ∀ p, E (lift p) = (dual p).comp T)
    {p : Z × R} {v : V} (feasible : T v = frame p) :
    E (lift p) (lift p) ≤ E v v := by
  let k := v - lift p
  have invisible : T k = 0 := by
    change T (v - lift p) = 0
    rw [map_sub, feasible, show T (lift p) = frame p from LinearMap.congr_fun work p, sub_self]
  have cross : E (lift p) k = 0 := by
    rw [equilibrium p, LinearMap.comp_apply, invisible, map_zero]
  have reverse : E k (lift p) = 0 := (positive.isSymm.eq k (lift p)).trans cross
  calc
    E (lift p) (lift p) ≤ E (lift p) (lift p) + E k k :=
      le_add_of_nonneg_right (positive.isNonneg.nonneg k)
    _ = E (lift p + k) (lift p + k) := by
      simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right, cross, reverse,
        add_zero, zero_add]
    _ = E v v := by rw [show lift p + k = v from add_sub_cancel _ _]

/-- Stationarity makes the reduced unit ellipsoid the exact image. -/
theorem image_iff {D : BilinForm R Z} {P : Z →ₗ[R] S}
    (projection : StationarySection D P) (positive : D.IsPosSemidef) (s : S) :
    (∃ z, P z = s ∧ D z z ≤ 1) ↔ projection.reducedForm s s ≤ 1 := by
  constructor
  · rintro ⟨z, maps, inside⟩
    simpa only [maps] using (projection.minimal positive z).trans inside
  · intro inside
    exact ⟨projection.lift s, projection.project s, inside⟩

/-- A projected conclusion can be checked over the exact image. The original
work frame can still depend on directions hidden by this projection. -/
theorem forall_image_iff {D : BilinForm R Z} {P : Z →ₗ[R] S}
    (projection : StationarySection D P) (positive : D.IsPosSemidef) (claim : S → Prop) :
    (∀ z, D z z ≤ 1 → claim (P z)) ↔
      ∀ s, projection.reducedForm s s ≤ 1 → claim s := by
  constructor
  · intro check s inside
    obtain ⟨z, maps, within⟩ := (image_iff projection positive s).mpr inside
    simpa only [maps] using check z within
  · intro check z inside
    exact check (P z) ((image_iff projection positive (P z)).mp ⟨z, rfl, inside⟩)

/-- A joint assembly constraint uses the same parameter before and after
patch elimination, so every field feasibility verdict is preserved. -/
theorem condensed_admits_iff {E : BilinForm R V} {T : V →ₗ[R] S}
    (patches : StationarySection E T) (positive : E.IsPosSemidef) (assemble : S →ₗ[R] W)
    (D : BilinForm R Z) (frame : Z × R →ₗ[R] W) (budget : R) :
    (∀ z, D z z ≤ 1 → ∃ v, assemble (T v) = frame (z, 1) ∧ E v v ≤ budget) ↔
      ∀ z, D z z ≤ 1 → ∃ s, assemble s = frame (z, 1) ∧ patches.reducedForm s s ≤ budget := by
  constructor
  · intro solve z within
    exact (patches.budget_iff positive assemble (frame (z, 1)) budget).mp (solve z within)
  · intro solve z within
    exact (patches.budget_iff positive assemble (frame (z, 1)) budget).mpr (solve z within)

end Max.EllipsoidCurlAdmission

/-- info: 'Max.EllipsoidCurlAdmission.admits_of_upperPencil' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlAdmission.admits_of_upperPencil

/-- info: 'Max.EllipsoidCurlAdmission.active_kernel_of_upperPencil' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlAdmission.active_kernel_of_upperPencil

/-- info: 'Max.EllipsoidCurlAdmission.affine_energy_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlAdmission.affine_energy_le

/-- info: 'Max.EllipsoidCurlAdmission.image_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlAdmission.image_iff

/-- info: 'Max.EllipsoidCurlAdmission.condensed_admits_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlAdmission.condensed_admits_iff
