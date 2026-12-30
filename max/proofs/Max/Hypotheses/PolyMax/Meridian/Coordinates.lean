import Max.Hypotheses.PolyMax.Meridian.Basic
import Max.Hypotheses.PolyMax.Splitting.Coulomb

/-! # Coordinates in a meridian plane

The transverse component is the signed radial coordinate times the
total inverse-cube weight. Dividing out the coordinate retains a
smooth two-equation system even on the axis.
-/

namespace Max.Hypotheses.PolyMax.Meridian

open Electrostatics Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a q : Fin n → ℝ} {x : ℝ × ℝ}

def includePlane : (ℝ × ℝ) →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap {
    toFun := plane
    map_add' := by
      intro u v
      ext i
      fin_cases i <;> simp [plane]
    map_smul' := by
      intro r u
      ext i
      fin_cases i <;> simp [plane]
  }

def project : Space →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)

@[simp] theorem includePlane_apply (x : ℝ × ℝ) : includePlane x = plane x := rfl
@[simp] theorem project_apply (u : Space) : project u = (u 0,u 1) := rfl
@[simp] theorem project_plane (x : ℝ × ℝ) : project (plane x) = x := rfl

theorem injective_plane : Function.Injective plane :=
  Function.LeftInverse.injective (g := project) project_plane

theorem injective_axis : Function.Injective axis :=
  Function.LeftInverse.injective (g := fun u : Space => u 0) (fun _ => rfl)

def total (a q : Fin n → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑ i, weight (axis ∘ a) q (plane x) i

def system (a q : Fin n → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((force a q x).1, total a q x)

theorem force_first (a q : Fin n → ℝ) (x : ℝ × ℝ) :
    (force a q x).1 = ∑ i, weight (axis ∘ a) q (plane x) i * (x.1 - a i) := by
  simp [force, field, plane, axis]

theorem force_second (a q : Fin n → ℝ) (x : ℝ × ℝ) :
    (force a q x).2 = total a q x * x.2 := by
  simp [force, field, plane, axis, total, sum_mul]

theorem field_normal (a q : Fin n → ℝ) (x : ℝ × ℝ) :
    field (axis ∘ a) q (plane x) 2 = 0 := by
  simp [field, axis, plane]

theorem equilibrium_iff :
    Equilibrium (axis ∘ a) q (plane x) ↔ (∀ i, plane x ≠ axis (a i)) ∧ force a q x = 0 := by
  apply and_congr_right
  intro _
  constructor
  · intro h
    simp [force, h]
  · intro h
    ext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
    · exact field_normal a q x

theorem system_smooth {z : (Fin n → ℝ) × ℝ × ℝ} (away : ∀ i, plane z.2 ≠ axis (a i)) :
    ContDiffAt ℝ 1 (fun y : (Fin n → ℝ) × ℝ × ℝ => system a y.1 y.2) z := by
  have s (i : Fin n) : ContDiffAt ℝ 1
      (fun y : (Fin n → ℝ) × ℝ × ℝ => weight (axis ∘ a) y.1 (plane y.2) i) z :=
    ((contDiff_apply ℝ ℝ i).contDiffAt.comp z contDiffAt_fst).div
      (((includePlane.contDiff.contDiffAt.comp z contDiffAt_snd).dist ℝ contDiffAt_const
        (away i)).pow 3) (pow_ne_zero 3 (dist_ne_zero.mpr (away i)))
  simp only [system, force_first, total]
  exact (ContDiffAt.sum fun i _ => (s i).mul
    ((contDiffAt_fst.comp z contDiffAt_snd).sub contDiffAt_const)).prodMk
    (ContDiffAt.sum fun i _ => s i)

end
end Max.Hypotheses.PolyMax.Meridian
