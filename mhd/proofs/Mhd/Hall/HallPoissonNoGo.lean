import Mhd.Hall.HallLeafRigidity
import Mhd.Hall.HallLeafBracket
import Mathlib.Analysis.Normed.Operator.Basic

/-! Uniqueness of the native bracket under the flow, Casimir and translation constraints,
and the resulting Jacobi obstruction on the exact, zero-guide face space. -/
namespace Mhd.HallLeafModes
open Mhd.HallAdjoint (hallCross)
open Mhd.NativeHallGuide
open Mhd.HallJacobi (grid action gradient gradient_action nested state)
noncomputable section

private def difference (B A : Tri) : Tri :=
  LinearMap.mk₂ ℝ (fun x u : X ↦ B x u - A x u)
    (by intro x y u; apply LinearMap.ext; intro v
        simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply]; ring)
    (by intro t x u; apply LinearMap.ext; intro v
        simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]; ring)
    (by intro x u v; apply LinearMap.ext; intro w
        simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply]; ring)
    (by intro t x u; apply LinearMap.ext; intro v
        simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]; ring)

private theorem difference_apply (B A : Tri) (x u v : X) :
    difference B A x u v = B x u v - A x u v := rfl

/-- A skew state-linear bracket with the native energy-generated flow and the
native helicity as a Casimir is uniquely determined by translation covariance. -/
theorem native_bracket_unique (B : Tri)
    (skew : ∀ x u v, B x u v + B x v u = 0)
    (flow : ∀ x u, B x u x = native x u x)
    (casimir : ∀ x u, B x u (Q x) = 0)
    (invariant : ∀ g x u v, B (translate g x) (translate g u) (translate g v) = B x u v) :
    B = nativeForm := by
  have hz : difference B nativeForm = 0 := by
    refine correction_zero (difference B nativeForm) ?_ ?_ ?_ ?_
    · intro a b c
      simp only [difference_apply, nativeForm_apply]
      linarith only [skew a b c, native_skew a b c]
    · intro a b
      simp only [difference_apply, nativeForm_apply, flow, sub_self]
    · intro a b
      simp only [difference_apply, nativeForm_apply, casimir, native_casimir_of_current a b
        (current_Q a), sub_self]
    · intro g a b c
      simp only [difference_apply, nativeForm_apply, invariant, native_translate]
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  have eq := congrArg (fun (T : Tri) ↦ T x u v) hz
  simp only [difference_apply, LinearMap.zero_apply] at eq
  exact sub_eq_zero.mp eq


private theorem face_project_action (b v : Faces) :
    face (project (action grid b v)) = action grid b v := by
  change face (project (-curl grid _)) = -curl grid _
  rw [map_neg, map_neg, face_project_curl]

private theorem action_project (b v : Faces) : action grid b (face (project v)) = action grid b v := by
  change -curl grid (scatter grid (fun q ↦ hallCross 1 (gatherEdges grid (current grid (face (project v))) q)
    (gatherEdges grid (pairing grid b) q))) = _
  rw [current_project]
  rfl

private theorem paired_action_project (u b v : Faces) :
    metricPair grid (face (project u)) (action grid b v) = metricPair grid u (action grid b v) := by
  have h := (Mhd.HallJacobi.observables_agree_iff grid (face (project u)) u).mpr (current_project u)
  change metricPair _ _ (-curl grid _) = metricPair _ _ (-curl grid _)
  rw [← map_neg]
  exact h _

private theorem action_of_native_pairing (L : X → X → X)
    (h : ∀ x u v, mass u (L x v) = native x u v) (x v : X) :
    face (L x v) = action grid (face x) (face v) := by
  have hv : L x v = project (action grid (face x) (face v)) := by
    apply sub_eq_zero.mp
    apply mass_faithful face_injective
    intro u
    change massForm u (_ - _) = 0
    rw [map_sub, massForm_apply, massForm_apply, h, native, mass, face_project_action, sub_self]
  rw [hv, face_project_action]

private theorem native_nested (L : X → X → X) (h : ∀ x u v, mass u (L x v) = native x u v)
    (u v w : Faces) : mass (project u) (L (L (project state) (project w)) (project v)) =
      nested grid state u v w := by
  calc
    _ = native (L (project state) (project w)) (project u) (project v) := h _ _ _
    _ = metricPair grid u (action grid (action grid state w) v) := by
      unfold native
      rw [action_of_native_pairing L h, show face (project state) = state from face_project_curl _,
        action_project, action_project, paired_action_project]
    _ = metricPair grid (gradient grid u v) (action grid state w) := (gradient_action _ _ _ _).symm
    _ = nested grid state u v w := (gradient_action _ _ _ _).symm

/-- The trilinear scalar bracket of a state-linear operator in the physical mass pairing. -/
def operatorForm (L : X →L[ℝ] X →L[ℝ] X) : Tri :=
  LinearMap.mk₂ ℝ (fun x u : X ↦ (massForm u).comp (L x).toLinearMap)
    (by intro a b u; apply LinearMap.ext; intro v
        change massForm u (L (a+b) v) = massForm u (L a v) + massForm u (L b v)
        rw [map_add, add_apply, map_add])
    (by intro t a u; apply LinearMap.ext; intro v
        change massForm u (L (t • a) v) = t • massForm u (L a v)
        rw [map_smul, smul_apply, map_smul])
    (by intro a u v; apply LinearMap.ext; intro w
        change massForm (u+v) (L a w) = massForm u (L a w) + massForm v (L a w)
        rw [map_add, LinearMap.add_apply])
    (by intro t a u; apply LinearMap.ext; intro w
        change massForm (t • u) (L a w) = t • massForm u (L a w)
        rw [map_smul, LinearMap.smul_apply])

/-- No translation-covariant, state-linear Poisson tensor on this leaf has both the
given magnetic-energy flow and native quadratic helicity as a Casimir. -/
theorem not_linear_jacobi (L : X →L[ℝ] X →L[ℝ] X)
    (skew : ∀ x u v, mass u (L x v) + mass v (L x u) = 0)
    (flow : ∀ x u, mass u (L x x) = native x u x)
    (casimir : ∀ x u, mass u (L x (Q x)) = 0)
    (invariant : ∀ g x u v, mass (translate g u) (L (translate g x) (translate g v)) =
      mass u (L x v)) : ¬ ∀ x u v w : X,
      mass u (L (L x w) v) + mass v (L (L x u) w) + mass w (L (L x v) u) = 0 := by
  intro jacobi
  have unique := native_bracket_unique (operatorForm L) skew flow casimir invariant
  have agree (x u v : X) : mass u (L x v) = native x u v :=
    congrArg (fun (T : Tri) ↦ T x u v) unique
  let u := Mhd.HallJacobi.xAtOrigin
  let v := Mhd.HallJacobi.zAtOrigin
  let w := Mhd.HallJacobi.zAtYOne
  have eq := jacobi (project state) (project u) (project v) (project w)
  let l : X → X → X := fun x y ↦ L x y
  change mass (project u) (l (l (project state) (project w)) (project v)) +
    mass (project v) (l (l (project state) (project u)) (project w)) +
    mass (project w) (l (l (project state) (project v)) (project u)) = 0 at eq
  rw [native_nested l agree, native_nested l agree, native_nested l agree] at eq
  obtain ⟨a, b, c⟩ := Mhd.HallJacobi.native_jacobi_counterexample
  rw [show nested grid state u v w = 0 from a, show nested grid state v w u = 0 from b,
    show nested grid state w u v = _ from c] at eq
  norm_num at eq
end
end Mhd.HallLeafModes
