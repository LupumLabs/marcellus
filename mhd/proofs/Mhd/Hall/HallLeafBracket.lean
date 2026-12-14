import Mhd.Hall.HallLeafTranslations

/-! Linearity and skew symmetry of the native bracket in exact-face coordinates. -/

namespace Mhd.HallLeafModes

open Mhd.HallAdjoint (dot hallCross)
open Mhd.HallAdjoint.Periodic (pair)
open Mhd.NativeHallGuide
open Mhd.HallJacobi (grid action)

noncomputable section

private theorem metric_symmetric (a b : Faces) : metricPair grid a b = metricPair grid b a := by
  simp [metricPair, pair, dot, mul_comm]

private theorem metric_smul_left (t : ℝ) (a v : Faces) :
    metricPair grid (t • a) v = t • metricPair grid a v := by
  simp [metricPair, pair, dot, mul_assoc, ← mul_add, ← Finset.mul_sum]
  ring

private def metricForm : Faces →ₗ[ℝ] Faces →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (metricPair grid)
    (by intro a b v; simp [metricPair, pair, dot, add_mul, Finset.sum_add_distrib]; ring)
    metric_smul_left
    (by intro a u v; simp [metricPair, pair, dot, mul_add, Finset.sum_add_distrib]; ring)
    (by intro t a v
        rw [metric_symmetric a (t • v), metric_smul_left, metric_symmetric v a])

@[simp] private theorem metricForm_apply (a b : Faces) :
    metricForm a b = metricPair grid a b := rfl

/-- The exact-face mass pairing as a bilinear form in the phase coordinates. -/
def massForm : X →ₗ[ℝ] X →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ mass
    (by intro a b v; change metricForm (face (a + b)) (face v) =
        metricForm (face a) (face v) + metricForm (face b) (face v);
        simp only [map_add, LinearMap.add_apply])
    (by intro t a v; change metricForm (face (t • a)) (face v) = t • metricForm (face a) (face v);
        simp only [map_smul, LinearMap.smul_apply])
    (by intro a u v; change metricForm (face a) (face (u + v)) =
        metricForm (face a) (face u) + metricForm (face a) (face v); simp only [map_add])
    (by intro t a v; change metricForm (face a) (face (t • v)) = t • metricForm (face a) (face v);
        simp only [map_smul])

@[simp] theorem massForm_apply (x y : X) : massForm x y = mass x y := rfl

theorem mass_symmetric (x y : X) : mass x y = mass y x := by
  exact metric_symmetric (face x) (face y)

theorem mass_faithful (injective : Function.Injective face) (x : X)
    (h : ∀ u, mass u x = 0) : x = 0 := by
  apply injective
  rw [map_zero]
  have sum_zero : (∑ q, dot (face x q) (face x q)) = 0 := by
    have hpair := h x
    change grid.volume * (∑ q, dot (face x q) (face x q)) = 0 at hpair
    exact (mul_eq_zero.mp hpair).resolve_left grid.volume_pos.ne'
  have row_nonneg (q : Mhd.HallJacobi.Site) : 0 ≤ dot (face x q) (face x q) := by
    dsimp [dot]
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  funext q
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ row_nonneg q)).mp sum_zero q (by simp)
  rcases hq : face x q with ⟨a, b, c⟩
  rw [hq] at hz
  dsimp [dot] at hz
  have ha : a * a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
  have hb : b * b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
  have hc : c * c = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
  simp [show a = 0 by simpa using ha, show b = 0 by simpa using hb, show c = 0 by simpa using hc]

private def crossForm : Faces →ₗ[ℝ] Faces →ₗ[ℝ] Faces :=
  LinearMap.mk₂ ℝ (fun a b q ↦ hallCross 1 (a q) (b q))
    (by intro x y z; funext q; simp [hallCross, add_mul, sub_eq_add_neg]; abel_nf; simp)
    (by intro t x z; funext q; simp [hallCross, mul_assoc, mul_sub])
    (by intro x y z; funext q; simp [hallCross, mul_add, sub_eq_add_neg]; abel_nf; simp)
    (by intro t x z; funext q; simp [hallCross, mul_left_comm, mul_sub])

@[simp] private theorem crossForm_apply (a b : Faces) (q : Mhd.HallJacobi.Site) :
    crossForm a b q = hallCross 1 (a q) (b q) := rfl

private abbrev U (a : Faces) := gatherEdges grid (current grid a)
private abbrev V (a : Faces) := gatherEdges grid (pairing grid a)

private theorem action_eq (a v : Faces) :
    action grid a v = -curl grid (scatter grid (crossForm (U v) (V a))) := rfl

private def actionForm : Faces →ₗ[ℝ] Faces →ₗ[ℝ] Faces :=
  LinearMap.mk₂ ℝ (action grid)
    (by intro a b v; simp only [action_eq, V, map_add, neg_add])
    (by intro t a v; simp only [action_eq, V, map_smul, smul_neg])
    (by intro a u v; simp only [action_eq, U, map_add, LinearMap.add_apply, neg_add])
    (by intro t a v; simp only [action_eq, U, map_smul, LinearMap.smul_apply, smul_neg])

/-- Evaluation of the native bracket on three exact-face coordinate vectors. -/
def native (x u v : X) : ℝ := metricPair grid (face u) (action grid (face x) (face v))

private def scalarLast (x u : X) : X →ₗ[ℝ] ℝ :=
  ((metricForm (face u)).comp (actionForm (face x))).comp face

def nativeForm : X →ₗ[ℝ] X →ₗ[ℝ] X →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ scalarLast
    (by intro a b v; apply LinearMap.ext; intro w; simp only [scalarLast, LinearMap.comp_apply, map_add,
        LinearMap.add_apply])
    (by intro t a v; apply LinearMap.ext; intro w
        simp only [scalarLast, LinearMap.comp_apply, map_smul, LinearMap.smul_apply])
    (by intro a u v; apply LinearMap.ext; intro w; simp only [scalarLast, LinearMap.comp_apply, map_add,
        LinearMap.add_apply])
    (by intro t a v; apply LinearMap.ext; intro w
        simp only [scalarLast, LinearMap.comp_apply, map_smul, LinearMap.smul_apply])

@[simp] theorem nativeForm_apply (x u v : X) : nativeForm x u v = native x u v := rfl

private theorem native_work (x u v : X) :
    native x u v = -metricPair grid (U (face u)) (crossForm (U (face v)) (V (face x))) := by
  unfold native
  rw [action_eq]
  change metricForm (face u) (-curl grid (scatter grid _)) = _
  rw [map_neg, metricForm_apply, curl_adjoint, scatter_adjoint]

theorem native_skew (x u v : X) : native x u v + native x v u = 0 := by
  rw [native_work, native_work]
  have row (q : Mhd.HallJacobi.Site) :
      dot (U (face u) q) (crossForm (U (face v)) (V (face x)) q) =
        -dot (U (face v) q) (crossForm (U (face u)) (V (face x)) q) := by
    simp only [crossForm_apply, dot, hallCross]
    ring
  simp only [metricPair, pair, row, Finset.sum_neg_distrib]
  ring

theorem native_casimir_of_current (x u : X)
    (h : current grid (face (Q x)) = pairing grid (face x)) : native x u (Q x) = 0 := by
  rw [native_work]
  have same : U (face (Q x)) = V (face x) := congrArg (gatherEdges grid) h
  rw [same]
  have hz : crossForm (V (face x)) (V (face x)) = 0 := by
    funext q
    simp [hallCross, mul_comm]
  rw [hz, ← metricForm_apply, map_zero, neg_zero]

theorem native_flow_hom (t : ℝ) (x u : X) : native (t • x) u (t • x) = t ^ 2 * native x u x := by
  simp only [← nativeForm_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem native_translate (g : Shift) (x u v : X) :
    native (translate g x) (translate g u) (translate g v) = native x u v := by
  simp only [native, face_translate, shift_action, shift_metric]

end

end Mhd.HallLeafModes
