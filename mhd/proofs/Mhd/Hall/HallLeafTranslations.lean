import Mhd.Hall.HallLeafBasis

/-! The two real phases in each wave direction carry actual native spatial translations. -/
namespace Mhd.HallLeafModes
open Mhd.HallAdjoint (dot hallCross)
open Mhd.HallAdjoint.Periodic (Field pair)
open Mhd.NativeHallGuide
open Mhd.HallJacobi (Site grid action)
noncomputable section

private def imageZ (g : Shift) (i : I) (r : Row) : ℤ :=
  let a := faceZ (i.1,i.2.1,0) r
  let b := faceZ (i.1,i.2.1,1) r
  match wave i.1 g with
  | 0 => faceZ i r
  | 1 => if i.2.2 = 0 then -a-b else a
  | _ => if i.2.2 = 0 then b else -a-b

set_option maxRecDepth 12000 in
private theorem image_check (g : Shift) (i : I) (r : Row) :
    imageZ g i r = faceZ i (offset g r.1,r.2) := by decide +revert +kernel

private theorem image_realize (g : Shift) (i : I) : face (phaseImage g i) = realize (imageZ g i) := by
  funext q
  generalize hs : wave i.1 g = s
  fin_cases s <;> by_cases h : i.2.2 = 0 <;>
    simp [phaseImage, imageZ, hs, h, face, realize, unpack, map_neg, map_sub]

theorem face_translate (g : Shift) (x : X) : face (translate g x) = shift g (face x) := by
  have eq : face.comp (translate g) = (shift g).comp face := by
    apply coordinate_ext
    intro i
    simp only [LinearMap.comp_apply, translate, columns_single, image_realize]
    rw [show face (single i) = realize (faceZ i) from columns_single _ i]
    funext q
    simp [realize, unpack, shift, image_check]
  exact LinearMap.congr_fun eq x

private theorem commutations (g : Shift) (q : Site) :
    offset g (grid.wraps.x q) = grid.wraps.x (offset g q) ∧
    offset g (grid.wraps.y q) = grid.wraps.y (offset g q) ∧
    offset g (grid.wraps.z q) = grid.wraps.z (offset g q) ∧
    offset g (grid.wraps.x.symm q) = grid.wraps.x.symm (offset g q) ∧
    offset g (grid.wraps.y.symm q) = grid.wraps.y.symm (offset g q) ∧
    offset g (grid.wraps.z.symm q) = grid.wraps.z.symm (offset g q) := by decide +revert +kernel

private theorem shift_ops (g : Shift) (b : Faces) :
    curl grid (shift g b) = shift g (curl grid b) ∧
    current grid (shift g b) = shift g (current grid b) ∧
    gatherEdges grid (shift g b) = shift g (gatherEdges grid b) ∧
    gatherFaces grid (shift g b) = shift g (gatherFaces grid b) ∧
    scatter grid (shift g b) = shift g (scatter grid b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals funext q
  all_goals simp [curl, current, gatherEdges, gatherFaces, scatter, Field.x, Field.y, Field.z,
    Field.ofComponents, Module.End.mul_apply, shift,
    (commutations g _).1, (commutations g _).2.1, (commutations g _).2.2.1,
    (commutations g _).2.2.2.1, (commutations g _).2.2.2.2.1, (commutations g _).2.2.2.2.2]

theorem shift_action (g : Shift) (b v : Faces) :
    action grid (shift g b) (shift g v) = shift g (action grid b v) := by
  let cross (a c : Faces) : Faces := fun q ↦ hallCross 1 (a q) (c q)
  have cross_shift (a c : Faces) : cross (shift g a) (shift g c) = shift g (cross a c) := rfl
  change -curl grid (scatter grid (cross (gatherEdges grid (current grid (shift g v)))
    (gatherEdges grid (scatter grid (gatherFaces grid (shift g b)))))) =
    shift g (-curl grid (scatter grid (cross (gatherEdges grid (current grid v))
      (gatherEdges grid (scatter grid (gatherFaces grid b))))))
  simp only [(shift_ops g _).2.1, (shift_ops g _).2.2.1, (shift_ops g _).2.2.2.1,
    (shift_ops g _).2.2.2.2, (shift_ops g _).1, cross_shift, map_neg]

private def perm (g : Shift) : Equiv.Perm Site where
  toFun := offset g
  invFun q := (q.1-g.1, q.2.1-g.2, q.2.2)
  left_inv q := by simp [offset]
  right_inv q := by simp [offset]

theorem shift_metric (g : Shift) (a b : Faces) :
    metricPair grid (shift g a) (shift g b) = metricPair grid a b := by
  unfold metricPair pair
  congr 1
  exact Equiv.sum_comp (perm g) (fun q ↦ dot (a q) (b q))
end
end Mhd.HallLeafModes
