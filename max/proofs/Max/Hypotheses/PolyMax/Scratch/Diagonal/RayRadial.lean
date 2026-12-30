import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayVolume
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Three bounded planar projections for a radial direction

Drop the three coordinates in cyclic order after normalizing the
displacement from a site. Their signed Jacobians combined against the
corresponding unit components give the exact radial triple product.
No spherical coordinate divides by a possibly zero component.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRadial

open NormedSpace RaySurface RayVolume Set Filter Topology
set_option autoImplicit false
noncomputable section

variable {x p : Space} {f : Plane → Space} {a : Plane}

def drop (k : Fin 3) : Space →L[ℝ] Plane :=
  (EuclideanSpace.proj (k+1)).prod (EuclideanSpace.proj (k+2))

theorem drop_coord (k : Fin 3) (x : Space) : drop k x = (x (k+1),x (k+2)) := rfl

def unit (p x : Space) := normalize (x-p)

def view (p : Space) (k : Fin 3) := drop k ∘ unit p

theorem length (off : x ≠ p) : ‖unit p x‖ = 1 := norm_normalize (sub_ne_zero.mpr off)

theorem component (off : x ≠ p) (k : Fin 3) : |unit p x k| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ k).trans_eq (length off)

theorem smooth (off : x ≠ p) : ContDiffAt ℝ 1 (unit p) x := by
  have d : ContDiffAt ℝ 1 (fun y => y-p) x := contDiffAt_id.sub contDiffAt_const
  have ne := sub_ne_zero.mpr off
  exact ((d.norm ℝ ne).inv (norm_ne_zero_iff.mpr ne)).smul d

theorem regular (off : x ≠ p) (k : Fin 3) : ContDiffAt ℝ 1 (view p k) x :=
  (drop k).contDiff.contDiffAt.comp x (smooth off)

theorem split (u : Space) (L : Plane →L[ℝ] Space) :
    triple u (L fst) (L snd) = ∑ k, u k * ((drop k).comp L).det := by
  simp only [Fin.sum_univ_three,jac,ContinuousLinearMap.comp_apply,drop_coord,triple]
  simp only [zero_add,show (1:Fin 3)+1=2 by decide,show (1:Fin 3)+2=0 by decide,
    show (2:Fin 3)+1=0 by decide,show (2:Fin 3)+2=1 by decide]
  ring

theorem projected (off : f a ≠ p) (hf : ContDiffAt ℝ 1 f a) :
    let L := fderiv ℝ (unit p ∘ f) a
    triple (unit p (f a)) (L fst) (L snd) =
      ∑ k, unit p (f a) k * (fderiv ℝ (view p k ∘ f) a).det := by
  dsimp only
  rw [split]
  refine Finset.sum_congr rfl fun k _ => ?_
  have d := ((smooth off).comp a hf).differentiableAt one_ne_zero
  rw [← ((drop k).hasFDerivAt.comp a d.hasFDerivAt).fderiv]
  rfl

theorem derivative (off : f a ≠ p) (hf : ContDiffAt ℝ 1 f a) (u : Plane) :
    let L := fderiv ℝ (unit p ∘ f) a
    fderiv ℝ f a u = dist (f a) p • L u +
      fderiv ℝ (fun y => ‖f y-p‖) a u • unit p (f a) := by
  let N (y : Plane) := ‖f y-p‖
  have h : (fun y => f y-p) = N • (unit p ∘ f) := by
    funext y
    exact (norm_smul_normalize _).symm
  have left := (hf.differentiableAt one_ne_zero).hasFDerivAt.sub_const p
  have d := ((smooth off).comp a hf).differentiableAt one_ne_zero
  have dN := (((hf.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr off)).differentiableAt
    one_ne_zero).hasFDerivAt
  have right := dN.smul d.hasFDerivAt
  rw [h] at left
  rw [dist_eq_norm]
  exact DFunLike.congr_fun (left.unique right) u

theorem angular (off : f a ≠ p) (hf : ContDiffAt ℝ 1 f a) :
    let D := fderiv ℝ f a
    triple (f a-p) (D fst) (D snd) / dist (f a) p^3 =
      ∑ k, unit p (f a) k * (fderiv ℝ (view p k ∘ f) a).det := by
  rw [← projected off hf]
  dsimp only
  have top : f a-p = dist (f a) p • unit p (f a) := by
    rw [dist_eq_norm,unit,norm_smul_normalize]
  apply (div_eq_iff (pow_ne_zero 3 (dist_ne_zero.mpr off))).mpr
  rw [mul_comm,← RayVolume.scale _ _ _ _ (fderiv ℝ (fun y => ‖f y-p‖) a fst)
    (fderiv ℝ (fun y => ‖f y-p‖) a snd)]
  exact congr (congr (congrArg triple top) (derivative off hf fst)) (derivative off hf snd)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRadial
