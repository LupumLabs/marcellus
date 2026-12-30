import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayIntegral
import Mathlib.LinearAlgebra.Basis.Fin

/-! # The directional Jacobian as a scalar triple product

For the positive first-coordinate chart, the Jacobian is the triple
product of the field and its two derivatives divided by the cube of
the first coordinate. In particular both input and output projections
remain present. The identity below keeps orientation until integration.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayVolume

open Electrostatics RaySurface RayAtlas RayAngle RayIntegral
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a : Plane} {f : Plane → Space}

def triple (u v w : Space) :=
  u 0 * (v 1*w 2 - v 2*w 1) + u 1 * (v 2*w 0 - v 0*w 2) + u 2 * (v 0*w 1 - v 1*w 0)

def normal (v w : Space) : Space →ₗ[ℝ] ℝ where
  toFun u := triple u v w
  map_add' := by intro x y; simp [triple]; ring
  map_smul' := by intro r x; simp [triple]; ring

theorem scale (u v w : Space) (r b c : ℝ) :
    triple (r • u) (r • v + b • u) (r • w + c • u) = r^3 * triple u v w := by
  simp only [triple,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
  ring

def fst : Plane := (1,0)
def snd : Plane := (0,1)

theorem jac (L : Plane →L[ℝ] Plane) :
    L.det = (L fst).1 * (L snd).2 - (L snd).1 * (L fst).2 := by
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Module.Basis.coe_finTwoProd_repr,fst,snd]

theorem affine (x u v : Plane) :
    triple (dir x) (lift u) (lift v) = u.1*v.2-v.1*u.2 := by
  simp [triple,dir,lift,mul_comm]

theorem directional (h : f a ∈ Domain p q) (hf : ContDiffAt ℝ 1 f a) :
    let J := fderiv ℝ (field p q) (f a)
    let D := fderiv ℝ f a
    let y := field p q (f a)
    triple y (J (D fst)) (J (D snd)) =
      (y 0)^3 * (fderiv ℝ (bearing p q ∘ f) a).det := by
  let y := field p q (f a)
  let D := fderiv ℝ f a
  let J := fderiv ℝ (field p q) (f a)
  let H := fderiv ℝ (plot p q f) a
  let d := dir (plot p q f a)
  have eq (u) : J (D u) = y 0 • lift (H u) + J (D u) 0 • d := derivative h hf u
  have top : y = y 0 • d := recover h.2.ne'
  change triple y (J (D fst)) (J (D snd)) = (y 0)^3 * H.det
  calc
    _ = triple (y 0 • d) (y 0 • lift (H fst) + J (D fst) 0 • d)
        (y 0 • lift (H snd) + J (D snd) 0 • d) := by
      exact congr (congr (congrArg triple top) (eq fst)) (eq snd)
    _ = _ := by rw [scale,affine,jac]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayVolume
