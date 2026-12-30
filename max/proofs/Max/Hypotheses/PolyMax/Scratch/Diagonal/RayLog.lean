import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCoordinate
import Max.Hypotheses.PolyMax.Conditioned.WeakSite.Kernel

/-! # Removing a common scale before taking the direction

For each source, write a displacement as a radial change plus the
differentials of three bounded scalar readings. The radial part scales
the point field by minus twice its logarithmic change. A fourth reading
per site compares that change to the change at the reference site.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLog

open RayAdjugate RayRatio RayCoordinate Conditioned.WeakSite Finset
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  (C : Frame p q x) (i : Fin n)

def rate (v : Space) := v (C.k i) / coord p x C.k i

def ds (h : Fin 3) := fderiv ℝ (read (table p q (side C i h))) x
def dt := fderiv ℝ (read (table p q (link C i))) x

theorem side_rate (live : q i ≠ 0) (h : Fin 3) (v : Space) :
    coord p x C.k i * ds C i h v = v h - rate C i v * (x-p i) h := by
  have e := differential (side_ok C i live h).1 v
  rw [side_eq C i live] at e
  change coord p x C.k i * ds C i h v =
    RayCoordinate.scale q i i * v h - (x-p i) h / coord p x C.k i * v (C.k i) at e
  rw [e,self_scale i live,rate]
  ring

theorem link_rate (live : ∀ j, q j ≠ 0) (v : Space) :
    dt C i v = ratio C i * (rate C C.a v - rate C i v) := by
  have e := differential (link_ok C i live).1 v
  change coord p x C.k i * dt C i v =
    RayCoordinate.scale q C.a i * v (C.k C.a) - ratio C i * v (C.k i) at e
  apply mul_left_cancel₀ (C.nz i)
  rw [e,rate,rate]
  have z := C.nz i
  have a := C.nz C.a
  let r := RayCoordinate.scale q C.a i * coord p x C.k C.a / coord p x C.k i
  rw [show ratio C i = r from rfl]
  unfold r
  field_simp

theorem recover (live : q i ≠ 0) (v : Space) :
    ∑ h, ds C i h v • (coord p x C.k i • basis h) =
      v - rate C i v • (x-p i) := by
  simp_rw [smul_smul,mul_comm (ds C i _ v),side_rate C i live]
  ext h
  simp [basis,Pi.single_apply]

theorem euler (b : ℝ) (w : Space) : derivative b w w = (-2:ℝ) • source b w := by
  by_cases z : w = 0
  · simp [z,source]
  have pos := norm_pos_iff.mpr z
  rw [derivative_apply,real_inner_self_eq_norm_sq,← sub_smul,source,smul_smul]
  congr 1
  field_simp
  ring

def vector (h : Fin 3) :=
  derivative (q i) (x-p i) (coord p x C.k i • basis h)

def weight := (2 / ratio C i) • source (q i) (x-p i)

theorem site (live : ∀ j, q j ≠ 0) (v : Space) :
    derivative (q i) (x-p i) v + (2 * rate C C.a v) • source (q i) (x-p i) =
      dt C i v • weight C i + ∑ h, ds C i h v • vector C i h := by
  have add := congrArg (derivative (q i) (x-p i)) (recover C i (live i) v)
  rw [map_sum,map_sub,map_smul,euler] at add
  simp only [map_smul] at add
  unfold vector weight
  simp only [map_smul]
  rw [add,link_rate C i live,smul_smul,smul_smul]
  have nz := ratio_ne C i live
  rw [show ratio C i * (rate C C.a v - rate C i v) * (2 / ratio C i) =
      2 * rate C C.a v - 2 * rate C i v by field_simp]
  module

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLog
