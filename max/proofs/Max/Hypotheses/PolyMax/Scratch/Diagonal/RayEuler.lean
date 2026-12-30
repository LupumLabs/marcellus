import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayOrders
import Max.Hypotheses.PolyMax.Conditioned.Barrier.Taylor

/-! # Euler defects for a single actual Coulomb field

Inside distance 4r of the centre, the radial derivative is close
to minus twice the field. Outside 4r it is close to the change
in field from the centre. Both errors are proportional to the
two-sided distance ratio. The inside estimate includes a pole
exactly at the centre.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEuler

open Electrostatics Conditioned.WeakSite RayCrossover
set_option autoImplicit false
noncomputable section

def mass (q : ℝ) (x p : Space) := |q| / dist x p ^ 3
def force (q : ℝ) (x p : Space) := source q (x-p)
def jac (q : ℝ) (x p : Space) := derivative q (x-p)

variable {x p c : Space} {r d e : ℝ}

theorem nonneg (q : ℝ) (x p : Space) : 0 ≤ mass q x p := by
  unfold mass
  positivity

theorem norm_le (off : x ≠ p) (q : ℝ) (v : Space) :
    ‖jac q x p v‖ ≤ 4 * (mass q x p * ‖v‖) := by
  have one := jacobian_bound (p := fun _ : Fin 1 => p) (x := x)
    (fun _ => q) (fun _ => off) v
  simpa only [jacobian_apply,Conditioned.slope,Fin.sum_univ_one,jac,
    derivative_apply,mass,← dist_eq_norm] using one

theorem near_rate (rp : 0 < r) (dp : 0 ≤ d) (h : d ≤ 4*r)
    (ok : tail r d ≤ e) : d ≤ 16 * e * r := by
  rcases le_total d r with hi|hi
  · rw [small rp dp hi,div_le_iff₀ rp] at ok
    linarith only [dp,ok]
  have pos := rp.trans_le hi
  have ep := (RayCrossover.nonneg rp.le dp).trans ok
  rw [← RayCrossover.flip,small pos rp.le hi,div_le_iff₀ pos] at ok
  linarith only [ok,h,mul_le_mul_of_nonneg_left h ep]

theorem inner (q : ℝ) (off : x ≠ p) (rp : 0 < dist x c)
    (h : dist c p ≤ 4*dist x c) (ok : tail (dist x c) (dist c p) ≤ e) :
    ‖jac q x p (x-c) - (-2:ℝ) • force q x p‖ ≤
      1024 * e * (dist x c * mass q x p) := by
  have a := near_rate rp dist_nonneg h ok
  have ep := (RayCrossover.nonneg rp.le dist_nonneg).trans ok
  have b := nonneg q x p
  rw [force,← RayLog.euler,← show jac q x p = derivative q (x-p) from rfl,← map_sub,
    show x-c-(x-p) = p-c by abel]
  apply (norm_le off q _).trans
  rw [← dist_eq_norm,dist_comm p c]
  linarith only [mul_le_mul_of_nonneg_right a b,mul_nonneg ep (mul_nonneg rp.le b)]

theorem taylor (q : ℝ) (off : x ≠ p) (close : dist x c ≤ dist x p / 2) :
    ‖jac q x p (x-c) - (force q x p - force q c p)‖ ≤
      mass q x p * dist x c * (512 * (dist x c / dist x p)) := by
  have one := Conditioned.field_remainder (p := fun _ : Fin 1 => p)
    (q := fun _ => q) (dist_pos.mpr off) (fun _ => le_rfl) close
  rw [fderiv_field (fun _ => off),jacobian_apply,field,field,Conditioned.slope] at one
  have same : ‖jac q x p (x-c) - (force q x p - force q c p)‖ =
      ‖force q c p - force q x p - jac q x p (c-x)‖ := by
    rw [← neg_sub c x,map_neg]
    congr 1
    abel
  rw [same]
  simpa only [Fin.sum_univ_one,mass,jac,force,derivative_apply,source,
    Electrostatics.weight,← dist_eq_norm] using one

theorem far (q : ℝ) (off : x ≠ p) (rp : 0 < dist x c)
    (h : 4*dist x c < dist c p) (ok : tail (dist x c) (dist c p) ≤ e) :
    ‖jac q x p (x-c) - (force q x p - force q c p)‖ ≤
      1024 * e * (dist x c * mass q x p) := by
  have le : dist c p ≤ 2 * dist x p := by
    linarith [dist_triangle c x p,dist_comm x c]
  have close : dist x c ≤ dist x p / 2 := by linarith
  have dp := dist_pos.mpr off
  have large : dist x c ≤ dist c p := by linarith
  have pos := rp.trans_le large
  rw [← RayCrossover.flip,small pos rp.le large] at ok
  have comp : dist x c / dist x p ≤ 2 * (dist x c / dist c p) := by
    rw [← mul_div_assoc,div_le_div_iff₀ dp pos]
    linarith only [mul_le_mul_of_nonneg_left le rp.le]
  apply (taylor q off close).trans
  rw [mul_comm (mass q x p),mul_comm (1024 * e)]
  exact mul_le_mul_of_nonneg_left (by linarith only [comp,ok])
    (mul_nonneg rp.le (nonneg ..))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEuler
