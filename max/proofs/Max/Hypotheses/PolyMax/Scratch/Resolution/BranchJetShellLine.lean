import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShell

/-! # Straight physical charts from cancellation on each shell

The remaining transverse field is a vector combination of the same
inverse-cube profiles. If all horizontal dipoles vanish, the inverse
chart through the central equilibrium agrees with the straight axis
over its entire guaranteed interval.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellLine

open Electrostatics Finset BranchJetShell BranchChart BranchChartMap BranchChartLine
open SplitScale Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space} {t : ℝ}

def dipole (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (a : ℝ) :=
  ∑ i ∈ group p x a, weight p q x i • (x-p i)

theorem decompose (off : ∀ i, x ≠ p i) (unit : ‖e‖ = 1) (plane : Planar p x e)
    (q : Fin n → ℝ) (t : ℝ) :
    field p q (x+t • e) = (scalar p q x t) • e +
      ∑ a ∈ nodes p x, PowerKernel.value (3/2) a (t^2) • dipole p q x a := by
  have tr :
      ∑ i, weight p q (x+t • e) i • (x-p i) =
        ∑ a ∈ nodes p x, PowerKernel.value (3/2) a (t^2) • dipole p q x a := by
    rw [← sum_fiberwise_of_maps_to (fun i _ => member p x i)]
    apply sum_congr rfl
    intro a _
    rw [dipole,smul_sum]
    exact sum_congr rfl fun i hi => by
      rw [along off unit plane,(mem_filter.mp hi).2,mul_comm,mul_smul]
  rw [← tr,field,scalar,← gather p q x (fun a => PowerKernel.value (3/2) a (t^2)),
    mul_sum,sum_smul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [along off unit plane]
  module

theorem axial (off : ∀ i, x ≠ p i) (unit : ‖e‖ = 1) (plane : Planar p x e)
    (balance : Balanced p q x) (t : ℝ) :
    field p q (x+t • e) = (scalar p q x t) • e := by
  rw [decompose off unit plane]
  exact add_eq_left.mpr (sum_eq_zero fun a ha => by rw [dipole,balance a ha,smul_zero])

variable [NeZero n] (C : Param p q x e L M)

theorem point (plane : Planar p x e) (balance : Balanced p q x)
    (near : |t| ≤ radius p x M) : path C t = x+t • e := by
  have src : x+t • e ∈ C.P.source := by
    rw [C.source,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      C.axis.1,mul_one]
    unfold radius at near
    linarith [reach_pos C.root.1 M]
  have same : C.P (x+t • e) = t • e := by
    rw [C.coe,BranchChartMap.coord,height,add_sub_cancel_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,C.axis.1,axial C.root.1 C.axis.1 plane balance,
      map_smul,C.inv.zero]
    simp
  rw [path,← same,C.P.left_inv src,same]

theorem reduced (plane : Planar p x e) (balance : Balanced p q x)
    (near : |t| ≤ radius p x M) : residual C t = scalar p q x t := by
  rw [BranchChartLine.residual,point C plane balance near,projection C.root.1 C.axis.1 plane]

include C in
theorem recovered (plane : Planar p x e) (balance : Balanced p q x)
    {y : Space} (root : Equilibrium p q y) (near : dist x y ≤ radius p x M) :
    y = x + height x e y • e :=
  (BranchJetDisk.recover C root near).symm.trans
    (point C plane balance ((norm_height x y C.axis.1).trans near))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellLine
