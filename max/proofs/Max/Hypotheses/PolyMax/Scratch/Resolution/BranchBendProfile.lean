import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendPlanar
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendResponse

/-! # Normalizing the transverse moment at every even order

Differentiating the axial field of one equatorial unit source identifies
the transverse profile coefficient with the same factor as the odd
mass moments. In particular the transverse cancellation condition is
exactly equivalent to vanishing of the horizontal dipole moments.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendProfile

open Electrostatics BranchJetShell BranchJetShellMoment BranchBendPlanar
open BranchBendResponse BranchBendOrder BranchBendForce HeightAdaptivePower
open HeightAdaptiveAxial Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space}

private theorem first (j : ℕ) :
    iteratedDeriv (2*j+1) (fun t => t*profile 1 t) 0 =
      ((2*j+1:ℕ):ℝ)*iteratedDeriv (2*j) (profile 1) 0 := by
  have f : ContDiffAt ℝ (2*j+1:ℕ) (fun t : ℝ => t) 0 := contDiffAt_id
  have g := (BranchBendPlanar.smooth (by norm_num : (0:ℝ) ≤ 1) (2*j+1)).contDiffAt (x := 0)
  rw [iteratedDeriv_fun_mul f g,sum_eq_single 1]
  · simp [iteratedDeriv_fun_id_zero]
  · intro i _ ne
    simp [iteratedDeriv_fun_id_zero,ne]
  · simp

theorem coefficient (j : ℕ) :
    iteratedDeriv (2*j) (profile 1) 0 / ((2*j).factorial:ℝ) = factor j := by
  let p : Fin 1 → Space := fun _ => EuclideanSpace.single 0 1
  let e : Space := EuclideanSpace.single 1 1
  let q : Fin 1 → ℝ := fun _ => 1
  have len (i) : dist 0 (p i) = 1 := by simp [p]
  have off (i) : 0 ≠ p i := dist_pos.mp (by rw [len i]; norm_num)
  have one : ‖e‖ = 1 := by simp [e]
  have plane : Planar p 0 e := by
    intro i
    simp [e,p,EuclideanSpace.inner_single_left]
  have eq : curve p q 0 e = fun t => t*profile 1 t := by
    funext t
    rw [curve,real_inner_comm,projection off one plane,BranchJetShell.scalar,
      ← gather p q 0 (fun a => PowerKernel.value (3/2) a (t^2))]
    simp [profile,Electrostatics.weight,node,len,q]
  have hit := BranchJetShellMoment.odd off one plane q 1 j
  rw [HeightAdaptivePower.coefficient,eq,first,moment,← gather p q 0 (fun a => (a*1^2)^j)]
    at hit
  simp [Electrostatics.weight,node,len,q,Nat.factorial_succ] at hit
  rw [← hit]
  field_simp

theorem vector (off : ∀ i, x ≠ p i) (one : ‖e‖ = 1) (plane : Planar p x e)
    (q : Fin n → ℝ) (R : ℝ) (j : ℕ) :
    sideways p q x e R (2*j) = (R^(2*j)*factor j) • horizontal p q x j := by
  rw [sideways,BranchBendPlanar.even off one plane,smul_smul,← coefficient]
  congr 1
  ring

theorem cancellation (off : ∀ i, x ≠ p i) (one : ‖e‖ = 1) (plane : Planar p x e) :
    Quiet (transverse p q x e) (2*d) ↔ ∀ j < d, horizontal p q x j = 0 := by
  refine ⟨fun low j hj => ?_,quiet off one plane⟩
  have eq := vector off one plane q 1 j
  rw [sideways,low (2*j) (by omega),smul_zero,one_pow,one_mul] at eq
  have nz : factor j ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one (gain j))
  exact (smul_eq_zero.mp eq.symm).resolve_left nz

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendProfile
