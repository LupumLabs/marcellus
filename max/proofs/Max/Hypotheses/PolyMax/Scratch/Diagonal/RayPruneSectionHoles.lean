import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Remove a finite collection of distinct scalar zeros

The quotient after removing the linear factors stays holomorphic
on the same closed annulus. Multiplication by an arbitrary power of
the coordinate balances the two boundary circles in the next test.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionHoles

open Set Metric Filter Topology

set_option autoImplicit false
noncomputable section

variable {f : ℂ → ℂ} {S : Finset ℂ} {A : Set ℂ} {r R : ℝ}

theorem remove (smooth : DifferentiableOn ℂ f A)
    (inside : ∀ z ∈ S, A ∈ 𝓝 z) (root : ∀ z ∈ S, f z = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g A ∧ ∀ z, f z = g z * ∏ u ∈ S, (z-u) := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => exact ⟨f,smooth,by simp⟩
  | @insert a s ha ih =>
    have zero := root a (Finset.mem_insert_self ..)
    have next := (Complex.differentiableOn_dslope (inside a (Finset.mem_insert_self ..))).mpr
      smooth
    have factor (z : ℂ) : (z-a) * dslope f a z = f z := by
      simpa only [smul_eq_mul,zero,sub_zero] using sub_smul_dslope f a z
    have zeros (z : ℂ) (hz : z ∈ s) : dslope f a z = 0 := by
      have ne : z ≠ a := fun e => ha (e ▸ hz)
      exact (mul_eq_zero.mp ((factor z).trans (root z (Finset.mem_insert_of_mem hz)))).resolve_left
        (sub_ne_zero.mpr ne)
    obtain ⟨g,diff,eq⟩ := ih next (fun z h => inside z (Finset.mem_insert_of_mem h)) zeros
    refine ⟨g,diff,fun z => ?_⟩
    rw [← factor z,eq,Finset.prod_insert ha]
    ring

def ringSet (r R : ℝ) := {z : ℂ | ‖z‖ ∈ Icc (r/16) (16*R)}

theorem closed (r R : ℝ) : IsClosed (ringSet r R) :=
  isClosed_Icc.preimage continuous_norm

theorem edge {z : ℂ} (hz : z ∈ frontier (ringSet r R)) :
    ‖z‖ = r/16 ∨ ‖z‖ = 16*R := by
  have h := (closed r R).frontier_subset hz
  rcases h.1.eq_or_lt with a|a
  · exact .inl a.symm
  rcases h.2.eq_or_lt with b|b
  · exact .inr b
  exact (hz.2 (mem_interior_iff_mem_nhds.mpr
    ((continuous_norm.continuousAt.eventually (Ioo_mem_nhds a b)).mono fun _ h =>
      Ioo_subset_Icc_self h))).elim

def product (S : Finset ℂ) (z : ℂ) := ∏ u ∈ S, ‖z-u‖

theorem maximum (k : ℕ) (rp : 0 < r) (le : r ≤ R)
    (smooth : DifferentiableOn ℂ f (ringSet r R))
    (inside : ∀ z ∈ S, ‖z‖ ∈ Icc r R) (root : ∀ z ∈ S, f z = 0) :
    ∃ g : ℂ → ℂ, (∀ z, ‖g z‖ * product S z = ‖z‖^k * ‖f z‖) ∧
      ∃ z, (‖z‖ = r/16 ∨ ‖z‖ = 16*R) ∧ ∀ y ∈ ringSet r R, ‖g y‖ ≤ ‖g z‖ := by
  have room (z) (hz : z ∈ S) : ringSet r R ∈ 𝓝 z := by
    have lo : r/16 < ‖z‖ := by linarith only [rp,(inside z hz).1]
    have hi : ‖z‖ < 16*R := by linarith only [rp,le,(inside z hz).2]
    exact (continuous_norm.continuousAt.eventually (Ioo_mem_nhds lo hi)).mono
      (fun _ h => Ioo_subset_Icc_self h)
  obtain ⟨H,dh,eq⟩ := remove smooth room root
  let g (z : ℂ) := z^k * H z
  have dg : DifferentiableOn ℂ g (ringSet r R) := (differentiableOn_id.pow k).mul dh
  have top : DiffContOnCl ℂ g (ringSet r R) := ⟨dg,by
    rw [(closed r R).closure_eq]; exact dg.continuousOn⟩
  have bounded : Bornology.IsBounded (ringSet r R) :=
    (isBounded_closedBall (x := (0:ℂ)) (r := 16*R)).subset
      (fun z hz => mem_closedBall.mpr (by rw [dist_zero_right]; exact hz.2))
  have ne : (ringSet r R).Nonempty := by
    refine ⟨(r:ℂ),?_⟩
    simp only [ringSet,mem_setOf_eq,mem_Icc,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    constructor <;> linarith
  obtain ⟨z,hz,high⟩ := Complex.exists_mem_frontier_isMaxOn_norm bounded ne top
  refine ⟨g,fun w => ?_,z,edge hz,fun y hy => high (subset_closure hy)⟩
  simp only [g,product,eq w,norm_mul,norm_pow,norm_prod,mul_assoc]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionHoles
