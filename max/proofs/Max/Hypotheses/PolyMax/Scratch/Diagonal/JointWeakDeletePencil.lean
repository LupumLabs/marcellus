import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCount
import Max.Hypotheses.PolyMax.Conditioned.WeakSite.Kernel
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Regularizing an extra equilibrium by a single radial change

The one-source derivative is invertible when its strength is
nonzero. Adding a sufficiently small positive multiple of this
operator to any fixed derivative removes every kernel direction.
No bound on the smallest allowable perturbation is asserted.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePencil

open Electrostatics Conditioned.WeakSite Topology Filter Set Module

set_option autoImplicit false
noncomputable section

theorem active {q : ℝ} {z : Space} (hq : q ≠ 0) (hz : z ≠ 0) :
    Function.Bijective (derivative q z) := by
  have inj : Function.Injective (derivative q z).toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra ne
    have pos : 0 < |q| / ‖z‖^3 * ‖x‖ := by positivity
    exact (pos.trans_le (derivative_lower q hz x)).ne'
      (by rw [show derivative q z x = 0 from hx,norm_zero])
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

theorem avoid (A B : Space →L[ℝ] Space) (inv : Function.Bijective B) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Function.Bijective (A + t • B : Space →L[ℝ] Space) := by
  let L := LinearEquiv.ofBijective B.toLinearMap inv
  let f : Module.End ℝ Space := L.symm.toLinearMap.comp (-A.toLinearMap)
  let S : Set ℝ := {u | f.HasEigenvalue u}
  have finite : S.Finite := f.finite_hasEigenvalue
  have closed : IsClosed (S \ {0}) := finite.sdiff.isClosed
  have miss : (0:ℝ) ∉ S \ {0} := fun h => h.2 rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds (closed.isOpen_compl.mem_nhds miss),
    self_mem_nhdsWithin] with t ht pos
  have inj : Function.Injective (A + t • B).toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra ne
    have eig : f.HasEigenvector t x := by
      rw [End.hasEigenvector_iff,End.mem_eigenspace_iff]
      refine ⟨?_,ne⟩
      change L.symm (-(A x)) = t • x
      rw [L.symm_apply_eq,map_smul]
      exact (eq_neg_of_add_eq_zero_right (show A x + t • B x = 0 from hx)).symm
    exact ht ⟨End.hasEigenvalue_of_hasEigenvector eig,(show 0 < t from pos).ne'⟩
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePencil
