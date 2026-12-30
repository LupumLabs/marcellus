import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDipole
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedImpulse
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTips

/-! # The actual two-site transfer

At every off-site point the norm of the net force change controls
each entry of the net change of the Jacobian, in nearest-gap units.
There is no lower bound on the distance between the two sites.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDipoleBound

open Electrostatics Conditioned Resolution.SplitScale SignSpread EventModel
open JointMixedDipole JointMixedTideStep JointMixedLinear JointWeakDeleteMerge JointWeakDeleteTips

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {x a : Space}

def invR (x a : Space) := (dist x a)⁻¹

def dir (x a : Space) := invR x a • (x-a)

theorem unit (h : x ≠ a) : ‖dir x a‖ = 1 := by
  rw [dir,invR,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (dist_pos.mpr h)),
    ← dist_eq_norm,inv_mul_cancel₀ (dist_ne_zero.mpr h)]

theorem matrix (h : x ≠ a) (c : ℝ) (u v : Axis) :
    term x a c u v = c * (invR x a ^ 3 * shape (dir x a) u v) := by
  have nz := dist_ne_zero.mpr h
  simp only [term,tidal,r2,shape,dir,invR,PiLp.smul_apply,smul_eq_mul]
  field_simp

theorem vector (x a : Space) (c : ℝ) :
    RayEuler.force c x a = c • (invR x a ^ 2 • dir x a) := by
  rw [RayEuler.force,WeakSite.source,← dist_eq_norm,dir,invR,smul_smul,smul_smul,
    div_eq_mul_inv,inv_pow,mul_assoc,← mul_inv,← pow_succ]

theorem change (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x : Space) :
    field p (merge q i j - q) x = q i •
      (invR x (p j) ^ 2 • dir x (p j) - invR x (p i) ^ 2 • dir x (p i)) := by
  have e := JointMixedImpulse.affine p q (merge q i j - q) x 1
  rw [one_smul,add_sub_cancel,one_smul] at e
  have eq := JointWeakDeleteMerge.value p q i j x
  rw [e,add_sub_cancel_left,RaySignedPair.change,vector,vector,← smul_sub] at eq
  exact eq

theorem entries (off : ∀ k, x ≠ p k) (d : Directed q i j) (u v : Axis) :
    J p (merge q i j - q) x u v = q i *
      (invR x (p j) ^ 3 * shape (dir x (p j)) u v -
        invR x (p i) ^ 3 * shape (dir x (p i)) u v) := by
  rw [entry,← Finset.sum_subset (Finset.subset_univ {j,i})]
  · rw [Finset.sum_pair d.ne.symm,Pi.sub_apply,Pi.sub_apply,
      JointWeakDeleteMerge.zero q d.ne,at_target q d.ne,matrix (off j),matrix (off i)]
    ring
  intro k _ hk
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  simp [unchanged q hk.2 hk.1,term]

theorem estimate [NeZero n] (off : ∀ k, x ≠ p k) (d : Directed q i j) (u v : Axis) :
    gap p x * |J p (merge q i j - q) x u v| ≤ 20 * ‖field p (merge q i j - q) x‖ := by
  have pos (k) : 0 < invR x (p k) := inv_pos.mpr (dist_pos.mpr (off k))
  have low (k) : gap p x * invR x (p k) ≤ 1 := by
    rw [invR,← div_eq_mul_inv,div_le_one (dist_pos.mpr (off k))]
    exact nearest p x k
  rw [entries off d,abs_mul,change,norm_smul,Real.norm_eq_abs]
  have h := JointMixedDipole.compare (unit (off j)) (unit (off i)) (gap_pos off)
    (pos j) (pos i) (low j) (low i) u v
  linear_combination |q i| * h

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDipoleBound
