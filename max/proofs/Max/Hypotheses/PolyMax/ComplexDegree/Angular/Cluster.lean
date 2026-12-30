import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Motion
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Variation

/-! # The angular mass of one cluster at a pole -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Sheet Lift Moments.PathTest

variable {n : ℕ} {p : Fin n → Space} {M : ℝ}

/-- Drop at most the two incident edges. No relation between signs, centers
and positions inside the cluster is needed. -/
theorem cluster (hn : 2 ≤ n) (hm : 0 < M) (hp : Function.Injective p)
    (sep : ∀ j k, j ≠ k → 4 ≤ M * dist (p j) (p k))
    (diam : ∀ j k, dist (p j) (p k) ≤ M)
    (i : Fin n) (x : Signs n → Space) (near : ∀ u, dist (x u) (p i) ≤ 1/M^10)
    (far : ∀ u j, j ≠ i → 1/M ≤ dist (x u) (p j))
    (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space) :
    (∑ u, (kernel p e (univ.erase k) y (signed p u (x u))).re) ≤
      Real.exp (n / M^7) * 8 := by
  let a := e.symm i
  let b := (finRotate n).symm a
  let s := univ.erase k
  let t := (s.erase a).erase b
  have cut : s ≠ univ := erase_ne_self.mpr (mem_univ _)
  have sub : t ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
  have gap (j) (hj : j ≠ i) : 1/M ≤ dist (p i) (p j) :=
    (div_le_iff₀' hm).mpr (le_trans (by norm_num) (sep i j hj.symm))
  have err (u : Signs n) j (hj : j ∈ t) :
      |angle p e (x u) y j - angle p e (p i) y j| ≤ 1/M^7 := by
    obtain ⟨ne₁,rest⟩ := mem_erase.mp hj
    have first : e j ≠ i := fun eq => (mem_erase.mp rest).1 (e.eq_symm_apply.mpr eq)
    have last : e (finRotate n j) ≠ i := fun eq =>
      ne₁ ((finRotate n).eq_symm_apply.mpr (e.eq_symm_apply.mpr eq))
    exact cosine_motion_of_gap (hp.ne (edge_ne hn e j)) hm (far _ _ first)
      (far _ _ last) (gap _ first) (gap _ last) (diam _ _) (near u) y
  have few : n - t.card ≤ 3 := by
    have c : s.card = n - 1 := by simp [s]
    have f : s.card - 1 ≤ (s.erase a).card := pred_card_le_card_erase
    have g : (s.erase a).card - 1 ≤ t.card := pred_card_le_card_erase
    omega
  have card : (t.card : ℝ) ≤ n := by
    exact_mod_cast (card_le_univ t).trans_eq (Fintype.card_fin n)
  refine (variation_exp cut sub (δ := fun _ => 1/M^7) (fun _ _ => by positivity) err).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact mul_le_mul (Real.exp_le_exp.mpr (by gcongr))
    (le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) few) (by norm_num))
      (by positivity) (by positivity)

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
