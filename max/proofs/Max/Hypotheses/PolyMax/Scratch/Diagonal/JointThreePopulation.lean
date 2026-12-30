import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeExclude

/-! # A population bound uniform in the approximating triple

Every root may choose a different triple, a different
corrected charge at each of its sites, and a different weak
axis. The bound covers the union without summing over any of
those choices.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreePopulation

open Electrostatics Conditioned Resolution Resolution.SplitScale
open BranchMoment BranchCuspKernel BranchCuspImplicit BranchCuspQuartic
open JointThreeKernel JointThreeAngle JointThreeSource JointThreeTest JointThreeBalance
open JointThreeNormal JointThreeBend
open JointThreeProjection JointThreeError JointThreeGap
open JointMixedRegularTest (tol)
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y e f v w N : Space}
  {R s δ : ℝ}
  {ι : Fin 3 ↪ Fin n}

variable [NeZero n] {L W : ℕ} {B : Space →L[ℝ] Space}

open JointThreeExclude

def rows (p : Fin n → Space) (q : Fin n → ℝ) (U : Finset Space) (m W : ℕ) :=
  U.filter fun x => Fits p q x m W

theorem population :
    ∃ D K : ℕ, ∀ {n : ℕ} [NeZero n] (p : Fin n → Space) {q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → ∀ m : ℕ,
      {x | Fits p q x m (need D m)}.encard ≤ ↑(K*n*(m+1)^3 : ℕ) := by
  obtain ⟨D,test⟩ := cut
  obtain ⟨C,cap⟩ := BranchCuspPopulation.ordinary
  refine ⟨D,C*(9*D+50)^3,?_⟩
  intro n _ p q live m
  have small : {x | Fits p q x m (need D m)} ⊆
      {x | Equilibrium p q x ∧ ¬BranchCuspPopulation.Exceptional p q x (m+4) (need D m)} := by
    intro x hx
    refine ⟨?_,test live hx⟩
    obtain ⟨_,_,h,_⟩ := hx
    exact h.root
  have le : m+4+need D m+1 ≤ (9*D+50)*(m+1) := by
    unfold need
    nlinarith
  apply (Set.encard_le_encard small).trans
  exact (cap p live _ _).trans (ENat.coe_le_coe.mpr
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 3)).trans_eq (by ring)))

theorem count :
    ∃ D K : ℕ, ∀ {n : ℕ} [NeZero n] (p : Fin n → Space) {q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → ∀ (U : Finset Space) (m W : ℕ), need D m ≤ W →
        (rows p q U m W).card ≤ K*n*(m+1)^3 := by
  obtain ⟨D,K,cap⟩ := population
  refine ⟨D,K,?_⟩
  intro n _ p q live U m W fine
  have small : ↑(rows p q U m W) ⊆ {x | Fits p q x m (need D m)} := by
    intro x hx
    obtain ⟨ι,Q,h,good⟩ := (Finset.mem_filter.mp hx).2
    have le : tol W ≤ tol (need D m) :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) fine)
    have nn := (JointMixedRegularTest.pos (need D m)).le
    have one : tol (need D m) ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    exact ⟨ι,Q,⟨h.root,h.sp,nn,one,h.support,h.tail.trans
      (mul_le_mul_of_nonneg_right le h.sp.le),h.force.trans
      (mul_le_mul_of_nonneg_right le (mul_pos (gap_pos h.root.1) h.sp).le)⟩,good⟩
  have le := (Set.encard_le_encard small).trans (cap p live m)
  rwa [Set.encard_coe_eq_coe_finsetCard,ENat.coe_le_coe] at le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreePopulation
