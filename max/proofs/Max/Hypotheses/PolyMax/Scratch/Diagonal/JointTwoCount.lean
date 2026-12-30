import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoCore

/-! # One count on the original array for both kinds of approximation

Test each physical root only once, irrespective of how many
triples, pairs, normals or background representations work.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoCount

open Electrostatics Conditioned Resolution Resolution.SplitScale
open BranchMoment BranchCuspKernel BranchCuspImplicit BranchCuspQuartic
open JointThreeKernel JointThreeAngle JointThreeSource JointThreeTest JointThreeBalance
open JointThreeNormal JointThreeBend
open JointThreeProjection JointThreeError JointThreeGap
open JointMixedRegularTest (tol)
open JointThreeExclude BranchCuspPopulation
open JointTwoAppend JointTwoField JointTwoCore
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y e f v w N : Space}
  {R s δ : ℝ}
  {ι : Fin 2 ↪ Fin n} {a : Space} {u : ℝ} {m : ℕ}

variable [NeZero n] {L W : ℕ} {B : Space →L[ℝ] Space}

def eligible (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (m W : ℕ) :=
  Fits p q x m W ∨ Pair p q x m W

def rootsAt (p : Fin n → Space) (q : Fin n → ℝ) (U : Finset Space) (m W : ℕ) :=
  U.filter fun x => eligible p q x m W

theorem count :
    ∃ D K : ℕ, ∀ {n : ℕ} [NeZero n] (p : Fin n → Space) {q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → ∀ (U : Finset Space) (m : ℕ),
      (rootsAt p q U m (need D m)).card ≤ K*n*(m+1)^3 := by
  obtain ⟨D,test⟩ := JointTwoCore.exclude
  obtain ⟨C,cap⟩ := BranchCuspPopulation.ordinary
  refine ⟨D,C*(9*D+50)^3,?_⟩
  intro n _ p q live U m
  have small : ↑(rootsAt p q U m (need D m)) ⊆
      {x | Equilibrium p q x ∧ ¬Exceptional p q x (m+4) (need D m)} := by
    intro x hx
    have price := (Finset.mem_filter.mp hx).2
    refine ⟨?_,test live price⟩
    rcases price with ⟨_,_,h,_⟩ | pair
    · exact h.root
    exact pair.1
  have le : m+4+need D m+1 ≤ (9*D+50)*(m+1) := by
    unfold need
    nlinarith
  have high := (Set.encard_le_encard small).trans (cap p live _ _)
  rw [Set.encard_coe_eq_coe_finsetCard,ENat.coe_le_coe] at high
  exact high.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 3)).trans_eq (by ring))

def pairCharge (ι : Fin 2 ↪ Fin n) (q : Fin n → ℝ) (i : Fin n) :=
  if i ∈ Set.range ι then q i else 0

omit [NeZero n] in
theorem slope_le (nn : 0 ≤ δ)
    (low : ∀ i ∉ Set.range ι, |q i| / dist x (p i)^3 ≤ δ) :
    slope p (pairCharge ι q - q) x ≤ n*δ := by
  unfold Conditioned.slope
  apply (Finset.sum_le_card_nsmul _ _ δ ?_).trans_eq
  · rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  intro i _
  by_cases hi : i ∈ Set.range ι
  · simpa [pairCharge,hi] using nn
  simpa [pairCharge,hi] using low i hi

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoCount
