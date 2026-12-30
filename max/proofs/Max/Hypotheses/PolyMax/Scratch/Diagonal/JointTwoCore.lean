import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoField
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderPivot

/-! # Two sites and an unrestricted background force

There is no upper bound on the force omitted at the original
root. Only the unsigned inverse cubes of the omitted sources
are tested. All derivatives still refer to the full field.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoCore

open Electrostatics Conditioned Resolution Resolution.SplitScale
open BranchMoment BranchCuspKernel BranchCuspImplicit BranchCuspQuartic
open JointThreeKernel JointThreeAngle JointThreeSource JointThreeTest JointThreeBalance
open JointThreeNormal JointThreeBend
open JointThreeProjection JointThreeError JointThreeGap
open JointMixedRegularTest (tol)
open JointThreeExclude BranchCuspPopulation
open JointTwoAppend JointTwoField
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y e f v w N : Space}
  {R s δ : ℝ}
  {ι : Fin 2 ↪ Fin n} {a : Space} {u : ℝ} {m : ℕ}

variable [NeZero n] {L W : ℕ} {B : Space →L[ℝ] Space}

def Pair (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (m W : ℕ) :=
  Equilibrium p q x ∧ 0 < slope p q x ∧
  2*tol m*slope p q x ≤ |JointBatchAxis.total p q x| ∧
  ∃ (ι : Fin 2 ↪ Fin n) (Q : Fin n → ℝ),
    (∀ i ∉ Set.range ι, Q i = 0) ∧ slope p (Q-q) x ≤ tol (W+1)*slope p q x ∧
    ∃ i, dist x (p (ι i)) ≤ 2^m*gap p x

theorem realize (hit : Pair p q x m W) (fine : m ≤ W) :
    ∃ a, gap p x ≤ dist x a ∧ Fits (append a p) (append 0 q) x m W := by
  obtain ⟨r,sp,high,d,Q,sub,small,i,near⟩ := hit
  obtain ⟨a,u,far,low,cancel⟩ := supply r.1 (field p Q x)
    (mul_pos (JointMixedRegularTest.pos (W+1)) sp)
  have model : Model (three d) (append a p) (append 0 q) (append u Q) x (tol W) := by
    refine ⟨JointTwoAppend.root r far,by rwa [unchanged],(JointMixedRegularTest.pos W).le,
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)),JointTwoField.support sub u,?_,?_⟩
    · have eq : append u Q - append 0 q = append u (Q-q) := by
        funext t
        cases t using Fin.cases <;> simp [append]
      rw [eq,JointTwoAppend.size,unchanged]
      rw [JointOrderPivot.half] at low small
      linarith only [low,small]
    rw [JointTwoAppend.zero,cancel,neg_add_cancel,norm_zero,unchanged,distance far]
    exact mul_nonneg (JointMixedRegularTest.pos W).le (mul_pos (gap_pos r.1) sp).le
  refine ⟨a,far,three d,append u Q,model,JointTwoField.signed model
    (JointOrderPivot.mono fine) ?_,i.succ,?_⟩
  · rw [unchanged,JointBatchAxis.total,Fin.sum_univ_succ]
    simpa [append,weight,JointBatchAxis.total] using high
  rw [distance far]
  simpa [append,three] using near

theorem exclude :
    ∃ D : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {x : Space} {m : ℕ}, (∃ i, q i ≠ 0) →
      Fits p q x m (need D m) ∨ Pair p q x m (need D m) →
      ¬ Exceptional p q x (m+4) (need D m) := by
  obtain ⟨D,excl⟩ := cut
  refine ⟨D,?_⟩
  intro n _ p q x m live h ex
  rcases h with fit|pair
  · exact excl live fit ex
  obtain ⟨a,far,fit⟩ := realize pair ((Nat.le_add_right _ _).trans (upper D m))
  obtain ⟨i,hi⟩ := live
  exact excl ⟨i.succ,by simpa [append] using hi⟩ fit (lifts far ex)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoCore
