import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeClip
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeBill
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoField

/-! # Three measurable sources of a signed margin

Use the projected altitudes, a visible transfer inside the
triple or a direct test on the full original signed slope.
The distance to one site is checked separately.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeScreen

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointWeakDeleteGeneric JointMixedStar JointMixedNetwork JointMixedMate
open JointMixedColumns JointMixedGroup JointMixedGroupPrice JointOrderStar
open JointOrderReuse JointDoseUncovered JointDoseNet JointBatchNet JointBatchRemainder
open JointMixedRegularTest (tol)
open JointThreeExclude JointThreeSource JointThreeAltitude Finset
open JointWeakDeleteMerge (merge)
open JointOrderScale (Visible)
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R h H A b W : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ}
  {j i : Fin n} {T U V X : Finset Space} {F : Finset (Edge n)}
  {x y : Space} {k : Axis} {l : Fin n} {ι : Fin 3 ↪ Fin n}

def Inside (ι : Fin 3 ↪ Fin n) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (m : ℕ) :=
  ∃ i ∈ Set.range ι, ∃ j ∈ Set.range ι, ∃ k, Visible p q (merge q i j) k m x

def Margin (ι : Fin 3 ↪ Fin n) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (m : ℕ) :=
  2*tol (m+8)*slope p q x ≤ |JointBatchAxis.total p q x| ∨
  Separated ι p x m ∨ Inside ι p q x m

def Near (ι : Fin 3 ↪ Fin n) (p : Fin n → Space) (x : Space) (m : ℕ) :=
  ∃ u, dist x (p (ι u)) ≤ 2^(m+8)*gap p x

theorem resolved (h : Model ι p q Q x (tol W)) (fine : m+10 ≤ W)
    (test : Margin ι p q x m) (near : Near ι p x m) : Fits p q x (m+8) W := by
  refine ⟨ι,Q,h,?_,near⟩
  rcases test with high|sep|⟨i,hi,j,hj,k,vis⟩
  · exact JointTwoField.signed h (JointOrderPivot.mono (by omega)) high
  · exact (JointOrderPivot.mono (by omega : m+4 ≤ m+8)).trans
      (JointThreeAltitude.mass h (by omega) sep)
  exact JointThreeVisible.margin h hi hj vis fine

def Clipped (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (m W : ℕ) :=
  ∃ ι : Fin 3 ↪ Fin n, Near ι p x m ∧ Margin ι p q x m ∧
    JointThreeClip.tail ι p q x ≤ tol W*(gap p x*slope p q x)

theorem clipped (root : Equilibrium p q x) (sp : 0 < slope p q x)
    (fine : m+10 ≤ W) (test : Clipped p q x m W) : Fits p q x (m+8) W := by
  obtain ⟨ι,near,high,low⟩ := test
  exact resolved (JointThreeClip.model root sp low) fine high near

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeScreen
