import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedProfile

/-! # From a reuse tail on one true maximizer to Polynomial Maxwell

The threshold test leaves all positions charged by up to k transfers
untouched. The series test uses the same physical witness for every
threshold. The count includes each extra observation separately only
when a different sending site uses it.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCriterion

open Electrostatics Challenge Level SignSpread JointWeakDeleteTips
open JointWeakDeleteGeneric JointWeakDeleteMultiplicity JointWeakDeleteInventory
open JointWeakDeletePolynomialStep JointTailCensus JointTailNamed JointPolynomialCrowd
open JointMixedReached JointTailRoster JointPolynomialPrice JointWeakFloor RayReached
open JointMixedStar
open JointMixedProfile JointMixedOverlap JointMixedWeight JointMixedIntegral
open RayIntegral RaySurface RayAngle RayAtlas
open Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n k A B a : ℕ}

/-- Only the mass of the positions charged by more than k senders needs an estimate. -/
def Exception (k A B a : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
    ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
      (s : Sample p q 0 z) (τ : ℝ) (j : Fin n), Ready p q ∧ DeleteStart.Full p q ∧
      Floor p q τ ∧ Hub q j ∧
      ↑(n-1 : ℕ) * JointMixedProfile.price s τ j k ≤ ↑(A*maxCount n + B*n^a : ℕ)

/-- The area tail as a function of the number of transfers, on one sample. -/
def Decay (A B a : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
    ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
      (s : Sample p q 0 z) (τ : ℝ) (j : Fin n), Ready p q ∧ DeleteStart.Full p q ∧
      Floor p q τ ∧ Hub q j ∧ ∀ l < n-1,
        (l+1:ℝ≥0∞)*(l+2)*JointMixedProfile.price s τ j l ≤ ↑(A*maxCount n+B*n^a : ℕ)

theorem single (h : Exception k A B a) : JointMixedGate.Target (k+A) B a := by
  filter_upwards [h] with n ok
  intro inst
  obtain ⟨p,q,z,s,τ,j,r,f,g,b,cap⟩ := ok
  refine ⟨p,q,z,s,τ,j,r,f,g,b,?_⟩
  apply (threshold r.prepared.inj r.prepared.active s τ j k).trans
  apply (add_le_add le_rfl cap).trans_eq
  push_cast
  ring

theorem all (h : Decay A B a) : JointMixedGate.Target A B a := by
  filter_upwards [h] with n ok
  intro inst
  obtain ⟨p,q,z,s,τ,j,r,f,g,b,cap⟩ := ok
  exact ⟨p,q,z,s,τ,j,r,f,g,b,series r.prepared.inj r.prepared.active s τ j _ cap⟩

theorem polynomial (h : Exception k A B a) : PolynomialMaxwell :=
  JointMixedGate.polynomial (single h)

theorem polynomial_of_decay (h : Decay A B a) : PolynomialMaxwell :=
  JointMixedGate.polynomial (all h)

theorem forced (no : ¬PolynomialMaxwell) (k A B a : ℕ) :
    ∃ᶠ n : ℕ in atTop, ∃ _inst : NeZero n,
      ∀ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
        (s : Sample p q 0 z) (τ : ℝ) (j : Fin n), Ready p q → DeleteStart.Full p q →
        Floor p q τ → Hub q j → ↑(A*maxCount n+B*n^a : ℕ) <
          ↑(n-1 : ℕ) * JointMixedProfile.price s τ j k := by
  have fail : ¬Exception k A B a := fun h => no (polynomial h)
  unfold Exception at fail
  push Not at fail
  exact fail

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCriterion
