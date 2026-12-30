import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedColumn

/-! # The weighted original-root estimate implies Polynomial Maxwell

The receiver and the floor are fixed for the full regular maximizer.
Losses refer to the first obstruction to continuation of a named
root. A birth later along a transfer leaves this weight unchanged.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTarget

open Electrostatics Level Challenge RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed JointMixedOwners JointMixedStar
open JointPolynomialCrowd JointMixedReached RayDirection RayReached
open JointMixedRoot JointMixedOverlap
open JointMixedAccount JointWeakDeleteGeneric JointWeakFloor SignSpread
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n A B a : ℕ}

def Test (n A B a : ℕ) [NeZero n] : Prop :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n), Ready p q ∧ DeleteStart.Full p q ∧
    Floor p q τ ∧ Hub q j ∧
    JointMixedRoot.weighted s τ j ≤ ↑(A*maxCount n + B*n^a : ℕ)

/-- The remaining estimate. All rows, angular weights and losses use one array. -/
def Target (A B a : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Test n A B a

theorem sufficient (h : Target A B a) : JointMixedGate.Target A B a := by
  filter_upwards [h] with n yes
  intro inst
  obtain ⟨p,q,z,s,τ,j,r,f,g,b,cap⟩ := yes
  exact ⟨p,q,z,s,τ,j,r,f,g,b,
    (JointMixedColumn.sandwich r.prepared.inj r.prepared.active s τ j).1.trans cap⟩

theorem converse (h : JointMixedGate.Target A B a) : Target (2*A) (2*B) a := by
  filter_upwards [h] with n yes
  intro inst
  obtain ⟨p,q,z,s,τ,j,r,f,g,b,cap⟩ := yes
  refine ⟨p,q,z,s,τ,j,r,f,g,b,?_⟩
  apply (JointMixedColumn.sandwich r.prepared.inj r.prepared.active s τ j).2.trans
  apply (mul_le_mul_right cap 2).trans_eq
  push_cast
  ring

theorem polynomial (h : Target A B a) : PolynomialMaxwell :=
  JointMixedGate.polynomial (sufficient h)

theorem forced (no : ¬PolynomialMaxwell) (A B a : ℕ) :
    ∃ᶠ n : ℕ in atTop, ∃ _inst : NeZero n,
      ∀ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
        (s : Sample p q 0 z) (τ : ℝ) (j : Fin n), Ready p q → DeleteStart.Full p q →
        Floor p q τ → Hub q j →
        ↑(A*maxCount n+B*n^a : ℕ) < JointMixedRoot.weighted s τ j := by
  have fail : ¬Target A B a := fun h => no (polynomial h)
  unfold Target Test at fail
  push Not at fail
  exact fail

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTarget
