import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedStrong
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTarget

/-! # It suffices to bound the weighted losses on roots of nearly full weight

Fix the tolerance before choosing any of the arrays. For example r=8
only asks about roots of weight strictly above seven eighths. Even
the worst possible transfer losses outside that class are affordable.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedHigh

open Electrostatics Level Challenge RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed JointMixedOwners JointMixedStar
open JointPolynomialCrowd JointMixedReached RayDirection RayReached
open JointMixedRoot JointMixedOverlap
open JointMixedAccount
open JointPolynomialPrice JointTailRoster JointWeakFloor JointTailSlice RayPartition
open JointMixedCost JointMixedDeficit
open JointMixedStrong JointWeakDeleteGeneric SignSpread
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n r A B a : ℕ}

def Test (n r A B a : ℕ) [NeZero n] : Prop :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n), Ready p q ∧ DeleteStart.Full p q ∧
    Floor p q τ ∧ Hub q j ∧ effort s τ j r ≤ ↑(A*maxCount n + B*n^a : ℕ)

/-- Bound the remaining effort at one fixed shortfall tolerance. -/
def Target (r A B a : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Test n r A B a

theorem extend (h : Target r A B a) :
    ∃ D, JointMixedTarget.Target (A+r*64) D (max a 56) := by
  obtain ⟨C,cap⟩ := JointMixedDiscount.uniform
  refine ⟨B+r*C,?_⟩
  filter_upwards [h,eventually_ge_atTop 128] with n test hn
  intro inst
  obtain ⟨p,q,z,s,τ,j,ok,f,g,b,part⟩ := test
  have hp := ok.prepared.inj
  have hq := ok.prepared.active
  refine ⟨p,q,z,s,τ,j,ok,f,g,b,?_⟩
  apply (JointMixedStrong.split hp hq s τ j r).trans
  apply (add_le_add part (mul_le_mul_right (cap hn hp hq g s) _)).trans
  have bound : A*maxCount n + B*n^a + r*(64*maxCount n+C*n^56) ≤
      (A+r*64)*maxCount n + (B+r*C)*n^(max a 56) := by
    have pos : 0 < n := by omega
    apply (Nat.add_le_add (Nat.add_le_add_left
      (Nat.mul_le_mul_left B (Nat.pow_le_pow_right pos (le_max_left a 56))) _)
      (Nat.mul_le_mul_left r (Nat.add_le_add_left
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_right pos (le_max_right a 56))) _))).trans_eq
    ring
  exact_mod_cast bound

theorem polynomial (h : Target r A B a) : PolynomialMaxwell := by
  obtain ⟨_,paid⟩ := extend h
  exact JointMixedTarget.polynomial paid

theorem forced (no : ¬PolynomialMaxwell) (r A B a : ℕ) :
    ∃ᶠ n : ℕ in atTop, ∃ _inst : NeZero n,
      ∀ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
        (s : Sample p q 0 z) (τ : ℝ) (j : Fin n), Ready p q → DeleteStart.Full p q →
        Floor p q τ → Hub q j → ↑(A*maxCount n+B*n^a : ℕ) < effort s τ j r := by
  have fail : ¬Target r A B a := fun h => no (polynomial h)
  unfold Target Test at fail
  push Not at fail
  exact fail

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedHigh
