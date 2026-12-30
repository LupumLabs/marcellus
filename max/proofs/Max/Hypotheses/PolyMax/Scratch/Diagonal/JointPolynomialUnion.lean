import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialChain

/-! # Degree four for the measurable union over all coarser inspections

Charge against the finest roster just once. The bound keeps positions
distinct on each bearing and gives the exact remaining integral on the
same angular square.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialUnion

open Electrostatics Resolution Resolution.SplitScale Resolution.Component
open Resolution.BranchCone Resolution.BranchFold Resolution.BranchMoment
open Resolution.BranchPhysical BranchEigen BranchSpectrum
open Level JointTailComponent JointTailRoster JointTailSparse JointTailAxis
open JointPolynomialChain JointPolynomialPrice JointTailSlice JointWeakFloor
open JointTailNamed RaySurface RayAtlas RayAngle RayIntegral Set MeasureTheory
open scoped ENNReal Classical
open Conditioned (slope slope_pos scale_eq)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m d r : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ}

def left (s : Sample p q 0 z) (τ : ℝ) (d r : ℕ) :=
  core s τ d \ JointPolynomialChain.paid s τ d r

theorem split (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (hd : 2^r+25 ≤ d) :
    unpaid s τ d = RayApart.charge p q (left s τ d r) +
      RayApart.charge p q (JointPolynomialChain.paid s τ d r) ∧
      RayApart.charge p q (JointPolynomialChain.paid s τ d r) ≤
        ((light s r 2).card : ℝ≥0∞) := by
  obtain ⟨A⟩ := JointTailSlice.charts hp hq s τ d
  have ms : MeasurableSet (core s τ d) := A.cover ▸ MeasurableSet.iUnion A.measurable
  have dom : core s τ d ⊆ Domain p q := fun _ hy => RayReached.sub s hy.1.1
  have sub : JointPolynomialChain.paid s τ d r ⊆ core s τ d := fun _ hy => hy.1
  constructor
  · rw [unpaid,RayApart.charge,angular A dom RayBudget.measurable,
      RayApart.split A dom sub (JointPolynomialChain.measured hp hq h s hd)]
    rfl
  exact (RayApart.mono _ _ (thin hp hq h s hd)).trans
    (JointTailSparse.debit hp hq s Subset.rfl ms r 2).2

theorem degree4 :
    ∃ C : ℕ, ∀ {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin m → Space} {τ : ℝ}, Function.Injective p → (∀ i, q i ≠ 0) →
      Floor p q τ → ∀ (s : Sample p q 0 z) (r : ℕ), 2^r+25 ≤ linear n →
        RayApart.charge p q (JointPolynomialChain.paid s τ (linear n) r) ≤ ↑(C*n^4 : ℕ) := by
  obtain ⟨C,cap⟩ := JointTailRoster.bound
  refine ⟨2*C,?_⟩
  intro n m _ p q z τ hp hq h s r fine
  have le : 2^r+1 ≤ n := by have := (JointPolynomialPrice.range n).1; omega
  apply (split hp hq h s fine).2.trans
  have k := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left (C*n) (Nat.pow_le_pow_left le 3))
  exact_mod_cast ((cap ⟨0,hq 0⟩ s r 2).trans k).trans_eq
    (show C*n*n^3*2 = 2*C*n^4 by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialUnion
