import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailAxis
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailSparse
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialPrice

/-! # Degree four for every component meeting a visible observation

Search anywhere on the entire component and allow any admissible
orders of the derivative tests separately at each point. The test
need not be positive at the arriving root or its critical limit.
The bound is on distinct terminal positions with angular multiplicity.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialVisible

open Electrostatics Resolution Resolution.SplitScale Resolution.Component
open Resolution.BranchCone Resolution.BranchFold Resolution.BranchMoment
open Resolution.BranchPhysical BranchEigen BranchSpectrum
open Level JointTailComponent JointTailRoster JointTailSparse
open JointTailSlice JointWeakFloor JointTailAxis JointPolynomialPrice MeasureTheory Set
open scoped ENNReal
open Conditioned (slope slope_pos scale_eq)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m d r : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ}

def detected (s : Sample p q 0 z) (τ : ℝ) (d r : ℕ) :=
  {y ∈ core s τ d | ∃ x ∈ cell p q r y, ∃ L W : ℕ,
    2*L+4*W+94 ≤ 2^r ∧ Visible p q x L W}

theorem covered (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (hd : 2^r+25 ≤ d) :
    detected s τ d r ⊆ sparse s (core s τ d) r 2 := by
  rintro y ⟨hy,x,hx,L,W,fine,vis⟩
  exact (iff_light hp hq h hd s Subset.rfl hy).mpr
    (JointTailAxis.sub ⟨0,hq 0⟩ s fine hx vis)

theorem bound :
    ∃ C : ℕ, ∀ {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin m → Space} {τ : ℝ}, Function.Injective p → (∀ i, q i ≠ 0) →
      Floor p q τ → ∀ (s : Sample p q 0 z) (d r : ℕ), 2^r+25 ≤ d →
        RayApart.charge p q (detected s τ d r) ≤ ↑(C*n*(2^r+1)^3 : ℕ) := by
  obtain ⟨C,cap⟩ := JointTailRoster.bound
  refine ⟨2*C,?_⟩
  intro n m _ p q z τ hp hq h s d r hd
  obtain ⟨A⟩ := JointTailSlice.charts hp hq s τ d
  have ms : MeasurableSet (core s τ d) := A.cover ▸ MeasurableSet.iUnion A.measurable
  apply (RayApart.mono _ _ (covered hp hq h s hd)).trans
  apply (JointTailSparse.debit hp hq s Subset.rfl ms r 2).2.trans
  exact_mod_cast (cap ⟨0,hq 0⟩ s r 2).trans_eq
    (show C*n*(2^r+1)^3*2 = 2*C*n*(2^r+1)^3 by ring)

theorem degree4 :
    ∃ C : ℕ, ∀ {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin m → Space} {τ : ℝ}, Function.Injective p → (∀ i, q i ≠ 0) →
      Floor p q τ → ∀ (s : Sample p q 0 z) (r : ℕ), 2^r+25 ≤ linear n →
        RayApart.charge p q (detected s τ (linear n) r) ≤ ↑(C*n^4 : ℕ) := by
  obtain ⟨C,cap⟩ := bound
  refine ⟨C,?_⟩
  intro n m _ p q z τ hp hq h s r fine
  have le : 2^r+1 ≤ n := by have := (JointPolynomialPrice.range n).1; omega
  apply (cap hp hq h s _ _ fine).trans
  exact_mod_cast (Nat.mul_le_mul_left (C*n) (Nat.pow_le_pow_left le 3)).trans_eq
    (show C*n*n^3 = C*n^4 by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialVisible
