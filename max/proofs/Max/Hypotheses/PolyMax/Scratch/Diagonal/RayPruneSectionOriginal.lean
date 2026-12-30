import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionMany
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialCrowd

/-! # Pay for detected annuli on the original polynomial remainder

Use exactly the original sample, floor and depth. The added debit
is at most 32 n³. Every arriving label of a remaining position avoids
every annulus with a small original population, at every depth.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionOriginal

open Electrostatics Level JointTailRoster JointTailNamed JointTailSlice
open JointPolynomialPrice JointPolynomialCrowd RayPruneSectionArea
open RayPruneSectionInterval RayPruneSectionRoster Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {j : Fin m} {i l : Fin n} {τ : ℝ} {y : Space}

def leftOver (s : Sample p q 0 z) (τ : ℝ) :=
  residual s (linear n) (remaining s τ)

def paid (s : Sample p q 0 z) (τ : ℝ) :=
  charge s (linear n) (remaining s τ)

theorem sub (s : Sample p q 0 z) (τ : ℝ) :
    remaining s τ ⊆ core s τ (linear n) :=
  fun _ hy => JointTailCrowd.subset s hy.1

theorem measured (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) : MeasurableSet (remaining s τ) := by
  have ms := RayPruneSectionDebit.measured hp hq s τ (linear n) (bits n) (bits n)
  exact ms.diff (JointTailSparse.measured s ms (level n) (rooms n))

theorem balance (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) :
    rest s τ = RayApart.charge p q (leftOver s τ) + RayApart.charge p q (paid s τ) ∧
      RayApart.charge p q (paid s τ) ≤ ↑(32*n^3 : ℕ) :=
  ⟨(debit hp hq s (sub s τ) (measured hp hq s τ) (linear n)).1,
    cubic hp hq s (sub s τ) (measured hp hq s τ)⟩

theorem dense (s : Sample p q 0 z) (miss : y ∈ leftOver s τ) (arr : arrives s j y)
    (pos : z j ∈ shell p q i l M) :
    4*(6*linear n+2) < (roster z (shell p q i l M)).card :=
  numerous s (sub s τ) miss arr pos

theorem no_comparison (s : Sample p q 0 z) (miss : y ∈ leftOver s τ)
    (arr : arrives s j y) (pos : z j ∈ shell p q i l M) :
    ¬ Seen p q i l M (linear n) :=
  blind s (sub s τ) miss arr pos

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionOriginal
