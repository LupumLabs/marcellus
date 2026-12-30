import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailSparse
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionDebit

/-! # Angular balance after removing lightly occupied components

The residue is an explicit set of actual terminal positions. Every
arriving label and every point on its closed trace are in the same
physical component as the terminal. The debit for light components
includes any path that never reached a plane or a sphere.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailCrowd

open Electrostatics Level Challenge JointTailSlice JointWeakFloor
open JointTailPrice JointTailGrid JointTailDebit JointTailSparse JointTailRoster
open JointTailComponent JointTailTrace JointTailNamed
open Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m d t r u : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ} {y x : Space} {j : Fin m}

def left (s : Sample p q 0 z) (τ : ℝ) (d t r u : ℕ) :=
  crowded s (RayPruneSectionDebit.rest s τ d t t) r u

def mass (s : Sample p q 0 z) (τ : ℝ) (d t r u : ℕ) :=
  RayApart.charge p q (left s τ d t r u)

theorem subset (s : Sample p q 0 z) :
    RayPruneSectionDebit.rest s τ d t t ⊆ core s τ d := fun _ h => h.1.1.1

theorem heavy (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (hd : 2^r+25 ≤ d) (s : Sample p q 0 z)
    (mem : y ∈ left s τ d t r u) :
    u < (roster z (cell p q r y)).card ∧
      ∀ j, arrives s j y → path p q (z j) (field p q y) ⊆ cell p q r y := by
  refine ⟨lt_of_not_ge fun low => mem.2
    ((iff_light hp hq h hd s (subset s) mem.1).mpr low),?_⟩
  intro j arr
  have obs := subset s mem.1
  rw [← terminal hp hq h hd s obs arr]
  exact same hp hq h hd s obs arr

def cost (n d t a : ℕ) := JointTailFee.loss n d + 2*(bill n t t + 4*n^2 + a)

theorem balance (hn : 2 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (ht : 3 ≤ t) (r u d : ℕ) :
    (2:ℝ≥0∞)^t * m ≤ 32*m + 2^t * cost n d t (light s r u).card +
      2 * 2^t * mass s τ d t r u := by
  have cap := JointTailFee.total hn hp hq h s d
  have ang := JointTailPrice.total hp hq s τ d t ht
  obtain ⟨eq,face⟩ := RayPruneSectionDebit.debit hp hq s τ d t t
  obtain ⟨sep,few⟩ := JointTailSparse.debit hp hq s (subset s)
    (RayPruneSectionDebit.measured hp hq s τ d t t) r u
  rw [JointTailPrice.split hp hq s τ d t t,eq,sep] at cap
  let D : ℝ≥0∞ := 2^t
  let S := RayPruneSectionDebit.rest s τ d t t
  calc
    _ ≤ _ := mul_le_mul_right cap D
    _ = D * JointTailFee.loss n d + 2 * (D * amount s τ d t t) +
        2 * D * RayApart.charge p q (RayPruneSectionDebit.paid s τ d t t) +
        2 * D * RayApart.charge p q (sparse s S r u) + 2 * D * mass s τ d t r u := by
      unfold mass left S
      ring
    _ ≤ D * JointTailFee.loss n d + 2 * (16*m + D * bill n t t) +
        2 * D * ↑(4*n^2 : ℕ) + 2 * D * (light s r u).card + 2 * D * mass s τ d t r u := by
      exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl
        (mul_le_mul_right ang _)) (mul_le_mul_right face _)) (mul_le_mul_right few _)) le_rfl
    _ = _ := by unfold cost D; push_cast; ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailCrowd
