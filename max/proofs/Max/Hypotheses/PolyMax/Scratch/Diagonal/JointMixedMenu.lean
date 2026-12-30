import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedProfile
import Mathlib.Data.Nat.Choose.Bounds

/-! # Price the choice of a single occupied component and fixed senders

The small-field level and the receiver are held fixed. The number of
choices of k+1 distinct senders and a component is polynomial for
every fixed k. No terminal observations enter the list.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMenu

open Electrostatics Level Challenge Resolution JointWeakFloor JointTailNamed
open JointMixedReached JointMixedProfile JointMixedOverlap JointMixedStar
open JointPolynomialCrowd JointPolynomialPrice JointTailRoster JointTailComponent
open RayDirection RayReached RaySurface RayAngle RayAtlas RayIntegral
open Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}

abbrev Slot (n : ℕ) := Set Space × Finset (Fin n)

def menu (p : Fin n → Space) (hq : ∀ i, q i ≠ 0) (j : Fin n) (k : ℕ) : Finset (Slot n) :=
  (Component.nodes p (q := q) ⟨0,hq 0⟩ Set.univ (level n)) ×ˢ
    ((senders j).powersetCard (k+1))

theorem entry (hq : ∀ i, q i ≠ 0) (j : Fin n) {k : ℕ} {D : Finset (Fin n)}
    (mem : D ∈ (senders j).powersetCard (k+1)) {x : Space} (h : Equilibrium p q x) :
    (cell p q (level n) x,D) ∈ menu p hq j k ∧ x ∈ cell p q (level n) x := by
  have act : ∃ i, q i ≠ 0 := ⟨0,hq 0⟩
  have hx := Component.root_core (j := level n) act h
  refine ⟨Finset.mem_product.mpr ⟨?_,mem⟩,mem_connectedComponentIn
    (Component.core_small act hx)⟩
  exact (Component.member p act Set.univ).mpr ⟨x,⟨Set.mem_univ _,hx⟩,rfl⟩

theorem bound :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] (p : Fin n → Space) {q : Fin n → ℝ}
      (hq : ∀ i, q i ≠ 0) (j : Fin n) (k : ℕ), 128 ≤ n →
        (menu p hq j k).card ≤ C*n^(k+5) := by
  obtain ⟨C,cap⟩ := Component.bound
  refine ⟨C,?_⟩
  intro n _ p q hq j k hn
  have act : ∃ i, q i ≠ 0 := ⟨0,hq 0⟩
  have hi := cap p act Set.univ (level n)
  rw [(Component.finite p act Set.univ _).encard_eq_coe_toFinset_card,ENat.coe_le_coe] at hi
  have small : 2^JointPolynomialCrowd.level n + 1 ≤ n := by
    have := (room hn).2.2
    have := (JointPolynomialPrice.range n).1
    omega
  rw [menu,Finset.card_product,Finset.card_powersetCard,JointMixedStar.count]
  apply (Nat.mul_le_mul (hi.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)))
    ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le n 1) _))).trans_eq
  rw [show k+5 = (1+3)+(k+1) by omega,pow_add n (1+3),pow_add n 1,pow_one]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMenu
