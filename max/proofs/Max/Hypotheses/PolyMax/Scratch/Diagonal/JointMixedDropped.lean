import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPortion

/-! # A sharper price at the original cutoff and cheap bearing

A low-weight start loses at least an eighth of a unit. Restrict the
second-arrival fee to these starts, absorb it at large depth and
add the global fee for missing the common bearing.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDropped

open Electrostatics Level Challenge RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed JointMixedOwners JointMixedStar
open JointPolynomialCrowd JointMixedReached RayDirection RayReached
open JointMixedRoot JointMixedOverlap
open JointMixedAccount
open JointPolynomialPrice JointTailRoster JointWeakFloor JointTailSlice RayPartition
open JointMixedCost JointMixedDeficit
open JointMixedStrong JointWeakDeleteGeneric SignSpread
open JointWeakDeleteTips JointWeakDeleteInventory
open JointMixedBearings
open JointMixedMiss JointMixedKept JointMixedPortion
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m r : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {τ : ℝ} {a : Plane} {x : Space}


def weak (s : Sample p q 0 z) (τ : ℝ) :=
  Finset.univ.filter fun i => 1 ≤ (8:ℝ≥0∞) * (1 - JointMixedRoot.weight s τ (z i))

theorem portion (s : Sample p q 0 z) (τ : ℝ) :
    ((weak s τ).card:ℝ≥0∞) ≤ 8 * short s τ (weak s τ) := by
  rw [short,Finset.mul_sum]
  have part (i) (hi : i ∈ weak s τ) :
      1 ≤ (8:ℝ≥0∞) * (1 - JointMixedRoot.weight s τ (z i)) := (Finset.mem_filter.mp hi).2
  simpa using Finset.sum_le_sum part

theorem split (s : Sample p q 0 z) (obs : Cheap s τ a) :
    (dropped s τ 8 a).card ≤ (weak s τ).card + (miss s τ a).card := by
  have sub : dropped s τ 8 a ⊆ (weak s τ).image z ∪ miss s τ a := by
    intro x hx
    obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp hx
    by_cases high : x ∈ strong s τ 8
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨mem,obs.1,fun yes => no (Finset.mem_filter.mpr ⟨high,yes⟩)⟩)
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem
    refine Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,?_⟩))
    apply le_of_not_gt
    intro lt
    exact high (Finset.mem_filter.mpr ⟨mem,by simpa using lt⟩)
  exact ((Finset.card_le_card sub).trans (Finset.card_union_le ..)).trans
    (Nat.add_le_add_right Finset.card_image_le _)

theorem priced (hn : 200000000 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (obs : Cheap s τ a) :
    2000 * linear n * (dropped s τ 8 a).card ≤ 69304*m + 20000*linear n*JointMixedCost.cost s := by
  have big : 100000000 ≤ linear n := by have := (JointPolynomialPrice.range n).2; omega
  have b := JointMixedPortion.priced (by omega : 4096 ≤ n) hp hq h s
  have first := b Finset.univ
  rw [JointMixedPortion.full,Finset.card_univ,Fintype.card_fin] at first
  have missed : 200*linear n*(miss s τ a).card ≤
      200*linear n*JointMixedCost.cost s + 693*m + 693*m := by
    exact_mod_cast (mul_le_mul_right obs.2.2 (200*(linear n:ℝ≥0∞))).trans first
  have second := mul_le_mul_right (portion s τ) (200*(linear n:ℝ≥0∞))
  rw [mul_left_comm] at second
  have low : 200*linear n*(weak s τ).card ≤
      8*(200*linear n*JointMixedCost.cost s + 693*m + 693*(weak s τ).card) := by
    exact_mod_cast second.trans (mul_le_mul_right (b (weak s τ)) _)
  have both := Nat.mul_le_mul_left (linear n) (split s obs)
  rw [mul_add] at both
  have enough := Nat.mul_le_mul_right (weak s τ).card big
  simp only [mul_assoc] at low missed ⊢
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDropped
