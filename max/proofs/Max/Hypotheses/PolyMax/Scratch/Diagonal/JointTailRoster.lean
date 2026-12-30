import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailComponent

/-! # Original labels in components with a bounded population

Take all occupied components at the given precision. In each component
count only the supplied original labels, including every label there
whether or not its lift reaches the terminal set being tested.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailRoster

open Electrostatics Level RaySurface RayAngle RayTrace RayIntegral RayAtlas
open Resolution Resolution.SplitScale JointWeakFloor JointTailSlice
open JointTailNamed JointTailTrace JointTailComponent
open Finset Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {A : Set Space} {x : Space}

def roster (z : Fin m → Space) (A : Set Space) : Finset (Fin m) :=
  univ.filter fun j => z j ∈ A

def light (_s : Sample p q 0 z) (r u : ℕ) : Finset (Fin m) :=
  univ.filter fun j => (roster z (cell p q r (z j))).card ≤ u

omit [NeZero n] in
theorem counts (s : Sample p q 0 z) (A : Set Space) :
    ((roster z A).card : ℕ∞) ≤ (A ∩ {x | Equilibrium p q x}).encard := by
  have sub : (↑((roster z A).image z) : Set Space) ⊆ A ∩ {x | Equilibrium p q x} := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact ⟨(mem_filter.mp hj).2,(Level.zero_iff.mp (s.reg j)).1⟩
  have h := encard_le_encard sub
  rwa [encard_coe_eq_coe_finsetCard,card_image_of_injective _ s.inj] at h

theorem bound :
    ∃ C : ℕ, ∀ {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin m → Space}, (∃ i, q i ≠ 0) → ∀ (s : Sample p q 0 z) (r u : ℕ),
        (light s r u).card ≤ C*n*(2^r+1)^3*u := by
  obtain ⟨C,cap⟩ := Component.bound
  refine ⟨C,?_⟩
  intro n m _ p q z act s r u
  let V : Set Space := {x | (roster z (cell p q r x)).card ≤ u}
  let T := Component.nodes p act V r
  have sub : light s r u ⊆ T.biUnion (roster z) := by
    intro j hj
    have root := (Level.zero_iff.mp (s.reg j)).1
    have hx := Component.root_core (j := r) act root
    have mem : cell p q r (z j) ∈ T :=
      (Component.member p act V).mpr ⟨z j,⟨(mem_filter.mp hj).2,hx⟩,rfl⟩
    exact mem_biUnion.mpr ⟨_,mem,mem_filter.mpr ⟨mem_univ _,
      mem_connectedComponentIn (Component.core_small act hx)⟩⟩
  have few (A) (ha : A ∈ T) : (roster z A).card ≤ u := by
    obtain ⟨x,⟨h,_⟩,rfl⟩ := (Component.member p act V).mp ha
    exact h
  have size := cap p act V r
  rw [(Component.finite p act V _).encard_eq_coe_toFinset_card,ENat.coe_le_coe] at size
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ ∑ A ∈ T, (roster z A).card := card_biUnion_le
    _ ≤ ∑ _A ∈ T, u := sum_le_sum few
    _ = T.card * u := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ size

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailRoster
