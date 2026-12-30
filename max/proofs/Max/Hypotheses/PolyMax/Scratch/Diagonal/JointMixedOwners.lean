import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCriterion
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCover

/-! # Assign many sending sites to one original start, before integration

A reused bias terminal can have two arriving starts. Only the sender
set carried by a single one of those starts will be used. No claim
is made that the singular positions on different merges agree.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedOwners

open Electrostatics Level Challenge Resolution JointWeakFloor JointTailNamed
open JointMixedReached JointMixedProfile JointMixedOverlap JointMixedStar
open JointPolynomialCrowd JointPolynomialPrice JointTailRoster JointTailComponent
open RayDirection RayReached RaySurface RayAngle RayAtlas RayIntegral
open Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin (maxCount n) → Space} {τ : ℝ} {y : Space} {j : Fin n} {k : ℕ}

def send (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :=
  (senders j).filter fun i => stopsAt p q i j x

def owned (s : Sample p q 0 z) (S : Set Space) (j : Fin n)
    (A : Set Space) (D : Finset (Fin n)) :=
  {y ∈ S | ∃ a, arrives s a y ∧ z a ∈ A ∧ D ⊆ send p q j (z a)}

omit [NeZero n] in
theorem measured (s : Sample p q 0 z) {S : Set Space} (ms : MeasurableSet S)
    (j : Fin n) (A : Set Space) (D : Finset (Fin n)) :
    MeasurableSet (owned s S j A D) := by
  have eq : owned s S j A D = S ∩ ⋃ a,
      {y | arrives s a y} ∩ {_y : Space | z a ∈ A ∧ D ⊆ send p q j (z a)} := by
    ext y
    simp [owned]
  rw [eq]
  exact ms.inter (MeasurableSet.iUnion fun a =>
    (JointTailNamed.measurable s a).inter (MeasurableSet.const _))

theorem same_start (s : Sample p q 0 z) (hy : y ∈ events s τ j (2*k))
    (good : Good p q (dir (bearing p q y))) :
    ∃ a, arrives s a y ∧ k < (send p q j (z a)).card := by
  let T := (senders j).filter fun i => y ∈ common s τ i j
  let V := fun a => send p q j (z a)
  have sub : T ⊆ (JointMixedArrival.arrivals s y).biUnion V := by
    intro i hi
    obtain ⟨mem,_,a,arr,stop⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_biUnion.mpr
      ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,arr⟩,Finset.mem_filter.mpr ⟨mem,stop⟩⟩
  exact JointMixedArrival.single s (JointMixedOverlap.subset s τ hy.1) rfl good T V sub hy.2

theorem select (s : Sample p q 0 z) (hy : y ∈ events s τ j (2*k))
    (good : Good p q (dir (bearing p q y))) :
    ∃ (a : Fin (maxCount n)) (D : Finset (Fin n)), arrives s a y ∧
      D ∈ (senders j).powersetCard (k+1) ∧ D ⊆ send p q j (z a) := by
  obtain ⟨a,arr,large⟩ := same_start s hy good
  obtain ⟨D,hD⟩ := Finset.powersetCard_nonempty.mpr large
  obtain ⟨sub,len⟩ := Finset.mem_powersetCard.mp hD
  exact ⟨a,D,arr,Finset.mem_powersetCard.mpr ⟨sub.trans (Finset.filter_subset ..),len⟩,sub⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedOwners
