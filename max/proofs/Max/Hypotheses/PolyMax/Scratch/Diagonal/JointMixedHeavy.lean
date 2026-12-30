import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedAccount

/-! # Heavy reuse forces heavy original roots after integration

For every positive j, the mass of positions used by at least 2j−1
senders is bounded by the total weight of roots stopped by at least j.
The latter is at most twice the mass used by at least j senders.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedHeavy

open Electrostatics Level Challenge RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed JointMixedOwners JointMixedStar
open JointPolynomialCrowd JointMixedReached RayDirection RayReached
open JointMixedRoot JointMixedOverlap
open JointMixedAccount
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin (maxCount n) → Space}

def labels (_s : Sample p q 0 z) (j : Fin n) (l : ℕ) :=
  Finset.univ.filter fun a => l ≤ losses p q j (z a)

theorem indexed (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (l : ℕ) :
    heavy s τ j l = named s (remaining s τ) (labels s j l) := by
  rw [heavy,Finset.sum_filter,rows,Finset.sum_image s.inj.injOn,named,labels,Finset.sum_filter]
  rfl

theorem lower (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (k : ℕ) :
    JointMixedProfile.price s τ j (2*k) ≤ heavy s τ j (k+1) := by
  rw [indexed]
  apply JointMixedAccount.lower hp hq s (JointMixedOverlap.subset s τ)
    (JointMixedOverlap.measured hp hq s τ) (fun _ h => h.1)
  intro y hy good
  obtain ⟨a,arr,big⟩ := JointMixedOwners.same_start s hy good
  exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,big⟩,arr⟩

theorem upper (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (k : ℕ) :
    heavy s τ j (k+1) ≤ 2 * JointMixedProfile.price s τ j k := by
  rw [indexed]
  have ms := JointMixedOverlap.measured hp hq s τ
  have mu : MeasurableSet (JointMixedProfile.events s τ j k) :=
    JointMixedLayers.measured (T := senders j) (V := fun i => common s τ i j) ms
      (fun i _ => joint hp hq s τ i j) _
  apply JointMixedAccount.upper hp hq s ms (fun _ h => JointMixedOverlap.subset s τ h.1) mu
  rintro a ha y ⟨mem,arr⟩
  refine ⟨mem,lt_of_lt_of_le (show k < losses p q j (z a) from
    (Finset.mem_filter.mp ha).2) ?_⟩
  unfold losses reuse JointMixedWeight.overlap
  apply Finset.card_le_card
  intro i hi
  obtain ⟨donor,stop⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨donor,mem,a,arr,stop⟩

theorem sandwich (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) {l : ℕ} (pos : 0 < l) :
    JointMixedProfile.price s τ j (2*l-2) ≤ heavy s τ j l ∧
      heavy s τ j l ≤ 2 * JointMixedProfile.price s τ j (l-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [show 2*(k+1)-2 = 2*k by omega]
  exact ⟨lower hp hq s τ j k,upper hp hq s τ j k⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedHeavy
