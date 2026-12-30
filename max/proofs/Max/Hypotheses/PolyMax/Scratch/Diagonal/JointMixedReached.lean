import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSample
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCarry

/-! # Original starts observed under both a bias ray and a directed merge

The two terminal positions need not agree. Only their original starting
label is required to be the same. The integral counts each distinct
bias position once for this merge, even when two labels there are lost.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedReached

open Electrostatics Challenge Level SignSpread JointWeakDeleteTips
open JointWeakDeleteGeneric JointWeakDeleteMultiplicity JointWeakDeleteInventory
open JointWeakDeletePolynomialStep JointTailCensus JointTailNamed JointPolynomialCrowd
open JointTailRoster JointPolynomialPrice JointWeakFloor RayReached Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {i j : Fin n}

def stopsAt (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x : Space) :=
  ∃ t u, Hits p q i j t u x

theorem inventory (r : Ready p q) (full : DeleteStart.Full p q)
    {w : Fin (maxCount n) → Space} (s : Sample p q 0 w) :
    rows s = JointWeakDeleteIndex.all p q := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    exact (JointWeakDeletePartition.member r.prepared.initial).mpr
      (JointTailCensus.regular s x hx).1
  rw [JointTailCensus.count]
  exact ((Set.ncard_eq_toFinset_card _ (isolated_equilibria_finite p q).1).symm.trans full).le

theorem price (hn : 2 ≤ n) (r : Ready p q) (full : DeleteStart.Full p q)
    (dir : Directed q i j) :
    maxCount n - maxCount (n-1) ≤ (lost r dir).card := by
  cases n with
  | zero => omega
  | succ n =>
    have paid : Paid (n+1) (lost r dir).card :=
      ⟨p,q,i,j,r,full,dir,JointWeakDeleteCarry.pay r dir Finset.card_le_card_sdiff_add_card⟩
    exact Nat.sub_le_iff_le_add.mpr ((step hn paid).trans_eq (Nat.add_comm ..))

theorem restrict (r : Ready p q) (full : DeleteStart.Full p q) (dir : Directed q i j)
    {z : Fin (maxCount n) → Space} (s : Sample p q 0 z) :
    ∃ w : Fin (lost r dir).card → Space, Sample p q 0 w ∧ Set.range w ⊆ Set.range z ∧
      ∀ x, x ∈ Set.range w ↔ stopsAt p q i j x := by
  let e := (lost r dir).equivFin.symm
  let w (a) := (e a).val
  have on (x) : x ∈ Set.range w ↔ stopsAt p q i j x := by
    rw [stopsAt,← listed r dir]
    constructor
    · rintro ⟨a,rfl⟩
      exact (e a).property
    intro hx
    obtain ⟨a,eq⟩ := e.surjective ⟨x,hx⟩
    exact ⟨a,congrArg Subtype.val eq⟩
  refine ⟨w,⟨Subtype.val_injective.comp e.injective,?_⟩,?_,on⟩
  · intro a
    obtain ⟨_,_,root,_⟩ := (on _).mp ⟨a,rfl⟩
    exact Level.zero_iff.mpr root
  intro x hx
  obtain ⟨_,_,root,_⟩ := (on x).mp hx
  have lab := (JointWeakDeletePartition.member r.prepared.initial).mpr root.1
  rw [← inventory r full s] at lab
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp lab
  exact ⟨a,ha⟩

variable [NeZero n]

def common (s : Sample p q 0 z) (τ : ℝ) (i j : Fin n) :=
  {y ∈ remaining s τ | ∃ a, arrives s a y ∧ stopsAt p q i j (z a)}

def amount (s : Sample p q 0 z) (τ : ℝ) (i j : Fin n) :=
  RayApart.charge p q (common s τ i j)

theorem identify (s : Sample p q 0 z) {l : ℕ} {w : Fin l → Space} (a : Sample p q 0 w)
    (old : Set.range w ⊆ Set.range z) (on : ∀ x, x ∈ Set.range w ↔ stopsAt p q i j x)
    (τ : ℝ) : common s τ i j = remaining s τ ∩ ends a := by
  ext y
  refine and_congr_right fun hy => ?_
  have dom := RayReached.sub s (JointTailCrowd.subset s hy.1).1.1
  rw [RayReached.iff]
  constructor
  · rintro ⟨k,arr,stop⟩
    obtain ⟨b,eq⟩ := (on _).mpr stop
    exact ⟨dom,b,by rw [eq]; exact arr⟩
  rintro ⟨_,b,arr⟩
  obtain ⟨k,eq⟩ := old ⟨b,rfl⟩
  exact ⟨k,by unfold arrives; rwa [eq],(on _).mp ⟨b,eq.symm⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedReached
