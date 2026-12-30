import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedIncrementRoot
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteIdentity

/-! # One orientation and credit for actual replacements

Keep only the original roots of orientation opposite the donor.
Charge their first stops and credit every root of that orientation
on the shortened array not reached by uninterrupted continuation.
The sign correction at the removed pole saves one unit per sender.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedReplacement

open Electrostatics Level Challenge RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed JointMixedOwners JointMixedStar
open JointPolynomialCrowd JointMixedReached RayDirection RayReached
open JointMixedRoot JointMixedOverlap
open JointMixedAccount
open JointPolynomialPrice JointTailRoster JointWeakFloor JointTailSlice RayPartition
open JointMixedCost JointMixedDeficit
open JointMixedStrong JointWeakDeleteGeneric SignSpread
open JointWeakDeleteTips JointWeakDeleteInventory
open JointWeakDeletePairs JointWeakDeleteIdentity JointWeakDeleteSigned JointWeakDeleteIndex
open JointWeakDeleteFamily JointWeakDeleteMerge JointWeakDeleteRegion
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x : Space} {z : Fin (maxCount n) → Space}

def against (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) : Prop :=
  if opposite (q i) then 0 < jac p q x else jac p q x < 0

def debit (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :=
  ((send p q j x).filter fun i => against p q i x).card

def credit : {n : ℕ} → (Fin n → Space) → (Fin n → ℝ) → Fin n → Fin n → ℕ
  | 0, _, _, i, _ => Fin.elim0 i
  | _+1, p, q, i, j => (freshSide p q i j (opposite (q i))).card

def returned (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) :=
  ∑ i ∈ senders j, credit p q i j

theorem limited (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :
    debit p q j x ≤ losses p q j x := Finset.card_filter_le ..

theorem opposite_only (r : Ready p q) (full : DeleteStart.Full p q) (s : Sample p q 0 z)
    (d : Directed q i j) :
    (rows s).filter (fun x => stopsAt p q i j x ∧ against p q i x) =
      lostSide r d (opposite (q i)) := by
  rw [lostSide,side,← JointMixedIncrementRoot.identify r full s d,Finset.filter_filter]
  ext x
  simp only [Finset.mem_filter,against]

theorem step (hn : 4 ≤ n) (r : Ready p q) (full : DeleteStart.Full p q)
    (d : Directed q i j) :
    change n + 1 + 2 * credit p q i j ≤ 2 * (lostSide r d (opposite (q i))).card := by
  cases n with
  | zero => omega
  | succ m =>
    let B := drop p (merge q i j) i
    have reg : Regular B.1 B.2 := (JointWeakDeleteActual.legal r.prepared.inj
      r.prepared.active r.net d.ne (r.active i j) (r.endpoint i j)).regular
    have bound : (all B.1 B.2).card ≤ maxCount m := by
      have h := JointWeakDeleteCount.regular_bound (by omega : 0 < m)
        (y := fun v : all B.1 B.2 => v.val) Subtype.val_injective
        (fun v => reg _ (JointWeakDeleteIndex.mem_all.mp v.property).1)
      rwa [Fintype.card_coe] at h
    have h := saving r d
    have size : (all p q).card = maxCount (m+1) :=
      (Set.ncard_eq_toFinset_card _ (isolated_equilibria_finite p q).1).symm.trans full
    have gap := JointWeakDeleteMaximum.five hn
    dsimp only at h
    rw [size] at h
    rw [credit,change,Nat.succ_sub_one]
    rw [Nat.succ_sub_one] at gap
    dsimp only [B] at bound
    omega

theorem actual (hn : 4 ≤ n) (r : Ready p q) (full : DeleteStart.Full p q)
    (s : Sample p q 0 z) (big : Hub q j) :
    (n-1)*(change n + 1) + 2 * returned p q j ≤ 2 * ∑ x ∈ rows s, debit p q j x := by
  have part (i) (hi : i ∈ senders j) :
      change n + 1 + 2 * credit p q i j ≤
        2 * ((rows s).filter (fun x => stopsAt p q i j x ∧ against p q i x)).card := by
    have d : Directed q i j := ⟨(Finset.mem_erase.mp hi).1,big i⟩
    rw [opposite_only r full s d]
    exact step hn r full d
  have sum := Finset.sum_le_sum part
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,JointMixedStar.count,
    ← Finset.mul_sum,← Finset.mul_sum] at sum
  apply sum.trans_eq
  congr 1
  calc
    _ = ∑ i ∈ senders j, ∑ x ∈ rows s,
        if stopsAt p q i j x ∧ against p q i x then 1 else 0 := by
      simp [Finset.sum_boole]
    _ = _ := by
      rw [Finset.sum_comm]
      simp [debit,send,Finset.filter_filter,Finset.sum_boole]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedReplacement
