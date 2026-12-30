import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMatch

/-! # Only one donor needs few disjoint connected pairs on the common ray

The maximizing array, floor, hub and cheap bearing are shared by
every candidate donor. Pay for all missed labels first. Even if
all other donors are expensive, one matching bound at scale M/n
up to polynomial error implies Polynomial Maxwell.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedOne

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
open JointMixedMiss
open JointMixedKept JointMixedPacking JointWeakDeletePolynomialContact
open JointWeakDeleteContact JointWeakDeletePairs JointMixedReplacement
open JointMixedMatch
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n r A B d : ℕ}

def Test (n r A B d : ℕ) [NeZero n] : Prop :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (a : Plane),
    Ready p q ∧ DeleteStart.Full p q ∧ Floor p q τ ∧ Hub q j ∧ Cheap s τ a ∧
      ∃ i ∈ senders j, n * JointMixedMatch.amount s τ i j r a ≤ A*maxCount n + B*n^d

/-- The open common-bearing pair estimate at fixed r. -/
def Target (r A B d : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Test n r A B d

theorem bound [NeZero n] (hn : 128 ≤ n) (test : Test n r A B d) {K : ℕ}
    (cost : ∀ {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin (maxCount n) → Space},
      (∃ i, q i ≠ 0) → ∀ s : Sample p q 0 z, JointMixedCost.cost s ≤ K*n^55) :
    n * change n ≤ 2*(A+64*(r+1))*maxCount n + (2*(B+(r+1)*K)+1)*n^(max d 56) := by
  obtain ⟨p,q,z,s,τ,j,a,ok,f,h,big,obs,i,mem,cheap⟩ := test
  have dir : Directed q i j := ⟨(Finset.mem_erase.mp mem).1,big i⟩
  have step := Nat.mul_le_mul_left n (JointMixedMatch.one (by omega) ok f s dir τ r a)
  have pay := JointMixedKept.priced hn ok.prepared.inj ok.prepared.active h s obs r
  have pos : 0 < n := by omega
  have exp : 56 ≤ max d 56 := le_max_right ..
  have fee : n*JointMixedCost.cost s ≤ K*n^(max d 56) := by
    apply (Nat.mul_le_mul_left n (cost ⟨0,ok.prepared.active 0⟩ s)).trans
    rw [mul_left_comm,← pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos exp)
  have low := pay.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left fee _))
  have high := cheap.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left B (Nat.pow_le_pow_right pos (le_max_left d 56))) _)
  have extra := Nat.le_self_pow (by omega : max d 56 ≠ 0) n
  rw [mul_add,mul_add,mul_left_comm n 2,mul_left_comm n 2,mul_one] at step
  apply step.trans
  apply (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 high)
    (Nat.mul_le_mul_left 2 low)) extra).trans_eq
  ring

theorem recurrence (test : Target r A B d) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, n * (maxCount n - maxCount (n-1)) ≤
      2*(A+64*(r+1))*maxCount n + C*n^(max d 56) := by
  obtain ⟨K,price⟩ := JointPolynomialCrowd.bounds
  refine ⟨2*(B+(r+1)*K)+1,?_⟩
  filter_upwards [test,eventually_ge_atTop 128] with n h hn
  letI : NeZero n := ⟨by omega⟩
  exact bound hn h (fun act s => price hn act s)

theorem polynomial (test : Target r A B d) : PolynomialMaxwell := by
  obtain ⟨_,inc⟩ := recurrence test
  exact JointWeakDeleteGrowth.polynomial inc

theorem forced (no : ¬PolynomialMaxwell) (r A B d : ℕ) :
    ∃ᶠ n : ℕ in atTop, ∃ _inst : NeZero n,
      ∀ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maxCount n) → Space)
        (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (a : Plane), Ready p q → DeleteStart.Full p q →
        Floor p q τ → Hub q j → Cheap s τ a → ∀ i ∈ senders j,
          A*maxCount n + B*n^d < n * JointMixedMatch.amount s τ i j r a := by
  have fail : ¬Target r A B d := fun h => no (polynomial h)
  unfold Target Test at fail
  push Not at fail
  exact fail

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedOne
