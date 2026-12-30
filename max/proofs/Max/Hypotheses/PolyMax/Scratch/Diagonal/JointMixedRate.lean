import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDropped
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedOne

/-! # K231 with the exact depth in the coefficient

Keep the dyadic denominator D through the recurrence. The
angular contribution to ΔM is at most 69.305 M/D, plus the
polynomial fee. The last 0.001 M/D covers passing from n−1 to n donors in
the common-star estimate. The same bearing is used throughout.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRate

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

variable {n A B d : ℕ}

/-- The recurrence only needs a price v for the increment after
the same observed labels are discarded. -/
theorem charge [NeZero n] (hn : 200000000 ≤ n) {K v : ℕ}
    {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin (maxCount n) → Space}
    {τ : ℝ} {a : Plane} (s : Sample p q 0 z) (ok : Ready p q)
    (h : Floor p q τ) (obs : Cheap s τ a)
    (cost : JointMixedCost.cost s ≤ K*n^55)
    (step : change n ≤ 2*v + 2*(dropped s τ 8 a).card + 1)
    (high : 2000*linear n*(n*v) ≤
      (1000*linear n*A+n)*maxCount n + 2000*linear n*B*n^d) :
    1000*linear n*n*change n ≤ (1000*linear n*A+69305*n)*maxCount n +
      (2000*B+20000*K+1000)*linear n*n^(max d 56) := by
  have pay := JointMixedDropped.priced hn ok.prepared.inj ok.prepared.active h s obs
  have pos : 0 < n := by omega
  have exp : 56 ≤ max d 56 := le_max_right ..
  have fee : n*JointMixedCost.cost s ≤ K*n^(max d 56) := by
    apply (Nat.mul_le_mul_left n cost).trans
    rw [mul_left_comm,← pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos exp)
  have upper := high.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_left d 56))) _)
  have extra := Nat.le_self_pow (by omega : max d 56 ≠ 0) n
  apply (Nat.mul_le_mul_left (1000*linear n*n) step).trans
  calc
    _ = 2000*linear n*(n*v) +
        n*(2000*linear n*(dropped s τ 8 a).card) + 1000*linear n*n := by ring
    _ ≤ ((1000*linear n*A+n)*maxCount n + 2000*linear n*B*n^(max d 56)) +
        n*(69304*maxCount n + 20000*linear n*JointMixedCost.cost s) +
        1000*linear n*n^(max d 56) :=
      Nat.add_le_add (Nat.add_le_add upper (Nat.mul_le_mul_left _ pay))
        (Nat.mul_le_mul_left _ extra)
    _ = (1000*linear n*A+69305*n)*maxCount n +
        (2000*B+1000)*linear n*n^(max d 56) + 20000*linear n*(n*JointMixedCost.cost s) := by ring
    _ ≤ _ := (Nat.add_le_add_left (Nat.mul_le_mul_left _ fee) _).trans_eq (by ring)

theorem advance [NeZero n] (hn : 200000000 ≤ n) {K : ℕ}
    {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin (maxCount n) → Space}
    {τ : ℝ} {j i : Fin n} {a : Plane} (s : Sample p q 0 z) (ok : Ready p q)
    (f : DeleteStart.Full p q) (h : Floor p q τ) (dir : Directed q i j) (obs : Cheap s τ a)
    (cost : JointMixedCost.cost s ≤ K*n^55)
    (high : 2000*linear n*(n*amount s τ i j 8 a) ≤
      (1000*linear n*A+n)*maxCount n + 2000*linear n*B*n^d) :
    1000*linear n*n*change n ≤ (1000*linear n*A+69305*n)*maxCount n +
      (2000*B+20000*K+1000)*linear n*n^(max d 56) := by
  have step := JointMixedMatch.one (by omega) ok f s dir τ 8 a
  exact charge hn s ok h obs cost step high

theorem bound [NeZero n] (hn : 200000000 ≤ n) (test : JointMixedOne.Test n 8 A B d) {K : ℕ}
    (cost : ∀ {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin (maxCount n) → Space},
      (∃ i, q i ≠ 0) → ∀ s : Sample p q 0 z, JointMixedCost.cost s ≤ K*n^55) :
    1000*linear n*n*change n ≤ (1000*linear n*(2*A)+69305*n)*maxCount n +
      (2000*B+20000*K+1000)*linear n*n^(max d 56) := by
  obtain ⟨p,q,z,s,τ,j,a,ok,f,h,big,obs,i,mem,cheap⟩ := test
  have dir : Directed q i j := ⟨(Finset.mem_erase.mp mem).1,big i⟩
  apply advance hn s ok f h dir obs (cost ⟨0,ok.prepared.active 0⟩ s)
  apply (Nat.mul_le_mul_left (2000*linear n) cheap).trans
  rw [add_mul,add_right_comm,show 1000*linear n*(2*A)*maxCount n +
      2000*linear n*B*n^d = 2000*linear n*(A*maxCount n+B*n^d) by ring]
  exact Nat.le_add_right ..

theorem recurrence (test : JointMixedOne.Target 8 A B d) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, 1000*linear n*n*(maxCount n - maxCount (n-1)) ≤
      (1000*linear n*(2*A)+69305*n)*maxCount n + C*linear n*n^(max d 56) := by
  obtain ⟨K,price⟩ := JointPolynomialCrowd.bounds
  refine ⟨2000*B+20000*K+1000,?_⟩
  filter_upwards [test,eventually_ge_atTop 200000000] with n h hn
  letI : NeZero n := ⟨by omega⟩
  exact bound hn h (fun act s => price (by omega) act s)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRate
