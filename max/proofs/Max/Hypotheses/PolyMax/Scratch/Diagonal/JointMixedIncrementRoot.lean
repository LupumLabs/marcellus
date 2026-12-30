import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedHigh

/-! # Increment bound with a single copy of the weighted losses

The original root survives on the shortened array unless its own
continuation stops. New roots are not used. The missing angular weight
is charged at full sender count before the one-step recurrence.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedIncrementRoot

open Electrostatics Level Challenge RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed JointMixedOwners JointMixedStar
open JointPolynomialCrowd JointMixedReached RayDirection RayReached
open JointMixedRoot JointMixedOverlap
open JointMixedAccount
open JointPolynomialPrice JointTailRoster JointWeakFloor JointTailSlice RayPartition
open JointMixedCost JointMixedDeficit
open JointMixedStrong JointWeakDeleteGeneric SignSpread
open JointWeakDeleteTips JointWeakDeleteInventory
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n A B a : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin (maxCount n) → Space} {i j : Fin n} {τ : ℝ}

omit [NeZero n] in
theorem exchange (s : Sample p q 0 z) (j : Fin n) :
    JointMixedRoot.total s j =
      ∑ i ∈ senders j, ((rows s).filter (stopsAt p q i j)).card := by
  calc
    _ = ∑ x ∈ rows s, ∑ i ∈ senders j, if stopsAt p q i j x then 1 else 0 := by
      simp [JointMixedRoot.total,losses,send,Finset.sum_boole]
    _ = _ := by rw [Finset.sum_comm]; simp [Finset.sum_boole]

omit [NeZero n] in
theorem identify (r : Ready p q) (f : DeleteStart.Full p q) (s : Sample p q 0 z)
    (d : Directed q i j) :
    (rows s).filter (stopsAt p q i j) = lost r d := by
  ext x
  rw [Finset.mem_filter,inventory r f s,listed]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨t,y,root,_⟩ := h
  exact (JointWeakDeletePartition.member r.prepared.initial).mpr root.1

omit [NeZero n] in
theorem actual (hn : 2 ≤ n) (r : Ready p q) (f : DeleteStart.Full p q) (s : Sample p q 0 z)
    (big : Hub q j) : (n-1) * change n ≤ JointMixedRoot.total s j := by
  have one (i) (hi : i ∈ senders j) :
      change n ≤ ((rows s).filter (stopsAt p q i j)).card := by
    have d : Directed q i j := ⟨(Finset.mem_erase.mp hi).1,big i⟩
    rw [identify r f s d]
    exact JointMixedReached.price hn r f d
  have sum := Finset.sum_le_sum one
  rwa [Finset.sum_const,smul_eq_mul,JointMixedStar.count,← exchange] at sum

theorem bound (hn : 128 ≤ n) (r : Ready p q) (f : DeleteStart.Full p q)
    (s : Sample p q 0 z) (big : Hub q j) (h : Floor p q τ)
    (cap : JointMixedRoot.weighted s τ j ≤ ↑(A*maxCount n+B*n^a : ℕ)) :
    n*change n ≤ (A+65)*maxCount n + (B*n^a+n*JointMixedCost.cost s) := by
  have total := (JointMixedDiscount.total hn r.prepared.inj r.prepared.active h s j).trans
    (add_le_add cap le_rfl)
  have nat : JointMixedRoot.total s j ≤ A*maxCount n+B*n^a +
      (64*maxCount n + n*JointMixedCost.cost s) := by exact_mod_cast total
  have le := (actual (by omega) r f s big).trans nat
  calc
    _ = (n-1)*change n + change n := by rw [← Nat.succ_mul,show (n-1).succ = n by omega]
    _ ≤ _ := Nat.add_le_add le (show change n ≤ maxCount n from Nat.sub_le ..)
    _ = _ := by ring

omit [NeZero n] in
theorem recurrence (h : JointMixedTarget.Target A B a) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, n * (maxCount n - maxCount (n-1)) ≤
      (A+65)*maxCount n + C*n^(max a 56) := by
  obtain ⟨K,price⟩ := JointPolynomialCrowd.bounds
  refine ⟨B+K,?_⟩
  filter_upwards [h,eventually_ge_atTop 128] with n test hn
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨p,q,z,s,τ,j,r,f,g,hub,cap⟩ := test
  apply (bound hn r f s hub g cap).trans
  apply Nat.add_le_add_left
  rw [add_mul]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
  apply (Nat.mul_le_mul_left n (price hn ⟨0,r.prepared.active 0⟩ s)).trans
  rw [mul_left_comm n,← pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right ..))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedIncrementRoot
