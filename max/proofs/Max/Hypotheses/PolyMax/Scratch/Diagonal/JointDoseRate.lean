import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseReturns

/-! # Charge every omitted start just once

One and the same shortened array contains all saved starts and
both positions of every credited pair. Use its legal inventory
directly. No correction for missed packing edges is necessary.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseRate

open Electrostatics Challenge Level RaySurface SignSpread Filter
open JointWeakDeleteGeneric JointWeakFloor JointMixedStar JointMixedNetwork JointMixedKept
open JointCycleEnds JointCycleInventory JointCycleStar JointOrderFamily JointDoseDebit
open JointPolynomialPrice JointCycleLargest
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {m M k R a J K A B d : ℕ}

theorem inventory {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
    {z : Fin (maxCount n) → Space} (s : Sample p q 0 z) (b : ℝ) (u : Plane) :
    (dropped s b 8 u).card + (kept s b 8 u).card = maxCount n := by
  have sub : kept s b 8 u ⊆ JointTailCensus.rows s :=
    fun _ h => (JointMixedKept.member s h).1
  rw [dropped,Finset.card_sdiff_add_card_eq_card sub,JointTailCensus.count]

theorem bound {n : ℕ} [NeZero n] (hn : 200000000 ≤ n)
    {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin (maxCount n) → Space}
    (s : Sample p q 0 z) {b : ℝ} {u : Plane} (r : Ready p q) (floor : Floor p q b)
    (obs : Cheap s b u) (cost : JointMixedCost.cost s ≤ K*n^55)
    (low : n*((kept s b 8 u).card - maxCount (n-1)) ≤ A*maxCount n + B*n^d) :
    2000*linear n*n*(maxCount n - maxCount (n-1)) ≤
      (2000*linear n*A+69304*n)*maxCount n + (2000*B+20000*K)*linear n*n^(max d 56) := by
  have hi := JointMixedDropped.priced hn r.prepared.inj r.prepared.active floor s obs
  have pos := NeZero.pos n
  have fee : n*JointMixedCost.cost s ≤ K*n^(max d 56) := by
    apply (Nat.mul_le_mul_left n cost).trans
    rw [mul_left_comm,← pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_right ..))
  have price := low.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_left d 56))) _)
  have old := inventory s b u
  have diff : maxCount n - maxCount (n-1) ≤
      ((kept s b 8 u).card - maxCount (n-1)) + (dropped s b 8 u).card := by omega
  apply (Nat.mul_le_mul_left _ diff).trans
  calc
    _ = 2000*linear n*(n*((kept s b 8 u).card - maxCount (n-1))) +
        n*(2000*linear n*(dropped s b 8 u).card) := by ring
    _ ≤ 2000*linear n*(A*maxCount n+B*n^(max d 56)) +
        n*(69304*maxCount n + 20000*linear n*JointMixedCost.cost s) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ price) (Nat.mul_le_mul_left _ hi)
    _ = (2000*linear n*A+69304*n)*maxCount n + 2000*B*linear n*n^(max d 56) +
        20000*linear n*(n*JointMixedCost.cost s) := by ring
    _ ≤ _ := (Nat.add_le_add_left (Nat.mul_le_mul_left _ fee) _).trans_eq (by ring)

theorem recurrence (h : JointDoseTarget.Target M k R a J K A B d) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, 2000*linear n*n*(maxCount n - maxCount (n-1)) ≤
      (2000*linear n*A+69304*n)*maxCount n + C*linear n*n^(max d 56) := by
  obtain ⟨W,cost⟩ := JointPolynomialCrowd.bounds
  obtain ⟨N,large⟩ := eventually_atTop.mp h
  refine ⟨2000*B+20000*W,?_⟩
  filter_upwards [eventually_ge_atTop (N+2),eventually_ge_atTop 200000000] with n hn high
  cases n with
  | zero => omega
  | succ m =>
    letI : NeZero m := ⟨by omega⟩
    obtain ⟨p,q,z,s,τ,j,u,r,big,_,g,o,P,F,hf,l,low⟩ := large m (by omega)
    have cap := JointDoseReturns.supply big hf.large.1.sub hf.good (P l).largest.1
    refine bound high s r g o (cost (by omega) ⟨0,r.prepared.active 0⟩ s)
      (le_trans (Nat.mul_le_mul_left _ ?_) low)
    rw [Nat.succ_sub_one,Nat.sub_sub]
    exact Nat.sub_le_sub_left cap _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseRate
