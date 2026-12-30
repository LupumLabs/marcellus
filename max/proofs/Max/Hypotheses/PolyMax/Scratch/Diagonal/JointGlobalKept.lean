import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalRate
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSnapshotTarget

/-! # The initial minority price on the original full retained witness

The depth, weight cutoff, excluded sites and bearing are exactly
those in K231. This estimate holds simultaneously at all the
precisions of K261 and needs no choice of donor.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalKept

open Electrostatics Challenge Level SignSpread RaySurface JointWeakDeleteGeneric
open JointMixedKept JointMixedSectionPrice JointWeakFloor JointTailCensus
open JointPolynomialPrice JointGlobalPartition
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin (maxCount n) → Space} {b : ℝ} {u : Plane}

omit [NeZero n] in
theorem listing (r : Ready p q) (f : DeleteStart.Full p q) (s : Sample p q 0 z) :
    Inventory p q (rows s) := by
  refine ⟨r.prepared.inj,r.prepared.active,Or.inl r.net,?_,JointTailCensus.regular s⟩
  rw [JointMixedReached.inventory r f s]
  exact fun _ => JointWeakDeletePartition.member r.prepared.initial

theorem removed (hn : 200000000 ≤ n) (r : Ready p q) (h : Floor p q b)
    (s : Sample p q 0 z) (obs : Cheap s b u) :
    n * (dropped s b 8 u).card ≤ 70 * maxCount n + 20 * n * JointMixedCost.cost s := by
  have amt := JointMixedDropped.priced hn r.prepared.inj r.prepared.active h s obs
  obtain ⟨lo,hi⟩ := JointPolynomialPrice.range n
  have low := Nat.mul_le_mul_right (dropped s b 8 u).card hi.le
  have high := Nat.mul_le_mul_right (JointMixedCost.cost s) lo
  rw [mul_assoc 2000, mul_assoc 20000] at amt
  rw [mul_assoc] at low
  rw [mul_assoc 20]
  omega

theorem lower :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin (maxCount n) → Space} {b : ℝ} {u : Plane}, 200000000 ≤ n →
      Ready p q → DeleteStart.Full p q → Floor p q b →
      ∀ s : Sample p q 0 z, Cheap s b u → ∀ l ≤ 18,
      n * maxCount n ≤ 2 * (n * charge p q (kept s b 8 u) 18 l) + 140 * maxCount n +
        K*n^(max 56 (3*l+8)) := by
  obtain ⟨K,all⟩ := JointGlobalRate.all
  obtain ⟨B,price⟩ := JointPolynomialCrowd.bounds
  refine ⟨40*B+K,?_⟩
  intro n _ p q z b u hn r f h s obs l le
  have sub : kept s b 8 u ⊆ rows s := fun _ hx => (JointMixedKept.member s hx).1
  have low := all (listing r f s) sub l le
  rw [JointTailCensus.count] at low
  have fee : JointMixedCost.cost s ≤ B*n^55 := price (by omega) ⟨0,r.prepared.active 0⟩ s
  have loss := (removed hn r h s obs).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ fee) _)
  have exp : max 55 (3*l+7) + 1 = max 56 (3*l+8) := by omega
  have big := Nat.pow_le_pow_right (NeZero.pos n) (le_max_left 56 (3*l+8))
  apply (Nat.mul_le_mul_left n low).trans
  rw [mul_add,mul_add,mul_left_comm n 2,mul_left_comm n 2,mul_left_comm n K,
    ← pow_succ',exp,add_mul]
  change 2 * _ + 2 * (n * (dropped s b 8 u).card) + _ ≤ _
  rw [mul_assoc 20,mul_left_comm n B,← pow_succ',show (55 : ℕ) + 1 = 56 by decide] at loss
  have more := Nat.mul_le_mul_left B big
  rw [mul_assoc 40]
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalKept
