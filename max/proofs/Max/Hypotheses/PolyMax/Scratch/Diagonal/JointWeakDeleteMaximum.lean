import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteLedger
import Max.Hypotheses.PolyMax.Challenge.Neutral.Maximum
import Max.Hypotheses.PolyMax.Cascade.GainMaximum

/-! # Two disjoint opposite pairs for every oriented deletion

At least five regular survivors must be lost when deleting one label
from a full inventory at n ≥ 4. Hence every edge directed from smaller
to larger absolute strength forces at least two disjoint opposite pairs
on the original regular maximizing array. The unsigned loss is at most
twice the number of pairs plus one, including any debit at the poles.
Ties are allowed with the exceptional connection in `joined`.
No jump hypothesis is used until the last statement.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMaximum

open Electrostatics Challenge SignSpread Filter Finset
open JointWeakDeleteIndex JointWeakDeleteTips JointWeakDeleteLedger
open JointWeakDeleteAtlas JointWeakDeletePartition

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}

theorem five (hn : 4 ≤ n) : maxCount (n-1) + 5 ≤ maxCount n := by
  have h := Cascade.GainMaximum.five (n := n-1) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h

theorem survivors {J : Type} [Fintype J] (hn : 4 ≤ n) {P : Fin (n-1) → Space}
    {Q : Fin (n-1) → ℝ} {y : J → Space}
    (inj : Function.Injective y) (reg : ∀ a, Nondegenerate P Q (y a)) :
    Fintype.card J + 5 ≤ maxCount n :=
  (Nat.add_le_add_right
    (JointWeakDeleteCount.regular_bound (by omega : 0 < n-1) inj reg) 5).trans (five hn)

theorem live (hn : 2 ≤ n) (hp : Function.Injective p) (active : ∀ a, q a ≠ 0)
    (full : DeleteStart.Full p q) : (∑ i, q i) ≠ 0 := by
  intro zero
  have bound := Neutral.isolated_le_maximum hp active zero
  rw [← (isolated_equilibria_finite p q).1.cast_ncard_eq,
    show (isolatedLocus p q).ncard = maxCount n from full,ENat.coe_le_coe] at bound
  exact (Neutral.upper hn).not_ge bound

theorem bill (hn : 2 ≤ n) (hp : Function.Injective p) (active : ∀ a, q a ≠ 0)
    (r : Regular p q) (full : DeleteStart.Full p q) (ne : i ≠ j) :
    maxCount n ≤ maxCount (n-1) + 2 * cost p q (atlas p q i j) + 1 := by
  have eq : (JointWeakDeleteIndex.all p q).card = maxCount n :=
    (Set.ncard_eq_toFinset_card _ (isolated_equilibria_finite p q).1).symm.trans full
  exact eq.symm.trans_le (charge hn hp active (live hn hp active full) r ne)

theorem forced (hn : 4 ≤ n) (hp : Function.Injective p) (active : ∀ a, q a ≠ 0)
    (r : Regular p q) (full : DeleteStart.Full p q) (dir : Directed q i j) :
    ∃ k, Nonempty (Pairs p q i j k) ∧ 2 ≤ k ∧
      maxCount n ≤ maxCount (n-1) + 2*k + 1 := by
  have h := bill (by omega : 2 ≤ n) hp active r full dir.ne
  exact ⟨_,extract hp active r dir,by have := five hn; omega,h⟩

theorem record (hn : 4 ≤ n) (jump : DeleteRate.Jump n d)
    (hp : Function.Injective p) (active : ∀ a, q a ≠ 0)
    (r : Regular p q) (full : DeleteStart.Full p q) (dir : Directed q i j) :
    ∃ k, Nonempty (Pairs p q i j k) ∧ 2 ≤ k ∧ maxCount n < 4*d*(2*k+1) := by
  obtain ⟨k,pairs,lo,hi⟩ := forced hn hp active r full dir
  exact ⟨k,pairs,lo,jump.2.trans_le (Nat.mul_le_mul_left _ (by omega))⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMaximum
