import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixMatrix
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Envelope

/-! # Elementary binary size bound for the compensated determinant

The multiplicative cost of one base is at most R L times its bit height.
Every additive coordinate costs at most A bits. The factor for the number
of determinant terms is bounded using the upper size of the row set.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixArch

open SixMatrix

set_option autoImplicit false
noncomputable section

variable {d K L R n H A B : ℕ} {c : Keys d} {γ : Roots d} {m : Input d}

theorem coordinate (size : ∀ i, (c i).natAbs ≤ 2 ^ n) (width : ∀ i, m i ≤ R)
    (bits : 2 * 2 ^ n * R ≤ 2 ^ A) (i : Fin d) : (coord c m i).natAbs ≤ 2 ^ A := by
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  refine (Nat.add_le_add (Nat.mul_le_mul (size _) (width _))
    (Nat.mul_le_mul (size _) (width _))).trans ?_
  exact (show 2 ^ n * R + 2 ^ n * R = 2 * 2 ^ n * R by ring).le.trans bits

theorem paid_bits (height : ∀ i, OneClear.height (γ i) ≤ 2 ^ H) (width : ∀ i, m i ≤ R) :
    (paid γ R m).natAbs ≤ 2 ^ (H * R * (d + 1)) := by
  calc
    _ = ∏ i, (OneClear.compensated (γ i) R (m i)).natAbs := map_prod Int.natAbsHom _ _
    _ ≤ ∏ _i : Fin (d + 1), (2 ^ H) ^ R := Finset.prod_le_prod' fun i _ =>
      (OneClear.bounded _ (width i)).trans (Nat.pow_le_pow_left (height i) _)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul, pow_mul]

theorem entry_bits (size : ∀ i, (c i).natAbs ≤ 2 ^ n) (height : ∀ i, OneClear.height (γ i) ≤ 2 ^ H)
    (width : ∀ i, m i ≤ R) (bits : 2 * 2 ^ n * R ≤ 2 ^ A) (budget : H * R * L ≤ B)
    (dim : d ≤ 3) {k : Fin d → ℕ} {l : ℕ} (deg : (∑ i, k i) < K) (exp : l < L) :
    (entry γ c R k l m).natAbs ≤ 2 ^ (A * K + 4 * B) := by
  rw [entry, Int.natAbs_mul, Int.natAbs_pow, pow_add]
  apply Nat.mul_le_mul
  · calc
      _ = ∏ i, (coord c m i ^ k i).natAbs := map_prod Int.natAbsHom _ _
      _ ≤ ∏ i, (2 ^ A) ^ k i := Finset.prod_le_prod' fun i _ => by
        rw [Int.natAbs_pow]
        exact Nat.pow_le_pow_left (coordinate size width bits i) _
      _ ≤ _ := by
        rw [Finset.prod_pow_eq_pow_sum, pow_mul]
        exact Nat.pow_le_pow_right (by positivity) deg.le
  refine (Nat.pow_le_pow_left (paid_bits height width) _).trans ?_
  rw [← pow_mul, mul_right_comm]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  rw [mul_comm 4]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left _ exp.le).trans budget) (by omega)

variable {I : Type} [Fintype I] [DecidableEq I] {k : I → Fin d → ℕ} {l : I → ℕ}
variable {e : I → Input d}

omit [DecidableEq I] in
theorem count (dim : d ≤ 3) (pos : 0 < K) (le : L ≤ K) (shape : Shape d K L R k l e) :
    Fintype.card I ≤ 2 ^ (4 * K) := by
  refine shape.upper.trans ((Nat.mul_le_mul le (Nat.pow_le_pow_right pos dim)).trans ?_)
  rw [mul_comm 4, pow_mul, ← pow_succ']
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _

theorem determinant (size : ∀ i, (c i).natAbs ≤ 2 ^ n) (height : ∀ i, OneClear.height (γ i) ≤ 2 ^ H)
    (bits : 2 * 2 ^ n * R ≤ 2 ^ A) (budget : H * R * L ≤ B)
    (dim : d ≤ 3) (pos : 0 < K) (le : L ≤ K) (shape : Shape d K L R k l e) :
    (matrix γ c R k l e).det.natAbs ≤ 2 ^ ((4 * K + A * K + 4 * B) * Fintype.card I) := by
  refine (Envelope.permutation _ (fun _ => 2 ^ (A * K + 4 * B))
    (fun i j => entry_bits size height (shape.width j) bits budget dim
      (shape.additive i) (shape.exponential i))).trans ?_
  rw [Finset.prod_const, Finset.card_univ, ← mul_pow, pow_mul, add_assoc (4 * K),
    pow_add (2 : ℕ) (4 * K)]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (count dim pos le shape)) _

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixArch
