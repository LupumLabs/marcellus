import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSharp

/-! # Uniform four-base valuation estimate

Let T bound the bit height of the four rational bases and n the bit
length of the signed exponents. For positive principal units at depth
one, two or three, the nontrivial product minus one has valuation below
2^730 T^12 n^70. At two the depth must be at least two. If an auxiliary
size exceeds 2ⁿ, a direct rational numerator bound replaces the determinant.
The number of bases in this estimate is fixed.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixUniform

open SixMatrix SixPrimitive SixSchedule

set_option autoImplicit false
set_option exponentiation.threshold 800
noncomputable section

variable {T n p s : ℕ}

def A (T n : ℕ) := 2 * T * (T * L n ^ 2) ^ 2

def H (T n : ℕ) := 2 * A T n

def bound (T n : ℕ) := 2 ^ 730 * T ^ 12 * n ^ 70

theorem first (hn : 16 ≤ n) (ht : 0 < T) : T ≤ A T n := by
  have := Lpos hn
  exact le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem next (T n : ℕ) : A T n ≤ H T n := Nat.le_mul_of_pos_left _ (by decide)

theorem narrow_cap (T n : ℕ) :
    2 * A T n * (A T n * L n ^ 2) ≤ SixPair.cap n (H T n) := by
  unfold SixPair.cap H
  exact le_trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (show A T n ≤ 2 * A T n by omega))) (by ring_nf; exact le_rfl)

theorem planar_cap (hn : 16 ≤ n) (ht : 0 < T) :
    T * q n T * 4 ≤ SixPair.cap (2 * n) (H T n) := by
  have eq : T * q n T * 4 = 8 * T ^ 4 * L n ^ 6 := by unfold q; ring
  have sm : 8 * T ^ 4 * L n ^ 6 ≤ H T n ^ 2 * L n ^ 2 := by
    rw [show H T n ^ 2 * L n ^ 2 = 16 * T ^ 6 * L n ^ 10 by unfold H A; ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide)))
      (Nat.pow_le_pow_right (Lpos hn) (by decide))
  rw [eq]
  exact sm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (SixSharp.line_le n) _))

theorem cost (T n : ℕ) : 4 * V (2 * n) (H T n) = bound T n := by
  unfold bound V K H A L
  ring

theorem pay (hn : 16 ≤ n) (ht : 0 < T) (small : s ≤ 3) :
    s * V (2 * n) (H T n) + 5 * n ≤ bound T n := by
  rw [← cost]
  have pos := ht.trans_le ((first hn ht).trans (next T n))
  have hk := (Lpos (n := 2 * n) (by omega)).trans_le (Klarge (2 * n) pos)
  have e : 5 * n ≤ V (2 * n) (H T n) :=
    le_trans (by omega : 5 * n ≤ 256 * (2 * n)) (Nat.le_mul_of_pos_right _ hk)
  linarith only [e, Nat.mul_le_mul_right (V (2 * n) (H T n)) small]

theorem direct (hn : 16 ≤ n) (ht : 0 < T) (hi : 2 ^ n ≤ max (H T n) (q n T)) :
    T * 2 ^ n * 4 ≤ bound T n := by
  have le : max (H T n) (q n T) ≤ 4 * T ^ 3 * L n ^ 6 := by
    refine max_le ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)))
    rw [show H T n = 4 * T ^ 3 * L n ^ 4 by unfold H A; ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Lpos hn) (by decide))
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hi.trans le))).trans ?_
  rw [show T * (4 * T ^ 3 * L n ^ 6) * 4 = 2 ^ 184 * T ^ 4 * n ^ 18 by unfold L; ring]
  unfold bound
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide))
    (Nat.pow_le_pow_right ht (by decide))) (Nat.pow_le_pow_right (by omega) (by decide))

theorem valuation [Fact p.Prime] (hs : 0 < s) (even : p = 2 → 2 ≤ s) (small : s ≤ 3)
    (hn : 16 ≤ n) (ht : 0 < T) {γ : Roots 3} {c : Keys 3} (h : Data p s n T γ c) :
    padicValRat p (form γ c - 1) < (bound T n : ℤ) := by
  by_cases big : max (H T n) (q n T) ≤ 2 ^ n
  swap
  · have v := SixRational.low (p := p) (SixRational.positive h.pos c) h.nontrivial
      (SixRational.bound h.height h.key)
    exact v.trans_le (Nat.cast_le.mpr (direct hn ht (le_of_not_ge big)))
  obtain ⟨size, width⟩ := max_le_iff.mp big
  have pa := ht.trans_le (first hn ht)
  have ph := pa.trans_le (next T n)
  have inc := (first hn ht).trans (next T n)
  have short := SixPair.bound (p := p) hs even hn ph size (narrow_cap T n)
  have triple := SixDescent.descend hs even (next T n)
    (SixStep.three hs hn pa ((next T n).trans size)
      (show A T n ≤ 2 * A T n * (A T n * L n ^ 2) from
        (next T n).trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos pa (Nat.pow_pos (Lpos hn)))))
      le_rfl) short
  have dn : 16 ≤ 2 * n := by omega
  have pair := SixPair.bound (p := p) hs even dn ph
    (size.trans (Nat.pow_le_pow_right (by decide) (by omega))) (planar_cap hn ht)
  obtain ⟨β, b, h', _, pivot, loss⟩ := normalize hs even h
  have nz : b (Fin.last 3) ≠ 0 := fun z => pivot (z.symm ▸ dvd_zero _)
  have growth := Nat.mul_le_mul_left s (SixSharp.larger n (H T n))
  have end' := pay hn ht small
  have narrow (reduce : SixPeel.Lower p s n (A T n) β b) :
      padicValRat p (form γ c - 1) < (bound T n : ℤ) := by
    obtain ⟨δ, a, good, le⟩ := reduce
    have v := triple δ a good
    omega
  by_cases eq : β 0 = 1
  · exact narrow (SixPeel.drop h' (first hn ht) eq)
  rcases SixRefine.alternative hn ht nz h'.pos eq with m | rel | plane
  · have v := SixStep.selected hs le_rfl hn ht (inc.trans size) h' pivot m
    unfold SixStep.Low at v
    have up := Nat.mul_le_mul_left s (SixDescent.grow (n := n) inc)
    omega
  · exact narrow (SixPeel.lower hs h' le_rfl rel)
  obtain ⟨δ, a, good, le⟩ := SixRefine.planar hs h' width le_rfl plane
  have v := pair δ a good
  omega

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixUniform
