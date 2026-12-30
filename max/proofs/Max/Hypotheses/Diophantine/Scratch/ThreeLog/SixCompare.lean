import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixArch
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixValuation
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Lower

/-! # Comparing determinant sizes with the rectangular rank bound

All margins are integer inequalities. A union of V^d coefficient columns
takes up at most half the rows. After subtracting the polynomial weights,
the resulting lower bound exceeds the binary cost of all entries and the
permutation factor.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixCompare

open SixMatrix SixSeries OneUnit

set_option autoImplicit false
noncomputable section

structure Budget (d K L R n H V A B : ℕ) : Prop where
  dim : d ≤ 3
  pos : 0 < L
  le : L ≤ K
  bits : 2 * 2 ^ n * R ≤ 2 ^ A
  cost : H * R * L ≤ B
  volume : 12 * V ^ d ≤ L * K ^ d
  strict : 2 * (5 * K + A * K + 4 * B) < V

variable {d K L R n H V A B p s : ℕ} {c : Keys d} {γ : Roots d}
variable {I : Type} [Fintype I] {k : I → Fin d → ℕ} {l : I → ℕ} {m : I → Input d}

theorem margin (b : Budget d K L R n H V A B) (shape : Shape d K L R k l m) :
    (4 * K + A * K + 4 * B) * Fintype.card I < gain V k := by
  have kl := b.pos.trans_le b.le
  have np : 0 < Fintype.card I := by
    have high := shape.lower
    have big : 0 < L * K ^ d := Nat.mul_pos b.pos (Nat.pow_pos kl)
    omega
  have half : 2 * V ^ d ≤ Fintype.card I := by
    have := b.volume.trans shape.lower
    omega
  have gr : Fintype.card I ≤ 2 * (Fintype.card I - V ^ d) := by omega
  have r : (∑ i, weight k i) ≤ Fintype.card I * K := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := weight k) (g := fun _ => K)
      (fun i _ => (shape.additive i).le)
  have e : (4 * K + A * K + 4 * B) * Fintype.card I + (∑ i, weight k i) <
      (Fintype.card I - V ^ d) * V := by
    linarith only [Nat.mul_lt_mul_of_pos_right b.strict np, Nat.mul_le_mul_right V gr, r]
  unfold gain target
  omega

theorem valuation [hp : Fact p.Prime] (hs : 0 < s)
    (size : ∀ i, (c i).natAbs ≤ 2 ^ n) (height : ∀ i, OneClear.height (γ i) ≤ 2 ^ H)
    (hg : ∀ i, Principal p s (γ i)) (nz : form γ c ≠ 1) (pivot : ¬(p : ℤ) ∣ c (Fin.last d))
    (b : Budget d K L R n H V A B) (selected : Selected K L R γ c) :
    padicValRat p (form γ c - 1) < ((s * V : ℕ) : ℤ) := by
  obtain ⟨I, fi, eq, k, l, m, shape, nonzero⟩ := selected
  by_contra! high
  have dvd := SixValuation.integer hs hg nz pivot high k l shape.width
  have lower := Lower.size nonzero dvd
  have upper := SixArch.determinant size height b.bits b.cost b.dim
    (b.pos.trans_le b.le) b.le shape
  have big : 2 ^ gain V k ≤ p ^ (s * gain V k) :=
    (Nat.pow_le_pow_left hp.out.two_le _).trans
      (Nat.pow_le_pow_right hp.out.pos (Nat.le_mul_of_pos_left _ hs))
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (margin b shape)).not_ge
    (big.trans (lower.trans upper))

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixCompare
