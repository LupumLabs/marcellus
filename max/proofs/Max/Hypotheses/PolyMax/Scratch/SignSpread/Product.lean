import Max.Hypotheses.PolyMax.Scratch.SignSpread.Modular
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Product bound for losses of matrix rank

A single nonsingular integer certificate has one determinant. Factoring it
modulo many pairwise coprime moduli uses the size of that same determinant.
The prime specialization records the exact local ranks. At prime powers a
factorization over the whole residue ring is required.

This elementary comparison does not derive modular factorizations from
real approximations or assume that a Coulomb root has integral coordinates.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Product

open Finset Modular

set_option autoImplicit false
noncomputable section

variable {n t : ℕ} {A : Square n ℤ} {ι : Type*} {P : Finset ι} {m r : ι → ℕ}

theorem divides (pos : ∀ i ∈ P, 0 < m i)
    (cop : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Nat.Coprime (m i) (m j))
    (localRank : ∀ i ∈ P, Compressed A (m i) (r i)) :
    (∏ i ∈ P, m i ^ (n - r i)) ∣ A.det.natAbs := by
  apply Int.natCast_dvd.mp
  rw [Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro i hi j hj ne
    exact ((cop i hi j hj ne).pow _ _).isCoprime
  intro i hi
  rw [Nat.cast_pow]
  exact divisibility (pos i hi) (localRank i hi)

theorem magnitude (reg : A.det ≠ 0) (pos : ∀ i ∈ P, 0 < m i)
    (cop : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Nat.Coprime (m i) (m j))
    (localRank : ∀ i ∈ P, Compressed A (m i) (r i)) :
    ∏ i ∈ P, m i ^ (n - r i) ≤ A.det.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr reg) (divides pos cop localRank)

theorem logarithmic (reg : A.det ≠ 0) (pos : ∀ i ∈ P, 0 < m i)
    (cop : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Nat.Coprime (m i) (m j))
    (localRank : ∀ i ∈ P, Compressed A (m i) (r i)) :
    ∑ i ∈ P, ((n - r i : ℕ) : ℝ) * Real.log (m i) ≤ Real.log A.det.natAbs := by
  have bound := magnitude reg pos cop localRank
  have live (i) (hi : i ∈ P) : 0 < (m i : ℝ) := by exact_mod_cast pos i hi
  have cast : (∏ i ∈ P, (m i : ℝ) ^ (n - r i)) ≤ A.det.natAbs := by exact_mod_cast bound
  have log := Real.log_le_log (prod_pos fun i hi => pow_pos (live i hi) _) cast
  rw [Real.log_prod (fun i hi => (pow_pos (live i hi) _).ne')] at log
  simpa only [Real.log_pow] using log

/-- A prime needs no chosen factorization. Use the rank over its residue field. -/
theorem primes (reg : A.det ≠ 0) (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, ((n - (reduce p A).rank : ℕ) : ℝ) * Real.log p ≤ Real.log A.det.natAbs := by
  apply logarithmic (m := id) (r := fun p => (reduce p A).rank) reg
    (fun p hp => (prime p hp).pos) (fun p hp q hq => (Nat.coprime_primes
      (prime p hp) (prime q hq)).mpr)
  intro p hp
  letI : Fact p.Prime := ⟨prime p hp⟩
  exact factors (reduce p A)

/-- If the product of the moduli exceeds the square of the geometric
mean cost per row, the dimension is at most twice the common rank cap. -/
theorem twice (reg : A.det ≠ 0) (pos : ∀ i ∈ P, 0 < m i)
    (cop : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Nat.Coprime (m i) (m j))
    (localRank : ∀ i ∈ P, Compressed A (m i) t)
    (gain : A.det.natAbs ^ 2 < (∏ i ∈ P, m i)^n) : n ≤ 2*t := by
  have b := magnitude (r := fun _ => t) reg pos cop localRank
  rw [Finset.prod_pow] at b
  by_contra! h
  apply gain.not_ge
  have le : n ≤ (n-t)*2 := by omega
  exact (Nat.pow_le_pow_right (prod_pos pos) le).trans
    (by rw [pow_mul]; exact Nat.pow_le_pow_left b _)

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Product
