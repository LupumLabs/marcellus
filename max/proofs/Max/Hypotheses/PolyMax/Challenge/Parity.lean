import Max.Hypotheses.PolyMax.Challenge.Maximum
import Max.Hypotheses.PolyMax.Index

/-! # Parity of a maximizing array

An arbitrarily small perturbation can give nonzero total charge while
retaining the full extremal count. For nonzero total charge, the index
at infinity and the index of each pole are odd.
-/

namespace Max.Hypotheses.PolyMax.Challenge

open Electrostatics Index Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

private theorem sign_eq (a : ℝ) (nz : a ≠ 0) :
    orientation a = 1 - 2 * ((if a < 0 then 1 else 0 : ℕ) : ℝ) := by
  rcases nz.lt_or_gt with neg|pos
  · norm_num [orientation,neg,neg.not_gt]
  · norm_num [orientation,pos,pos.not_gt]

/-- The contribution at infinity is even for a pure dipole, odd for a monopole. -/
theorem parity_of_far (inj : Function.Injective p) (active : ∀ i, q i ≠ 0)
    (far : ∑ i, q i ≠ 0 ∨ ∑ i, q i • p i ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    ∃ S : Finset Space, (S : Set Space) = equilibria q p ∧
      (S.card + if ∑ i, q i = 0 then 0 else 1) % 2 = n % 2 := by
  obtain ⟨S,all,count⟩ := count_from_positive inj active far reg
  refine ⟨S,Set.ext fun x => (all x).trans mem_iff.symm,?_⟩
  let neg := ∑ i, (if q i < 0 then 1 else 0 : ℕ)
  let negFar : ℕ := if ∑ i, q i < 0 then 1 else 0
  let pos := (S.filter fun x => 0 < (fderiv ℝ (field p q) x).det).card
  have charge : ∑ i, orientation (q i) = (n : ℝ) - 2 * neg := by
    rw [sum_congr rfl (fun i _ => sign_eq (q i) (active i)),sum_sub_distrib,← mul_sum]
    simp only [neg, Nat.cast_sum, sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin]
  rw [charge] at count
  split_ifs with mass
  · rw [mass,show orientation 0 = 0 by simp [orientation],add_zero] at count
    change (S.card : ℝ) = 2 * pos + (n - 2 * (neg : ℝ)) at count
    have eq : S.card + 2*neg = 2*pos + n := by
      exact_mod_cast (show (S.card : ℝ) + 2*neg = 2*pos + n by linarith only [count])
    omega
  rw [sign_eq _ mass] at count
  change (S.card : ℝ) + (1 - 2 * negFar) = 2 * pos + (n - 2 * (neg : ℝ)) at count
  have eq : S.card + 1 + 2*neg = 2*pos + n + 2*negFar := by
    exact_mod_cast (show (S.card : ℝ) + 1 + 2*neg = 2*pos + n + 2*negFar by linarith only [count])
  omega

theorem regular_parity (inj : Function.Injective p) (active : ∀ i, q i ≠ 0)
    (mass : ∑ i, q i ≠ 0) (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    ∃ S : Finset Space, (S : Set Space) = equilibria q p ∧ (S.card + 1) % 2 = n % 2 := by
  simpa only [if_neg mass] using parity_of_far inj active (.inl mass) reg

theorem maxCount_parity (hn : 0 < n) : (maxCount n + 1) % 2 = n % 2 := by
  obtain ⟨C,_,gp,_,mass,size⟩ := maxCount_certified 0 hn
  obtain ⟨S,all,parity⟩ := regular_parity gp.injective gp.active mass gp.nondegenerate
  rw [← all,Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] at size
  rwa [← size]

/-- An array at n+1 retaining the old maximum must beat it strictly. -/
theorem exceeds_maxCount {a : Fin (n+1) → Space} {r : Fin (n+1) → ℝ} (hn : 0 < n)
    (gp : RegularPosition a r) (mass : ∑ i, r i ≠ 0)
    (retain : (maxCount n : ℕ∞) ≤ (equilibria r a).encard) :
    (maxCount n : ℕ∞) < (equilibria r a).encard := by
  obtain ⟨S,all,parity⟩ := regular_parity gp.injective gp.active mass gp.nondegenerate
  rw [← all,Set.encard_coe_eq_coe_finsetCard] at retain ⊢
  rw [ENat.coe_le_coe] at retain
  apply ENat.coe_lt_coe.mpr
  have old := maxCount_parity hn
  omega

end
end Max.Hypotheses.PolyMax.Challenge
