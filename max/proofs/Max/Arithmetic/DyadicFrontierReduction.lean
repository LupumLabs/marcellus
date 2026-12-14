import Max.Arithmetic.DyadicFrontier
import Mathlib.Logic.Equiv.Fintype

/-!. Determinantal divisors of the full difference matrix with three frontier rows. -/

namespace Max.Arithmetic.DyadicFrontier

open Matrix

set_option autoImplicit false

section

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A diagonal interior forces its entire column set. Entries below that diagonal
can be arbitrary, so no division is needed to clear the boundary rows. -/
theorem diagonal_iff (d : ℤ) (w : I → ℤ) (C : Matrix J I ℤ) (B : Matrix J K ℤ) :
    (∀ f : I ⊕ J → I ⊕ K,
      d ∣ ((fromBlocks (diagonal w) 0 C B).submatrix id f).det) ↔
    (∀ g : J → K, d ∣ (∏ i, w i) * (B.submatrix id g).det) := by
  let M := fromBlocks (diagonal w) 0 C B
  have block (g : J → K) :
      (M.submatrix id (Sum.map id g)).det = (∏ i, w i) * (B.submatrix id g).det := by
    have e : M.submatrix id (Sum.map id g) =
        fromBlocks (diagonal w) 0 C (B.submatrix id g) := by
      ext (i | j) (k | l) <;> rfl
    rw [e, det_fromBlocks_zero₁₂, det_diagonal]
  constructor
  · intro h g
    rw [← block g]
    exact h _
  intro h f
  change d ∣ (M.submatrix id f).det
  by_cases hf : Function.Injective f
  · by_cases hall : ∀ i, ∃ j, f j = Sum.inl i
    · choose u hu using hall
      have hi : Function.Injective u := fun i j e => Sum.inl.inj <|
        (hu i).symm.trans ((congrArg f e).trans (hu j))
      obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair Sum.inl u Sum.inl_injective hi
      have right (j : J) : ∃ k, f (σ (Sum.inr j)) = Sum.inr k := by
        cases e : f (σ (Sum.inr j)) with
        | inr k => exact ⟨k, rfl⟩
        | inl i =>
          rw [← hu i, ← hσ] at e
          exact (Sum.inr_ne_inl (σ.injective (hf e))).elim
      choose g hg using right
      have e : M.submatrix id f = (M.submatrix id (Sum.map id g)).submatrix id σ.symm := by
        have e' : f = Sum.map id g ∘ σ.symm := by
          apply (Equiv.surjective σ).injective_comp_right
          funext j
          simp only [Function.comp_apply, Equiv.symm_apply_apply]
          cases j with
          | inl i => rw [hσ, hu]; rfl
          | inr j => exact hg j
        rw [e']
        rfl
      rw [e, det_permute', block]
      exact dvd_mul_of_dvd_right (h g) _
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      suffices (M.submatrix id f).det = 0 by rw [this]; exact dvd_zero _
      apply det_eq_zero_of_row_eq_zero (Sum.inl i)
      intro j
      simp only [M, submatrix_apply, id_eq]
      cases e : f j with
      | inr k => rfl
      | inl k =>
        have hik : i ≠ k := by rintro rfl; exact hi _ e
        exact diagonal_apply_ne _ hik
  · obtain ⟨i, j, e, hij⟩ := Function.not_injective_iff.mp hf
    rw [det_zero_of_column_eq hij (fun k => by simp [e])]
    exact dvd_zero _

end

abbrev Interior (n : ℕ) := Fin n ⊕ Fin (n - 1) ⊕ Fin (n - 2)

variable {n R : ℕ}

/-- The factor 2 in the third group is the second factorial in the z-coordinate. -/
def pivot (R : ℕ) : Interior n → ℤ
  | .inl i => i.val.factorial
  | .inr (.inl i) => 2^R * i.val.factorial
  | .inr (.inr i) => 2^(2*R+1) * i.val.factorial

theorem interior_product (hn : 2 ≤ n) (R : ℕ) :
    emultiplicity (2 : ℤ) (∏ i : Interior n, pivot R i) = (interiorDepth n R : ℕ∞) := by
  have h₂ : emultiplicity (2 : ℤ) 2 = ((1 : ℕ) : ℕ∞) := emultiplicity_eq_coe.mpr (by decide)
  have fac (m : ℕ) : (∑ i : Fin m, ν i.val.factorial) = factorialSum m :=
    Fin.sum_univ_eq_sum_range (fun j => ν j.factorial) m
  rw [Finset.emultiplicity_prod Int.prime_two, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [pivot, emultiplicity_mul Int.prime_two, emultiplicity_pow Int.prime_two,
    depth_nat (Nat.factorial_ne_zero _), h₂, ← ENat.coe_mul, mul_one, ← ENat.coe_add,
    ← Nat.cast_sum, Finset.sum_add_distrib, fac, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  congr 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m]
  unfold interiorDepth
  rw [show 3*(m+2)-5 = 3*m+1 by omega]
  simp only [Nat.add_sub_cancel, Nat.add_succ_sub_one]
  ring

/-- The unrestricted lower-left block holds the interior coefficients of A, B and C. -/
def reduced (n R : ℕ) (C : Matrix (Fin 3) (Interior n) ℤ) :
    Matrix (Interior n ⊕ Fin 3) (Interior n ⊕ Fin 6) ℤ :=
  fromBlocks (diagonal (pivot R)) 0 C
    (((n-2).factorial : ℤ) • boundary n (2^R))

theorem scale_iff {d : ℤ} {a : ℕ} (h : emultiplicity (2 : ℤ) d = (a : ℕ∞))
    (b : ℤ) (k : ℕ) : (2 : ℤ)^k ∣ d*b ↔ (2 : ℤ)^(k-a) ∣ b := by
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity,
    emultiplicity_mul Int.prime_two, h, ENat.coe_sub, tsub_le_iff_left]

theorem reduced_iff (hn : 2 ≤ n) (C : Matrix (Fin 3) (Interior n) ℤ)
    (k : ℕ) :
    (∀ f : Interior n ⊕ Fin 3 → Interior n ⊕ Fin 6,
      (2 : ℤ)^k ∣ ((reduced n R C).submatrix id f).det) ↔
    k ≤ interiorDepth n R + 3 * ν (n-2).factorial + boundaryDepth n R := by
  have h : emultiplicity (2 : ℤ) (((n-2).factorial : ℤ)^3) =
      ((3 * ν (n-2).factorial : ℕ) : ℕ∞) := by
    rw [emultiplicity_pow Int.prime_two, depth_nat (Nat.factorial_ne_zero _), ENat.coe_mul]
  rw [reduced, diagonal_iff]
  simp only [submatrix_smul, Pi.smul_apply, det_smul, Fintype.card_fin,
    scale_iff (interior_product hn R), scale_iff h]
  rw [boundary_iff (R := R) hn, Nat.sub_le_iff_le_add', Nat.sub_le_iff_le_add', add_assoc]

/-- All maximal minors, including the scaling from the ordinate, with sharpness. -/
theorem scaled_iff (hn : 2 ≤ n) (C : Matrix (Fin 3) (Interior n) ℤ)
    {r : ℤ} {s : ℕ} (hs : emultiplicity (2 : ℤ) r = (s : ℕ∞)) (k : ℕ) :
    (∀ f : Interior n ⊕ Fin 3 → Interior n ⊕ Fin 6,
      (2 : ℤ)^k ∣ r^(3*n) * ((reduced n R C).submatrix id f).det) ↔
    k + gain n R ≤ constantDepth n (s + R) := by
  have h : emultiplicity (2 : ℤ) (r^(3*n)) = ((3*s*n : ℕ) : ℕ∞) := by
    rw [emultiplicity_pow Int.prime_two, hs, ← ENat.coe_mul, mul_right_comm]
  simp only [scale_iff h]
  rw [reduced_iff (R := R) hn, Nat.sub_le_iff_le_add', ← accounting (R := R) hn s]
  omega

end Max.Arithmetic.DyadicFrontier
