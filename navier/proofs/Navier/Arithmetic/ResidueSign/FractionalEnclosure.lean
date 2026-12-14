import Navier.Arithmetic.ResidueSign.QuotientBits
import Navier.Arithmetic.RationalCancellation
import Mathlib.Algebra.BigOperators.Fin

/-! A fractional round accumulates local quotient bits modulo its grid and
encloses the CRT representative up to an integer shift. -/

namespace Navier.Arithmetic.ResidueSign

open RationalCancellation

set_option autoImplicit false

variable {k : ℕ}

def modulusProduct (moduli : Fin k → ℕ) : ℕ := ∏ i, moduli i

def cofactor (moduli : Fin k → ℕ) (i : Fin k) : ℕ := ∏ j ∈ Finset.univ.erase i, moduli j

private theorem mul_cofactor (moduli : Fin k → ℕ) (i : Fin k) :
    moduli i * cofactor moduli i = modulusProduct moduli :=
  Finset.mul_prod_erase Finset.univ moduli (Finset.mem_univ i)

private def coefficient (modulus residue inverse : ℕ) : ℕ := residue * inverse % modulus

private def crtNumerator (moduli residues inverses : Fin k → ℕ) : ℕ :=
  ∑ i, coefficient (moduli i) (residues i) (inverses i) * cofactor moduli i

private theorem crtNumerator_congruent {moduli residues inverses : Fin k → ℕ} {value : ℤ}
    (pairwise : (List.ofFn moduli).Pairwise Nat.Coprime)
    (residue : ∀ i, (residues i : ZMod (moduli i)) = (value : ZMod (moduli i)))
    (inverse : ∀ i, (inverses i : ZMod (moduli i)) * (cofactor moduli i : ZMod (moduli i)) = 1) :
    (modulusProduct moduli : ℤ) ∣ (crtNumerator moduli residues inverses : ℤ) - value := by
  have hdvd (i : Fin k) : (moduli i : ℤ) ∣ (crtNumerator moduli residues inverses : ℤ) - value := by
    have hval : (crtNumerator moduli residues inverses : ZMod (moduli i)) = (value : ZMod (moduli i)) := by
      unfold crtNumerator
      rw [Nat.cast_sum, Finset.sum_eq_single i]
      · rw [Nat.cast_mul, coefficient, ZMod.natCast_mod, Nat.cast_mul, mul_assoc, inverse i, mul_one,
          residue i]
      · intro j _ ne
        have dvd : moduli i ∣ cofactor moduli j :=
          Finset.dvd_prod_of_mem moduli (Finset.mem_erase.mpr ⟨ne.symm, Finset.mem_univ _⟩)
        rw [Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr dvd, mul_zero]
      · simp
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, Int.cast_natCast, hval, sub_self]
  apply Int.natCast_dvd.mpr
  rw [modulusProduct, ← List.prod_ofFn]
  exact product_dvd pairwise fun m hm => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    exact hdvd i

private def quotientState (moduli residues inverses : Fin k → ℕ) (p : ℕ) (i : Fin k) : ℕ × ℕ :=
  quotientBits (moduli i) (coefficient (moduli i) (residues i) (inverses i)) p

def roundAnchor (moduli residues inverses : Fin k → ℕ) (p : ℕ) : ℕ :=
  (∑ i, (quotientState moduli residues inverses p i).1) % 2 ^ p

theorem roundAnchor_lt (moduli residues inverses : Fin k → ℕ) (p : ℕ) :
    roundAnchor moduli residues inverses p < 2 ^ p := Nat.mod_lt _ (by positivity)

theorem roundAnchor_eq_fold (moduli residues inverses : Fin k → ℕ) (p : ℕ)
    (positive : ∀ i, 0 < moduli i) :
    roundAnchor moduli residues inverses p =
      (List.ofFn fun i => (quotientState moduli residues inverses p i).1).foldl (addModulo (2 ^ p)) 0 := by
  have digit_lt (digit : ℕ)
      (hd : digit ∈ List.ofFn (fun i => (quotientState moduli residues inverses p i).1)) : digit < 2 ^ p := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact (quotientBits_spec (Nat.mod_lt _ (positive i)) p).1
  rw [roundAnchor, fold_addModulo _ (by positivity) digit_lt, zero_add, List.sum_ofFn]

/-- The upper endpoint is strict because every local remainder is strictly
below its modulus. The shift accounts for the CRT congruence and grid reduction. -/
theorem round_lifted_bounds {moduli residues inverses : Fin k → ℕ} {value : ℤ}
    (nonempty : 0 < k) (positive : ∀ i, 0 < moduli i) (p : ℕ)
    (pairwise : (List.ofFn moduli).Pairwise Nat.Coprime)
    (residue : ∀ i, (residues i : ZMod (moduli i)) = (value : ZMod (moduli i)))
    (inverse : ∀ i, (inverses i : ZMod (moduli i)) * (cofactor moduli i : ZMod (moduli i)) = 1) :
    let M : ℤ := modulusProduct moduli
    let A : ℤ := roundAnchor moduli residues inverses p
    ∃ shift : ℤ, A * M ≤ 2 ^ p * (value + shift * M) ∧
      2 ^ p * (value + shift * M) < (A + k) * M := by
  let M := modulusProduct moduli
  let A := roundAnchor moduli residues inverses p
  let R : ℕ := 2 ^ p
  let states := quotientState moduli residues inverses p
  let digits : ℕ := ∑ i, (states i).1
  let error : ℕ := ∑ i, (states i).2 * cofactor moduli i
  let raw := crtNumerator moduli residues inverses
  have split (i : Fin k) : R * coefficient (moduli i) (residues i) (inverses i) =
      (states i).1 * moduli i + (states i).2 :=
    (quotientBits_spec (Nat.mod_lt _ (positive i)) p).2.2
  have sum_split : R * raw = digits * M + error := by
    unfold raw crtNumerator
    rw [Finset.mul_sum]
    calc
      _ = ∑ i, ((states i).1 * M + (states i).2 * cofactor moduli i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_assoc, split, add_mul, mul_assoc, mul_cofactor]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul]
  have error_lt : error < k * M := by
    have one_index : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, nonempty⟩, Finset.mem_univ _⟩
    have local_bound (i : Fin k) : (states i).2 * cofactor moduli i < M := by
      change _ < modulusProduct moduli
      rw [← mul_cofactor moduli i]
      apply Nat.mul_lt_mul_of_pos_right (quotientBits_spec (Nat.mod_lt _ (positive i)) p).2.1
      exact Finset.prod_pos fun j _ => positive j
    simpa [error, nsmul_eq_mul] using Finset.sum_lt_sum_of_nonempty one_index (fun i _ => local_bound i)
  have divmod : A + R * (digits / R) = digits := Nat.mod_add_div digits R
  obtain ⟨wrap, congruent⟩ := crtNumerator_congruent pairwise residue inverse
  change (raw : ℤ) - value = (M : ℤ) * wrap at congruent
  have sum_split' : (R : ℤ) * raw = (digits : ℤ) * M + error := by exact_mod_cast sum_split
  have divmod' : (A : ℤ) + (R : ℤ) * (↑(digits / R) : ℤ) = digits := by exact_mod_cast divmod
  have value_lifted : (R : ℤ) * (value + (wrap - (↑(digits / R) : ℤ)) * M) = (A : ℤ) * M + error := by
    calc
      _ = (R : ℤ) * ((raw : ℤ) - (↑(digits / R) : ℤ) * M) := by
        congr 1
        linear_combination -congruent
      _ = (digits : ℤ) * M + error - (R : ℤ) * (↑(digits / R) : ℤ) * M := by
        rw [mul_sub, sum_split']
        ring
      _ = _ := by linear_combination -(M : ℤ) * divmod'
  refine ⟨wrap - (↑(digits / R) : ℤ), ?_, ?_⟩
  · change (A : ℤ) * M ≤ (R : ℤ) * (value + _)
    rw [value_lifted]
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  · change (R : ℤ) * (value + _) < ((A : ℤ) + k) * M
    rw [value_lifted, add_mul]
    have narrow : (error : ℤ) < (k : ℤ) * M := by exact_mod_cast error_lt
    omega

end Navier.Arithmetic.ResidueSign
