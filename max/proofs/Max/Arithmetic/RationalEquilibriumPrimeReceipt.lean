import Max.Arithmetic.RationalEquilibrium

/-!
# Reference prime-factorization certificates

The trial-factorization reference computes the prime divisors of the input constants.
A positive table supplies an integer activity valuation for each prime. A modular
witness can certify infeasibility using a single prime and one combination of rows.
-/

namespace Max.RationalEquilibrium

open Finset

set_option autoImplicit false

variable {E S : Type*} [Fintype E] [Fintype S]

/-- A finite integer matrix with exactly one row per input prime and one column
    per activity. -/
def checkImageTable (N : E → S → ℤ) (K : E → ℚ) (Z : ↥(inputPrimes K) → S → ℤ) : Bool :=
  decide (∀ e, 0 < K e) && decide (∀ p e, row N (Z p) e = padicValRat p.val (K e))

theorem checkImageTable_correct (N : E → S → ℤ) (K : E → ℚ) :
    (∃ Z, checkImageTable N K Z = true) ↔ RationalActivity N K := by
  classical
  constructor
  · rintro ⟨Z, good⟩
    simp only [checkImageTable, Bool.and_eq_true, decide_eq_true_eq] at good
    exact (rationalActivity_iff_prime_images N K good.1).mpr
      (fun p hp => ⟨Z ⟨p, hp⟩, good.2 ⟨p, hp⟩⟩)
  · intro feasible
    obtain ⟨x, xpos, xeq⟩ := feasible
    have Kpos (e : E) : 0 < K e := by
      rw [← xeq]
      exact prod_pos fun s _ => zpow_pos (xpos s) _
    have h := (rationalActivity_iff_prime_images N K Kpos).mp ⟨x, xpos, xeq⟩
    have witness (p : ↥(inputPrimes K)) : ∃ z : S → ℤ, ∀ e, row N z e = padicValRat p.val (K e) :=
      h p.val p.property
    choose Z hZ using witness
    refine ⟨Z, ?_⟩
    simpa only [checkImageTable, Bool.and_eq_true, decide_eq_true_eq] using And.intro Kpos hZ

/-- An integer combination of all rows has coefficients divisible by the
    modulus, while its right-hand side fails that same divisibility test. -/
def checkModularObstruction (N : E → S → ℤ) (K : E → ℚ) (p d : ℕ) (c : E → ℤ) : Bool :=
  decide (p ∈ inputPrimes K ∧ 1 < d ∧
    (∀ s, (d : ℤ) ∣ ∑ e, c e * N e s) ∧ ¬(d : ℤ) ∣ ∑ e, c e * padicValRat p (K e))

theorem modularObstruction_sound (N : E → S → ℤ) (K : E → ℚ) (p d : ℕ) (c : E → ℤ)
    (passes : checkModularObstruction N K p d c = true) : ¬ RationalActivity N K := by
  simp only [checkModularObstruction, decide_eq_true_eq] at passes
  obtain ⟨hp, _, cols, fails⟩ := passes
  letI : Fact p.Prime := ⟨input_prime K hp⟩
  rintro ⟨x, hx, xeq⟩
  apply modular_image_obstruction N (fun e => padicValRat p (K e)) c d cols fails
  refine ⟨fun s => padicValRat p (x s), fun e => ?_⟩
  rw [← valuation_monomial N x hx e p, xeq e]

end Max.RationalEquilibrium
