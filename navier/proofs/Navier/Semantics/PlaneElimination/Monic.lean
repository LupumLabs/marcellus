import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Real.Basic
import Navier.Semantics.PlaneElimination.Eliminant

/-! # Eliminants from monic division and checked pseudo-division

For a monic divisor in `Y`, the cofactor of `p` is the negative of the quotient of `q * b - C r`.
The remainder check certifies the reconstructed identity. The same check applies to `-p`
when the leading coefficient of `p` is `-1`.

A checked pseudo-division identity can also be composed with an eliminant for the remainder.
The pseudo-division multiplier is absorbed into the cofactor of `q`. The resulting eliminant
covers common zeros on every fibre, including the zeros of the multiplier.
-/

open Polynomial
open scoped Polynomial.Bivariate

namespace Navier.Semantics.PlaneElimination

variable {R : Type*} [CommRing R]

/-- Check a supplied cofactor `b` and nonzero `r` by division with the monic sign of `p`. -/
def OmittedCofactorCheck (p q b : R[X][Y]) (r : R[X]) : Prop :=
  r ≠ 0 ∧
    ((p.Monic ∧ (q * b - C r) %ₘ p = 0) ∨ ((-p).Monic ∧ (q * b - C r) %ₘ (-p) = 0))

variable {p q b : R[X][Y]} {r : R[X]}

/-- A zero remainder supplies the missing cofactor as the negative quotient. -/
theorem combo_of_modByMonic_eq_zero (h : (q * b - C r) %ₘ p = 0) :
    p * -((q * b - C r) /ₘ p) + q * b = C r := by
  have hdiv := modByMonic_add_div (q * b - C r) p
  rw [h, zero_add] at hdiv
  rw [mul_neg, hdiv, neg_sub, sub_add_cancel]

/-- For the supplied `b`, the remainder check is equivalent to existence of the omitted
cofactor whenever `p` has leading coefficient `1` or `-1` in `Y`. -/
theorem omittedCofactorCheck_iff :
    OmittedCofactorCheck p q b r ↔ (p.Monic ∨ (-p).Monic) ∧ r ≠ 0 ∧
      ∃ a : R[X][Y], p * a + q * b = C r := by
  constructor
  · rintro ⟨hr, ⟨hp, h⟩ | ⟨hp, h⟩⟩
    · exact ⟨Or.inl hp, hr, _, combo_of_modByMonic_eq_zero h⟩
    · exact ⟨Or.inr hp, hr, _, by simpa only [neg_mul_neg] using combo_of_modByMonic_eq_zero h⟩
  · rintro ⟨hp, hr, a, ha⟩
    have hsub : q * b - C r = p * -a := by
      rw [← ha, mul_neg]
      abel
    refine ⟨hr, ?_⟩
    rcases hp with hp | hp
    · exact Or.inl ⟨hp, (modByMonic_eq_zero_iff_dvd hp).2 ⟨-a, hsub⟩⟩
    · exact Or.inr ⟨hp, (modByMonic_eq_zero_iff_dvd hp).2
        ⟨a, by simpa only [mul_neg, neg_mul] using hsub⟩⟩

/-- An accepted pair supplies an eliminant for the original polynomials. -/
theorem OmittedCofactorCheck.eliminant (h : OmittedCofactorCheck p q b r) : Eliminant p q r := by
  obtain ⟨_, hr, a, ha⟩ := omittedCofactorCheck_iff.1 h
  exact ⟨hr, a, b, ha⟩

/-- Under either leading sign, every eliminant has accepted evidence with one cofactor. -/
theorem eliminant_iff_exists_omittedCofactorCheck (hp : p.Monic ∨ (-p).Monic) :
    Eliminant p q r ↔ ∃ b, OmittedCofactorCheck p q b r := by
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := h.combo
    exact ⟨b, omittedCofactorCheck_iff.2 ⟨hp, h.ne_zero, a, hab⟩⟩
  · rintro ⟨b, h⟩
    exact h.eliminant

/-- Compose two checked identities. In pseudo-division, `s` is a power of the leading
coefficient of `p`. The cofactor of `q` retains the entire multiplier `C s`. -/
theorem combo_of_pseudoDivision {s : R[X]} {u v a : R[X][Y]}
    (hreduce : C s * q = p * u + v) (hcombo : p * a + v * b = C r) :
    p * (a - u * b) + q * (C s * b) = C r := by
  calc
    p * (a - u * b) + q * (C s * b) = p * a + (C s * q - p * u) * b := by ring
    _ = p * a + v * b := by rw [hreduce, add_sub_cancel_left]
    _ = C r := hcombo

/-- Reassembly gives an eliminant even at abscissas where the multiplier vanishes. -/
theorem Eliminant.of_pseudoDivision {s : R[X]} {u v : R[X][Y]} (h : Eliminant p v r)
    (hreduce : C s * q = p * u + v) : Eliminant p q r := by
  obtain ⟨a, b, hab⟩ := h.combo
  exact ⟨h.ne_zero, a - u * b, C s * b, combo_of_pseudoDivision hreduce hab⟩

/-- The leading coefficient `X` of `X * Y` vanishes at a common real zero of `X * Y`
and `Y + 1`. Reassembly certifies `X`, and cancelling it would lose the point `(0, -1)`. -/
theorem exceptional_fibre_cannot_be_cancelled :
    Eliminant (C X * Y : ℤ[X][Y]) (Y + 1) X ∧
      ((0, -1) : ℝ × ℝ) ∈ commonZeros (C X * Y : ℤ[X][Y]) (Y + 1) ℝ ∧
      ¬Eliminant (C X * Y : ℤ[X][Y]) (Y + 1) 1 := by
  have hreduced : Eliminant (C X * Y : ℤ[X][Y]) (C X) X :=
    ⟨X_ne_zero, 0, 1, by simp⟩
  have hreduce : C X * (Y + 1) = (C X * Y : ℤ[X][Y]) * 1 + C X := by simp [mul_add]
  have hpoint : ((0, -1) : ℝ × ℝ) ∈ commonZeros (C X * Y : ℤ[X][Y]) (Y + 1) ℝ := by
    simp [commonZeros]
  refine ⟨hreduced.of_pseudoDivision hreduce, hpoint, ?_⟩
  intro h
  simpa using h.aeval_eq_zero hpoint.1 hpoint.2

end Navier.Semantics.PlaneElimination

/-- info: 'Navier.Semantics.PlaneElimination.omittedCofactorCheck_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.omittedCofactorCheck_iff

/-- info: 'Navier.Semantics.PlaneElimination.eliminant_iff_exists_omittedCofactorCheck' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.eliminant_iff_exists_omittedCofactorCheck

/-- info: 'Navier.Semantics.PlaneElimination.Eliminant.of_pseudoDivision' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.Eliminant.of_pseudoDivision

/-- info: 'Navier.Semantics.PlaneElimination.exceptional_fibre_cannot_be_cancelled' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.exceptional_fibre_cannot_be_cancelled
