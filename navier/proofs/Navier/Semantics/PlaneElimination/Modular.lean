import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Navier.Semantics.PlaneElimination.Eliminant

/-! # Deterministic modular checking for integer eliminants

A single family of integer polynomials supplies the coefficients for all modular checks.
Integer Bézout identities give pairwise coprimality, so the product of the moduli divides
every coefficient difference. A strict absolute bound below that product forces equality.

The power-of-two variant uses a lower bound for each modulus and a count of the lanes.
The modulus product belongs to the proof. The hypotheses describe the residue checks and
the magnitude bound on the lifted coefficients. Integer nonzeroness supplies the
`Eliminant` certificate, with soundness through `Eliminant.aeval_eq_zero`.
-/

open Polynomial
open scoped BigOperators Polynomial.Bivariate

namespace Navier.Semantics.PlaneElimination

/-- A Bézout identity for each strictly ordered pair of lane indices certifies pairwise
coprimality. -/
theorem pairwise_isCoprime_of_bezout {k : ℕ} {modulus : Fin k → ℤ}
    {u v : Fin k → Fin k → ℤ}
    (hbezout : ∀ i j, i < j → u i j * modulus i + v i j * modulus j = 1) :
    Pairwise (fun i j => IsCoprime (modulus i) (modulus j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨u i j, v i j, hbezout i j h⟩
  · exact (show IsCoprime (modulus j) (modulus i) from ⟨u j i, v j i, hbezout j i h⟩).symm

/-- A signed difference smaller in magnitude than the product of its coprime moduli is zero
when every residue agrees. -/
theorem eq_of_modEq_of_abs_sub_lt_prod {ι : Type*} [Fintype ι] {modulus : ι → ℤ}
    {a b : ℤ} (hcop : Pairwise (fun i j => IsCoprime (modulus i) (modulus j)))
    (hmod : ∀ i, a ≡ b [ZMOD modulus i]) (hbound : |a - b| < ∏ i, modulus i) :
    a = b := by
  have hdvd : (∏ i, modulus i) ∣ a - b :=
    Fintype.prod_dvd_of_coprime hcop fun i => (hmod i).symm.dvd
  have habs : |a - b| = 0 :=
    Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) hbound ((dvd_abs _ _).2 hdvd)
  exact sub_eq_zero.mp (abs_eq_zero.mp habs)

/-- Recover equality by checking every nested coefficient, first in `Y` then in `X`. -/
theorem eq_of_coeff_modEq_of_abs_sub_lt_prod {ι : Type*} [Fintype ι] {modulus : ι → ℤ}
    {f g : ℤ[X][Y]} (hcop : Pairwise (fun i j => IsCoprime (modulus i) (modulus j)))
    (hmod : ∀ i y x, (f.coeff y).coeff x ≡ (g.coeff y).coeff x [ZMOD modulus i])
    (hbound : ∀ y x, |(f.coeff y).coeff x - (g.coeff y).coeff x| < ∏ i, modulus i) :
    f = g := by
  apply Polynomial.ext
  intro y
  apply Polynomial.ext
  intro x
  exact eq_of_modEq_of_abs_sub_lt_prod hcop (fun i => hmod i y x) (hbound y x)

/-- Equality after polynomial reduction is equivalent to all the signed coefficient
congruences in a lane. The nested maps preserve multiplication, addition, and constants. -/
theorem reduction_eq_iff_coeff_modEq {m : ℤ} (hm : 0 ≤ m) {f g : ℤ[X][Y]} :
    f.map (mapRingHom (Int.castRingHom (ZMod m.toNat))) =
      g.map (mapRingHom (Int.castRingHom (ZMod m.toNat))) ↔
        ∀ y x, (f.coeff y).coeff x ≡ (g.coeff y).coeff x [ZMOD m] := by
  simp only [Polynomial.ext_iff, coeff_map, coe_mapRingHom, Int.coe_castRingHom,
    ZMod.intCast_eq_intCast_iff, Int.toNat_of_nonneg hm]

/-- Lane count and per-lane lower bounds give a mathematical product bound. -/
theorem pow_le_moduli_prod_of_count {k b H : ℕ} {modulus : Fin k → ℤ}
    (hmin : ∀ i, (2 : ℤ) ^ b ≤ modulus i) (hcount : H ≤ b * k) :
    (2 : ℤ) ^ H ≤ ∏ i, modulus i := by
  calc
    (2 : ℤ) ^ H ≤ 2 ^ (b * k) := pow_le_pow_right₀ (by decide) hcount
    _ = ∏ _i : Fin k, (2 : ℤ) ^ b := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    _ ≤ ∏ i, modulus i :=
      Finset.prod_le_prod (fun _ _ => pow_nonneg (by decide) _) (fun i _ => hmin i)

/-- Recover the integer identity from witnesses, lane coverage, a strict magnitude bound on
the discrepancy, and modular agreement for the same cofactors at every lane. -/
theorem mul_add_mul_eq_C_of_modular {k bits H : ℕ} {modulus : Fin k → ℤ}
    {u v : Fin k → Fin k → ℤ} {p q a b : ℤ[X][Y]} {r : ℤ[X]}
    (hbezout : ∀ i j, i < j → u i j * modulus i + v i j * modulus j = 1)
    (hmin : ∀ i, (2 : ℤ) ^ bits ≤ modulus i) (hcount : H ≤ bits * k)
    (hbound : ∀ y x,
      |((p * a + q * b).coeff y).coeff x - ((C r).coeff y).coeff x| < (2 : ℤ) ^ H)
    (hmod : ∀ i y x,
      ((p * a + q * b).coeff y).coeff x ≡ ((C r).coeff y).coeff x [ZMOD modulus i]) :
    p * a + q * b = C r :=
  eq_of_coeff_modEq_of_abs_sub_lt_prod (pairwise_isCoprime_of_bezout hbezout) hmod
    (fun y x => (hbound y x).trans_le (pow_le_moduli_prod_of_count hmin hcount))

/-- The recovered identity and integer nonzeroness give the existing eliminant certificate. -/
theorem eliminant_of_modular {k bits H : ℕ} {modulus : Fin k → ℤ}
    {u v : Fin k → Fin k → ℤ} {p q a b : ℤ[X][Y]} {r : ℤ[X]}
    (hbezout : ∀ i j, i < j → u i j * modulus i + v i j * modulus j = 1)
    (hmin : ∀ i, (2 : ℤ) ^ bits ≤ modulus i) (hcount : H ≤ bits * k)
    (hbound : ∀ y x,
      |((p * a + q * b).coeff y).coeff x - ((C r).coeff y).coeff x| < (2 : ℤ) ^ H)
    (hmod : ∀ i y x,
      ((p * a + q * b).coeff y).coeff x ≡ ((C r).coeff y).coeff x [ZMOD modulus i])
    (hr : r ≠ 0) :
    Eliminant p q r :=
  ⟨hr, a, b, mul_add_mul_eq_C_of_modular hbezout hmin hcount hbound hmod⟩

-- Even coprime composite moduli admit a nonzero discrepancy at the product threshold.
example : IsCoprime (4 : ℤ) 9 ∧ ((-36 : ℤ) ≡ 0 [ZMOD 4]) ∧
    ((-36 : ℤ) ≡ 0 [ZMOD 9]) ∧ |(-36 : ℤ)| = 4 * 9 ∧ (-36 : ℤ) ≠ 0 :=
  ⟨⟨-2, 1, by decide⟩, by decide⟩

-- Repeating modulus 3 still tests divisibility by its lcm, which is 3.
example : ((3 : ℤ) ≡ 0 [ZMOD 3]) ∧ Int.lcm 3 3 = 3 ∧ |(3 : ℤ)| < 3 * 3 ∧
    ¬ ((3 : ℤ) ≡ 0 [ZMOD (3 * 3)]) ∧ ¬ IsCoprime (3 : ℤ) 3 := by
  decide

-- The residue of a negative coefficient depends on its sign.
example : ((-1 : ℤ) ≡ 4 [ZMOD 5]) ∧ ¬ ((-1 : ℤ) ≡ 1 [ZMOD 5]) := by
  decide

-- A nonzero integer eliminant can reduce to zero in every supplied lane.
example : (C (6 : ℤ) : ℤ[X]) ≠ 0 ∧
    (C (6 : ℤ)).map (Int.castRingHom (ZMod 2)) = 0 ∧
    (C (6 : ℤ)).map (Int.castRingHom (ZMod 3)) = 0 := by
  refine ⟨C_ne_zero.mpr (by decide), ?_, ?_⟩
  all_goals
    rw [map_C, C_eq_zero]
    decide

end Navier.Semantics.PlaneElimination

/-- info: 'Navier.Semantics.PlaneElimination.mul_add_mul_eq_C_of_modular' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.mul_add_mul_eq_C_of_modular

/-- info: 'Navier.Semantics.PlaneElimination.eliminant_of_modular' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.eliminant_of_modular
