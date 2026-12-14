import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Choose

/-!
# Rational activities for integer monomial equations

A positive activity vector realizes each prescribed positive rational constant as a
product of integer powers. Prescribed conservation totals impose additional equations.
-/

namespace Max.RationalEquilibrium

open Finset

set_option autoImplicit false

variable {E S : Type*} [Fintype E] [Fintype S]

/-- The activity product for one signed stoichiometric row. -/
def monomial {F : Type*} [DivisionCommMonoid F] (N : E → S → ℤ) (x : S → F) (e : E) : F :=
  ∏ s, x s ^ N e s

/-- Apply the same signed row to integer exponents. -/
def row (N : E → S → ℤ) (z : S → ℤ) (e : E) : ℤ :=
  ∑ s, N e s * z s

/-- A row combination that is divisible in every column must also be divisible
on every vector in the integral image. -/
theorem modular_image_obstruction (N : E → S → ℤ) (rhs c : E → ℤ) (d : ℤ)
    (columns : ∀ s, d ∣ ∑ e, c e * N e s) (mismatch : ¬d ∣ ∑ e, c e * rhs e) :
    ¬ ∃ z : S → ℤ, ∀ e, row N z e = rhs e := by
  rintro ⟨z, realizes⟩
  apply mismatch
  have weighted : (∑ e, c e * rhs e) = ∑ s, (∑ e, c e * N e s) * z s := by
    simp_rw [← realizes, row, Finset.mul_sum, ← mul_assoc, Finset.sum_mul]
    exact sum_comm
  rw [weighted]
  exact Finset.dvd_sum fun s _ => dvd_mul_of_dvd_left (columns s) (z s)

/-- One strictly positive rational activity assignment realizes all rows. -/
def RationalActivity (N : E → S → ℤ) (K : E → ℚ) : Prop :=
  ∃ x : S → ℚ, (∀ s, 0 < x s) ∧ ∀ e, monomial N x e = K e

/-- Prime divisors of the reduced input numerators and denominators. -/
def inputPrimes (K : E → ℚ) : Finset ℕ :=
  univ.biUnion fun e => (K e).num.natAbs.primeFactors ∪ (K e).den.primeFactors

theorem input_prime (K : E → ℚ) {p : ℕ} (hp : p ∈ inputPrimes K) : p.Prime := by
  obtain ⟨e, _, he⟩ := mem_biUnion.mp hp
  rcases mem_union.mp he with hn | hd
  · exact Nat.prime_of_mem_primeFactors hn
  · exact Nat.prime_of_mem_primeFactors hd

/-- Numerator and denominator each reconstruct over any larger set of primes. -/
private theorem reconstructNat (n : ℕ) (hn : n ≠ 0) (P : Finset ℕ)
    (contains : n.primeFactors ⊆ P) :
    (∏ p ∈ P, (p : ℚ) ^ n.factorization p) = n := by
  have small : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn
  have large : (∏ p ∈ P, p ^ n.factorization p) = n := by
    refine Eq.trans ?_ small
    symm
    apply prod_subset contains
    intro p _ hp
    have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [hz]
  exact_mod_cast large

theorem reconstructConstant (K : E → ℚ) (e : E) (positive : 0 < K e) :
    (∏ p ∈ inputPrimes K, (p : ℚ) ^ padicValRat p (K e)) = K e := by
  let q := K e
  have numpos : 0 < q.num := Rat.num_pos.mpr positive
  have includes : q.num.natAbs.primeFactors ∪ q.den.primeFactors ⊆ inputPrimes K :=
    subset_biUnion_of_mem (fun i => (K i).num.natAbs.primeFactors ∪ (K i).den.primeFactors) (mem_univ e)
  have numprod := reconstructNat q.num.natAbs (by omega) (inputPrimes K) (subset_union_left.trans includes)
  have denprod := reconstructNat q.den q.den_ne_zero (inputPrimes K) (subset_union_right.trans includes)
  change (∏ p ∈ inputPrimes K, (p : ℚ) ^ padicValRat p q) = q
  calc
    _ = ∏ p ∈ inputPrimes K, ((p : ℚ) ^ q.num.natAbs.factorization p) / ((p : ℚ) ^ q.den.factorization p) := by
      apply prod_congr rfl
      intro p hp
      have prime := input_prime K hp
      have nz : (p : ℚ) ≠ 0 := by exact_mod_cast prime.ne_zero
      rw [Nat.factorization_def _ prime, Nat.factorization_def _ prime, padicValRat, zpow_sub₀ nz]
      simp [padicValInt]
    _ = (q.num.natAbs : ℚ) / (q.den : ℚ) := by rw [prod_div_distrib, numprod, denprod]
    _ = q := by
      have num_eq : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
        simpa only [Int.cast_natCast] using congrArg (fun n : ℤ => (n : ℚ)) (Int.natAbs_of_nonneg numpos.le)
      rw [num_eq, Rat.num_div_den]

private theorem valuation_prod {I : Type*} (p : ℕ) [Fact p.Prime] (s : Finset I)
    (f : I → ℚ) (hn : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hni := hn i (mem_insert_self i s)
    have hns : ∀ j ∈ s, f j ≠ 0 := fun j hj => hn j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi, padicValRat.mul hni (prod_ne_zero_iff.mpr hns), ih hns]

omit [Fintype E] in
theorem valuation_monomial (N : E → S → ℤ) (x : S → ℚ) (hx : ∀ s, 0 < x s) (e : E)
    (p : ℕ) [Fact p.Prime] :
    padicValRat p (monomial N x e) = row N (fun s => padicValRat p (x s)) e := by
  unfold monomial row
  rw [valuation_prod p _ _ (fun s _ => zpow_ne_zero _ (hx s).ne')]
  simp

private theorem zpow_finset_sum {I F : Type*} [CommGroupWithZero F] (b : F) (hb : b ≠ 0)
    (t : Finset I) (f : I → ℤ) : b ^ (∑ i ∈ t, f i) = ∏ i ∈ t, b ^ f i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => simp [hi, zpow_add₀ hb, ih]

omit [Fintype E] in
/-- Assemble a rational activity vector from integer prime exponents, then
    commute the finite products to recover the prescribed row exponents. -/
theorem monomial_rebuild (N : E → S → ℤ) (P : Finset ℕ) (hp : ∀ p ∈ P, p ≠ 0)
    (Z : ℕ → S → ℤ) (e : E) :
    monomial N (fun s => ∏ p ∈ P, (p : ℚ) ^ Z p s) e =
      ∏ p ∈ P, (p : ℚ) ^ row N (Z p) e := by
  unfold monomial row
  calc
    _ = ∏ s, ∏ p ∈ P, (p : ℚ) ^ (N e s * Z p s) := by
      apply prod_congr rfl
      intro s _
      rw [← prod_zpow]
      apply prod_congr rfl
      intro p _
      rw [mul_comm, zpow_mul]
    _ = ∏ p ∈ P, ∏ s, (p : ℚ) ^ (N e s * Z p s) := prod_comm
    _ = _ := by
      apply prod_congr rfl
      intro p hp'
      exact (zpow_finset_sum (p : ℚ) (by exact_mod_cast hp p hp') univ _).symm

/-- Only primes dividing an actual input numerator or denominator are needed.
    The integer linear systems are both necessary and sufficient. -/
theorem rationalActivity_iff_prime_images (N : E → S → ℤ) (K : E → ℚ) (hK : ∀ e, 0 < K e) :
    RationalActivity N K ↔ ∀ p ∈ inputPrimes K, ∃ z : S → ℤ,
      ∀ e, row N z e = padicValRat p (K e) := by
  classical
  constructor
  · rintro ⟨x, hx, h⟩ p hp
    letI : Fact p.Prime := ⟨input_prime K hp⟩
    refine ⟨fun s => padicValRat p (x s), fun e => ?_⟩
    rw [← valuation_monomial N x hx, h e]
  · intro h
    have witnesses (p : ℕ) : ∃ z : S → ℤ, p ∈ inputPrimes K → ∀ e, row N z e = padicValRat p (K e) := by
      by_cases hp : p ∈ inputPrimes K
      · obtain ⟨z, hz⟩ := h p hp
        exact ⟨z, fun _ => hz⟩
      · exact ⟨fun _ => 0, fun h' => (hp h').elim⟩
    choose Z hZ using witnesses
    refine ⟨fun s => ∏ p ∈ inputPrimes K, (p : ℚ) ^ Z p s, ?_, ?_⟩
    · intro s
      apply prod_pos
      intro p hp
      exact zpow_pos (by exact_mod_cast (input_prime K hp).pos) _
    · intro e
      rw [monomial_rebuild N _ (fun p hp => (input_prime K hp).ne_zero)]
      refine Eq.trans ?_ (reconstructConstant K e (hK e))
      apply prod_congr rfl
      intro p hp
      rw [hZ p hp e]

end Max.RationalEquilibrium
