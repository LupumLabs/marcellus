import Max.Arithmetic.RationalEquilibrium
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

/-!
# Coprime power-primitive bases for rational activities

A basis represents each positive input constant by signed powers of pairwise
coprime natural atoms. A power-primitive atom can be composite.
-/

namespace Max.RationalEquilibrium

open Finset

set_option autoImplicit false

/-- The atom is greater than one and has no proper natural perfect-power representation. -/
def PowerPrimitive (a : ℕ) : Prop :=
  1 < a ∧ ∀ d : ℕ, 1 < d → ¬ ∃ r : ℕ, r ^ d = a

/-- The signed exponent of each atom in every input constant. -/
structure CoprimeBasis (B E : Type*) where
  atom : B → ℕ
  exponent : B → E → ℤ

variable {B E S : Type*}

def CoprimeBasis.ValidAtoms (basis : CoprimeBasis B E) : Prop :=
  (∀ i, PowerPrimitive (basis.atom i)) ∧
    Pairwise (fun i j => Nat.Coprime (basis.atom i) (basis.atom j))

def CoprimeBasis.Represents [Fintype B] (basis : CoprimeBasis B E) (K : E → ℚ) : Prop :=
  ∀ e, (∏ i, (basis.atom i : ℚ) ^ basis.exponent i e) = K e

/-- Dividing every prime exponent of an atom by their gcd expresses the atom as
a perfect power of that degree. For a power-primitive atom the gcd must be one. -/
theorem PowerPrimitive.factorization_gcd_eq_one {a : ℕ} (ha : PowerPrimitive a) :
    a.primeFactors.gcd a.factorization = 1 := by
  let g := a.primeFactors.gcd a.factorization
  have divides {p : ℕ} (hp : p ∈ a.primeFactors) : g ∣ a.factorization p := gcd_dvd hp
  let root := ∏ p ∈ a.primeFactors, p ^ (a.factorization p / g)
  have reconstruct : root ^ g = a := by
    have original : (∏ p ∈ a.primeFactors, p ^ a.factorization p) = a :=
      Nat.prod_factorization_pow_eq_self (Nat.ne_zero_of_lt ha.1)
    refine Eq.trans ?_ original
    rw [show root = ∏ p ∈ a.primeFactors, p ^ (a.factorization p / g) from rfl, ← prod_pow]
    apply prod_congr rfl
    intro p hp
    rw [← pow_mul, Nat.div_mul_cancel (divides hp)]
  have nonzero : g ≠ 0 := by
    intro zero
    rw [zero, pow_zero] at reconstruct
    exact (Nat.ne_of_lt ha.1) reconstruct
  change g = 1
  by_contra other
  exact ha.2 g (by omega) ⟨root, reconstruct⟩

private theorem row_linear_combination [Fintype S] (N : E → S → ℤ) (x y : S → ℤ)
    (a b : ℤ) (e : E) :
    row N (fun s => a * x s + b * y s) e = a * row N x e + b * row N y e := by
  unfold row
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  ring

/-- Bézout combinations of integral image witnesses realize their gcd scale. -/
private theorem gcd_scale_in_image {I : Type*} [Fintype S] (N : E → S → ℤ) (y : E → ℤ)
    (t : Finset I) (f : I → ℕ)
    (scaled : ∀ i ∈ t, ∃ z : S → ℤ, ∀ e, row N z e = (f i : ℤ) * y e) :
    ∃ z : S → ℤ, ∀ e, row N z e = ((t.gcd f : ℕ) : ℤ) * y e := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun e => by simp [row]⟩
  | @insert i t hi ih =>
    obtain ⟨x, hx⟩ := scaled i (mem_insert_self i t)
    obtain ⟨z, hz⟩ := ih (fun j hj => scaled j (mem_insert_of_mem hj))
    let a := f i
    let b := t.gcd f
    refine ⟨fun s => a.gcdA b * x s + a.gcdB b * z s, fun e => ?_⟩
    rw [row_linear_combination, hx e, hz e, gcd_insert]
    change a.gcdA b * ((a : ℤ) * y e) + a.gcdB b * ((b : ℤ) * y e) =
      (a.gcd b : ℤ) * y e
    rw [Nat.gcd_eq_gcd_ab]
    ring

/-- On a prime belonging to atom `i`, coprimality makes every other atom's
valuation zero. The remaining valuation is its multiplicity times the input exponent. -/
private theorem valuation_at_atom [Fintype B] (basis : CoprimeBasis B E) (K : E → ℚ)
    (atoms : basis.ValidAtoms) (binds : basis.Represents K) (i : B)
    {p : ℕ} (hp : p ∈ (basis.atom i).primeFactors) (e : E) :
    padicValRat p (K e) = ((basis.atom i).factorization p : ℤ) * basis.exponent i e := by
  classical
  have prime := Nat.prime_of_mem_primeFactors hp
  letI : Fact p.Prime := ⟨prime⟩
  have pos (j : B) : 0 < (basis.atom j : ℚ) := by exact_mod_cast (Nat.zero_lt_of_lt (atoms.1 j).1)
  rw [← binds e]
  change padicValRat p (monomial (fun r j => basis.exponent j r)
    (fun j => (basis.atom j : ℚ)) e) = _
  rw [valuation_monomial _ _ pos, row, sum_eq_single i]
  · rw [padicValRat.of_nat, ← Nat.factorization_def _ prime, mul_comm]
  · intro j _ hji
    have nd : ¬p ∣ basis.atom j := by
      intro hj
      have both := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hj
      have cop : (basis.atom i).gcd (basis.atom j) = 1 := atoms.2 hji.symm
      exact prime.not_dvd_one (cop ▸ both)
    simp [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd nd]
  · simp

variable [Fintype B] [Fintype S]

/-- Realize the inputs by multiplying the activity witnesses for the individual atoms. -/
theorem CoprimeBasis.rationalActivity_of_images (basis : CoprimeBasis B E)
    (N : E → S → ℤ) (K : E → ℚ) (positive : ∀ i, 0 < basis.atom i)
    (binds : basis.Represents K)
    (images : ∀ i, ∃ z : S → ℤ, ∀ e, row N z e = basis.exponent i e) :
    RationalActivity N K := by
  classical
  choose Z hZ using images
  refine ⟨fun s => ∏ i, (basis.atom i : ℚ) ^ Z i s, ?_, ?_⟩
  · intro s
    exact prod_pos fun i _ => zpow_pos (by exact_mod_cast positive i) _
  · intro e
    calc
      _ = ∏ s, ∏ i, ((basis.atom i : ℚ) ^ Z i s) ^ N e s := by
        apply prod_congr rfl
        intro s _
        exact (prod_zpow _ univ _).symm
      _ = ∏ i, ∏ s, ((basis.atom i : ℚ) ^ Z i s) ^ N e s := prod_comm
      _ = ∏ i, (basis.atom i : ℚ) ^ basis.exponent i e := by
        apply prod_congr rfl
        intro i _
        have nz (p : ℕ) (hp : p ∈ ({basis.atom i} : Finset ℕ)) : p ≠ 0 := by
          rw [mem_singleton.mp hp]
          exact (positive i).ne'
        simpa [hZ i e, monomial] using
          monomial_rebuild N {basis.atom i} nz (fun _ => Z i) e
      _ = K e := binds e

/-- For a coprime power-primitive basis, the integer image test needs one row
per supplied atom, including atoms whose prime multiplicities all exceed one. -/
theorem rationalActivity_iff_basis_images (N : E → S → ℤ) (K : E → ℚ)
    (basis : CoprimeBasis B E) (atoms : basis.ValidAtoms) (binds : basis.Represents K) :
    RationalActivity N K ↔ ∀ i, ∃ z : S → ℤ, ∀ e, row N z e = basis.exponent i e := by
  constructor
  · rintro ⟨x, xpos, realizes⟩ i
    have scaled (p : ℕ) (hp : p ∈ (basis.atom i).primeFactors) :
        ∃ z : S → ℤ, ∀ e, row N z e = ((basis.atom i).factorization p : ℤ) * basis.exponent i e := by
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      refine ⟨fun s => padicValRat p (x s), fun e => ?_⟩
      rw [← valuation_monomial N x xpos e p, realizes e]
      exact valuation_at_atom basis K atoms binds i hp e
    obtain ⟨z, hz⟩ := gcd_scale_in_image N (basis.exponent i) (basis.atom i).primeFactors
      (basis.atom i).factorization scaled
    exact ⟨z, fun e => by simpa [(atoms.1 i).factorization_gcd_eq_one] using hz e⟩
  · exact basis.rationalActivity_of_images N K (fun i => Nat.zero_lt_of_lt (atoms.1 i).1) binds

end Max.RationalEquilibrium
