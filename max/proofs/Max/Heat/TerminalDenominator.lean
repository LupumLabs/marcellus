import Max.Heat.SteadyDyadicReplay
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Exact denominators from a lifted drive and a single modular row. -/

namespace Max.TerminalDenominator

open Matrix

set_option autoImplicit false

/-- The primal equation permits scale d. The dual row detects order d
in the modular image of the drive. Its modulus may be larger than d. -/
structure Certificate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℤ)
    (d m : ℕ) (u r : Fin n → ℤ) : Prop where
  positive : 0 < d
  modulus : 0 < m
  primal : A *ᵥ u = (d : ℤ) • b
  dual : ∀ j, (m : ℤ) ∣ (r ᵥ* A) j
  order : d = m / Int.gcd (m : ℤ) (r ⬝ᵥ b)

variable {n d m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {b u r : Fin n → ℤ}

/-- The scaled drive is in the integral image exactly at multiples of d.
No rank hypothesis is needed, even for a floating component. -/
theorem Certificate.scale_iff (h : Certificate A b d m u r) (k : ℕ) :
    (∃ y, A *ᵥ y = (k : ℤ) • b) ↔ d ∣ k := by
  constructor
  · rintro ⟨y, hy⟩
    have hz : (m : ℤ) ∣ (k : ℤ) * (r ⬝ᵥ b) := by
      rw [← smul_eq_mul, ← dotProduct_smul, ← hy, dotProduct_mulVec]
      exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (h.dual j) _
    have hd := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (m : ℤ) (r ⬝ᵥ b))
    rw [h.order, Nat.div_dvd_iff_dvd_mul hd (Nat.pos_of_dvd_of_pos hd h.modulus),
      ← Int.natCast_dvd_natCast, Nat.cast_mul, Int.gcd_eq_gcd_ab, add_mul]
    refine dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ?_
    rw [mul_comm _ (k : ℤ), ← mul_assoc]
    exact dvd_mul_of_dvd_left hz _
  · rintro ⟨z, rfl⟩
    refine ⟨(z : ℤ) • u, ?_⟩
    rw [mulVec_smul, h.primal, smul_smul, Nat.cast_mul, mul_comm]

theorem Certificate.least (h : Certificate A b d m u r) {k : ℕ} (hk : 0 < k)
    {y : Fin n → ℤ} (hy : A *ᵥ y = (k : ℤ) • b) : d ≤ k :=
  Nat.le_of_dvd hk ((h.scale_iff k).mp ⟨y, hy⟩)

/-- Exact precision spectrum for the circuit whose integer rows were checked. -/
theorem Certificate.steady_iff {electrodes faces : ℕ}
    {c : CurrentCertificate.Circuit n electrodes faces}
    {rows : SteadyDyadicReplay.ClearedRows n} (valid : rows.ValidFor c)
    (h : Certificate rows.matrix rows.rhs d m u r) (e : ℕ) :
    (∃ y, c.Steady (SteadyDyadicReplay.dyadicPotential e y)) ↔ ∃ k ≤ e, d = 2 ^ k := by
  rw [← Nat.dvd_prime_pow Nat.prime_two, ← h.scale_iff]
  simp only [rows.steady_iff_numerator c valid, Nat.cast_pow, Nat.cast_ofNat]
  rfl

end Max.TerminalDenominator
