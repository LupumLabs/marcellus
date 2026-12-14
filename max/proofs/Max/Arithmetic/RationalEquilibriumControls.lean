import Max.Arithmetic.RationalEquilibriumPrimeReceipt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational equilibrium controls

The three-row family has a genuine closed cycle at every positive parameter.
Its square-root obstruction and the separate conserved-total control distinguish
positive real activities from positive rational activities.
-/

namespace Max.RationalEquilibrium.Controls

open Finset

set_option autoImplicit false

/-- The rows encode 2C ⇌ A+B, B ⇌ A, and 4C ⇌ 3A+B. The last row is twice the
first row plus the second. -/
def N : Fin 3 → Fin 3 → ℤ := ![![1, 1, -2], ![1, -1, 0], ![3, 1, -4]]

def constants {F : Type*} [Monoid F] (k : F) : Fin 3 → F := ![k, 1, k ^ 2]

theorem balanced : ∀ e, ∑ s, N e s = 0 := by
  decide +kernel

/-- The exhibited cycle generates every integer row relation. -/
theorem cycle_shape (w : Fin 3 → ℤ) :
    (∀ s, ∑ e, w e * N e s = 0) ↔ w 0 = -2 * w 2 ∧ w 1 = -w 2 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    norm_num [N, Fin.sum_univ_succ] at h0 h1
    omega
  · rintro ⟨h0, h1⟩ s
    fin_cases s <;> norm_num [N, Fin.sum_univ_succ, h0, h1] <;> ring

/-- For the entire one-parameter family every multiplicative cycle is closed. -/
theorem all_cycles_close (k : ℚ) (hk : 0 < k) (w : Fin 3 → ℤ)
    (cycle : ∀ s, ∑ e, w e * N e s = 0) :
    (∏ e, constants k e ^ w e) = 1 := by
  obtain ⟨h0, _⟩ := (cycle_shape w).mp cycle
  have two : k ^ (2 : ℤ) = k ^ (2 : ℕ) := zpow_ofNat k 2
  simp only [constants, Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    one_zpow, Finset.univ_eq_empty, prod_empty, mul_one, one_mul]
  change k ^ w 0 * (k ^ 2) ^ w 2 = 1
  rw [← two, ← zpow_mul, ← zpow_add₀ hk.ne', h0]
  simp

/-- The first two rows force the activity ratio A/C to be a square root of the
parameter. Given a positive square root `r`, the vector `(r, r, 1)` realizes all three rows. -/
theorem activities_iff_square {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (k : F) :
    (∃ x : Fin 3 → F, (∀ s, 0 < x s) ∧ ∀ e, monomial N x e = constants k e) ↔
      ∃ r : F, 0 < r ∧ r ^ 2 = k := by
  constructor
  · rintro ⟨x, hx, rows⟩
    have h0 := rows 0
    have h1 := rows 1
    norm_num [monomial, N, constants, Fin.prod_univ_succ] at h0 h1
    have xeq : x 0 = x 1 := by
      apply (mul_inv_eq_one₀ (hx 1).ne').mp
      exact h1
    refine ⟨x 0 / x 2, div_pos (hx 0) (hx 2), ?_⟩
    rw [← xeq] at h0
    rw [← h0]
    field_simp
  · rintro ⟨r, hr, sq⟩
    refine ⟨![r, r, 1], ?_, ?_⟩
    · intro s
      fin_cases s <;> simp [hr]
    · intro e
      fin_cases e <;> norm_num [monomial, N, constants, Fin.prod_univ_succ, ← sq, hr.ne', zpow_neg]
      all_goals try simp only [zpow_ofNat]
      all_goals ring

theorem every_positive_profile_real (k : ℝ) (hk : 0 < k) :
    ∃ x : Fin 3 → ℝ, (∀ s, 0 < x s) ∧ ∀ e, monomial N x e = constants k e :=
  (activities_iff_square k).mpr ⟨Real.sqrt k, Real.sqrt_pos.mpr hk, Real.sq_sqrt hk.le⟩

/-- At parameter two the right-hand side has odd valuation in a combination
of rows whose coefficients are all even. -/
theorem two_has_no_rational_profile : ¬RationalActivity N (constants (2 : ℚ)) := by
  intro h
  have hk (e : Fin 3) : 0 < constants (2 : ℚ) e := by fin_cases e <;> decide +kernel
  have hp : 2 ∈ inputPrimes (constants (2 : ℚ)) := by decide +kernel
  obtain ⟨z, hz⟩ := (rationalActivity_iff_prime_images N _ hk).mp h 2 hp
  have h0 := hz 0
  have h1 := hz 1
  have vt : padicValRat 2 2 = 1 := padicValRat.self (by decide : 1 < 2)
  norm_num [row, N, constants, Fin.sum_univ_succ, vt] at h0 h1
  omega

/-- Each physical row separately has its own strictly positive rational witness. -/
theorem individual_rows_feasible (e : Fin 3) :
    ∃ x : Fin 3 → ℚ, (∀ s, 0 < x s) ∧ monomial N x e = constants 2 e := by
  fin_cases e
  · refine ⟨![2, 1, 1], ?_, ?_⟩ <;> decide +kernel
  · refine ⟨![1, 1, 1], ?_, ?_⟩ <;> decide +kernel
  · refine ⟨![1, 4, 1], ?_, ?_⟩ <;> decide +kernel

theorem four_has_rational_profile : RationalActivity N (constants (4 : ℚ)) :=
  (activities_iff_square (4 : ℚ)).mpr ⟨2, by norm_num, by norm_num⟩

theorem modular_receipt_two :
    checkModularObstruction N (constants (2 : ℚ)) 2 2 ![1, 1, 0] = true ∧
    checkModularObstruction N (constants (4 : ℚ)) 2 2 ![1, 1, 0] = false := by
  decide +kernel

theorem two_refused_by_modular_receipt : ¬ RationalActivity N (constants (2 : ℚ)) :=
  modularObstruction_sound _ _ _ _ _ modular_receipt_two.1

/-- A nonzero cycle closes. Each row has a rational activity witness,
and the joint real solution uses the positive square root of two. -/
theorem sqrt_two_cycle_control :
    (∀ s, ∑ e, (![-2, -1, 1] : Fin 3 → ℤ) e * N e s = 0) ∧
    (∀ w : Fin 3 → ℤ, (∀ s, ∑ e, w e * N e s = 0) → ∏ e, constants (2 : ℚ) e ^ w e = 1) ∧
    (∀ e, ∃ x : Fin 3 → ℚ, (∀ s, 0 < x s) ∧ monomial N x e = constants 2 e) ∧
    (∃ x : Fin 3 → ℝ, (∀ s, 0 < x s) ∧ ∀ e, monomial N x e = constants 2 e) ∧
    ¬ RationalActivity N (constants (2 : ℚ)) :=
  ⟨by decide +kernel, all_cycles_close 2 (by norm_num), individual_rows_feasible,
    every_positive_profile_real 2 (by norm_num), two_refused_by_modular_receipt⟩

/-- Both denominator and numerator matter for 9/4. The 2-adic witness needs
negative integers, and assigning zero to the 3-adic row fails. -/
def fracTable (p : ↥(inputPrimes (constants (9 / 4 : ℚ)))) : Fin 3 → ℤ :=
  if p.val = 2 then ![-1, -1, 0] else ![1, 1, 0]

theorem signed_input_tables :
    inputPrimes (constants (9 / 4 : ℚ)) = {2, 3} ∧
    checkImageTable N (constants (9 / 4 : ℚ)) fracTable = true ∧
    checkImageTable N (constants (9 / 4 : ℚ))
      (fun p => if p.val = 2 then fracTable p else 0) = false ∧
    checkImageTable N (constants (4 : ℚ)) (fun _ => ![1, 1, 0]) = true ∧
    checkImageTable N (constants (1 : ℚ)) (fun _ _ => 0) = true := by
  decide +kernel

/-- Adding a fixed conserved total creates a separate obstruction even when the
    positive rational activity law b = a² is feasible without that total. -/
theorem conserved_class_control :
    (∃ a b : ℚ, 0 < a ∧ 0 < b ∧ b = a ^ 2) ∧
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b = a ^ 2 ∧ a + 2 * b = 2) ∧
    ¬(∃ a b : ℚ, 0 < a ∧ 0 < b ∧ b = a ^ 2 ∧ a + 2 * b = 2) := by
  refine ⟨⟨1, 1, by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
  · let t := Real.sqrt 17
    have tsq : t ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    have tn : 0 ≤ t := Real.sqrt_nonneg _
    have ht : 0 < (t - 1) / 4 := by nlinarith
    refine ⟨(t - 1) / 4, ((t - 1) / 4) ^ 2, ht, sq_pos_of_pos ht, rfl, ?_⟩
    nlinarith
  · rintro ⟨a, b, _, _, hb, ht⟩
    have sq : (4 * a + 1) ^ 2 = 17 := by nlinarith
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    have odd : padicValRat 17 (17 : ℚ) = 1 :=
      padicValRat.self (by decide : 1 < 17)
    have twice := padicValRat.pow (p := 17) (4 * a + 1) (k := 2)
    rw [sq, odd] at twice
    omega

end Max.RationalEquilibrium.Controls
