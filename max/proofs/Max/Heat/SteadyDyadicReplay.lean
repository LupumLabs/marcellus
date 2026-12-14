import Max.Geometry.IntegralWindingObstructions
import Max.Heat.SteadyHeat
import Mathlib.Tactic.Linarith

/-!
# Exact dyadic steady replay

Positive row factors clear the denominators of the original steady equations. A numerator and
common power of two give an exact witness, while a separating row modulo an odd integer excludes
every dyadic precision. A finite binary64 potential belongs to the dyadic grid of precision 1074.
Acceptance of a dyadic witness establishes exact feasibility at its own precision.
-/

namespace Max.SteadyDyadicReplay

open Matrix CurrentCertificate IntegralWindingObstructions
open scoped BigOperators

set_option autoImplicit false

variable {cells electrodes faces : ℕ}

/-- A potential grid with spacing `1 / 2^precision` and unbounded signed numerators. -/
def dyadicPotential (precision : ℕ) (numerator : Fin cells → ℤ) : Fin cells → ℚ :=
  fun v => (numerator v : ℚ) / (2 : ℚ) ^ precision

/-- Finitely many individually dyadic potentials admit one common precision. -/
theorem exists_common_precision (p : Fin cells → ℚ)
    (dyadic : ∀ v, ∃ (precision : ℕ) (numerator : ℤ),
      p v = (numerator : ℚ) / (2 : ℚ) ^ precision) :
    ∃ (precision : ℕ) (numerator : Fin cells → ℤ), p = dyadicPotential precision numerator := by
  choose precisions numerators coordinate using dyadic
  let precision := Finset.univ.sup precisions
  refine ⟨precision, fun v => numerators v * (2 : ℤ) ^ (precision - precisions v), ?_⟩
  funext v
  have le : precisions v ≤ precision := Finset.le_sup (Finset.mem_univ v)
  have power : (2 : ℚ) ^ precision = (2 : ℚ) ^ precisions v * (2 : ℚ) ^ (precision - precisions v) := by
    rw [← pow_add, Nat.add_sub_of_le le]
  rw [coordinate, dyadicPotential, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, power,
    mul_div_mul_right _ _ (by positivity)]

/-- The matrix of the original cell equations, with fixed drives moved to the right-hand side. -/
def coefficients (c : Circuit cells electrodes faces) : Matrix (Fin cells) (Fin cells) ℚ :=
  fun v w => c.outflow (fun e => c.conductance e * c.incidence w e) v

def target (c : Circuit cells electrodes faces) : Fin cells → ℚ :=
  fun v => c.portInflow v - c.outflow (c.replay 0) v

private theorem finiteSum_eq_sum {n : ℕ} (f : Fin n → ℚ) : finiteSum f = ∑ i, f i :=
  List.sum_ofFn

theorem coefficients_mulVec (c : Circuit cells electrodes faces) (p : Fin cells → ℚ)
    (v : Fin cells) :
    (coefficients c *ᵥ p) v = c.outflow (c.replay p) v - c.outflow (c.replay 0) v := by
  have faceDifference (e : Fin faces) : c.replay p e - c.replay 0 e =
      c.conductance e * c.gradient p e := by
    simpa using c.replay_sub p 0 e
  calc
    _ = ∑ w, ∑ e, c.incidence v e * (c.conductance e * c.incidence w e) * p w := by
      simp only [coefficients, mulVec, dotProduct, Circuit.outflow, finiteSum_eq_sum,
        Finset.sum_mul]
    _ = ∑ e, c.incidence v e * (c.conductance e * c.gradient p e) := by
      rw [Finset.sum_comm]
      simp only [c.gradient_eq_incidence_sum, finiteSum_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun w _ => ?_
      ring
    _ = _ := by
      simp only [← faceDifference, Circuit.outflow, finiteSum_eq_sum, mul_sub,
        Finset.sum_sub_distrib]

theorem steady_iff_rows (c : Circuit cells electrodes faces) (p : Fin cells → ℚ) :
    c.Steady p ↔ ∀ v, (coefficients c *ᵥ p) v = target c v := by
  simp only [Circuit.Steady, Circuit.Feasible, coefficients_mulVec, target, sub_left_inj]

/-- Integer data for the same rows, with a supplied positive multiplier for each cell. -/
structure ClearedRows (cells : ℕ) where
  factor : Fin cells → ℕ
  matrix : Matrix (Fin cells) (Fin cells) ℤ
  rhs : Fin cells → ℤ

namespace ClearedRows

variable (rows : ClearedRows cells) (c : Circuit cells electrodes faces)

/-- Every integer row and its right-hand side must be a positive multiple of the original. -/
def ValidFor : Prop := ∀ v, 0 < rows.factor v ∧
  (∀ w, (rows.matrix v w : ℚ) = (rows.factor v : ℚ) * coefficients c v w) ∧
  (rows.rhs v : ℚ) = (rows.factor v : ℚ) * target c v

instance : Decidable (rows.ValidFor c) := by
  unfold ValidFor
  infer_instance

def checkRows : Bool := decide (rows.ValidFor c)

theorem checkRows_iff : rows.checkRows c = true ↔ rows.ValidFor c := by
  simp [checkRows]

theorem steady_iff_numerator (valid : rows.ValidFor c) (precision : ℕ)
    (numerator : Fin cells → ℤ) :
    c.Steady (dyadicPotential precision numerator) ↔
      rows.matrix *ᵥ numerator = fun v => (2 : ℤ) ^ precision * rows.rhs v := by
  have power_ne_zero : (2 : ℚ) ^ precision ≠ 0 := by positivity
  rw [steady_iff_rows, funext_iff]
  apply forall_congr'
  intro v
  obtain ⟨positive, matrixRow, rhsRow⟩ := valid v
  have factor_ne_zero : (rows.factor v : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
  have lhs : ((rows.matrix *ᵥ numerator) v : ℚ) / (2 : ℚ) ^ precision =
      (rows.factor v : ℚ) * (coefficients c *ᵥ dyadicPotential precision numerator) v := by
    simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, matrixRow, div_eq_mul_inv,
      Finset.sum_mul, Finset.mul_sum, dyadicPotential]
    exact Finset.sum_congr rfl fun w _ => by ring
  have rhs : (((2 : ℤ) ^ precision * rows.rhs v : ℤ) : ℚ) / (2 : ℚ) ^ precision =
      (rows.factor v : ℚ) * target c v := by
    push_cast
    rw [rhsRow, mul_div_cancel_left₀ _ power_ne_zero]
  rw [← mul_right_inj' factor_ne_zero, ← lhs, ← rhs, div_left_inj' power_ne_zero, Int.cast_inj]

/-- Check the row binding and the exact integer equations for the supplied numerator. -/
def checkWitness (precision : ℕ) (numerator : Fin cells → ℤ) : Bool :=
  rows.checkRows c && decide
    (rows.matrix *ᵥ numerator = fun v => (2 : ℤ) ^ precision * rows.rhs v)

theorem checkWitness_iff (precision : ℕ) (numerator : Fin cells → ℤ) :
    rows.checkWitness c precision numerator = true ↔
      rows.ValidFor c ∧ c.Steady (dyadicPotential precision numerator) := by
  simp only [checkWitness, Bool.and_eq_true, checkRows_iff, decide_eq_true_eq]
  exact and_congr_right fun valid => (rows.steady_iff_numerator c valid precision numerator).symm

end ClearedRows

section Modular

variable {ι κ : Type*} [Fintype κ]

/-- An exact dyadic witness reduces modulo every odd integer, where its denominator is a unit. -/
theorem solvableOver_of_dyadic_numerator (A : Matrix ι κ ℤ) (b : ι → ℤ) {m : ℕ}
    (odd : Odd m) {precision : ℕ} {numerator : κ → ℤ}
    (equations : A *ᵥ numerator = fun v => (2 : ℤ) ^ precision * b v) :
    SolvableOver (ZMod m) A b := by
  have twoUnit : IsUnit (2 : ZMod m) := by
    simpa using (ZMod.isUnit_iff_coprime 2 m).mpr odd.coprime_two_left
  obtain ⟨denominator, hDenominator⟩ := twoUnit.pow precision
  obtain ⟨x, hx⟩ := solvableOver_of_integral (ZMod m) A _ ⟨numerator, equations⟩
  refine ⟨(↑(denominator⁻¹) : ZMod m) • x, ?_⟩
  rw [mulVec_smul, hx]
  funext v
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    ← hDenominator, ← mul_assoc, Units.inv_mul, one_mul]

end Modular

namespace ClearedRows

variable (rows : ClearedRows cells) (c : Circuit cells electrodes faces)

/-- Check a separating row modulo an odd integer against the bound original rows. -/
def checkObstruction (modulus : ℕ) (row : Fin cells → ZMod modulus) : Bool :=
  rows.checkRows c && decide (modulus % 2 = 1) &&
    checkModularRow rows.matrix rows.rhs modulus row

theorem checkObstruction_sound {modulus : ℕ} {row : Fin cells → ZMod modulus}
    (checked : rows.checkObstruction c modulus row = true) (precision : ℕ)
    (numerator : Fin cells → ℤ) : ¬ c.Steady (dyadicPotential precision numerator) := by
  simp only [checkObstruction, Bool.and_eq_true, checkRows_iff, decide_eq_true_eq] at checked
  obtain ⟨⟨valid, odd⟩, modular⟩ := checked
  obtain ⟨annihilates, separates⟩ := of_decide_eq_true modular
  intro steady
  exact not_solvableOver_of_row (ZMod modulus) rows.matrix rows.rhs row annihilates separates
    (solvableOver_of_dyadic_numerator _ _ (Nat.odd_iff.mpr odd)
      ((rows.steady_iff_numerator c valid precision numerator).mp steady))

theorem checkObstruction_excludes_dyadic {modulus : ℕ} {row : Fin cells → ZMod modulus}
    (checked : rows.checkObstruction c modulus row = true) {p : Fin cells → ℚ}
    (dyadic : ∀ v, ∃ (precision : ℕ) (numerator : ℤ),
      p v = (numerator : ℚ) / (2 : ℚ) ^ precision) : ¬ c.Steady p := by
  obtain ⟨precision, numerator, rfl⟩ := exists_common_precision p dyadic
  exact rows.checkObstruction_sound c checked precision numerator

end ClearedRows

section BalancedTicks

open Finset

private theorem step_nonneg (z q : ℤ) : 0 ≤ (z - q) * (z - q - 1) := by
  rcases le_or_gt z q with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

/-- The excess over balanced integer drops is a sum of nonnegative integer terms. -/
theorem tickEnergy_defect {m : ℕ} (z : Fin m → ℤ) (q r : ℤ)
    (total : ∑ i, z i = (m : ℤ) * q + r) :
    ∑ i, (z i) ^ 2 - ((m : ℤ) * q ^ 2 + r * (2 * q + 1)) =
      ∑ i, (z i - q) * (z i - q - 1) := by
  have term (i : Fin m) : (z i - q) * (z i - q - 1) =
      (z i) ^ 2 - (2 * q + 1) * z i + (q ^ 2 + q) := by ring
  simp_rw [term]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, total]
  simp
  ring

theorem tickEnergy_least {m : ℕ} (z : Fin m → ℤ) (q r : ℤ)
    (total : ∑ i, z i = (m : ℤ) * q + r) :
    (m : ℤ) * q ^ 2 + r * (2 * q + 1) ≤ ∑ i, (z i) ^ 2 := by
  apply sub_nonneg.mp
  rw [tickEnergy_defect z q r total]
  exact sum_nonneg fun i _ => step_nonneg (z i) q

/-- Equality holds precisely when every drop is one of the two adjacent tick counts. -/
theorem tickEnergy_eq_iff {m : ℕ} (z : Fin m → ℤ) (q r : ℤ)
    (total : ∑ i, z i = (m : ℤ) * q + r) :
    ∑ i, (z i) ^ 2 = (m : ℤ) * q ^ 2 + r * (2 * q + 1) ↔
      ∀ i, z i = q ∨ z i = q + 1 := by
  rw [← sub_eq_zero, tickEnergy_defect z q r total,
    sum_eq_zero_iff_of_nonneg (fun (i : Fin m) _ => step_nonneg (z i) q)]
  simp only [mem_univ, true_implies, mul_eq_zero, sub_eq_zero]
  constructor <;> intro h i
  · rcases h i with he | he <;> omega
  · rcases h i with he | he <;> omega

end BalancedTicks

end Max.SteadyDyadicReplay
