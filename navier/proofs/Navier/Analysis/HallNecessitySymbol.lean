import Navier.Analysis.HallStencilMode
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# A scalar polynomial directly from an ambient Hall matrix

Pair the magnetic x input with the magnetic y output, first on both
quadratures and then at reflected frequencies θ and π−θ. This extracts
a polynomial in h = sin² θ from a matrix with arbitrary site dependence.
Circular distance bounds the degree without a circulant completion.
-/

namespace Navier.Analysis.Hall.Necessity

open Real Matrix Polynomial Finset
open Stencil (Site Supported distance cosine sine)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {q : ℤ} {θ : ℝ} {R : ℕ}

abbrev Law (n : ℕ) := Matrix (Site n) (Site n) ℝ

def response (A : Law n) (a : ZMod n → ℝ) : ℝ :=
  ∑ i, ∑ j, A (2, i) (0, j) * (a i * a j)

def quadrature (A : Law n) (θ : ℝ) : ℝ :=
  response A (cosine n θ 0) + response A (sine n θ 0)

private theorem cos_index (angle : n * θ = (q : ℝ) * (2 * π)) (i j : ZMod n) :
    cos (i.val * θ - j.val * θ) = cos ((i - j).val * θ) := by
  have h : (((i - j).val : ℤ) : ZMod n) = (((i.val : ℤ) - j.val : ℤ) : ZMod n) := by
    simp
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp h
  have hs : (i.val : ℝ) - j.val - (i - j).val = (n : ℝ) * k := by exact_mod_cast hk
  have eq : i.val * θ - j.val * θ =
      (i - j).val * θ + ((k * q : ℤ) : ℝ) * (2 * π) := by
    rw [Int.cast_mul]
    linear_combination θ * hs + (k : ℝ) * angle
  rw [eq, cos_add_int_mul_two_pi]

private theorem cos_distance (angle : n * θ = (q : ℝ) * (2 * π)) (i j : ZMod n) :
    cos (i.val * θ - j.val * θ) = cos (distance i j * θ) := by
  unfold distance
  rcases le_total (j - i).val (i - j).val with le | le
  · rw [min_eq_left le, ← cos_index angle j i, ← neg_sub, cos_neg]
  rw [min_eq_right le, cos_index angle i j]

private theorem quadrature_eq (A : Law n) (angle : n * θ = (q : ℝ) * (2 * π)) :
    quadrature A θ = ∑ i, ∑ j, A (2, i) (0, j) * cos (distance i j * θ) := by
  unfold quadrature response
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← cos_distance angle, cos_sub, mul_add]
  simp [cosine, sine]

/-- An offset contributes only its even part after frequency reflection. -/
def harmonic (k : ℕ) : ℝ[X] :=
  if k % 2 = 0 then (Chebyshev.T ℝ (k / 2 : ℕ)).comp (1 - C 2 * X) else 0

private theorem harmonic_degree (k : ℕ) : (harmonic k).natDegree ≤ k / 2 := by
  have dx : (1 - C (2 : ℝ) * X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  unfold harmonic
  split
  · refine natDegree_comp_le.trans ?_
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
    simpa using Nat.mul_le_mul_left (k / 2) dx
  simp

private theorem harmonic_eval (k : ℕ) (θ : ℝ) :
    2 * (harmonic k).eval (sin θ ^ 2) =
      cos (k * θ) + cos (k * (π - θ)) := by
  rw [mul_sub (k : ℝ) π, cos_nat_mul_pi_sub]
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [harmonic, if_pos (by omega), Nat.mul_div_cancel_left _ (by decide),
      eval_comp, eval_sub, eval_one, eval_mul, eval_C, eval_X, ← cos_two_mul_eq_one_sub,
      Chebyshev.T_real_cos, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, pow_mul,
      neg_one_sq, one_pow]
    rw [show (r : ℝ) * (2 * θ) = 2 * r * θ by ring]
    ring
  rw [harmonic, if_neg (by omega), eval_zero, pow_succ, pow_mul, neg_one_sq, one_pow]
  ring

def extracted (A : Law n) : ℝ[X] :=
  C (n : ℝ)⁻¹ * ∑ i, ∑ j, C (A (2, i) (0, j)) * harmonic (distance i j)

theorem extracted_degree {A : Law n} (support : Supported A R) :
    (extracted A).natDegree ≤ R / 2 := by
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro j _
  rcases le_or_gt (distance i j) R with short | far
  · exact (natDegree_C_mul_le _ _).trans
      ((harmonic_degree _).trans (Nat.div_le_div_right short))
  simp [support (2, i) (0, j) far]

omit [NeZero n] in
theorem reflected (hn : 2 ∣ n) (angle : n * θ = (q : ℝ) * (2 * π)) :
    n * (π - θ) = (((n / 2 : ℕ) - q : ℤ) : ℝ) * (2 * π) := by
  have twice : 2 * ((n / 2 : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hn
  rw [Int.cast_sub, Int.cast_natCast]
  linear_combination -angle - π * twice

theorem extracted_eval (A : Law n) (hn : 2 ∣ n) (angle : n * θ = (q : ℝ) * (2 * π)) :
    2 * n * (extracted A).eval (sin θ ^ 2) = quadrature A θ + quadrature A (π - θ) := by
  have nz : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [extracted, eval_mul, eval_C, ← mul_assoc, mul_assoc (2 : ℝ), mul_inv_cancel₀ nz,
    mul_one, quadrature_eq A angle, quadrature_eq A (reflected hn angle)]
  simp only [eval_finsetSum, eval_mul, eval_C, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, harmonic_eval, mul_add]

end
end Navier.Analysis.Hall.Necessity

/-- info: 'Navier.Analysis.Hall.Necessity.extracted_degree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Necessity.extracted_degree

/-- info: 'Navier.Analysis.Hall.Necessity.reflected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Necessity.reflected

/-- info: 'Navier.Analysis.Hall.Necessity.extracted_eval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Necessity.extracted_eval
