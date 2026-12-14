import Navier.FreeSurfaceResponseResidualSource.RieszScaling
import Navier.FreeSurfaceResponse.ResidualTensor

/-! Rectangular signed moments, without triangular off-diagonal doubling. -/

namespace Navier.FreeSurfaceResponseResidualSource.RieszMoments

open Polynomial MeasureTheory
open Navier.Semantics FreeSurfaceVertical FreeSurfacePolynomialDenotation
open Navier.FreeSurfaceResponse ResidualMoments ResidualScaling
open scoped RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def crossGram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c d : Fin 3 → E) : ℝ :=
  ∑ i, ∑ j, inner ℝ (c i) (d j) / ((i.val + j.val + 1 : ℕ) : ℝ)

theorem inner_path_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c d : Fin 3 → E) :
    (∫ theta in (0 : ℝ)..1, inner ℝ (path c theta) (path d theta)) = crossGram c d := by
  have expand (theta : ℝ) : inner ℝ (path c theta) (path d theta) =
      ∑ i, ∑ j, inner ℝ (theta ^ i.val • c i) (theta ^ j.val • d j) := by
    unfold path
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl (fun j _ => inner_monomial_integral _ _ _ _)
    · intro j _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro i _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem physical_inner_path_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : ℝ) (positive : 0 < H) (c d : Fin 3 → E) :
    (∫ time in (0 : ℝ)..H, inner ℝ (path c (time / H)) (path d (time / H))) =
      H * crossGram c d := by
  have rescale := intervalIntegral.integral_comp_div
    (fun theta => inner ℝ (path c theta) (path d theta)) (a := 0) (b := H) positive.ne'
  simpa only [zero_div, div_self positive.ne', inner_path_integral, smul_eq_mul] using rescale

theorem crossGram_phases {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c d : Fin 2 → Fin 3 → E) :
    crossGram (fun i => (WithLp.toLp 2 (fun phase => c phase i) : PiLp 2 (fun _ : Fin 2 => E)))
      (fun i => WithLp.toLp 2 (fun phase => d phase i)) =
      ∑ phase, crossGram (c phase) (d phase) := by
  simp only [crossGram, PiLp.inner_apply, Fin.sum_univ_two, add_div, Finset.sum_add_distrib]

theorem spatial_cross {n m : ℕ} (c : Fin n → ℚ) (d : Fin m → ℚ) :
    FreeSurfacePolynomial.moment (spatial c * spatial d) =
      ∑ r, ∑ s, c r * d s / ((r.val + s.val + 1 : ℕ) : ℚ) := by
  simp only [spatial, Finset.sum_mul, Finset.mul_sum, moment_sum,
    Polynomial.monomial_mul_monomial, moment_monomial]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_comm]

def tensorMixed {n m : ℕ} (c : Fin 3 → Fin n → ℚ) (d : Fin 3 → Fin m → ℚ) : ℚ :=
  ∑ i, ∑ j, ∑ r, ∑ s,
    c i r * d j s / (((i.val + j.val + 1 : ℕ) : ℚ) * ((r.val + s.val + 1 : ℕ) : ℚ))

theorem crossGram_tensor {n m : ℕ} (c : Fin 3 → Fin n → ℚ) (d : Fin 3 → Fin m → ℚ) :
    crossGram (fun i => rational (spatial (c i))) (fun i => rational (spatial (d i))) =
      (tensorMixed c d : ℝ) := by
  unfold crossGram tensorMixed
  simp only [rational_inner, spatial_cross, Rat.cast_sum, Rat.cast_div, Rat.cast_mul,
    Rat.cast_natCast, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring

def pairDenominator {n m : ℕ} (i j : Fin 3) (r : Fin n) (s : Fin m) : ℕ :=
  (i.val + j.val + 1) * (r.val + s.val + 1)

theorem pairDenominator_positive {n m : ℕ} (i j : Fin 3) (r : Fin n) (s : Fin m) :
    0 < pairDenominator i j r s := by
  unfold pairDenominator
  positivity

theorem pairDenominator_divides {n m : ℕ} (hn : n ≤ 12) (hm : m ≤ 12)
    (i j : Fin 3) (r : Fin n) (s : Fin m) : pairDenominator i j r s ∣ momentScale := by
  exact moment_denominator_divides ⟨i.val + j.val, by omega⟩ ⟨r.val + s.val, by omega⟩

def integerMixed {n m : ℕ} (c : Fin 3 → Fin n → ℤ) (d : Fin 3 → Fin m → ℤ) : ℤ :=
  ∑ i, ∑ j, ∑ r, ∑ s,
    ((momentScale / pairDenominator i j r s : ℕ) : ℤ) * c i r * d j s

theorem integerMixed_meaning {n m : ℕ} (hn : n ≤ 12) (hm : m ≤ 12)
    (c : Fin 3 → Fin n → ℤ) (d : Fin 3 → Fin m → ℤ) :
    (integerMixed c d : ℚ) / (momentScale : ℚ) =
      tensorMixed (fun i r => (c i r : ℚ)) (fun j s => (d j s : ℚ)) := by
  simp only [integerMixed, tensorMixed, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  rw [Nat.cast_div_charZero (pairDenominator_divides hn hm i j r s)]
  simp only [pairDenominator, Nat.cast_mul]
  norm_num [momentScale]
  ring

theorem tensorMixed_divisors {n m : ℕ} (c : Fin 3 → Fin n → ℚ)
    (d : Fin 3 → Fin m → ℚ) (dc dd : ℚ) :
    tensorMixed (fun i r => c i r / dc) (fun j s => d j s / dd) =
      tensorMixed c d / (dc * dd) := by
  simp only [tensorMixed, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  simp only [div_eq_mul_inv]
  ring

theorem integerMixed_scaled_meaning {n m : ℕ} (hn : n ≤ 12) (hm : m ≤ 12)
    (c : Fin 3 → Fin n → ℤ) (d : Fin 3 → Fin m → ℤ) (dc dd : ℚ) :
    tensorMixed (fun i r => (c i r : ℚ) / dc) (fun j s => (d j s : ℚ) / dd) =
      (integerMixed c d : ℚ) / ((momentScale : ℚ) * dc * dd) := by
  rw [tensorMixed_divisors, ← integerMixed_meaning hn hm c d]
  ring

theorem physical_integerMixed {n m : ℕ} (hn : n ≤ 12) (hm : m ≤ 12)
    (H : ℝ) (positive : 0 < H) (c : Fin 3 → Fin n → ℤ)
    (d : Fin 3 → Fin m → ℤ) (dc dd : ℚ) :
    (∫ time in (0 : ℝ)..H,
      inner ℝ (path (fun i => rational (spatial (fun r => (c i r : ℚ) / dc))) (time / H))
        (path (fun j => rational (spatial (fun s => (d j s : ℚ) / dd))) (time / H))) =
      H * ((integerMixed c d : ℚ) / ((momentScale : ℚ) * dc * dd) : ℝ) := by
  rw [physical_inner_path_integral H positive, crossGram_tensor,
    integerMixed_scaled_meaning hn hm c d dc dd]
  push_cast
  rfl

end
end Navier.FreeSurfaceResponseResidualSource.RieszMoments
