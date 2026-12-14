import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Trajectory
import Navier.FreeSurfaceResponseCurl.VolumeGram

/-! One exact interpolatory rule for all rows of each committed cell. The
rational weights integrate the Lagrange products analytically. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse

open Polynomial Navier.FreeSurfaceResponse
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

noncomputable section

def nodeDegree (c : Trajectory) : ℕ := 1 + (c.depthDegree + 7) * c.temporalDegree

abbrev Node (c : Trajectory) := Fin (nodeDegree c + 1)

def uniformNode {degree : ℕ} (i : Fin (degree + 1)) : ℚ := (i.val : ℚ) / (degree : ℚ)

theorem uniformNode_injective {degree : ℕ} (positive : 0 < degree) :
    Function.Injective (uniformNode (degree := degree)) := by
  intro i j h
  have nonzero : (degree : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
  have eq : (i.val : ℚ) = (j.val : ℚ) := (div_left_inj' nonzero).mp h
  exact Fin.ext (by exact_mod_cast eq)

def node (c : Trajectory) (i : Node c) : ℚ := uniformNode i

theorem node_injective (c : Trajectory) : Function.Injective (node c) := by
  exact uniformNode_injective (by unfold nodeDegree; positivity)

def weight {n : ℕ} (x : Fin n → ℚ) (i : Fin n) : ℚ :=
  ∑ j : Fin n, (VolumeGram.basis x i).coeff j.val / (j.val + 1 : ℚ)

def barycentricWeight (c : Trajectory) (i : Node c) : ℚ := weight (node c) i

def uniformCardinalNumerator {degree : ℕ} (i : Fin (degree + 1)) : Polynomial ℤ :=
  ∏ k ∈ Finset.univ.erase i, (C (degree : ℤ) * X - C (k.val : ℤ))

def uniformCardinalDenominator {degree : ℕ} (i : Fin (degree + 1)) : ℤ :=
  ∏ k ∈ Finset.univ.erase i, ((i.val : ℤ) - (k.val : ℤ))

private theorem basis_uniformCardinal {degree : ℕ} (positive : 0 < degree) (i : Fin (degree + 1)) :
    VolumeGram.basis uniformNode i = C (uniformCardinalDenominator i : ℚ)⁻¹ *
      (uniformCardinalNumerator i).map (Int.castRingHom ℚ) := by
  have nonzero : (degree : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
  simp only [VolumeGram.basis, Lagrange.basis, uniformCardinalDenominator, uniformCardinalNumerator,
    Int.cast_prod, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Int.coe_castRingHom, Int.cast_natCast, Int.cast_sub]
  rw [← Finset.prod_inv_distrib, map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  have inverse : (uniformNode i - uniformNode k)⁻¹ =
      (degree : ℚ) * ((i.val : ℚ) - (k.val : ℚ))⁻¹ := by
    rw [uniformNode, uniformNode, ← sub_div, inv_div, div_eq_mul_inv]
  have product : C (degree : ℚ) * C (uniformNode k) = C (k.val : ℚ) := by
    rw [← map_mul, uniformNode]
    congr 1
    field_simp
  rw [Lagrange.basisDivisor, inverse, map_mul, mul_comm (C (degree : ℚ)), mul_assoc,
    mul_sub, product]

/-- For every positive uniform node degree, the integer factors used by the
native time rule compute the exact rational cardinal weight. -/
theorem uniformWeight_numerator {degree : ℕ} (positive : 0 < degree) (i : Fin (degree + 1)) :
    weight uniformNode i =
      ∑ j : Fin (degree + 1), ((uniformCardinalNumerator i).coeff j.val : ℚ) /
        ((uniformCardinalDenominator i : ℚ) * (j.val + 1 : ℚ)) := by
  unfold weight
  apply Finset.sum_congr rfl
  intro j _
  simp only [basis_uniformCardinal positive, coeff_C_mul, coeff_map, Int.coe_castRingHom,
    div_eq_mul_inv, mul_inv_rev]
  ring

def cardinalNumerator (c : Trajectory) (i : Node c) : Polynomial ℤ :=
  uniformCardinalNumerator i

def cardinalDenominator (c : Trajectory) (i : Node c) : ℤ :=
  uniformCardinalDenominator i

theorem barycentricWeight_numerator (c : Trajectory) (i : Node c) :
    barycentricWeight c i =
      (∑ j : Node c,
        ((cardinalNumerator c i).coeff j.val : ℚ) /
          ((cardinalDenominator c i : ℚ) * (j.val + 1 : ℚ))) :=
  uniformWeight_numerator (by unfold nodeDegree; positivity) i

private theorem realBasis_eq {n : ℕ} (x : Fin n → ℚ) (i : Fin n) :
    VolumeGram.realBasis x i = Lagrange.basis Finset.univ (fun j => (x j : ℝ)) i := by
  rw [VolumeGram.realBasis, VolumeGram.basis, Lagrange.basis, Lagrange.basis, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun j _ => by simp [Lagrange.basisDivisor]

theorem weight_cast {n : ℕ} {x : Fin n → ℚ} (distinct : Function.Injective x) (i : Fin n) :
    (weight x i : ℝ) = ∫ θ in (0 : ℝ)..1, (VolumeGram.realBasis x i).eval θ := by
  have degree : (VolumeGram.realBasis x i).natDegree < n := by
    rw [VolumeGram.realBasis, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
      VolumeGram.basis, Lagrange.natDegree_basis distinct.injOn (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    have := i.isLt
    omega
  have expand (θ : ℝ) : (VolumeGram.realBasis x i).eval θ =
      ∑ j : Fin n, ((VolumeGram.basis x i).coeff j.val : ℝ) * θ ^ j.val := by
    rw [Polynomial.eval_eq_sum_range' degree, ← Fin.sum_univ_eq_sum_range]
    simp [VolumeGram.realBasis, Polynomial.coeff_map]
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum]
  · push_cast [weight]
    apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp only [one_pow, zero_pow (by omega : j.val + 1 ≠ 0), sub_zero]
    ring
  · intro j _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem quadrature_exact {n : ℕ} {x : Fin n → ℚ} (distinct : Function.Injective x)
    (p : Polynomial ℝ) (degree : p.natDegree < n) :
    (∫ θ in (0 : ℝ)..1, p.eval θ) = ∑ i, (weight x i : ℝ) * p.eval (x i : ℝ) := by
  have injective : Set.InjOn (fun i => (x i : ℝ)) (Finset.univ : Finset (Fin n)) := by
    intro i _ j _ same
    change (x i : ℝ) = (x j : ℝ) at same
    exact distinct (by exact_mod_cast same)
  have hdeg : p.degree < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact p.degree_le_natDegree.trans_lt (by exact_mod_cast degree)
  have expansion (θ : ℝ) : p.eval θ =
      ∑ i, p.eval (x i : ℝ) * (VolumeGram.realBasis x i).eval θ := by
    have h := congrArg (Polynomial.eval θ) (Lagrange.eq_interpolate injective hdeg)
    simpa only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, realBasis_eq] using h
  rw [show (∫ θ in (0 : ℝ)..1, p.eval θ) =
    ∫ θ in (0 : ℝ)..1, ∑ i, p.eval (x i : ℝ) * (VolumeGram.realBasis x i).eval θ from
      congrArg (fun f : ℝ → ℝ => ∫ θ in (0 : ℝ)..1, f θ) (funext expansion),
    intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [intervalIntegral.integral_const_mul, ← weight_cast distinct i, mul_comm]
  · intro i _
    exact ((VolumeGram.realBasis x i).continuous.const_mul _).intervalIntegrable _ _

def startSeconds (c : Trajectory) : ℝ := wordValue c.receipt.start.bits.val

/-- The right endpoint is the start plus the original duration in real
seconds. It is independent of rounding the receipt's clock readouts. -/
theorem physicalSeconds (c : Trajectory) (f : ℝ → ℝ) :
    ((c.duration : ℝ) * ∫ θ in (0 : ℝ)..1, f θ) =
      ∫ t in startSeconds c..(startSeconds c + wordValue c.receipt.duration.bits.val),
        f ((t - startSeconds c) / c.duration) := by
  rw [← c.duration_word, intervalIntegral.integral_comp_sub_right (f := fun s => f (s / c.duration))]
  have origin : startSeconds c - startSeconds c = 0 := sub_self _
  have endTime : startSeconds c + (c.duration : ℝ) - startSeconds c = c.duration := by ring
  rw [origin, endTime, intervalIntegral.integral_comp_div _ c.duration_pos.ne']
  simp [c.duration_pos.ne']

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse
