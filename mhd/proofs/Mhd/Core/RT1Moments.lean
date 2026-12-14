import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# RT1 moments on the centered reference cell

The model uses rational polynomial coefficients on `[-1/2, 1/2]^3`. Each component
has its own normal coordinate and two transverse coordinates. Moments use exact
monomial integration in these coordinates. The two traces use the same positive
coordinate orientation.
-/

namespace Mhd.RT1Moments

open scoped BigOperators Matrix

/-- Coefficients of the transverse monomials `1`, `s`, `t`, and `s * t`, in that order. -/
abbrev Bilinear := Fin 4 → ℚ

/-- Transverse coefficients for the left trace, right trace, and normal bubble. -/
abbrev Component := Fin 3 → Bilinear

/-- The exact integral of a monomial of degree `degree` on `[-1/2, 1/2]`. -/
def centeredMoment (degree : ℕ) : ℚ :=
  if degree % 2 = 0 then 1 / (((degree : ℚ) + 1) * 2 ^ degree) else 0

def transversePowers : Fin 4 → ℕ × ℕ := ![(0, 0), (1, 0), (0, 1), (1, 1)]

/-- The two-dimensional box integral of each pair of transverse monomials. -/
def transverseGram : Matrix (Fin 4) (Fin 4) ℚ := fun i j =>
  centeredMoment ((transversePowers i).1 + (transversePowers j).1) *
    centeredMoment ((transversePowers i).2 + (transversePowers j).2)

def transverseWeights : Bilinear := ![1, 1 / 12, 1 / 12, 1 / 144]

theorem transverse_gram_diagonal : transverseGram = Matrix.diagonal transverseWeights := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transverseGram, transversePowers, centeredMoment, Matrix.diagonal_apply,
      transverseWeights]

/-- Pair the given polynomial with each of the four transverse monomials. -/
def transverseMoments (p : Bilinear) : Bilinear := transverseGram *ᵥ p

theorem transverse_moments_apply (p : Bilinear) (i : Fin 4) :
    transverseMoments p i = transverseWeights i * p i := by
  rw [transverseMoments, transverse_gram_diagonal, Matrix.mulVec_diagonal]

theorem transverse_weight_pos (i : Fin 4) : 0 < transverseWeights i := by
  fin_cases i <;> norm_num [transverseWeights]

theorem transverse_moments_bijective : Function.Bijective transverseMoments := by
  constructor
  · intro p q equal
    funext i
    have momentEqual := congrFun equal i
    simp only [transverse_moments_apply] at momentEqual
    exact mul_right_injective₀ (transverse_weight_pos i).ne' momentEqual
  · intro moments
    refine ⟨fun i => moments i / transverseWeights i, ?_⟩
    funext i
    rw [transverse_moments_apply, mul_div_cancel₀ _ (transverse_weight_pos i).ne']

/-- Monomial coefficients of the three normal basis functions, in ascending degree. -/
def normalBasisCoeffs : Fin 3 → Fin 3 → ℚ :=
  ![![1 / 2, -1, 0], ![1 / 2, 1, 0], ![-1 / 4, 0, 1]]

def normalValue (x : ℚ) (basis : Fin 3) : ℚ :=
  ∑ degree : Fin 3, normalBasisCoeffs basis degree * x ^ degree.val

def normalIntegral (basis : Fin 3) : ℚ :=
  ∑ degree : Fin 3, normalBasisCoeffs basis degree * centeredMoment degree.val

theorem normal_values (x : ℚ) :
    normalValue x = ![1 / 2 - x, 1 / 2 + x, x ^ 2 - 1 / 4] := by
  funext i
  fin_cases i <;>
    norm_num [normalValue, normalBasisCoeffs, Fin.sum_univ_three, Matrix.cons_val_two] <;> ring

/-- Every quadratic in the normal coordinate has coefficients in the reference basis. -/
theorem normal_polynomial_represented (a b c x : ℚ) :
    (a - b / 2 + c / 4) * normalValue x 0 + (a + b / 2 + c / 4) * normalValue x 1 +
      c * normalValue x 2 = a + b * x + c * x ^ 2 := by
  simp [normal_values, Matrix.cons_val_two]
  ring

theorem normal_integrals : normalIntegral = ![1 / 2, 1 / 2, -1 / 6] := by
  funext i
  fin_cases i <;>
    norm_num [normalIntegral, normalBasisCoeffs, centeredMoment, Fin.sum_univ_three,
      Matrix.cons_val_two]

theorem bubble_integral : normalIntegral 2 = -1 / 6 := by
  simp [normal_integrals]

theorem bubble_integral_ne_zero : normalIntegral 2 ≠ 0 := by
  rw [bubble_integral]
  norm_num

/-- The transverse polynomial on a slice at the given normal coordinate. -/
def normalTrace (p : Component) (x : ℚ) : Bilinear := fun i =>
  ∑ n : Fin 3, normalValue x n * p n i

/-- The transverse polynomial obtained by integrating in the normal coordinate. -/
def normalMean (p : Component) : Bilinear := fun i =>
  ∑ n : Fin 3, normalIntegral n * p n i

theorem normal_trace_left (p : Component) : normalTrace p (-1 / 2) = p 0 := by
  funext i
  norm_num [normalTrace, normal_values, Fin.sum_univ_three, Matrix.cons_val_two]

theorem normal_trace_right (p : Component) : normalTrace p (1 / 2) = p 1 := by
  funext i
  norm_num [normalTrace, normal_values, Fin.sum_univ_three, Matrix.cons_val_two]

theorem normal_mean_apply (p : Component) (i : Fin 4) :
    normalMean p i = (p 0 i + p 1 i) / 2 + normalIntegral 2 * p 2 i := by
  simp [normalMean, normal_integrals, Fin.sum_univ_three]
  ring

def faceMoments (p : Component) (x : ℚ) : Bilinear := transverseMoments (normalTrace p x)

def interiorMoments (p : Component) : Bilinear := transverseMoments (normalMean p)

/-- The left, right, and interior moments distinguish all twelve component coefficients. -/
theorem component_moments_unique {p q : Component}
    (left : faceMoments p (-1 / 2) = faceMoments q (-1 / 2))
    (right : faceMoments p (1 / 2) = faceMoments q (1 / 2))
    (interior : interiorMoments p = interiorMoments q) : p = q := by
  have leftEqual : p 0 = q 0 := transverse_moments_bijective.1 (by
    simpa only [faceMoments, normal_trace_left] using left)
  have rightEqual : p 1 = q 1 := transverse_moments_bijective.1 (by
    simpa only [faceMoments, normal_trace_right] using right)
  have meanEqual : normalMean p = normalMean q := transverse_moments_bijective.1 interior
  have bubbleEqual : p 2 = q 2 := by
    funext i
    have momentEqual := congrFun meanEqual i
    simp only [normal_mean_apply, leftEqual, rightEqual] at momentEqual
    exact mul_right_injective₀ bubble_integral_ne_zero (add_left_cancel momentEqual)
  funext i
  fin_cases i
  · exact leftEqual
  · exact rightEqual
  · exact bubbleEqual

/-- Every set of twelve reference-cell moments determines exactly one component. -/
theorem component_unisolvent (left right interior : Bilinear) :
    ∃! p : Component, faceMoments p (-1 / 2) = left ∧ faceMoments p (1 / 2) = right ∧
      interiorMoments p = interior := by
  obtain ⟨l, leftMatch⟩ := transverse_moments_bijective.2 left
  obtain ⟨r, rightMatch⟩ := transverse_moments_bijective.2 right
  obtain ⟨m, meanMatch⟩ := transverse_moments_bijective.2 interior
  let p : Component := ![l, r, fun i => 3 * (l i + r i) - 6 * m i]
  have mean : normalMean p = m := by
    funext i
    rw [normal_mean_apply, bubble_integral]
    simp [p]
    ring
  have momentMatches : faceMoments p (-1 / 2) = left ∧ faceMoments p (1 / 2) = right ∧
      interiorMoments p = interior := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [faceMoments, normal_trace_left, p, Matrix.cons_val_zero] using leftMatch
    · simpa only [faceMoments, normal_trace_right, p, Matrix.cons_val_one, Matrix.cons_val_zero]
        using rightMatch
    · simpa only [interiorMoments, mean] using meanMatch
  exact ⟨p, momentMatches, fun q h =>
    component_moments_unique (h.1.trans momentMatches.1.symm) (h.2.1.trans momentMatches.2.1.symm)
      (h.2.2.trans momentMatches.2.2.symm)⟩

/-- Integrate a component times a transverse polynomial by multiplying the monomial moments. -/
def volumePairing (p : Component) (source : Bilinear) : ℚ :=
  ∑ n : Fin 3, ∑ j : Fin 4, ∑ i : Fin 4,
    p n i * source j * (normalIntegral n * transverseGram j i)

theorem volume_pairing_eq_moments (p : Component) (source : Bilinear) :
    volumePairing p source = source ⬝ᵥ interiorMoments p := by
  simp only [volumePairing, interiorMoments, transverseMoments, normalMean, Matrix.mulVec,
    dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun n _ => ?_))
  ring

theorem linear_source_pairing (p : Component) (a b c : ℚ) :
    volumePairing p ![a, b, c, 0] =
      a * interiorMoments p 0 + b * interiorMoments p 1 + c * interiorMoments p 2 := by
  simp [volume_pairing_eq_moments, dotProduct, Fin.sum_univ_four]

/-- Matching the constant and two transverse linear moments preserves every affine source pairing. -/
theorem preserves_linear_source {p q : Component}
    (constant : interiorMoments p 0 = interiorMoments q 0)
    (first : interiorMoments p 1 = interiorMoments q 1)
    (second : interiorMoments p 2 = interiorMoments q 2) (a b c : ℚ) :
    volumePairing p ![a, b, c, 0] = volumePairing q ![a, b, c, 0] := by
  rw [linear_source_pairing, linear_source_pairing, constant, first, second]

/--
info: 'Mhd.RT1Moments.component_unisolvent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms component_unisolvent

/--
info: 'Mhd.RT1Moments.preserves_linear_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms preserves_linear_source

end Mhd.RT1Moments
