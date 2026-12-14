import Max.Remeshing.RemeshingQuadraticEnvelopeRationalViolation

/-! # Positive denominators in the rational envelope violation replay -/

namespace Max.RationalEnvelopeViolationCapture

open Matrix Max.RemeshingQuadraticEnvelope

set_option autoImplicit false

abbrev Coord := Fin 3
abbrev Aug := Coord ⊕ Unit

/-- A supplied matrix uses one positive common denominator for all entries. -/
def scaledForm {ι : Type*} (a : Matrix ι ι ℤ) (d : ℕ) : Form ι :=
  fun i j => (a i j : ℚ) / d

/-- A supplied vector uses one positive common denominator for all coordinates. -/
def scaledVector {ι : Type*} (x : ι → ℤ) (d : ℕ) : ι → ℚ :=
  fun i => (x i : ℚ) / d

def bilinear {ι : Type*} [Fintype ι] (a : Matrix ι ι ℤ) (l r : ι → ℤ) : ℤ :=
  l ⬝ᵥ (a *ᵥ r)

/-- The native action uses the positive generator numerator and leaves the augmented
coordinate fixed. The mathematical flow uses its negative. -/
def velocity (g : Matrix Coord Coord ℤ) (n : Aug → ℤ) : Aug → ℤ :=
  Sum.elim (g *ᵥ (n ∘ Sum.inl)) 0

private theorem mulVec_scaled {ι : Type*} [Fintype ι] (a : Matrix ι ι ℤ) (d : ℕ)
    (x : ι → ℤ) (s : ℕ) :
    scaledForm a d *ᵥ scaledVector x s = scaledVector (a *ᵥ x) (d * s) := by
  funext i
  simp [scaledForm, scaledVector, Matrix.mulVec, dotProduct, div_mul_div_comm,
    ← Finset.sum_div]

private theorem dot_scaled {ι : Type*} [Fintype ι] (l r : ι → ℤ) (s t : ℕ) :
    scaledVector l s ⬝ᵥ scaledVector r t = (l ⬝ᵥ r : ℤ) / ((s * t : ℕ) : ℚ) := by
  simp [scaledVector, dotProduct, div_mul_div_comm, ← Finset.sum_div]

private theorem bilinear_scaled {ι : Type*} [Fintype ι] (a : Matrix ι ι ℤ)
    (l r : ι → ℤ) (d s t : ℕ) :
    scaledVector l s ⬝ᵥ (scaledForm a d *ᵥ scaledVector r t) =
      (bilinear a l r : ℚ) / ((s * (d * t) : ℕ) : ℚ) := by
  rw [mulVec_scaled, dot_scaled, bilinear]

private theorem lift_scaled (g : Matrix Coord Coord ℤ) (n : Aug → ℤ) (d s : ℕ) :
    liftGenerator (scaledForm g d) *ᵥ scaledVector n s =
      -(scaledVector (velocity g n) (d * s)) := by
  rw [liftGenerator, fromBlocks_mulVec]
  have comp : scaledVector n s ∘ Sum.inl = scaledVector (n ∘ Sum.inl) s := rfl
  simp only [Matrix.zero_mulVec, add_zero, Matrix.neg_mulVec, comp, mulVec_scaled]
  funext i
  cases i <;> simp [scaledVector, velocity]

private theorem eval_derivative_scaled (g : Matrix Coord Coord ℤ) (a : Matrix Aug Aug ℤ)
    (n : Aug → ℤ) (gd pd nd : ℕ) :
    evalRat (generatorDerivative (scaledForm g gd) (scaledForm a pd)) (scaledVector n nd) =
      -((bilinear a (velocity g n) n + bilinear a n (velocity g n) : ℤ) : ℚ) /
        ((gd * nd * (pd * nd) : ℕ) : ℚ) := by
  simp only [evalRat, generatorDerivative, Matrix.add_mulVec, dotProduct_add,
    ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec, lift_scaled]
  rw [dotProduct_comm (scaledForm a pd *ᵥ scaledVector n nd)]
  simp only [neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg, bilinear_scaled]
  rw [show nd * (pd * (gd * nd)) = gd * nd * (pd * nd) by ring]
  push_cast
  ring

/-- Closed integer score comparisons and strict negativity of the sum of the two
native derivative terms imply acceptance for the exact rational model. -/
theorem check_of_numerators {P : Type*} [Fintype P] (g : Matrix Coord Coord ℤ)
    (pieces : P → Matrix Aug Aug ℤ) (i : P) (n : Aug → ℤ) (gd pd nd : ℕ)
    (hg : 0 < gd) (hp : 0 < pd) (hn : 0 < nd)
    (active : ∀ j, bilinear (pieces j) n n ≤ bilinear (pieces i) n n)
    (deriv : bilinear (pieces i) (velocity g n) n + bilinear (pieces i) n (velocity g n) < 0) :
    checkRationalGeneratorViolation (scaledForm g gd) (fun j => scaledForm (pieces j) pd)
      i (scaledVector n nd) = true := by
  simp only [checkRationalGeneratorViolation, decide_eq_true_eq]
  constructor
  · intro j
    simp only [evalRat, bilinear_scaled]
    apply (div_le_div_iff_of_pos_right (by positivity)).2
    exact_mod_cast active j
  · rw [eval_derivative_scaled]
    apply div_pos _ (by positivity)
    exact neg_pos.mpr (by exact_mod_cast deriv)

end Max.RationalEnvelopeViolationCapture
