import Max.BackwardEuler.GuardFaceEuler

/-! # Integer identities for guard-face implicit Euler words

A state has three integer numerators and one positive denominator. The native
rows use the drift matrix `-25 L`. The endpoint comparison puts both
states over the product of their denominators.
-/

namespace Max.GuardFaceEulerWordCapture

open Max.RemeshingQuadraticEnvelope
open Max.RemeshingQuadraticEnvelope.GuardFaceControls (model generator)
open Max.GuardFaceEuler (lossMatrix lossMatrix_psd eulerStep)
open scoped BigOperators Matrix NNReal

set_option autoImplicit false

noncomputable def stateValue (a : Fin 3 → ℤ) (d : ℕ) : GuardFaceEuler.State :=
  WithLp.toLp 2 (fun i => (a i : ℝ) / (d : ℝ))

noncomputable def ratioValue (p q : ℕ) : ℝ≥0 :=
  ⟨(p : ℝ) / (q : ℝ), by positivity⟩

def driftEntry (m : Fin 2) (i j : Fin 3) : ℤ :=
  (-25 * generator m i j).num

private theorem driftEntry_rat : ∀ m i j, (driftEntry m i j : ℚ) = -25 * generator m i j := by
  decide +kernel

private theorem driftEntry_real (m : Fin 2) (i j : Fin 3) :
    (driftEntry m i j : ℝ) = -25 * lossMatrix m i j := by
  have e := congrArg (Rat.castHom ℝ) (driftEntry_rat m i j)
  simpa [lossMatrix, model] using e

def driftDot (m : Fin 2) (i : Fin 3) (a : Fin 3 → ℤ) : ℤ :=
  ∑ j, driftEntry m i j * a j

private theorem driftDot_real (m : Fin 2) (i : Fin 3) (a : Fin 3 → ℤ) :
    (driftDot m i a : ℝ) = -25 * ∑ j, lossMatrix m i j * (a j : ℝ) := by
  simp [driftDot, driftEntry_real, Finset.mul_sum, mul_assoc]

/-- Three successful integer row equalities identify the submitted successor
with the unique real solution of the implicit Euler equation. -/
theorem euler_of_rows (m : Fin 2) (x y : Fin 3 → ℤ) (dx dy p q : ℕ)
    (hx : 0 < dx) (hy : 0 < dy) (hq : 0 < q)
    (rows : ∀ i, (x i * dy) * (25 * (q : ℤ)) =
      (25 * (q : ℤ) * y i - (p : ℤ) * driftDot m i y) * dx) :
    stateValue y dy = eulerStep (m, ratioValue p q) (stateValue x dx) := by
  apply (LossRelative.implicitEuler_solve_iff (lossMatrix_psd m) _ _ _).mp
  apply WithLp.ofLp_injective 2
  funext i
  change ((1 + (ratioValue p q : ℝ) • lossMatrix m) *ᵥ (fun j => (y j : ℝ) / dy)) i =
    (x i : ℝ) / dx
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  change (y i : ℝ) / dy + ((p : ℝ) / q) *
    (∑ j, lossMatrix m i j * ((y j : ℝ) / dy)) = (x i : ℝ) / dx
  have sum : (∑ j, lossMatrix m i j * ((y j : ℝ) / dy)) =
      (∑ j, lossMatrix m i j * (y j : ℝ)) / dy := by
    simp [Finset.sum_div, mul_div_assoc]
  have row : (x i : ℝ) * dy * (25 * (q : ℝ)) =
      (25 * (q : ℝ) * y i - (p : ℝ) * (driftDot m i y : ℝ)) * dx := by
    exact_mod_cast rows i
  rw [driftDot_real] at row
  rw [sum]
  field_simp
  linear_combination -row / 25

def crossInitial (x : Fin 3 → ℤ) (dy : ℕ) (i : Fin 3) : ℤ := x i * dy

def crossTerminal (y : Fin 3 → ℤ) (dx : ℕ) (i : Fin 3) : ℤ := y i * dx

def readDifference (x y : Fin 3 → ℤ) (dx dy : ℕ) : ℤ :=
  crossInitial x dy 2 - crossTerminal y dx 2

def energyTerm (x y : Fin 3 → ℤ) (dx dy : ℕ) (i : Fin 3) : ℤ :=
  (crossInitial x dy i - crossTerminal y dx i) * (crossInitial x dy i + crossTerminal y dx i)

def energyLoss (x y : Fin 3 → ℤ) (dx dy : ℕ) : ℤ :=
  ∑ i, energyTerm x y dx dy i

private theorem state_read (x : Fin 3 → ℤ) (dx : ℕ) :
    model.read (stateValue x dx).ofLp = (x 2 : ℝ) / dx := by
  norm_num [GeneratorModel.read, model, GuardFaceControls.load, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_two, stateValue]

private theorem state_norm (x : Fin 3 → ℤ) (dx : ℕ) :
    ‖stateValue x dx‖ ^ 2 = ∑ i, ((x i : ℝ) / dx)^2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp [dotProduct, stateValue, pow_two]

private theorem scaled_read (x y : Fin 3 → ℤ) (dx dy : ℕ) (hx : 0 < dx) (hy : 0 < dy) :
    (readDifference x y dx dy : ℝ) = ((dx : ℝ) * dy) *
      (model.read (stateValue x dx).ofLp - model.read (stateValue y dy).ofLp) := by
  simp only [readDifference, crossInitial, crossTerminal, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, state_read]
  field_simp

private theorem scaled_loss (x y : Fin 3 → ℤ) (dx dy : ℕ) (hx : 0 < dx) (hy : 0 < dy) :
    (energyLoss x y dx dy : ℝ) =
      ((dx : ℝ) * dy) ^ 2 * (‖stateValue x dx‖ ^ 2 - ‖stateValue y dy‖ ^ 2) := by
  simp only [energyLoss, energyTerm, crossInitial, crossTerminal, Int.cast_sum, Int.cast_mul,
    Int.cast_add, Int.cast_sub, Int.cast_natCast, state_norm, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  ring

/-- The terminal test gives a read estimate for the submitted endpoints,
including a zero loss or a zero multiplier. -/
theorem read_of_terminal (x y : Fin 3 → ℤ) (dx dy b d : ℕ)
    (hx : 0 < dx) (hy : 0 < dy) (hd : 0 < d)
    (loss : 0 ≤ energyLoss x y dx dy)
    (bound : (readDifference x y dx dy)^2 * (d : ℤ)^2 ≤
      energyLoss x y dx dy * (b : ℤ)^2) :
    0 ≤ ‖stateValue x dx‖ ^ 2 - ‖stateValue y dy‖ ^ 2 ∧
      |model.read (stateValue y dy).ofLp - model.read (stateValue x dx).ofLp| ≤
        (ratioValue b d : ℝ) * Real.sqrt (‖stateValue x dx‖ ^ 2 - ‖stateValue y dy‖ ^ 2) := by
  have hscale : 0 < ((dx : ℝ) * dy)^2 := by positivity
  have hl : 0 ≤ (energyLoss x y dx dy : ℝ) := by exact_mod_cast loss
  rw [scaled_loss x y dx dy hx hy] at hl
  refine ⟨nonneg_of_mul_nonneg_right hl hscale, ?_⟩
  have h : (readDifference x y dx dy : ℝ)^2 * (d : ℝ)^2 ≤
      (energyLoss x y dx dy : ℝ) * (b : ℝ)^2 := by exact_mod_cast bound
  rw [scaled_read x y dx dy hx hy, scaled_loss x y dx dy hx hy, mul_pow,
    mul_assoc, mul_assoc, mul_le_mul_iff_right₀ hscale] at h
  rw [abs_sub_comm]
  have hs : (model.read (stateValue x dx).ofLp - model.read (stateValue y dy).ofLp)^2 ≤
      ((b : ℝ) / d)^2 * (‖stateValue x dx‖^2 - ‖stateValue y dy‖^2) := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    simpa only [mul_comm ((b : ℝ)^2)] using h
  change |_ - _| ≤ ((b : ℝ) / d) * Real.sqrt _
  simpa only [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ (b : ℝ) / d)] using
    Real.abs_le_sqrt hs

end Max.GuardFaceEulerWordCapture
