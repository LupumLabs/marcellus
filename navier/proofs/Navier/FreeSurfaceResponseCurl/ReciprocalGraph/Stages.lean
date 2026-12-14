import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.RadauCoercivity
import Navier.ReciprocalGraphDecisionSource.Meaning
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Comparing two reciprocal Radau advances with a common source, load and
energy metric. Operators here are in kinetic and surface energy coordinates. -/

namespace Navier.FreeSurfaceResponseCurl.ReciprocalGraph

open scoped RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section

section Operators

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

abbrev EnergyState (V H : Type) := WithLp 2 (V × H)

local notation "Z" => EnergyState V H

/-- The generator on the left-hand side of the implicit stage equations.
Its height row is negative because the time derivative equals the flux. -/
def coupled (K : V →L[ℝ] V) (B : V →L[ℝ] H) (z : Z) : Z :=
  WithLp.toLp 2 (K z.fst + B.adjoint z.snd, -B z.fst)

/-- Full-minus-filtered source terms evaluated on the filtered trajectory. -/
def geometryDefect (full filtered : V →L[ℝ] H) (z : Z) : Z :=
  WithLp.toLp 2 (-(full.adjoint z.snd - filtered.adjoint z.snd), full z.fst - filtered z.fst)

private theorem defect_eq_operator_difference (K : V →L[ℝ] V) (full filtered : V →L[ℝ] H) (z : Z) :
    geometryDefect full filtered z = coupled K filtered z - coupled K full z := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp [geometryDefect, coupled]
  · simp [geometryDefect, coupled]
    abel

theorem coupled_sub (K : V →L[ℝ] V) (B : V →L[ℝ] H) (a b : Z) :
    coupled K B (a - b) = coupled K B a - coupled K B b := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp [coupled, map_sub]
    abel
  · simp [coupled, map_sub]
    abel

theorem coupled_work (K : V →L[ℝ] V) (B : V →L[ℝ] H) (z : Z) :
    inner ℝ z (coupled K B z) = inner ℝ z.fst (K z.fst) := by
  simp only [coupled, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
    inner_add_right, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm (B z.fst) z.snd]
  ring

def inverseTableau (z : Fin 2 → Z) (j : Fin 2) : Z :=
  if j = 0 then (3 / 2 : ℝ) • z 0 + (1 / 2 : ℝ) • z 1
  else (-9 / 2 : ℝ) • z 0 + (5 / 2 : ℝ) • z 1

omit [CompleteSpace V] [CompleteSpace H] in
theorem inverseTableau_sub (a b : Fin 2 → Z) (j : Fin 2) :
    inverseTableau (fun i => a i - b i) j = inverseTableau a j - inverseTableau b j := by
  unfold inverseTableau
  split_ifs <;> module

omit [CompleteSpace V] [CompleteSpace H] in
/-- The coefficients used to evaluate native raw residuals are those of the
inverse tableau in the exact stage equation. -/
theorem inverseTableau_source (z : Fin 2 → Z) (j : Fin 2) :
    inverseTableau z j = ∑ k, NavierReciprocalGraphDecisionSource.inverseCoefficient j k • z k := by
  open NavierReciprocalGraphDecisionSource in
  fin_cases j <;> simp [inverseTableau, Fin.sum_univ_two, inverse_words.1, inverse_words.2.1,
    inverse_words.2.2.1, inverse_words.2.2.2]

/-- The same load and source enter both branches on the complete common
height space. A filtered geometry changes the graph coupling only. -/
def Stages (K : V →L[ℝ] V) (B : V →L[ℝ] H) (D : ℝ) (old : Z)
    (wind stage : Fin 2 → Z) : Prop :=
  ∀ j, inverseTableau (fun i => stage i - old) j + D • coupled K B (stage j) = D • wind j

private theorem geometry_error_equation (K : V →L[ℝ] V) (full filtered : V →L[ℝ] H)
    (D : ℝ) (old : Z) (wind f t : Fin 2 → Z)
    (hf : Stages K full D old wind f) (ht : Stages K filtered D old wind t) (j : Fin 2) :
    inverseTableau (fun i => f i - t i) j + D • coupled K full (f j - t j) =
      D • geometryDefect full filtered (t j) := by
  have difference (i : Fin 2) : f i - t i = (f i - old) - (t i - old) := by abel
  apply sub_eq_zero.mp
  calc
    _ = (inverseTableau (fun i => f i - old) j + D • coupled K full (f j)) -
        (inverseTableau (fun i => t i - old) j + D • coupled K filtered (t j)) := by
      rw [coupled_sub, defect_eq_operator_difference]
      rw [show (fun i => f i - t i) = (fun i => (f i - old) - (t i - old)) from funext difference,
        inverseTableau_sub]
      module
    _ = 0 := by rw [hf j, ht j, sub_self]

/-- Squared energy-coordinate norm of the two independent physical defects.
The velocity leg represents a mass-dual force, while the height leg is the
stiffness-scaled rate. Duration is applied to this norm at the stage level. -/
def rateDefectSquare (full filtered : V →L[ℝ] H) (z : Z) : ℝ :=
  ‖full.adjoint z.snd - filtered.adjoint z.snd‖ ^ 2 + ‖full z.fst - filtered z.fst‖ ^ 2

private theorem defect_norm_sq (full filtered : V →L[ℝ] H) (z : Z) :
    ‖geometryDefect full filtered z‖ ^ 2 = rateDefectSquare full filtered z := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [geometryDefect, rateDefectSquare, WithLp.toLp_fst, WithLp.toLp_snd, norm_neg]

/-- A posteriori bound comparing two coupled reciprocal advances. Both the
state error and the observer bound use only defects on the filtered stages. -/
theorem radau_geometry_error_bound (K : V →L[ℝ] V)
    (viscosity : ∀ v, 0 ≤ inner ℝ v (K v)) (full filtered : V →L[ℝ] H)
    (D : ℝ) (duration : 0 ≤ D) (old : Z) (wind f t : Fin 2 → Z)
    (hf : Stages K full D old wind f) (ht : Stages K filtered D old wind t) (observer : H) :
    let budget := D ^ 2 * ((3 / 4 : ℝ) * rateDefectSquare full filtered (t 0) +
      (1 / 4 : ℝ) * rateDefectSquare full filtered (t 1))
    ‖f 1 - t 1‖ ^ 2 ≤ 4 * budget ∧
      (inner ℝ observer (f 1 - t 1).snd) ^ 2 ≤ 4 * ‖observer‖ ^ 2 * budget := by
  let e := fun j => f j - t j
  let d := fun j => D • coupled K full (e j)
  let r := fun j => D • geometryDefect full filtered (t j)
  let budget := D ^ 2 * ((3 / 4 : ℝ) * rateDefectSquare full filtered (t 0) +
    (1 / 4 : ℝ) * rateDefectSquare full filtered (t 1))
  have row (j : Fin 2) : inverseTableau e j + d j = r j :=
    geometry_error_equation K full filtered D old wind f t hf ht j
  have e₀ := row 0
  have e₁ := row 1
  simp only [inverseTableau, if_true, if_neg (show (1 : Fin 2) ≠ 0 by decide)] at e₀ e₁
  have passive (j : Fin 2) : 0 ≤ inner ℝ (e j) (d j) := by
    change 0 ≤ inner ℝ (e j) (D • coupled K full (e j))
    rw [real_inner_smul_right, coupled_work]
    exact mul_nonneg duration (viscosity _)
  have normR (j : Fin 2) : ‖r j‖ ^ 2 = D ^ 2 * rateDefectSquare full filtered (t j) := by
    simp only [r, norm_smul, Real.norm_eq_abs, abs_of_nonneg duration, mul_pow, defect_norm_sq]
  have endpoint := radau_passive_endpoint_bound (e 0) (e 1) (d 0) (d 1)
    (r 0) (r 1) e₀ e₁ (passive 0) (passive 1)
  simp only [normR] at endpoint
  have energyBound : ‖e 1‖ ^ 2 ≤ 4 * budget := by
    convert endpoint using 1
    unfold budget
    ring
  have normHeight : ‖(e 1).snd‖ ^ 2 ≤ ‖e 1‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have observed := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm observer (e 1).snd) 2
  rw [sq_abs, mul_pow] at observed
  change ‖e 1‖ ^ 2 ≤ 4 * budget ∧ (inner ℝ observer (e 1).snd) ^ 2 ≤ _
  refine ⟨energyBound, observed.trans ?_⟩
  calc
    _ ≤ ‖observer‖ ^ 2 * (4 * budget) :=
      mul_le_mul_of_nonneg_left (normHeight.trans energyBound) (sq_nonneg _)
    _ = _ := by ring

def coupledAdjoint (K : V →L[ℝ] V) (B : V →L[ℝ] H) (z : Z) : Z :=
  WithLp.toLp 2 (K.adjoint z.fst - B.adjoint z.snd, B z.fst)

private theorem coupled_adjoint (K : V →L[ℝ] V) (B : V →L[ℝ] H) (x z : Z) :
    inner ℝ z (coupled K B x) = inner ℝ (coupledAdjoint K B z) x := by
  simp only [coupled, coupledAdjoint, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
    inner_add_right, inner_neg_right, inner_sub_left,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  ring

/-- One unweighted transposed stage solve preserves the observer sign and
therefore the cancellation between its velocity and height defect sources. -/
theorem radau_geometry_adjoint (K : V →L[ℝ] V) (full filtered : V →L[ℝ] H)
    (D : ℝ) (old : Z) (wind f t : Fin 2 → Z)
    (hf : Stages K full D old wind f) (ht : Stages K filtered D old wind t) (observer : H)
    (dual0 dual1 : Z)
    (a₀ : (3 / 2 : ℝ) • dual0 + (-9 / 2 : ℝ) • dual1 + D • coupledAdjoint K full dual0 = 0)
    (a₁ : (1 / 2 : ℝ) • dual0 + (5 / 2 : ℝ) • dual1 + D • coupledAdjoint K full dual1 =
      WithLp.toLp 2 (0, observer)) :
    inner ℝ observer (f 1 - t 1).snd =
      inner ℝ dual0 (D • geometryDefect full filtered (t 0)) +
        inner ℝ dual1 (D • geometryDefect full filtered (t 1)) := by
  let e := fun j => f j - t j
  have e₀ := congrArg (inner ℝ dual0) (geometry_error_equation K full filtered D old wind f t hf ht 0)
  have e₁ := congrArg (inner ℝ dual1) (geometry_error_equation K full filtered D old wind f t hf ht 1)
  change inner ℝ dual0 (inverseTableau e 0 + D • coupled K full (e 0)) = _ at e₀
  change inner ℝ dual1 (inverseTableau e 1 + D • coupled K full (e 1)) = _ at e₁
  have d₀ := congrArg (fun z => inner ℝ z (e 0)) a₀
  have d₁ := congrArg (fun z => inner ℝ z (e 1)) a₁
  simp only [inverseTableau, if_true, if_neg (show (1 : Fin 2) ≠ 0 by decide), inner_add_right,
    real_inner_smul_right, coupled_adjoint] at e₀ e₁
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at d₀
  simp only [inner_add_left, real_inner_smul_left] at d₁
  have readout : inner ℝ (WithLp.toLp 2 ((0 : V), observer)) (e 1) = inner ℝ observer (e 1).snd := by
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, inner_zero_left, zero_add]
  rw [readout] at d₁
  change inner ℝ observer (e 1).snd = _
  simp only [real_inner_smul_right]
  linarith only [e₀, e₁, d₀, d₁]

end Operators
end
end Navier.FreeSurfaceResponseCurl.ReciprocalGraph
