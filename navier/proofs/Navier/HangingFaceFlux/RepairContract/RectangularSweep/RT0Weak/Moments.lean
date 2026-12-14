import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Independent nodal values and elementary interval integrals for the tensor tests. -/

open MeasureTheory Polynomial
open scoped BigOperators

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak

noncomputable section

def xNode : Fin 4 → ℝ := ![0, 1, 3/2, 2]
def yNode : Fin 3 → ℝ := ![0, 1/2, 1]

theorem xNode_strictMono : StrictMono xNode := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · change (0 : ℝ) < 1
    norm_num
  · change (1 : ℝ) < 3/2
    norm_num
  · change (3/2 : ℝ) < 2
    norm_num

theorem yNode_strictMono : StrictMono yNode := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · change (0 : ℝ) < 1/2
    norm_num
  · change (1/2 : ℝ) < 1
    norm_num

section Interpolation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- This polynomial is zero at all nodes and changes the derivative at just node i. -/
private def derivativeBasis (nodes : ι → ℝ) (i : ι) : Polynomial ℝ :=
  (X - C (nodes i)) * (Lagrange.basis Finset.univ nodes i)^2

private theorem derivativeBasis_value (nodes : ι → ℝ) (i j : ι) :
    (derivativeBasis nodes i).eval (nodes j) = 0 := by
  by_cases h : i = j
  · subst j
    simp [derivativeBasis]
  · simp [derivativeBasis, Lagrange.eval_basis_of_ne h (Finset.mem_univ j)]

private theorem derivativeBasis_deriv_value (nodes : ι → ℝ) (h : Function.Injective nodes) (i j : ι) :
    (derivativeBasis nodes i).derivative.eval (nodes j) = if i = j then 1 else 0 := by
  by_cases he : i = j
  · subst j
    simp [derivativeBasis, derivative_mul, Lagrange.eval_basis_self h.injOn (Finset.mem_univ i)]
  · simp [derivativeBasis, pow_two, derivative_mul,
      Lagrange.eval_basis_of_ne he (Finset.mem_univ j), he]

/-- Correct the derivative of a Lagrange interpolant without changing its nodal values. -/
private theorem exists_hermite (nodes : ι → ℝ) (h : Function.Injective nodes) (w v : ι → ℝ) :
    ∃ P : Polynomial ℝ, (∀ j, P.eval (nodes j) = w j) ∧
      (∀ j, P.derivative.eval (nodes j) = v j) := by
  let base := Lagrange.interpolate Finset.univ nodes w
  let correction := ∑ i, C (v i - base.derivative.eval (nodes i)) * derivativeBasis nodes i
  have hbase (j : ι) : base.eval (nodes j) = w j :=
    Lagrange.eval_interpolate_at_node w h.injOn (Finset.mem_univ j)
  refine ⟨base + correction, ?_, ?_⟩
  · intro j
    simp [correction, eval_finsetSum, hbase, derivativeBasis_value]
  · intro j
    have hc : correction.derivative.eval (nodes j) = v j - base.derivative.eval (nodes j) := by
      simp only [correction, derivative_sum, derivative_C_mul, eval_finsetSum, eval_mul, eval_C,
        derivativeBasis_deriv_value nodes h]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    rw [derivative_add, eval_add, hc]
    ring

end Interpolation

private theorem exists_moments {n : ℕ} (nodes : Fin (n+1) → ℝ)
    (hnodes : Function.Injective nodes) (v w : Fin (n+1) → ℝ) (m : Fin n → ℝ)
    (hw : ∀ i : Fin n, w i.succ - w i.castSucc = m i) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ (∀ i, f (nodes i) = v i) ∧
      ∀ i : Fin n, (∫ t in (nodes i.castSucc)..(nodes i.succ), f t) = m i := by
  obtain ⟨P,hP,hP'⟩ := exists_hermite nodes hnodes w v
  have hs : ContDiff ℝ 1 (fun t => P.derivative.eval t) := by
    simpa using P.derivative.contDiff_aeval (𝕜 := ℝ) 1
  refine ⟨fun t => P.derivative.eval t, hs, hP', ?_⟩
  intro i
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := nodes i.castSucc) (b := nodes i.succ)
    (fun t _ => P.hasDerivAt t) (hs.continuous.intervalIntegrable _ _)
  rw [h, hP, hP, hw]

theorem exists_xMoments (v : Fin 4 → ℝ) (m : Fin 3 → ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ (∀ i, f (xNode i) = v i) ∧
      ∀ i : Fin 3, (∫ t in (xNode i.castSucc)..(xNode i.succ), f t) = m i := by
  refine exists_moments xNode xNode_strictMono.injective v
    ![0, m 0, m 0 + m 1, m 0 + m 1 + m 2] m ?_
  intro i
  fin_cases i <;> simp

theorem exists_yMoments (v : Fin 3 → ℝ) (m : Fin 2 → ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ (∀ i, f (yNode i) = v i) ∧
      ∀ i : Fin 2, (∫ t in (yNode i.castSucc)..(yNode i.succ), f t) = m i := by
  refine exists_moments yNode yNode_strictMono.injective v ![0, m 0, m 0 + m 1] m ?_
  intro i
  fin_cases i <;> simp

/-- A cell-moment factor can have zero values at all grid nodes. -/
example (k : Fin 3) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ (∀ i, f (xNode i) = 0) ∧
      ∀ i : Fin 3, (∫ t in (xNode i.castSucc)..(xNode i.succ), f t) = if i = k then 1 else 0 :=
  exists_xMoments (fun _ => 0) (fun i => if i = k then 1 else 0)

/-- A face-value factor can have zero integral on all grid intervals. -/
example (k : Fin 3) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ (∀ i, f (yNode i) = if i = k then 1 else 0) ∧
      ∀ i : Fin 2, (∫ t in (yNode i.castSucc)..(yNode i.succ), f t) = 0 :=
  exists_yMoments (fun i => if i = k then 1 else 0) (fun _ => 0)

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak
