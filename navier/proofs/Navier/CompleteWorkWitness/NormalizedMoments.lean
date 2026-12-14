import Navier.CompleteWorkWitness.CandidatePolynomial
import Navier.CompleteWorkWitness.EndpointModel

/-! Exact normalized-time physical tensor products. The three moment sums
are the same signed integers computed by the source, not new test equations. -/
namespace Navier.CompleteWorkWitness.NormalizedMoments
open Set MeasureTheory Navier.Semantics
open Aeneas Aeneas.Std NavierCompleteWorkSource Navier.CompleteWork
open FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure FreeSurfaceTriadPolynomial
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
noncomputable section

def testPolynomial (test : SourceInput.SourceTest) : PhysicalMoments.Polynomials :=
  fun i j m => Synthesis.realPolynomial (SourceInput.view test) m i j

theorem q48_real : (Budgets.q48:ℝ)=(2^48:ℝ) := by norm_num [Budgets.q48]

theorem chart_sum (f : Fin 3 → Fin 3 → Fin 6 → ℝ) :
    (∑ i,∑ j,∑ m,f i j m)=∑ m,∑ c,f (TensorMomentIndex.componentChart c).1
      (TensorMomentIndex.componentChart c).2 m := by
  have rows (i : Fin 3) : (∑ j,∑ m,f i j m)=∑ m,∑ j,f i j m := Finset.sum_comm
  simp_rw [rows]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  let term : Fin 3×Fin 3 → ℝ:=fun ij => f ij.1 ij.2 m
  change (∑ i,∑ j,term (i,j))=∑ c,term (TensorMomentIndex.componentChart c)
  rw [TensorMomentIndex.componentChart.sum_comp,Fintype.sum_prod_type]

theorem test_tensor (test : SourceInput.SourceTest) (s : ℝ) :
    TensorMoments.tensor (testPolynomial test) s=(2:ℝ) • FreeSurfacePairedWork.strainTensor
      (FreeSurfaceWeakSmoothEmbedding.embedC1 (TestPolynomial.field (SourceInput.view test) s)) := by
  exact Synthesis.tensorL2_is_twice_strain _ _

theorem action_integral (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest)
    (positive : 0<CellBudget.tensorDen input) :
    (∫ s in Icc (0:ℝ) 1,TensorMoments.normalizedInner (CandidatePolynomial.realPolynomial input) (testPolynomial test) s)=
      (EndpointModel.action input test:ℝ)/(2*(CellBudget.tensorDen input:ℝ)*(Budgets.q48:ℝ)*151200) := by
  have hk : (CellBudget.tensorDen input:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt positive
  have hh : (Budgets.q48:ℝ)≠0 := by norm_num [Budgets.q48]
  rw [TensorMoments.normalized_inner_integral]
  have entries (i j : Fin 3) (m : Fin 6) :
      Moments.realBilinear (CandidatePolynomial.realPolynomial input i j m) (testPolynomial test i j m)=
      (Moments.bilinear (CandidatePolynomial.integer input i j m)
        (TestPolynomial.polynomial (SourceInput.view test) m i j):ℝ)/
        ((CellBudget.tensorDen input:ℝ)*(Budgets.q48:ℝ)*151200) :=
    by
      change Moments.realBilinear
        (fun t d => (CandidatePolynomial.integer input i j m t d:ℝ)/(CellBudget.tensorDen input:ℝ))
        (fun t d => (TestPolynomial.polynomial (SourceInput.view test) m i j t d:ℝ)/(2^48:ℝ))=_
      rw [←q48_real]
      exact (Moments.bilinear_real (CandidatePolynomial.integer input i j m)
        (TestPolynomial.polynomial (SourceInput.view test) m i j)
        (CellBudget.tensorDen input:ℝ) (Budgets.q48:ℝ) hk hh).symm
  simp_rw [entries]
  simp only [←Finset.sum_div]
  have same : (∑ i,∑ j,∑ m,(Moments.bilinear (CandidatePolynomial.integer input i j m)
      (TestPolynomial.polynomial (SourceInput.view test) m i j):ℝ))=(EndpointModel.action input test:ℝ) := by
    rw [chart_sum]
    simp only [EndpointModel.action,AggregateModel.action_complete,Int.cast_sum,RawMoments.candidate,
      RawMoments.testTensor,CandidatePolynomial.integer]
  rw [same]
  ring

theorem strain_integral (test : SourceInput.SourceTest) :
    (∫ s in Icc (0:ℝ) 1,TensorMoments.normalizedInner (testPolynomial test) (testPolynomial test) s)=
      (EndpointModel.strain test:ℝ)/(2*(Budgets.q48:ℝ)^2*151200) := by
  have hh : (Budgets.q48:ℝ)≠0 := by norm_num [Budgets.q48]
  rw [TensorMoments.normalized_inner_integral]
  have entries (i j : Fin 3) (m : Fin 6) :
      Moments.realBilinear (testPolynomial test i j m) (testPolynomial test i j m)=
      (Moments.bilinear (TestPolynomial.polynomial (SourceInput.view test) m i j)
        (TestPolynomial.polynomial (SourceInput.view test) m i j):ℝ)/
        ((Budgets.q48:ℝ)*(Budgets.q48:ℝ)*151200) :=
    by
      change Moments.realBilinear
        (fun t d => (TestPolynomial.polynomial (SourceInput.view test) m i j t d:ℝ)/(2^48:ℝ))
        (fun t d => (TestPolynomial.polynomial (SourceInput.view test) m i j t d:ℝ)/(2^48:ℝ))=_
      rw [←q48_real]
      exact (Moments.bilinear_real (TestPolynomial.polynomial (SourceInput.view test) m i j)
        (TestPolynomial.polynomial (SourceInput.view test) m i j)
        (Budgets.q48:ℝ) (Budgets.q48:ℝ) hh hh).symm
  simp_rw [entries]
  simp only [←Finset.sum_div]
  have same : (∑ i,∑ j,∑ m,(Moments.bilinear (TestPolynomial.polynomial (SourceInput.view test) m i j)
      (TestPolynomial.polynomial (SourceInput.view test) m i j):ℝ))=(EndpointModel.strain test:ℝ) := by
    rw [chart_sum]
    change _=(AggregateModel.action (RawMoments.testTensor test) (RawMoments.testTensor test) 54:ℝ)
    rw [AggregateModel.action_complete]
    simp only [Int.cast_sum,RawMoments.testTensor]
  rw [same]
  ring

theorem trace_integral (input : free_surface.complete_work.TriadCellInput) (positive : 0<CellBudget.tensorDen input) :
    (∫ s in Icc (0:ℝ) 1,TensorMoments.fiber (CandidatePolynomial.realPolynomial input)
      (CandidatePolynomial.realPolynomial input) 2 2 s)=
      (EndpointModel.trace input:ℝ)/(2*(CellBudget.tensorDen input:ℝ)^2*151200) := by
  have hk : (CellBudget.tensorDen input:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt positive
  rw [show (∫ s in Icc (0:ℝ) 1,TensorMoments.fiber (CandidatePolynomial.realPolynomial input)
      (CandidatePolynomial.realPolynomial input) 2 2 s)=
      (1/2:ℝ)*∑ m,Moments.realBilinear (CandidatePolynomial.realPolynomial input 2 2 m)
        (CandidatePolynomial.realPolynomial input 2 2 m) from PhysicalMoments.unit_horizontal_product _ _ _ _]
  have entries (m : Fin 6) : Moments.realBilinear (CandidatePolynomial.realPolynomial input 2 2 m)
      (CandidatePolynomial.realPolynomial input 2 2 m)=
      (Moments.bilinear (CandidatePolynomial.integer input 2 2 m) (CandidatePolynomial.integer input 2 2 m):ℝ)/
        ((CellBudget.tensorDen input:ℝ)*(CellBudget.tensorDen input:ℝ)*151200) :=
    by
      exact (Moments.bilinear_real (CandidatePolynomial.integer input 2 2 m)
        (CandidatePolynomial.integer input 2 2 m) (CellBudget.tensorDen input:ℝ)
        (CellBudget.tensorDen input:ℝ) hk hk).symm
  simp_rw [entries]
  rw [←Finset.sum_div]
  have same : (∑ m,(Moments.bilinear (CandidatePolynomial.integer input 2 2 m)
      (CandidatePolynomial.integer input 2 2 m):ℝ))=(EndpointModel.trace input:ℝ) := by
    simp only [EndpointModel.trace,AggregateModel.trace_complete,Int.cast_sum]
    rfl
  rw [same]
  ring

end
end Navier.CompleteWorkWitness.NormalizedMoments
