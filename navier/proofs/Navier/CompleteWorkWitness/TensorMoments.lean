import Navier.CompleteWorkWitness.PhysicalMoments

/-! Exact physical L2 tensor products, followed by exact normalized-time
integration. The factors one half arise from actual horizontal quadratures. -/
namespace Navier.CompleteWorkWitness.TensorMoments
open Set MeasureTheory Navier.Semantics FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen
open FreeSurfaceTriadTestClosure FreeSurfaceTriadMoments FreeSurfaceTriadPolynomial
open PhysicalMoments
open scoped BigOperators ENNReal RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
noncomputable section

def tensor (P : Polynomials) (s : ℝ) : TensorL2 := tensorL2 (series P s) (series_continuous P s)
def normalizedInner (P Q : Polynomials) (s : ℝ) : ℝ := period^(-2:ℤ)*inner ℝ (tensor P s) (tensor Q s)
def fiber (P Q : Polynomials) (i j : Fin 3) (s : ℝ) : ℝ :=
  ∫ r in Icc (0:ℝ) 1,horizontalIntegral (fun p => series P s i j (p,r)*series Q s i j (p,r))

theorem fiber_continuous (P Q : Polynomials) (i j : Fin 3) : Continuous (fiber P Q i j) := by
  have same : fiber P Q i j=fun s => ∫ r in Icc (0:ℝ) 1,
      (1/2:ℝ)*∑ m,evaluate (P i j m) s r*evaluate (Q i j m) s r := by
    funext s
    simp only [fiber,horizontal_series_product]
  rw [same]
  apply inner_integral_continuous (f:=fun z =>
    (1/2:ℝ)*∑ m,evaluate (P i j m) z.1 z.2*evaluate (Q i j m) z.1 z.2)
  exact continuous_const.mul (continuous_finsetSum _ (fun m _ =>
    (evaluate_continuous _).mul (evaluate_continuous _)))

theorem normalized_inner_fibers (P Q : Polynomials) (s : ℝ) :
    normalizedInner P Q s=∑ i,∑ j,fiber P Q i j s := by
  rw [normalizedInner,tensor,tensor,tensorL2_inner]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact slabIntegral_fiber _ ((series_continuous P s i j).mul (series_continuous Q s i j))

theorem normalized_inner_continuous (P Q : Polynomials) : Continuous (normalizedInner P Q) := by
  have same : normalizedInner P Q=fun s => ∑ i,∑ j,fiber P Q i j s := by
    funext s
    exact normalized_inner_fibers P Q s
  rw [same]
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => fiber_continuous P Q i j))

theorem normalized_inner_integral (P Q : Polynomials) :
    (∫ s in Icc (0:ℝ) 1,normalizedInner P Q s)=
      (1/2:ℝ)*∑ i,∑ j,∑ m,Moments.realBilinear (P i j m) (Q i j m) := by
  simp_rw [normalized_inner_fibers]
  rw [integral_finsetSum _ (fun i _ =>
    (continuous_finsetSum _ (fun j _ => fiber_continuous P Q i j)).continuousOn.integrableOn_compact isCompact_Icc)]
  have row (i : Fin 3) : (∫ s in Icc (0:ℝ) 1,∑ j,fiber P Q i j s)=
      ∑ j,∫ s in Icc (0:ℝ) 1,fiber P Q i j s :=
    integral_finsetSum _ (fun j _ => (fiber_continuous P Q i j).continuousOn.integrableOn_compact isCompact_Icc)
  simp_rw [row]
  have entry (i j : Fin 3) : (∫ s in Icc (0:ℝ) 1,fiber P Q i j s)=
      (1/2:ℝ)*∑ m,Moments.realBilinear (P i j m) (Q i j m) := unit_horizontal_product P Q i j
  simp_rw [entry]
  simp only [Finset.mul_sum]

end
end Navier.CompleteWorkWitness.TensorMoments
