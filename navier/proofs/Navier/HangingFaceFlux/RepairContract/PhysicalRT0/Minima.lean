import Navier.HangingFaceFlux.RepairContract.PhysicalRT0.Green
import Navier.HangingFaceFlux.RepairContract.PhysicalRT0.Tensor

/-! Attained affine minima and the weak test agreement for a supplied admitted anchor. -/

open Set InnerProductSpace MeasureTheory

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRT0

open TargetGap (Field conformingGradients)
open FiniteComparison (affineMinimizer minimumError)

noncomputable section

/-- All 24 named continuous Q₂ potentials have their measured broken gradients
in the strong L² closure of globally C¹ potentials' gradients. -/
theorem testGrad_mem (i : Fin 24) : testGrad i ∈ conformingGradients.topologicalClosure := by
  let g (k : Fin 5) : TwoPiece := ⟨nodalPiece k, nodalPiece_smooth k, nodalPiece_middle k⟩
  exact tensor_gradient_mem (g (testX i)) (g (testY i))

theorem test_agreement {a t : Field} (ht : t-a ∈ continuousSpace) (i : Fin 24) :
    inner ℝ (testGrad i) t = inner ℝ (testGrad i) a := by
  have hmem : t-a ∈ conformingGradients.topologicalClosureᗮ := by
    rwa [Submodule.orthogonal_closure]
  exact sub_eq_zero.mp (by simpa only [inner_sub_right] using
    Submodule.inner_right_of_mem_orthogonal (testGrad_mem i) hmem)

/-- An attained best approximation in a physically specified feasible set. -/
def Minimizes (admissible : Field → Prop) (q t : Field) : Prop :=
  admissible t ∧ ∀ w, admissible w → ‖q-t‖ ≤ ‖q-w‖

def discreteMin (a : Coeff) (q : Field) : Field := affineMinimizer discreteSpace (fluxField a) q

/-- The squared Hilbert discrepancy is the sum of Lebesgue integrals of the actual
cell representatives, for all square-integrable targets and trial fields. -/
theorem physical_mismatch_sq (q t : Field) :
    ‖q-t‖^2 = ∑ c, ∫ z in (TargetGap.box c).cell, ‖q c z-t c z‖^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro c _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (q c) (t c)] with z hz
  change inner ℝ ((q c-t c : Lp ℂ 2 _) z) ((q c-t c : Lp ℂ 2 _) z) = _
  rw [hz, Pi.sub_apply, real_inner_self_eq_norm_sq]

/-- The weak kernel is closed as an orthogonal complement in the complete physical L² space. -/
instance continuousProjection : continuousSpace.HasOrthogonalProjection := by
  letI : CompleteSpace continuousSpace := conformingGradients.isClosed_orthogonal.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

def continuousMin (a : Coeff) (q : Field) : Field := affineMinimizer continuousSpace (fluxField a) q

theorem attained_minima {d : Data} {a : Coeff} (ha : Admits d a) (q : Field) :
    Minimizes (DiscreteFeasible d) q (discreteMin a q) ∧
    Minimizes (ContinuousFeasible d) q (continuousMin a q) := by
  refine ⟨⟨(discrete_relative ha _).2 (FiniteComparison.affineMinimizer_feasible _ _ _), ?_⟩,
    ⟨(continuous_relative ha _).2 (FiniteComparison.affineMinimizer_feasible _ _ _), ?_⟩⟩
  · exact fun w hw => FiniteComparison.minimumError_le discreteSpace ((discrete_relative ha w).1 hw)
  · exact fun w hw => FiniteComparison.minimumError_le continuousSpace ((continuous_relative ha w).1 hw)

end
end Navier.HangingFaceFlux.RepairContract.PhysicalRT0
