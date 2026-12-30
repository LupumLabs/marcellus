import Max.Hypotheses.PolyMax.Diagonal.RaySpatial
import Max.Hypotheses.PolyMax.Diagonal.RayLayers
import Max.Hypotheses.PolyMax.Conditioned.Barrier

/-! # The residual on a set of critical positions

Keep the square of bearings and test the field against the
nearest distance times the unsigned slope at that position.
-/
namespace Max.Hypotheses.PolyMax.Diagonal.RaySlopeResidual

open Electrostatics Resolution.SplitScale RayAtlas RayIntegral Set MeasureTheory

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {S : Set Space}

def severe (p : Fin n → Space) (q : Fin n → ℝ) (B : ℝ) (S : Set Space) :=
  S ∩ {x | bearing p q x ∈ RayBudget.square ∧
    B * ‖field p q x‖ < gap p x * Conditioned.slope p q x}

theorem sub (p : Fin n → Space) (q : Fin n → ℝ) (B : ℝ) (S : Set Space) :
    severe p q B S ⊆ S := inter_subset_left

theorem measurable (p : Fin n → Space) (q : Fin n → ℝ) (B : ℝ) (ms : MeasurableSet S) :
    MeasurableSet (severe p q B S) := by
  have hf := RayReached.field_measurable p q
  have hb : Measurable (bearing p q) := by unfold bearing RayAngle.angle; fun_prop
  have sq : MeasurableSet (RayBudget.square) := measurableSet_Ioo.prod measurableSet_Ioo
  have hs : Measurable (Conditioned.slope p q) := by unfold Conditioned.slope; fun_prop
  exact ms.inter ((sq.preimage hb).inter (measurableSet_lt (measurable_const.mul hf.norm)
    ((RayLayers.gap_cont p).measurable.mul hs)))

end
end Max.Hypotheses.PolyMax.Diagonal.RaySlopeResidual
