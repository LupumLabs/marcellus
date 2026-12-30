import Max.Hypotheses.PolyMax.ComplexDegree.Physical
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # A common threshold preserving a weighted sum -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

variable {ι : Type*} [Fintype ι]

private def uniform : Measure ℝ := volume.restrict (Ioc 0 1)

private instance : IsProbabilityMeasure uniform where
  measure_univ := by simp [uniform,Real.volume_Ioc]

private theorem mean {a b : ℝ} (lo : 0 ≤ a) (le : a ≤ b) (hi : b ≤ 1) :
    (∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t ∂uniform) = b-a := by
  have sub : Ioc a b ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc lo hi
  rw [integral_indicator_one measurableSet_Ioc,Measure.real,uniform,Measure.restrict_apply
    measurableSet_Ioc,inter_eq_self_of_subset_left sub,Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr le)]

/-- One threshold works for the entire sum. Repeated endpoints are allowed. -/
theorem threshold (a b w : ι → ℝ) (bounded : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) :
    ∃ t ∈ Ioc (0:ℝ) 1, (∑ i, w i * (b i - a i)) ≤
      ∑ i, w i * (if a i < t ∧ t ≤ b i then 1 else 0) := by
  let f (i : ι) (t : ℝ) := w i * (Ioc (a i) (b i)).indicator (1 : ℝ → ℝ) t
  have int (i : ι) (_ : i ∈ Finset.univ) : Integrable (f i) uniform :=
    ((integrable_const (μ := uniform) (1:ℝ)).indicator measurableSet_Ioc).const_mul (w i)
  have null : uniform (Ioc 0 1)ᶜ = 0 := by
    rw [uniform,Measure.restrict_apply measurableSet_Ioc.compl,compl_inter_self,measure_empty]
  obtain ⟨t,mem,le⟩ := exists_notMem_null_integral_le (integrable_finsetSum _ int) null
  rw [integral_finsetSum _ int] at le
  have each (i) : (∫ t, f i t ∂uniform) = w i * (b i - a i) := by
    obtain ⟨lo,le,hi⟩ := bounded i
    exact (integral_const_mul _ _).trans (congrArg (w i * ·) (mean lo le hi))
  simp_rw [each] at le
  exact ⟨t,not_not.mp mem,by simpa only [f,indicator,mem_Ioc,Pi.one_apply] using le⟩

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
