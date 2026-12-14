import Navier.Semantics.FreeSurfaceWeakConstant
import Navier.Semantics.FreeSurfaceWeakPrimitive

/-! Converse vertical FTC for an arbitrary scalar distributional L2 pair on
the physical depth interval. Boundary values are derived from the canonical
continuous representative, not supplied as a Green or reconstruction premise.
This scalar result is not yet a horizontal-L2-valued slab admission theorem.
-/
namespace Navier.Semantics.FreeSurfaceWeakFTC
open Set MeasureTheory FreeSurfaceWeakInterval FreeSurfaceWeakTrace
open FreeSurfaceWeakConstant FreeSurfaceWeakPrimitive
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

def representative (u g : ℝ → ℝ) (r : ℝ) : ℝ :=
  bottomFormula u g + primitive g r

theorem h1_integrable_left {u g : ℝ → ℝ} (h : IsH1Pair u g) :
    Integrable u depthMeasure := by
  have hu : MemLp u 2 depthMeasure := h.1
  exact hu.integrable (by norm_num)

theorem h1_integrable_right {u g : ℝ → ℝ} (h : IsH1Pair u g) :
    Integrable g depthMeasure := by
  have hg : MemLp g 2 depthMeasure := h.2.1
  exact hg.integrable (by norm_num)

theorem weak_ftc {u g : ℝ → ℝ} (h : IsH1Pair u g) :
    u =ᵐ[depthMeasure] representative u g := by
  have iu := h1_integrable_left h
  have ig := h1_integrable_right h
  have intervalG : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ) ≤ 1)).mpr ig
  have ip : Integrable (primitive g) depthMeasure :=
    (primitive_continuousOn intervalG).integrableOn_compact isCompact_Icc
  let w : ℝ → ℝ := fun r => u r-primitive g r
  let c : ℝ := weightedConstant w
  have weakW : HasWeakDerivative w (fun _ => 0) := by
    have subtraction := h.2.2.sub (primitive_weakDerivative_of_integrable ig)
    simpa only [sub_self] using subtraction
  have constant := zero_derivative_constant weakW
  have integralOpen : (∫ r in depth, w r) = ∫ r in depth, c :=
    setIntegral_congr_ae isOpen_Ioo.measurableSet constant
  have integralClosed : (∫ r, w r ∂depthMeasure) = ∫ r, c ∂depthMeasure := by
    simpa only [depthMeasure, integral_Icc_eq_integral_Ioo, depth] using integralOpen
  have meanW : (∫ r, w r ∂depthMeasure) = bottomFormula u g := by
    change (∫ r, u r-primitive g r ∂depthMeasure) = _
    rw [integral_sub iu ip, depthIntegral_eq_interval, depthIntegral_eq_interval,
      primitive_mean ig]
    rfl
  have meanC : (∫ r, c ∂depthMeasure) = c := by
    rw [depthIntegral_eq_interval]
    simp
  have constantValue : c = bottomFormula u g := by
    rw [meanW, meanC] at integralClosed
    exact integralClosed.symm
  have openEquality : u =ᵐ[volume.restrict depth] representative u g := by
    apply (ae_restrict_iff' isOpen_Ioo.measurableSet).mpr
    filter_upwards [constant] with r hr hdepth
    have relation := hr hdepth
    change u r-primitive g r = c at relation
    rw [constantValue] at relation
    unfold representative
    linarith
  change u =ᵐ[volume.restrict (Icc (0:ℝ) 1)] representative u g
  rw [← Measure.restrict_congr_set
    (Ioo_ae_eq_Icc : Ioo (0:ℝ) 1 =ᵐ[volume] Icc 0 1)]
  exact openEquality

theorem representative_continuousOn {u g : ℝ → ℝ} (h : IsH1Pair u g) :
    ContinuousOn (representative u g) (Icc (0:ℝ) 1) := by
  have intervalG : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ) ≤ 1)).mpr
      (h1_integrable_right h)
  exact continuousOn_const.add (primitive_continuousOn intervalG)

theorem continuous_representative_unique {u g v : ℝ → ℝ} (h : IsH1Pair u g)
    (hv : ContinuousOn v (Icc (0:ℝ) 1)) (same : u =ᵐ[depthMeasure] v) :
    EqOn v (representative u g) (Icc (0:ℝ) 1) := by
  exact Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) (by norm_num : (0:ℝ) ≠ 1)
    (same.symm.trans (weak_ftc h)) hv (representative_continuousOn h)

theorem representative_bottom (u g : ℝ → ℝ) :
    representative u g 0 = bottomFormula u g := by
  rw [representative, primitive_zero, add_zero]

theorem representative_top (u g : ℝ → ℝ) :
    representative u g 1 = topFormula u g := rfl

def HasZeroBottom (u g : ℝ → ℝ) : Prop := bottomFormula u g = 0

theorem weak_ftc_zero_bottom {u g : ℝ → ℝ} (h : IsH1Pair u g)
    (bottom : HasZeroBottom u g) : u =ᵐ[depthMeasure] primitive g := by
  change bottomFormula u g = 0 at bottom
  have relation := weak_ftc h
  change u =ᵐ[depthMeasure] (fun r => bottomFormula u g+primitive g r) at relation
  simpa only [bottom, zero_add] using relation

theorem bottomFormula_congr_depth {u g v h : ℝ → ℝ}
    (hu : u =ᵐ[depthMeasure] v) (hg : g =ᵐ[depthMeasure] h) :
    bottomFormula u g = bottomFormula v h := by
  have first := integral_congr_ae hu
  have second : (∫ r, (1-r)*g r ∂depthMeasure) = ∫ r, (1-r)*h r ∂depthMeasure := by
    apply integral_congr_ae
    filter_upwards [hg] with r hr
    rw [hr]
  have result := congrArg₂ (fun x y : ℝ => x-y) first second
  simpa only [depthIntegral_eq_interval, bottomFormula] using result

theorem topFormula_congr_depth {u g v h : ℝ → ℝ}
    (hu : u =ᵐ[depthMeasure] v) (hg : g =ᵐ[depthMeasure] h) :
    topFormula u g = topFormula v h := by
  have same := integral_congr_ae hg
  rw [depthIntegral_eq_interval, depthIntegral_eq_interval] at same
  rw [topFormula, topFormula, bottomFormula_congr_depth hu hg, same]

theorem representative_congr_depth {u g v h : ℝ → ℝ}
    (hu : u =ᵐ[depthMeasure] v) (hg : g =ᵐ[depthMeasure] h)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    representative u g r = representative v h r := by
  have subMeasure : volume.restrict (Icc (0:ℝ) r) ≤ depthMeasure :=
    Measure.restrict_mono_set volume (Icc_subset_Icc le_rfl hr.2)
  have sameG : g =ᵐ[volume.restrict (Icc (0:ℝ) r)] h := ae_mono subMeasure hg
  have samePrimitive : primitive g r = primitive h r := by
    unfold primitive
    rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae sameG
  rw [representative, representative, bottomFormula_congr_depth hu hg, samePrimitive]

end
end Navier.Semantics.FreeSurfaceWeakFTC
