import Navier.Semantics.FreeSurfaceWeakTrace
import Mathlib.MeasureTheory.Integral.Prod

/-! Integration by parts for the explicit integral primitive of an L1 depth
function, derived from Fubini on the two-dimensional depth square. This is
not a Green premise for an unknown weak field.
-/
namespace Navier.Semantics.FreeSurfaceWeakPrimitive
open Set MeasureTheory FreeSurfaceWeakInterval FreeSurfaceWeakTrace
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

def depthMeasure : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

instance depthMeasure_finite : IsFiniteMeasure depthMeasure := by
  constructor
  rw [depthMeasure, Measure.restrict_apply_univ]
  exact isCompact_Icc.measure_lt_top

theorem depthIntegral_eq_interval (f : ℝ → ℝ) :
    (∫ r, f r ∂depthMeasure) = ∫ r in (0:ℝ)..1, f r := by
  rw [depthMeasure, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc]

theorem integral_lower_triangle (g : ℝ → ℝ) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    (∫ s, (if s ≤ r then g s else 0) ∂depthMeasure) = primitive g r := by
  change (∫ s, (Iic r).indicator g s ∂volume.restrict (Icc (0:ℝ) 1)) = _
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have sets : Iic r ∩ Icc (0:ℝ) 1 = Icc 0 r := by
    ext s
    constructor
    · intro h
      exact ⟨h.2.1, h.1⟩
    · intro h
      exact ⟨h.2, h.1, le_trans h.2 hr.2⟩
  rw [sets, integral_Icc_eq_integral_Ioc, primitive,
    intervalIntegral.integral_of_le hr.1]

theorem integral_upper_triangle (f : ℝ → ℝ) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ r, (if s ≤ r then f r else 0) ∂depthMeasure) = ∫ r in s..1, f r := by
  change (∫ r, (Ici s).indicator f r ∂volume.restrict (Icc (0:ℝ) 1)) = _
  rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have sets : Ici s ∩ Icc (0:ℝ) 1 = Icc s 1 := by
    ext r
    constructor
    · intro h
      exact ⟨h.1, h.2.2⟩
    · intro h
      exact ⟨h.1, le_trans hs.1 h.1, h.2⟩
  rw [sets, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hs.2]

theorem primitive_pairing {g ψ ψ' : ℝ → ℝ} (hg : Integrable g depthMeasure)
    (hψ : Continuous ψ) (hψ' : Continuous ψ')
    (derivative : ∀ r, HasDerivAt ψ (ψ' r) r) :
    (∫ r in (0:ℝ)..1, primitive g r*ψ' r) =
      (∫ r in (0:ℝ)..1, g r)*ψ 1 - ∫ r in (0:ℝ)..1, g r*ψ r := by
  let F : ℝ → ℝ → ℝ := fun r s => if s ≤ r then ψ' r*g s else 0
  have hiψ' : Integrable ψ' depthMeasure :=
    hψ'.continuousOn.integrableOn_compact isCompact_Icc
  have product : Integrable (Function.uncurry F) (depthMeasure.prod depthMeasure) := by
    have base := hiψ'.mul_prod hg
    change Integrable (({p : ℝ×ℝ | p.2 ≤ p.1}).indicator
      (fun p => ψ' p.1*g p.2)) (depthMeasure.prod depthMeasure)
    exact base.indicator (measurableSet_le measurable_snd measurable_fst)
  have swap := integral_integral_swap product
  have inside : ∀ᵐ r ∂depthMeasure, r ∈ Icc (0:ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have first (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      (∫ s, F r s ∂depthMeasure) = ψ' r*primitive g r := by
    have factor : (fun s => F r s) = fun s => ψ' r*(if s ≤ r then g s else 0) := by
      funext s
      by_cases hs : s ≤ r
      · simp only [F, if_pos hs]
      · simp only [F, if_neg hs, mul_zero]
    rw [factor, integral_const_mul, integral_lower_triangle g r hr]
  have second (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      (∫ r, F r s ∂depthMeasure) = g s*(ψ 1-ψ s) := by
    have factor : (fun r => F r s) = fun r => g s*(if s ≤ r then ψ' r else 0) := by
      funext r
      by_cases hr : s ≤ r
      · simp only [F, if_pos hr]
        ring
      · simp only [F, if_neg hr, mul_zero]
    rw [factor, integral_const_mul, integral_upper_triangle ψ' s hs,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => derivative r)
        (hψ'.intervalIntegrable s 1)]
  have firstIntegral : (∫ r, ∫ s, F r s ∂depthMeasure ∂depthMeasure) =
      ∫ r, primitive g r*ψ' r ∂depthMeasure := by
    apply integral_congr_ae
    filter_upwards [inside] with r hr
    rw [first r hr]
    ring
  have secondIntegral : (∫ s, ∫ r, F r s ∂depthMeasure ∂depthMeasure) =
      ∫ s, g s*(ψ 1-ψ s) ∂depthMeasure := by
    apply integral_congr_ae
    filter_upwards [inside] with s hs
    exact second s hs
  have intervalG : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ) ≤ 1)).mpr hg
  have hiGψ : Integrable (fun r => g r*ψ r) depthMeasure :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ) ≤ 1)).mp
      (intervalG.mul_continuousOn hψ.continuousOn)
  have expand : (∫ s, g s*(ψ 1-ψ s) ∂depthMeasure) =
      (∫ s, g s ∂depthMeasure)*ψ 1 - ∫ s, g s*ψ s ∂depthMeasure := by
    simp_rw [mul_sub]
    rw [integral_sub (hg.mul_const (ψ 1)) hiGψ, integral_mul_const]
  have result := firstIntegral.symm.trans (swap.trans (secondIntegral.trans expand))
  simpa only [depthIntegral_eq_interval] using result

theorem primitive_weakDerivative_of_integrable {g : ℝ → ℝ}
    (hg : Integrable g depthMeasure) : HasWeakDerivative (primitive g) g := by
  have intervalG : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ) ≤ 1)).mpr hg
  have hgOn : IntegrableOn g (Icc (0:ℝ) 1) := hg
  refine ⟨((primitive_continuousOn intervalG).locallyIntegrableOn measurableSet_Icc).mono_set
      Ioo_subset_Icc_self,
    hgOn.locallyIntegrableOn.mono_set Ioo_subset_Icc_self, ?_⟩
  intro φ hφ
  rw [integral_eq_interval (fun r hr => by
    rw [deriv_of_notMem_tsupport (fun h => hr (hφ.2.2 h)), mul_zero]),
    integral_eq_interval (fun r hr => by rw [test_zero_outside hφ hr, mul_zero])]
  have pair := primitive_pairing hg hφ.1.continuous (hφ.1.continuous_deriv (by simp))
    (fun r => (hφ.1.differentiable (by simp)).differentiableAt.hasDerivAt)
  simpa only [(test_endpoints hφ).2, mul_zero, zero_sub] using pair

theorem primitive_mean {g : ℝ → ℝ} (hg : Integrable g depthMeasure) :
    (∫ r in (0:ℝ)..1, primitive g r) = ∫ r in (0:ℝ)..1, (1-r)*g r := by
  have pair := primitive_pairing hg (continuous_const.sub continuous_id) continuous_const
    (fun r => (hasDerivAt_id r).const_sub 1)
  have negated : -(∫ r in (0:ℝ)..1, primitive g r) =
      -(∫ r in (0:ℝ)..1, g r*(1-r)) := by
    simpa only [id_eq, mul_neg_one, intervalIntegral.integral_neg, sub_self, mul_zero,
      zero_sub] using pair
  have commutative : (∫ r in (0:ℝ)..1, g r*(1-r)) =
      ∫ r in (0:ℝ)..1, (1-r)*g r := by
    apply intervalIntegral.integral_congr
    intro r _
    ring
  rw [commutative] at negated
  exact neg_inj.mp negated

theorem primitive_bottomFormula_of_integrable {g : ℝ → ℝ}
    (hg : Integrable g depthMeasure) : bottomFormula (primitive g) g = 0 := by
  rw [bottomFormula, primitive_mean hg, sub_self]

theorem primitive_topFormula_of_integrable {g : ℝ → ℝ}
    (hg : Integrable g depthMeasure) :
    topFormula (primitive g) g = ∫ r in (0:ℝ)..1, g r := by
  rw [topFormula, primitive_bottomFormula_of_integrable hg, zero_add]

end
end Navier.Semantics.FreeSurfaceWeakPrimitive
