import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Independent distributional derivatives on the physical depth interval.
The tests are smooth functions compactly supported in `(0,1)`. No smooth
closure, boundary Green identity, or work identity enters the definition.
This scalar interval prerequisite does not yet admit arbitrary slab H1 jets.
-/
namespace Navier.Semantics.FreeSurfaceWeakInterval
open Set MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

def depth : Set ℝ := Ioo 0 1

def IsTest (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ depth

/-- Interior weak derivative, with the usual distributional sign. Integrals
use ambient Lebesgue measure: compact support makes the test action local. -/
def HasWeakDerivative (u g : ℝ → ℝ) : Prop :=
  LocallyIntegrableOn u depth ∧ LocallyIntegrableOn g depth ∧
    ∀ φ, IsTest φ → (∫ r, u r * deriv φ r) = -(∫ r, g r * φ r)

/-- Ordinary scalar depth H1 data. This is a distributional L2 condition,
not membership in any closure of smooth functions. No boundary is imposed. -/
def IsH1Pair (u g : ℝ → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (Icc (0:ℝ) 1)) ∧
  MemLp g 2 (volume.restrict (Icc (0:ℝ) 1)) ∧ HasWeakDerivative u g

theorem test_zero_outside {φ : ℝ → ℝ} (hφ : IsTest φ) {r : ℝ}
    (hr : r ∉ depth) : φ r = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  exact fun h => hr (hφ.2.2 h)

theorem test_endpoints {φ : ℝ → ℝ} (hφ : IsTest φ) : φ 0 = 0 ∧ φ 1 = 0 := by
  constructor
  · exact test_zero_outside hφ (by simp [depth])
  · exact test_zero_outside hφ (by simp [depth])

theorem IsTest.deriv {φ : ℝ → ℝ} (hφ : IsTest φ) : IsTest (deriv φ) := by
  exact ⟨(contDiff_infty_iff_deriv.mp hφ.1).2, hφ.2.1.deriv,
    tsupport_deriv_subset.trans hφ.2.2⟩

theorem integrable_test_mul {g φ : ℝ → ℝ} (hg : LocallyIntegrableOn g depth)
    (hφ : IsTest φ) : Integrable (fun r => φ r * g r) := by
  have hi : Integrable ((tsupport φ).indicator g) := by
    rw [integrable_indicator_iff hφ.2.1.measurableSet]
    exact (hg.mono_set hφ.2.2).integrableOn_isCompact hφ.2.1
  have hm : Integrable (fun r => φ r * (tsupport φ).indicator g r) := by
    exact hi.smul_of_top_right (hφ.1.continuous.memLp_top_of_hasCompactSupport hφ.2.1 volume)
  convert hm using 1
  funext r
  by_cases hr : r ∈ tsupport φ
  · simp [hr]
  · simp [hr, image_eq_zero_of_notMem_tsupport hr]

/-- Testing a locally integrable function against all compactly supported
smooth tests determines it almost everywhere in the open depth interval. -/
theorem test_action_unique {g h : ℝ → ℝ}
    (hg : LocallyIntegrableOn g depth) (hh : LocallyIntegrableOn h depth)
    (same : ∀ φ, IsTest φ → (∫ r, φ r * g r) = ∫ r, φ r * h r) :
    ∀ᵐ r, r ∈ depth → g r = h r := by
  have zero := (isOpen_Ioo : IsOpen depth).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hg.sub hh) (fun φ smooth compact support => by
      have lhs := same φ ⟨smooth, compact, support⟩
      have ig := integrable_test_mul hg ⟨smooth, compact, support⟩
      have ih := integrable_test_mul hh ⟨smooth, compact, support⟩
      simpa only [smul_eq_mul, Pi.sub_apply, mul_sub, integral_sub ig ih, sub_eq_zero] using lhs)
  filter_upwards [zero] with r hr hdepth
  exact sub_eq_zero.mp (hr hdepth)

theorem HasWeakDerivative.unique {u g h : ℝ → ℝ}
    (hg : HasWeakDerivative u g) (hh : HasWeakDerivative u h) :
    ∀ᵐ r, r ∈ depth → g r = h r := by
  apply test_action_unique hg.2.1 hh.2.1
  intro φ hφ
  have first := hg.2.2 φ hφ
  have second := hh.2.2 φ hφ
  simp only [mul_comm] at first second ⊢
  linarith

theorem HasWeakDerivative.congr_ae {u g v h : ℝ → ℝ}
    (weak : HasWeakDerivative u g) (hu : u =ᵐ[volume] v) (hg : g =ᵐ[volume] h) :
    HasWeakDerivative v h := by
  refine ⟨weak.1.congr (ae_mono Measure.restrict_le_self hu),
    weak.2.1.congr (ae_mono Measure.restrict_le_self hg), ?_⟩
  intro φ hφ
  have first : (∫ r, v r * deriv φ r) = ∫ r, u r * deriv φ r := by
    apply integral_congr_ae
    filter_upwards [hu] with r hr
    rw [hr]
  have second : (∫ r, h r * φ r) = ∫ r, g r * φ r := by
    apply integral_congr_ae
    filter_upwards [hg] with r hr
    rw [hr]
  rw [first, second]
  exact weak.2.2 φ hφ

theorem HasWeakDerivative.sub {u g v h : ℝ → ℝ}
    (first : HasWeakDerivative u g) (second : HasWeakDerivative v h) :
    HasWeakDerivative (fun r => u r-v r) (fun r => g r-h r) := by
  refine ⟨first.1.sub second.1, first.2.1.sub second.2.1, ?_⟩
  intro φ hφ
  have iu : Integrable (fun r => u r*deriv φ r) := by
    simpa only [mul_comm] using integrable_test_mul first.1 hφ.deriv
  have iv : Integrable (fun r => v r*deriv φ r) := by
    simpa only [mul_comm] using integrable_test_mul second.1 hφ.deriv
  have ig : Integrable (fun r => g r*φ r) := by
    simpa only [mul_comm] using integrable_test_mul first.2.1 hφ
  have ih : Integrable (fun r => h r*φ r) := by
    simpa only [mul_comm] using integrable_test_mul second.2.1 hφ
  simp only [sub_mul, integral_sub iu iv, integral_sub ig ih,
    first.2.2 φ hφ, second.2.2 φ hφ]
  ring

theorem integral_eq_interval {f : ℝ → ℝ}
    (hf : ∀ r, r ∉ depth → f r = 0) :
    (∫ r, f r) = ∫ r in (0:ℝ)..1, f r := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (0:ℝ) 1) (fun r hr =>
    hf r (fun hd => hr ⟨hd.1.le, hd.2.le⟩))).symm

/-- Actual continuously differentiable functions satisfy the distributional
identity, by interval integration by parts and compact test support. -/
theorem of_hasDerivAt {u g : ℝ → ℝ} (hu : Continuous u) (hg : Continuous g)
    (hdu : ∀ r, HasDerivAt u (g r) r) : HasWeakDerivative u g := by
  refine ⟨hu.locallyIntegrable.locallyIntegrableOn depth,
    hg.locallyIntegrable.locallyIntegrableOn depth, ?_⟩
  intro φ hφ
  have hφd : Continuous (deriv φ) := hφ.1.continuous_deriv (by simp)
  have hdφ : ∀ r, HasDerivAt φ (deriv φ r) r :=
    fun r => (hφ.1.differentiable (by simp)).differentiableAt.hasDerivAt
  rw [integral_eq_interval (fun r hr => by
    rw [deriv_of_notMem_tsupport (fun h => hr (hφ.2.2 h)), mul_zero]),
    integral_eq_interval (fun r hr => by rw [test_zero_outside hφ hr, mul_zero])]
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu.continuousOn hφ.1.continuous.continuousOn (fun r _ => hdu r)
    (fun r _ => hdφ r) (hg.intervalIntegrable 0 1) (hφd.intervalIntegrable 0 1)
  simpa only [(test_endpoints hφ).1, (test_endpoints hφ).2, mul_zero, sub_zero, zero_sub]
    using ibp

/-- A useful nonsmooth introduction rule. A continuous function with an
integrable right derivative has the asserted distributional derivative;
continuity of the derivative is not assumed. -/
theorem of_hasRightDeriv {u g : ℝ → ℝ} (hu : Continuous u)
    (hg : LocallyIntegrableOn g depth) (hint : IntervalIntegrable g volume 0 1)
    (hdu : ∀ r ∈ depth, HasDerivWithinAt u (g r) (Ioi r) r) :
    HasWeakDerivative u g := by
  refine ⟨hu.locallyIntegrable.locallyIntegrableOn depth, hg, ?_⟩
  intro φ hφ
  have hφd : Continuous (deriv φ) := hφ.1.continuous_deriv (by simp)
  have hdφ : ∀ r, HasDerivWithinAt φ (deriv φ r) (Ioi r) r :=
    fun r => (hφ.1.differentiable (by simp)).differentiableAt.hasDerivAt.hasDerivWithinAt
  rw [integral_eq_interval (fun r hr => by
    rw [deriv_of_notMem_tsupport (fun h => hr (hφ.2.2 h)), mul_zero]),
    integral_eq_interval (fun r hr => by rw [test_zero_outside hφ hr, mul_zero])]
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    hu.continuousOn hφ.1.continuous.continuousOn
    (fun r hr => hdu r (by simpa [depth] using hr)) (fun r _ => hdφ r)
    hint (hφd.intervalIntegrable 0 1)
  simpa only [(test_endpoints hφ).1, (test_endpoints hφ).2, mul_zero, sub_zero, zero_sub]
    using ibp

end
end Navier.Semantics.FreeSurfaceWeakInterval
