import Navier.Semantics.FreeSurfaceWeakTrace
import Mathlib.Topology.Order.Compact

/-! Smooth zero-mean depth tests have smooth compactly supported primitives.
This is the test-function prerequisite for the converse weak FTC; it does
not assume a weak Green formula or a boundary trace of the unknown field.
-/
namespace Navier.Semantics.FreeSurfaceWeakTestPrimitive
open Set MeasureTheory FreeSurfaceWeakInterval FreeSurfaceWeakTrace
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

theorem primitive_contDiff {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (primitive q) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun r => (primitive_hasDerivAt hq.continuous r).differentiableAt, ?_⟩
  have derivative : deriv (primitive q) = q :=
    funext fun r => (primitive_hasDerivAt hq.continuous r).deriv
  rw [derivative]
  exact hq

theorem primitive_zero_left {q : ℝ → ℝ} {a b r : ℝ}
    (ha : 0 ≤ a) (hr : r ≤ a) (support : tsupport q ⊆ Ioo a b) :
    primitive q r = 0 := by
  apply intervalIntegral.integral_zero_ae
  filter_upwards [] with s hs
  have bound : s ≤ a := le_trans hs.2 (max_le ha hr)
  exact image_eq_zero_of_notMem_tsupport
    (fun h => (not_lt_of_ge bound) (support h).1)

theorem primitive_zero_right {q : ℝ → ℝ} {a b r : ℝ}
    (ha : 0 ≤ a) (hr : b ≤ r) (support : tsupport q ⊆ Ioo a b)
    (mean : (∫ s, q s) = 0) : primitive q r = 0 := by
  unfold primitive
  rw [intervalIntegral.integral_eq_integral_of_support_subset]
  · exact mean
  · intro s hs
    have inside := support (subset_tsupport q hs)
    exact ⟨lt_of_le_of_lt ha inside.1, le_trans inside.2.le hr⟩

theorem primitive_test_of_inner_support {q : ℝ → ℝ} {a b : ℝ}
    (hq : ContDiff ℝ ∞ q) (ha : 0 < a) (hb : b < 1)
    (support : tsupport q ⊆ Ioo a b) (mean : (∫ s, q s) = 0) :
    IsTest (primitive q) := by
  have hs : Function.support (primitive q) ⊆ Icc a b := by
    intro r nonzero
    by_contra outside
    change primitive q r ≠ 0 at nonzero
    by_cases left : a ≤ r
    · have right : b ≤ r := by
        by_contra h
        exact outside ⟨left, (lt_of_not_ge h).le⟩
      exact nonzero (primitive_zero_right ha.le right support mean)
    · exact nonzero (primitive_zero_left ha.le (lt_of_not_ge left).le support)
  have hts : tsupport (primitive q) ⊆ Icc a b :=
    closure_minimal hs isClosed_Icc
  refine ⟨primitive_contDiff hq,
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) hts, ?_⟩
  intro r hr
  have bounds := hts hr
  exact ⟨lt_of_lt_of_le ha bounds.1, lt_of_le_of_lt bounds.2 hb⟩

theorem test_has_inner_support {q : ℝ → ℝ} (hq : IsTest q) :
    ∃ a b : ℝ, 0 < a ∧ b < 1 ∧ tsupport q ⊆ Ioo a b := by
  by_cases empty : tsupport q = ∅
  · refine ⟨1/4, 3/4, by norm_num, by norm_num, ?_⟩
    simp only [empty, empty_subset]
  · have nonempty : (tsupport q).Nonempty := Set.nonempty_iff_ne_empty.mpr empty
    obtain ⟨a, least⟩ := hq.2.1.exists_isLeast nonempty
    obtain ⟨b, greatest⟩ := hq.2.1.exists_isGreatest nonempty
    have ainside := hq.2.2 least.1
    have binside := hq.2.2 greatest.1
    refine ⟨a/2, (b+1)/2, by linarith [ainside.1], by linarith [binside.2], ?_⟩
    intro r hr
    have lower := least.2 hr
    have upper := greatest.2 hr
    constructor <;> linarith [ainside.1, binside.2]

theorem test_primitive {q : ℝ → ℝ} (hq : IsTest q)
    (mean : (∫ s, q s) = 0) : IsTest (primitive q) := by
  obtain ⟨a, b, ha, hb, support⟩ := test_has_inner_support hq
  exact primitive_test_of_inner_support hq.1 ha hb support mean

theorem test_primitive_derivative {q : ℝ → ℝ} (hq : IsTest q) (r : ℝ) :
    deriv (primitive q) r = q r := (primitive_hasDerivAt hq.1.continuous r).deriv

end
end Navier.Semantics.FreeSurfaceWeakTestPrimitive
