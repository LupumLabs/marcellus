import Mhd.Hall.HallTemporalDefect
import Mhd.Hall.HallTemporalExistence

/-!
# A local time error bound from five flux norms

The first four norms enclose the defect of a quadratic curve. The fifth
charges the mismatch between its final value and the actual candidate.
The candidate need not solve the implicit equation or preserve divergence.
-/

namespace Mhd.HallMidpoint

open NativeHallGuide HallCurrentStress
open HallTerminalObservation (nativeSize)

variable {Site : Type*} [Fintype Site]

/-- Reachability under the semidiscrete flow, without a time discretization. -/
def FlowEndpoint (m : Grid Site) (k : Site → ℝ) (h : ℝ) (a b : Density Site) : Prop :=
  ∃ y : ℝ → Density Site, y 0 = a ∧ y 1 = b ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ q, HasDerivAt (fun t ↦ y t q) ((h • rate m k (y s)) q) s

theorem flowEndpoint_unique (m : Grid Site) (k : Site → ℝ) (h : ℝ) (a : Density Site) :
    ∃! b, FlowEndpoint m k h a b := by
  obtain ⟨y, hy, hode⟩ := temporal_exists m k h a
  refine ⟨y 1, ⟨y, hy, rfl, hode⟩, ?_⟩
  rintro _ ⟨z, hz, rfl, hode'⟩
  exact HallTemporalTube.orbit_eq hode' hode (hz.trans hy.symm) 1
    (Set.right_mem_Icc.mpr zero_le_one)

/-- info: 'Mhd.HallMidpoint.flowEndpoint_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flowEndpoint_unique

/-- Outward scalar bounds, apart from the five measured flux norms.
The positive integer n controls the polynomial growth estimate. -/
structure TemporalCertificate (m : Grid Site) (k : Site → ℝ) (h : ℝ)
    (a x : Density Site) (n : ℕ) (M R E : ℝ) where
  D₀ : Fin 3 → Fin 3 → ℝ
  D₁ : Fin 3 → Fin 3 → ℝ
  D₂ : Fin 3 → Fin 3 → ℝ
  g : ℝ
  hh : 0 ≤ h
  hD₀ : CurrentDifferenceBound m k a D₀
  hD₁ : CurrentDifferenceBound m k (a + (1 / 2 : ℝ) • temporalStart m k h a) D₁
  hD₂ : CurrentDifferenceBound m k (a + temporalStep m k h a x) D₂
  hg : temporalGrowth m h D₀ D₁ D₂ ≤ g
  hgn : g < (n : ℝ)
  hE : R + (9 / 4 * M) / (1 - g / n) ^ n ≤ E

/-- Bound for any trajectory from the installed field on the same grid. -/
theorem TemporalCertificate.endpoint {m : Grid Site} {k : Site → ℝ} {h M R E : ℝ}
    {a x : Density Site} {n : ℕ} (cert : TemporalCertificate m k h a x n M R E)
    (h₁ : densityL2 (temporalDefect m k h a x (1 / 4)) ≤ M)
    (h₂ : densityL2 (temporalDefect m k h a x (1 / 2)) ≤ M)
    (h₃ : densityL2 (temporalDefect m k h a x (3 / 4)) ≤ M)
    (h₄ : densityL2 (temporalDefect m k h a x 1) ≤ M)
    (hr : densityL2 (faradayResidual m k h a x) ≤ R)
    {y : ℝ → Density Site} (hy : y 0 = a)
    (hode : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ q, HasDerivAt (fun t ↦ y t q) ((h • rate m k (y s)) q) s) :
    densityL2 (x - y 1) ≤ E := by
  let p := temporalCurve m k h a x
  have hg : 0 ≤ cert.g := (temporalGrowth_nonneg cert.hh cert.hD₀).trans cert.hg
  have hwork (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (z : Density Site)
      (hz : z ∈ LinearMap.range (curl m)) :
      h * metricPair m z (bilinearRate m k (p s) z) ≤ cert.g * nativeSize m z ^ 2 :=
    (temporalCurve_work_le cert.hh cert.hD₀ cert.hD₁ cert.hD₂ s hs z hz).trans
      (mul_le_mul_of_nonneg_right cert.hg (sq_nonneg _))
  have hinit : densityL2 (y 0 - p 0) ≤ 0 := by
    rw [hy, show p 0 = a from temporalCurve_zero .., sub_self]
    exact (map_zero (densitySeminorm m)).le
  have hcurl (s : ℝ) (_ : s ∈ Set.Icc (0 : ℝ) 1) : p s - y 0 ∈ LinearMap.range (curl m) := by
    rw [hy]
    exact temporalCurve_sub_mem ..
  have ht := HallTemporalTube.endpoint_le_pow hg cert.hgn hode
    (fun s _ ↦ temporalCurve_hasDerivAt m k h a x s) hinit hcurl hwork
    (fun _ hs ↦ temporalDefect_le m k h a x h₁ h₂ h₃ h₄ hs)
  rw [zero_add] at ht
  refine le_trans ?_ cert.hE
  change densitySeminorm m (x - y 1) ≤ _
  rw [show x - y 1 = (x - p 1) + (-1 : ℝ) • (y 1 - p 1) by module]
  refine (map_add_le_add (densitySeminorm m) _ _).trans (add_le_add ?_ ?_)
  · rw [show x - p 1 = _ from sub_temporalCurve_one m k h a x]
    exact hr
  · rw [map_smul_eq_mul, norm_neg, norm_one, one_mul]
    exact ht

/-- info: 'Mhd.HallMidpoint.TemporalCertificate.endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TemporalCertificate.endpoint

end Mhd.HallMidpoint
