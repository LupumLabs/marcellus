import Mhd.Bridges.HallInterfaceResidual
import Mhd.Hall.HallCorrectionEnclosure
import Mhd.Hall.HallLayers

/-! A guide solve constructs a full nonlinear midpoint for transverse layered data. -/

namespace Mhd.InterfaceReduction.Native

open HallAdjoint (Triple)
open HallMidpoint NativeHallGuide HallDirectional HallCurrentStress

variable {Site : Type*} [Fintype Site] {grid : Grid Site} {k : Site → ℝ}
  {guide : Triple} {h : ℝ} {f : Faces Site}

/-- The two-sided trace solve gives a nonlinear root for every signed layered material. -/
theorem layered_trace {ι : Type*} [DecidableEq ι] [Fintype ι]
    (label : Site → ι) (value : ι → ℝ) (hk : Layered grid (value ∘ label))
    (ha : TransverseLayers grid (density f)) (guide : Triple) (h : ℝ) :
    let A := system grid guide h (value ∘ label)
    let R := (materials grid guide h label value).cut
    let E : ↥(halo grid label) →ₗᵢ[ℝ] Faces Site := (halo grid label).subtypeₗᵢ
    ∃! y : halo grid label, trace A R E y = defect A R E f ∧
      midpointResidual grid (value ∘ label) guide h (density f) (density (R (f - E y))) = 0 := by
  intro A R E
  obtain ⟨y, ⟨hy, hs⟩, _⟩ := solve grid guide h label value f
  have ht := (homogeneousRows grid guide h label value).trace_bijective
    (system_work grid guide h (value ∘ label))
  exact ⟨y, ⟨hy, ha.root hk hs⟩, fun z hz ↦ ht.1 (hz.1.trans hy.symm)⟩

/-- The numerical proposal may break both symmetries. Bound the weighted
current differences only on the layered part of its linear error ball.
The uniqueness conclusion covers every three-dimensional competitor. -/
theorem checked_layered_endpoint {n : ℕ} {e : Fin n ≃ Site}
    {u measured : Faces Site} {R δ : ℝ} {D : Fin 3 → Fin 3 → ℝ}
    (hk : Layered grid k) (ha : TransverseLayers grid (density f))
    (runs : ResidualRuns grid e (density measured) R)
    (evaluation : ‖f - system grid guide h k u - measured‖ ≤ δ)
    (stress : ∀ v : Faces Site, TransverseLayers grid (density v) → ‖u - v‖ ≤ R + δ →
      CurrentDifferenceBound grid k (density v) D)
    (margin : |h| * currentStressCap grid D / 4 < 1) :
    ∃ y, faradayResidual grid k h (density f + constant guide) y = 0 ∧
      densityL2 ((2 : ℝ) • density u - density f + constant guide - y) ≤ 2 * (R + δ) ∧
      ∀ z, faradayResidual grid k h (density f + constant guide) z = 0 → z = y := by
  let v := resolvent (system_work grid guide h k) f
  have hs : guidePreconditioner grid k guide h (density v) = density f := by
    rw [← density_lift]
    exact congrArg density (resolvent_spec (system_work grid guide h k) f)
  have hm := ha.root hk hs
  have he : ‖u - v‖ ≤ R + δ := (checked_absolute runs evaluation).2
  have hc := directionalCoercive (stress v (ha.solve hk hs) he) h
  refine ⟨(2 : ℝ) • density v - density f + constant guide, ?_, ?_, ?_⟩
  · have hmid : midpoint (density f) ((2 : ℝ) • density v - density f) = density v := by
      unfold NativeHallGuide.midpoint
      module
    rw [faradayResidual_eq_two_smul, hmid, hm, smul_zero]
  · rw [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right, ← smul_sub, ← map_sub, ← map_smul,
      density_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left he (by norm_num)
  · intro z hz
    rw [← sub_add_cancel z (constant guide), faradayResidual_eq_two_smul] at hz
    have hmid := midpoint_unique_of_root_margin (sub_pos.mpr margin) hc hm
      ((smul_eq_zero.mp hz).resolve_left (by norm_num))
    rw [← hmid]
    unfold NativeHallGuide.midpoint
    module

end Mhd.InterfaceReduction.Native
