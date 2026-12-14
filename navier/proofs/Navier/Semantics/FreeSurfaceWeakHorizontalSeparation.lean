import Navier.Semantics.FreeSurfaceWeakHorizontalPeriodization
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The full smooth periodic horizontal test family separates arbitrary physical L2 fields.
The null edges are removed only after separation on the open cell. -/
namespace Navier.Semantics.FreeSurfaceWeakHorizontalSeparation
open Set MeasureTheory FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open FreeSurfaceWeakSlabLift FreeSurfaceWeakPeriodic FreeSurfaceWeakHorizontalPeriodization
open scoped Topology ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section

theorem horizontalMeasure_eq_restrict_interior :
    horizontalMeasure = volume.restrict interiorCell := by
  rw [horizontalMeasure_eq]
  apply Measure.restrict_congr_set
  exact (Measure.set_prod_ae_eq
    (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := 0) (b := period))
    (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := 0) (b := period))).symm

theorem horizontal_ae_mem_square : ∀ᵐ x ∂horizontalMeasure, x ∈ square := by
  rw [horizontalMeasure_eq]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

theorem horizontal_ae_mem_interior : ∀ᵐ x ∂horizontalMeasure, x ∈ interiorCell := by
  rw [horizontalMeasure_eq_restrict_interior]
  exact ae_restrict_mem (isOpen_Ioo.prod isOpen_Ioo).measurableSet

/-- Orthogonality to every smooth periodic test forces an arbitrary L2 field to vanish. -/
theorem horizontalL2_separates (f : TopL2)
    (h : ∀ (χ : (ℝ × ℝ) → ℝ) (hχ : IsHorizontalTest χ),
      inner ℝ (horizontalL2 χ hχ.1.continuous) f = 0) : f = 0 := by
  have hloc : LocallyIntegrableOn (fun x => f x) interiorCell horizontalMeasure :=
    ((Lp.memLp f).integrable (by norm_num)).locallyIntegrable.locallyIntegrableOn _
  have zeroInside : ∀ᵐ x ∂horizontalMeasure, x ∈ interiorCell → f x = 0 := by
    apply (isOpen_Ioo.prod isOpen_Ioo).ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    intro χ hχ hc hs
    obtain ⟨χp, hp, same⟩ := exists_periodic_extension hχ hc hs
    have zero := h χp hp
    rw [real_l2_inner] at zero
    calc
      (∫ x, χ x • f x ∂horizontalMeasure) =
          ∫ x, horizontalL2 χp hp.1.continuous x * f x ∂horizontalMeasure := by
        apply integral_congr_ae
        filter_upwards [horizontalL2_coeFn χp hp.1.continuous, horizontal_ae_mem_square]
          with x hx hxs
        rw [hx, same hxs]
        rfl
      _ = 0 := zero
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [zeroInside, horizontal_ae_mem_interior] with x hx hxs
  exact hx hxs

theorem horizontalL2_ext (f g : TopL2)
    (h : ∀ (χ : (ℝ × ℝ) → ℝ) (hχ : IsHorizontalTest χ),
      inner ℝ (horizontalL2 χ hχ.1.continuous) f =
        inner ℝ (horizontalL2 χ hχ.1.continuous) g) : f = g := by
  apply sub_eq_zero.mp
  apply horizontalL2_separates (f-g)
  intro χ hχ
  rw [inner_sub_right, h χ hχ, sub_self]

end
end Navier.Semantics.FreeSurfaceWeakHorizontalSeparation
