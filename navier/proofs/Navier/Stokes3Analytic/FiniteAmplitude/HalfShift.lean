import Navier.Stokes3Analytic.FiniteAmplitude.HalfShiftDynamics
import Navier.Stokes3Analytic.FiniteAmplitude.HalfShiftFourier

/-! Real Fourier realization of the half-period parity split on the repeated torus. -/

namespace Navier.Stokes3Analytic.FiniteAmplitude

open Filter MeasureTheory Set HalfShiftFourier

set_option autoImplicit false

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {nu S : ℝ} {forms : EnergyForms H nu S} {base : Coeff}

/-- Identifications required to use the repeated Fourier operators in a real energy space.
Parseval uses the averaged norm. The range and the operator domain are stable under multiplication
by the half-period character. The two coefficient identities use the full linearized generator
and negative Leray advection. -/
structure RepeatedFourierEnergy (forms : EnergyForms H nu S) (base : Coeff) where
  coefficients : H →ₗ[ℝ] Coeff
  parseval : ∀ v : H, ‖v‖ ^ 2 = ∑' n, ‖coefficients v n‖ ^ 2
  shift_range : ∀ v : H, ∃ w : H, coefficients w = shift (coefficients v)
  shift_domain : ∀ v : forms.domain, ∃ w : forms.domain,
    coefficients (w : H) = shift (coefficients (v : H))
  primitive_base : ∀ n, classIndex n ≠ 0 → base n = 0
  linear_coefficients : ∀ v : forms.domain,
    coefficients (forms.linear v) = linearized nu lengths base (coefficients (v : H))
  advection_coefficients : ∀ v w : forms.domain,
    coefficients (forms.advection v w) = -Bilinear.B lengths (coefficients (v : H)) (coefficients (w : H))

namespace RepeatedFourierEnergy

variable (M : RepeatedFourierEnergy forms base)

theorem coefficients_injective : Function.Injective M.coefficients := by
  intro v w eq
  have hzero : M.coefficients (v - w) = 0 := by rw [map_sub, eq, sub_self]
  have hsq : ‖v - w‖ ^ 2 = 0 := by rw [M.parseval, hzero]; simp
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private def translate (v : H) : H := (M.shift_range v).choose

private theorem coefficients_translate (v : H) : M.coefficients (M.translate v) = shift (M.coefficients v) :=
  (M.shift_range v).choose_spec

/-- Parseval and the coefficient identities make translation an isometric involution. -/
def halfShift : HalfShift H where
  translate := {
    toFun := M.translate
    map_add' v w := M.coefficients_injective (by simp only [M.coefficients_translate, map_add])
    map_smul' c v := M.coefficients_injective (by
      simp only [M.coefficients_translate, map_smul, RingHom.id_apply]
      exact (shift.restrictScalars ℝ).map_smul c (M.coefficients v))
    norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
      change ‖M.translate v‖ ^ 2 = ‖v‖ ^ 2
      rw [M.parseval (M.translate v), M.parseval v, M.coefficients_translate]
      simp only [norm_shift_apply]) }
  involutive v := M.coefficients_injective (by
    change M.coefficients (M.translate (M.translate v)) = M.coefficients v
    rw [M.coefficients_translate, M.coefficients_translate, shift_involutive (M.coefficients v)])

@[simp] theorem coefficients_halfShift (v : H) :
    M.coefficients (M.halfShift.translate v) = shift (M.coefficients v) := M.coefficients_translate v

private theorem halfShift_mem_domain (v : forms.domain) : M.halfShift.translate (v : H) ∈ forms.domain := by
  obtain ⟨w, hw⟩ := M.shift_domain v
  have eq : M.halfShift.translate (v : H) = (w : H) :=
    M.coefficients_injective ((M.coefficients_halfShift _).trans hw.symm)
  rw [eq]
  exact w.property

/-- The full operator equivariance follows from the actual coefficient convolution and Laplacian. -/
def equivariance : HalfShiftEquivariance M.halfShift forms where
  onDomain := LinearMap.codRestrict forms.domain (M.halfShift.translate.toLinearMap.domRestrict forms.domain)
    M.halfShift_mem_domain
  coe_translate _ := rfl
  linear_translate v := by
    apply M.coefficients_injective
    rw [M.coefficients_halfShift, M.linear_coefficients, M.linear_coefficients]
    change shift (linearized nu lengths base (M.coefficients (v : H))) =
      linearized nu lengths base (M.coefficients (M.halfShift.translate (v : H)))
    rw [M.coefficients_halfShift, shift_linearized nu lengths (shift_eq_of_primitive_support M.primitive_base)]
  advection_translate v w := by
    apply M.coefficients_injective
    rw [M.coefficients_halfShift, M.advection_coefficients, M.advection_coefficients]
    change shift (-Bilinear.B lengths (M.coefficients (v : H)) (M.coefficients (w : H))) =
      -Bilinear.B lengths (M.coefficients (M.halfShift.translate (v : H)))
        (M.coefficients (M.halfShift.translate (w : H)))
    rw [map_neg, shift_B, M.coefficients_halfShift, M.coefficients_halfShift]

theorem coefficients_odd (v : H) : M.coefficients (M.halfShift.odd v) = oddCoefficients (M.coefficients v) := by
  rw [HalfShift.odd, map_smul, map_sub, M.coefficients_halfShift, oddCoefficients]
  change ((1 / 2 : ℝ) : ℂ) • (M.coefficients v - shift (M.coefficients v)) = _
  norm_num

theorem initial_is_odd {f : H} (hf : M.coefficients f = initialCoefficients) :
    M.halfShift.translate f = -f := by
  apply M.coefficients_injective
  rw [M.coefficients_halfShift, map_neg, hf, shift_initialCoefficients]

/-- A full evolution in the real Fourier realization yields the parity trajectory with its
spatial supremum controlled by the full Wiener norm. The unprojected equation, its regularity,
and the Wiener estimate are inputs. -/
theorem toParityTrajectory {D lambda T a : ℝ} {f : H} {w u : ℝ → H}
    (h : FullPerturbationTrajectory forms T a f w u) (hf : M.coefficients f = initialCoefficients)
    (spatial_le_wiener : ∀ v : forms.domain, InX 0 lengths (M.coefficients (v : H)) →
      forms.spatialSup v ≤ normRho 0 lengths (M.coefficients (v : H)))
    (hwiener : ∀ t ∈ Icc 0 T, InX 0 lengths (M.coefficients (w t)) ∧
      normRho 0 lengths (M.coefficients (w t)) ≤ D * |a| * Real.exp (lambda * t)) :
    ParityTrajectory forms D lambda T a f (fun t => M.halfShift.odd (w t))
      (fun t => M.halfShift.even (w t)) u (fun t => normRho 0 lengths (M.coefficients (w t))) := by
  refine h.toParityTrajectory M.equivariance (M.initial_is_odd hf) ?_ (fun t ht => (hwiener t ht).2) ?_
  · intro t _
    exact tsum_nonneg (term_nonneg 0 lengths _)
  · filter_upwards with t ht v hv
    have hcoeff : M.coefficients (M.equivariance.oddDomain v : H) = oddCoefficients (M.coefficients (w t)) := by
      rw [HalfShiftEquivariance.coe_oddDomain, hv, M.coefficients_odd]
    have hfinite : InX 0 lengths (M.coefficients (M.equivariance.oddDomain v : H)) := by
      rw [hcoeff]
      exact inX_oddCoefficients (hwiener t ht).1
    calc forms.spatialSup (M.equivariance.oddDomain v) ≤
        normRho 0 lengths (M.coefficients (M.equivariance.oddDomain v : H)) :=
          spatial_le_wiener _ hfinite
      _ ≤ normRho 0 lengths (M.coefficients (w t)) := by
        rw [hcoeff]
        exact normRho_oddCoefficients_le (hwiener t ht).1

end RepeatedFourierEnergy

end

end Navier.Stokes3Analytic.FiniteAmplitude
