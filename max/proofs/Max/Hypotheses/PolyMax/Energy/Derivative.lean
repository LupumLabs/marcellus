import Max.Hypotheses.PolyMax.Energy.Basic
import Max.Hypotheses.PolyMax.Parametric
import Max.Hypotheses.PolyMax.SignedBranch
import Max.Hypotheses.PolyMax.Splitting.Coulomb
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Derivatives at the two kinds of tilted zeros

Every regular physical equilibrium contributes +1. At any other zero
the derivative has the opposite orientation to the level map. A single
equal-dimensional Sard argument suffices for all off-root points.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Filter Topology MeasureTheory

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x a : Space}

private theorem diff_jacobian (q : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    DifferentiableAt ℝ (jacobian p q) x := by
  have h : jacobian p q =ᶠ[𝓝 x] fderiv ℝ (field p q) := by
    filter_upwards [eventually_all.mpr fun i => eventually_ne_nhds (away i)] with y hy
    exact (fderiv_field hy).symm
  exact (analyticAt_field away q).fderiv.differentiableAt.congr_of_eventuallyEq h

theorem diff_tilted (q : Fin n → ℝ) (a : Space) (away : ∀ i, x ≠ p i) :
    DifferentiableAt ℝ (tilted p q a) x := by
  have hf := (hasStrictFDerivAt_field (q := q) away).hasFDerivAt
  exact ((diff_jacobian q away).clm_apply hf.differentiableAt).add
    (hf.norm_sq.smul_const a).differentiableAt

theorem equilibrium_deriv (a : Space) (h : Equilibrium p q x) :
    fderiv ℝ (tilted p q a) x = (fderiv ℝ (field p q) x).comp (fderiv ℝ (field p q) x) := by
  have hf := (hasStrictFDerivAt_field (q := q) h.1).hasFDerivAt
  have d := ((diff_jacobian q h.1).hasFDerivAt.clm_apply hf).add (hf.norm_sq.smul_const a)
  rw [fderiv_field h.1]
  simpa [h.2] using! d.fderiv

theorem equilibrium_det (a : Space) (h : Nondegenerate p q x) :
    0 < (fderiv ℝ (tilted p q a) x).det := by
  rw [equilibrium_deriv a h.1]
  let A := fderiv ℝ (field p q) x
  change 0 < LinearMap.det (A.toLinearMap.comp A.toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_self_pos.mpr ((det_ne_iff_bijective _).mpr h.2)

theorem diff_level (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0) :
    DifferentiableAt ℝ (level p q) x := by
  have hf := (analyticAt_field away q).differentiableAt
  exact (hf.hasFDerivAt.norm_sq.differentiableAt.inv (pow_ne_zero _ (norm_ne_zero_iff.mpr nz))).neg.smul
    ((diff_jacobian q away).clm_apply hf)

theorem level_deriv (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0) (eq : level p q x = a) :
    fderiv ℝ (tilted p q a) x = (-(‖field p q x‖ ^ 2)) • fderiv ℝ (level p q) x := by
  have hf := (analyticAt_field away q).differentiableAt
  have d := hf.hasFDerivAt.norm_sq.smul ((diff_level away nz).hasFDerivAt.const_sub a)
  have h := d.congr_of_eventuallyEq ((hf.continuousAt.eventually_ne nz).mono fun _ ne =>
    tilted_eq a ne)
  refine h.fderiv.trans ?_
  ext v
  simp [eq, neg_smul]

theorem domain_open (p : Fin n → Space) (q : Fin n → ℝ) : IsOpen {x | domain p q x} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨away, nz⟩
  exact (eventually_all.mpr fun i => eventually_ne_nhds (away i)).and
    ((analyticAt_field away q).continuousAt.eventually_ne nz)

theorem ae_regular (p : Fin n → Space) (q : Fin n → ℝ) :
    ∀ᵐ a : Space, RegularLevel p q a := by
  refine ae_iff.mpr (measure_mono_null ?_ (Parametric.critical_image volume (level p q)))
  intro a ha
  by_contra h
  apply ha
  rintro x ⟨away, nz, eq⟩
  have inj : Function.Injective (fderiv ℝ (level p q) x) := by
    by_contra bad
    exact h ⟨x, ⟨diff_level away nz, bad⟩, eq⟩
  exact ⟨inj, LinearMap.injective_iff_surjective.mp
    (show Function.Injective (fderiv ℝ (level p q) x).toLinearMap from inj)⟩

end
end Max.Hypotheses.PolyMax.Energy
