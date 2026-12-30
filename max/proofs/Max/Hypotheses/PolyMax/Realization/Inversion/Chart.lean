import Max.Hypotheses.PolyMax.Basic
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-! # Two smooth inversion charts

The first is an inversion with center outside the unit sphere. The
second is an inversion with the reciprocal center followed by reflection
across the plane normal to the axis through that center. It is smooth
at zero, which represents the second cluster.
-/

namespace Max.Hypotheses.PolyMax.Realization.Inversion

open EuclideanGeometry Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def e : Space := EuclideanSpace.single 1 1

theorem norm_e : ‖e‖ = 1 := by simp [e]

def radius (a : ℝ) := Real.sqrt (1 - a^2)

def J (a : ℝ) : Space → Space := inversion (a⁻¹ • e) (radius a / a)

def hJ (a : ℝ) (x : Space) := (radius a / a) / dist x (a⁻¹ • e)

def flip : Space ≃ₗᵢ[ℝ] Space := (ℝ ∙ e)ᗮ.reflection

def K (a : ℝ) (x : Space) :=
  flip (inversion (a • e) (radius a) x - a • e) + a • e

def hK (a : ℝ) (x : Space) := radius a / dist x (a • e)

/-- The distance formula applies uniformly to every unit site. -/
structure Chart (a : ℝ) (Φ : Space → Space) (h : Space → ℝ) : Prop where
  inj : Function.Injective Φ
  smooth : ContDiffAt ℝ 2 Φ 0
  factor : ContDiffAt ℝ 2 h 0
  pos : 0 < h 0
  deriv : ∀ᶠ x in 𝓝 0, Function.Bijective (fderiv ℝ Φ x)
  dist : ∀ᶠ x in 𝓝 0, ∀ p : Space, ‖p‖ = 1 →
    dist (Φ x) p = h x / hJ a p * dist x (J a p)

theorem Chart.norm_sub {a : ℝ} {Φ : Space → Space} {h : Space → ℝ} (c : Chart a Φ h) :
    ∀ᶠ x in 𝓝 0, ∀ p : Space, ‖p‖ = 1 →
      ‖Φ x - p‖ = h x / hJ a p * ‖x - J a p‖ := by
  simpa only [dist_eq_norm] using c.dist

variable {a : ℝ}

theorem norm_axis (ha : 0 < a) : ‖a • e‖ = a := by
  rw [norm_smul, Real.norm_of_nonneg ha.le, norm_e, mul_one]

theorem radius_pos (ha : 0 < a) (h1 : a < 1) : 0 < radius a :=
  Real.sqrt_pos.mpr (by nlinarith)

theorem radius_sq (ha : 0 < a) (h1 : a < 1) : radius a ^ 2 = 1 - a^2 :=
  Real.sq_sqrt (by nlinarith)

theorem J_injective (ha : 0 < a) (h1 : a < 1) : Function.Injective (J a) :=
  inversion_injective _ (div_ne_zero (radius_pos ha h1).ne' ha.ne')

theorem K_injective (ha : 0 < a) (h1 : a < 1) : Function.Injective (K a) := by
  intro x y h
  exact inversion_injective _ (radius_pos ha h1).ne'
    (sub_left_inj.mp (flip.injective (add_right_cancel h)))

theorem J_involutive (ha : 0 < a) (h1 : a < 1) : Function.Involutive (J a) :=
  inversion_involutive _ (div_ne_zero (radius_pos ha h1).ne' ha.ne')

theorem hJ_zero (ha : 0 < a) : hJ a 0 = radius a := by
  rw [hJ, dist_zero_left, norm_axis (inv_pos.mpr ha)]
  field_simp

theorem hK_zero (ha : 0 < a) : hK a 0 = radius a / a := by
  rw [hK, dist_zero_left, norm_axis ha]

theorem J_apply (a : ℝ) (x : Space) :
    J a x = hJ a x ^ 2 • (x - a⁻¹ • e) + a⁻¹ • e := rfl

theorem K_apply (a : ℝ) (x : Space) :
    K a x = hK a x ^ 2 • flip (x - a • e) + a • e := by
  rw [K, show inversion (a • e) (radius a) x = hK a x ^ 2 • (x - a • e) + a • e from rfl,
    add_sub_cancel_right, map_smul]

theorem J_zero (ha : 0 < a) (h1 : a < 1) : J a 0 = a • e := by
  rw [J_apply, hJ_zero ha, radius_sq ha h1, zero_sub, smul_neg, smul_smul,
    ← neg_smul, ← add_smul]
  congr 1
  field_simp
  ring

theorem K_zero (ha : 0 < a) (h1 : a < 1) : K a 0 = a⁻¹ • e := by
  have he : flip e = -e := Submodule.reflection_orthogonalComplement_singleton_eq_neg e
  rw [K_apply, hK_zero ha, div_pow, radius_sq ha h1, zero_sub, map_neg, map_smul, he,
    smul_neg a, neg_neg, smul_smul, ← add_smul]
  congr 1
  field_simp
  ring

theorem J_coord_zero (_ha : 0 < a) (_h1 : a < 1) (j : Fin 3) (hj : j ≠ 1)
    {p : Space} (hp : p j = 0) : J a p j = 0 := by
  simp [J_apply, e, hp, hj]

end
end Max.Hypotheses.PolyMax.Realization.Inversion
