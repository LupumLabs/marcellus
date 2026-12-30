import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Orbit
import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Latitude

/-! # A lower bound on every finite orbit around the pole -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Spherical

open Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {s : Finset ι} {v : ι → Space}

def north : UnitSphere := ⟨pole,mem_sphere_zero_iff_norm.mpr norm_pole⟩

theorem likelihood_rotate (s : Finset ι) (v : ι → Space) (g : Space ≃ₗᵢ[ℝ] Space)
    (w : UnitSphere) :
    likelihood s (g ∘ v) w = likelihood s v (act g.symm w) := by
  simp only [likelihood_apply,Function.comp_apply,LinearIsometryEquiv.inner_map_eq_flip,act]

theorem mean_rotate (s : Finset ι) (v : ι → Space) (g : Space ≃ₗᵢ[ℝ] Space) :
    mean (likelihood s (g ∘ v)) = mean (likelihood s v) :=
  mean_invariant g.symm _ _ (likelihood_rotate s v g)

private theorem vertical_prod (s : Finset ι) (v : ι → Space) (w : UnitSphere) :
    (∏ i ∈ s, vertical (v i) w) =
      4^s.card * (likelihood s v north * likelihood s (fun _ => pole) w) := by
  rw [likelihood_apply,likelihood_apply,← prod_mul_distrib,
    ← prod_const (s := s) (4:ℝ),← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  change vertical (v i) w = 4 * ((1+⟪v i,pole⟫)/2 * ((1+⟪pole,(w:Space)⟫)/2))
  rw [real_inner_comm,pole_inner,pole_inner,vertical]
  ring

private theorem orbit_factor (hv : ∀ i ∈ s, ‖v i‖ = 1) (w : UnitSphere)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    ‖∏ i ∈ s, (ζ * lateral (v i) w + (vertical (v i) w : ℂ))‖^2 =
      (4^s.card * ∏ i ∈ s, vertical (v i) w) *
        likelihood s ((spin ζ hζ).symm ∘ v) w := by
  rw [norm_prod,← prod_pow,likelihood_rotate,likelihood_apply,← prod_const (s := s) (4:ℝ),
    ← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [factor_spin _ hζ (hv i hi) (unit w),LinearIsometryEquiv.symm_symm]
  change 2 * vertical (v i) w * (1 + ⟪v i,spin ζ hζ w⟫) =
    4 * vertical (v i) w * ((1 + ⟪v i,spin ζ hζ w⟫)/2)
  ring

/-- The same finite set of rotations works for every latitude and every
list of directions with fewer entries than its cardinality. -/
theorem latitude (hv : ∀ i ∈ s, ‖v i‖ = 1) {n : ℕ} {ζ : ℂ}
    (prim : IsPrimitiveRoot ζ n) (size : s.card < n)
    (unitζ : ∀ j : Fin n, ‖ζ^j.val‖ = 1) (w : UnitSphere) :
    (n:ℝ) * (likelihood s v north * likelihood s (fun _ => pole) w) ≤
      ∑ j : Fin n, likelihood s ((spin (ζ^j.val) (unitζ j)).symm ∘ v) w := by
  let A := ∏ i ∈ s, vertical (v i) w
  have pos : 0 ≤ A := prod_nonneg fun i hi =>
    mul_nonneg (coordinate_range (hv i hi)) (coordinate_range (unit w))
  have target := vertical_prod s v w
  rcases pos.eq_or_lt with h|h
  · have zero := (mul_eq_zero.mp (target.symm.trans h.symm)).resolve_left (by positivity)
    rw [zero,mul_zero]
    refine sum_nonneg fun j _ => (likelihood_range _ _ ?_ w).1
    exact fun i hi => by simp [hv i hi]
  have est := orbit_lower s (fun i => (vertical (v i) w : ℂ))
    (fun i => lateral (v i) w) prim size
  have eq : ‖∏ i ∈ s, (vertical (v i) w : ℂ)‖ = A := by
    rw [← Complex.ofReal_prod,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
  rw [eq] at est
  simp_rw [show ∀ j : Fin n, _ from fun j => orbit_factor hv w _ (unitζ j)] at est
  rw [← mul_sum] at est
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 4^s.card * A by positivity)).mp
  refine le_trans (le_of_eq ?_) est
  change A = _ at target
  rw [target]
  ring

end
end Max.Hypotheses.PolyMax.ComplexDegree.Spherical
