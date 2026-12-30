import Max.Hypotheses.PolyMax.Circles.Geometry

/-! # Exact scalar test for Coulomb equilibria on the perpendicular plane -/

namespace Max.Hypotheses.PolyMax.Circles

open Electrostatics Finset
open scoped ENat

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {u c : ι → ℝ} {x : Space}

/-- The first moment of one site in each opposite pair. -/
def coeff (u c : ι → ℝ) (i : ι) : ℝ := c i * height (u i)

def test (u c : ι → ℝ) := profile u (coeff u c) (3 / 2)

def normal : Space := !₂[0, 1, 0]

theorem normal_ne_zero : normal ≠ 0 := by
  intro e
  exact one_ne_zero (show (1 : ℝ) = 0 from congrArg (fun y : Space => y 1) e)

theorem test_order_bound (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1)
    (inj : Function.Injective u) (nz : c ≠ 0)
    (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ x ∈ s, analyticOrderAt (test u c) x ≤ ↑(Fintype.card ι - 1 : ℕ) := by
  refine profile_order_bound hu inj (by norm_num : (0 : ℝ) < 3/2) ?_ s hs
  obtain ⟨i, hi⟩ := Function.ne_iff.mp nz
  exact Function.ne_iff.mpr ⟨i, mul_ne_zero hi (height_pos (hu i)).ne'⟩

omit [Fintype ι] in
theorem weight_plane (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1)
    (hx : x 1 = 0) (c : ι → ℝ) (j : ι × Bool) :
    weight (site u) (charge c) x j = charge c j * (scale x ^ (-(3 / 2 : ℝ)) *
      (1 - u j.1 * parameter x) ^ (-(3 / 2 : ℝ))) := by
  rw [weight, ← Real.mul_rpow (scale_pos x).le (base_pos (hu j.1) (parameter_mem x)).le,
    ← dist_sq hu hx, ← Real.rpow_natCast_mul dist_nonneg, div_eq_mul_inv]
  rw [show ((2 : ℕ) : ℝ) * (-(3 / 2 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg dist_nonneg, Real.rpow_natCast]

theorem total_weight_plane (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1)
    (hx : x 1 = 0) (c : ι → ℝ) :
    ∑ j, weight (site u) (charge c) x j = 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun i _ => ?_
  simp [weight_plane hu hx, charge]

omit [Fintype ι] in
private theorem pair_field (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1)
    (hx : x 1 = 0) (c : ι → ℝ) (i : ι) :
    ∑ d : Bool, weight (site u) (charge c) x (i, d) • (x - site u (i, d)) =
      (-2 * scale x ^ (-(3/2 : ℝ)) *
        (coeff u c i * (1 - u i * parameter x) ^ (-(3/2 : ℝ)))) • normal := by
  rw [Fintype.sum_bool, weight_plane hu hx, weight_plane hu hx]
  ext j
  fin_cases j <;> simp [site, charge, normal, coeff, hx]
  ring

theorem field_plane (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1)
    (hx : x 1 = 0) (c : ι → ℝ) :
    field (site u) (charge c) x =
      (-2 * scale x ^ (-(3/2 : ℝ)) * test u c (parameter x)) • normal := by
  rw [field, Fintype.sum_prod_type, test, profile, mul_sum, sum_smul]
  exact sum_congr rfl fun i _ => pair_field hu hx c i

theorem equilibrium_iff (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1)
    (hx : x 1 = 0) (c : ι → ℝ) :
    Equilibrium (site u) (charge c) x ↔ test u c (parameter x) = 0 := by
  rw [Equilibrium, and_iff_right (off_sites hu hx), field_plane hu hx, smul_eq_zero,
    or_iff_left normal_ne_zero, mul_eq_zero, or_iff_right]
  exact mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos (scale_pos x) _).ne'

theorem exceptional_iff (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1)
    (hx : x 1 = 0) (c : ι → ℝ) :
    Exceptional (site u) (charge c) x ↔ test u c (parameter x) = 0 := by
  rw [Exceptional, and_iff_left (total_weight_plane hu hx c), equilibrium_iff hu hx]

end
end Max.Hypotheses.PolyMax.Circles
