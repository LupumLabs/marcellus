import Max.Hypotheses.PolyMax.Conditioned.Exterior.Transform
import Mathlib.Analysis.Normed.Module.Normalize

/-! # At most one distant equilibrium for a nonvanishing dipole

After inversion, use the dipole direction to obtain a smooth equation
whose derivative at zero is the dipole norm times the identity. The
uniform Lipschitz remainder scales with the total absolute charge.
The net charge can be arbitrary.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics EuclideanGeometry NormedSpace Exterior

set_option autoImplicit false
noncomputable section

private theorem unique_inverted {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {e x y : Space} {m c : ℝ} (he : ‖e‖ = 1) (dipole : ∑ i, q i • p i = m • e)
    (mass : ∑ i, |q i| = 1) (cm : c < m) (mp : 0 < m)
    (fx : ∑ i, q i • kernel (p i) e x = 0)
    (fy : ∑ i, q i • kernel (p i) e y = 0)
    (bound : ∀ i, ‖kernel (p i) e x - kernel (p i) e y - linear (p i) e (x-y)‖ ≤ c * ‖x-y‖) :
    x = y := by
  let err (i : Fin n) := kernel (p i) e x - kernel (p i) e y - linear (p i) e (x-y)
  have id : ∑ i, q i • err i = -(m • (x-y)) := by
    simp only [err, smul_sub, Finset.sum_sub_distrib, fx, fy, linear_sum _ e he dipole,
      sub_zero, zero_sub]
  have le : m * ‖x-y‖ ≤ c * ‖x-y‖ := by
    calc
      _ = ‖∑ i, q i • err i‖ := by rw [id, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos mp]
      _ ≤ ∑ i, |q i| * (c * ‖x-y‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, mass, one_mul]
  by_contra ne
  exact (mul_lt_mul_of_pos_right cm (norm_pos_iff.mpr (sub_ne_zero.mpr ne))).not_ge le

/-- An absolute exterior uniqueness threshold for arbitrary signed charges.
The normalization fixes the total absolute strength and the radius of
the sites. Only a lower bound on the dipole norm enters the threshold. -/
theorem exterior_unique :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (p : Fin n → Space) (q : Fin n → ℝ),
      (∀ i, ‖p i‖ ≤ 2) → (∑ i, |q i|) = 1 →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ≤ ‖∑ i, q i • p i‖ →
      ∀ x y : Space, A / δ ≤ ‖x‖ → A / δ ≤ ‖y‖ →
        Equilibrium p q x → Equilibrium p q y → x = y := by
  obtain ⟨K,hK,bound⟩ := kernel_bound
  let A := K + 8
  have pos : 0 < A := by unfold A; positivity
  refine ⟨A,pos,fun n p q hp mass δ hd hi large x y hx hy ex ey => ?_⟩
  let u := ∑ i, q i • p i
  let e := NormedSpace.normalize u
  let r := δ / A
  have mp : 0 < ‖u‖ := hd.trans_le large
  have he : ‖e‖ = 1 := norm_normalize (norm_pos_iff.mp mp)
  have hr : r ≤ 1/8 := by
    apply (div_le_iff₀ pos).mpr
    unfold A
    linarith
  have small : K * r < ‖u‖ := by
    apply lt_of_lt_of_le _ large
    rw [show r = δ / A from rfl, ← mul_div_assoc, div_lt_iff₀ pos]
    unfold A
    nlinarith
  have near (z : Space) (hz : A / δ ≤ ‖z‖) : ‖inversion 0 1 z‖ ≤ r := by
    rw [inversion_norm]
    exact (div_le_div_of_nonneg_left zero_le_one (div_pos pos hd) hz).trans_eq (by
      rw [one_div, inv_div])
  apply inversion_injective (0 : Space) (R := 1) one_ne_zero
  apply unique_inverted he (norm_smul_normalize u).symm mass small mp
    (transformed_zero e ((div_pos pos hd).trans_le hx) ex.2)
    (transformed_zero e ((div_pos pos hd).trans_le hy) ey.2)
  exact fun i => bound (p i) e (hp i) he.le r hr _ _ (near x hx) (near y hy)

end
end Max.Hypotheses.PolyMax.Conditioned
