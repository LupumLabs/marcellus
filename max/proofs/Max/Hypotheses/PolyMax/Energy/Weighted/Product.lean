import Max.Hypotheses.PolyMax.Energy.Ratio.Test

/-! # Laplacian of a product in physical coordinates -/

namespace Max.Hypotheses.PolyMax.Energy

open Filter Topology Laplacian Index

set_option autoImplicit false
noncomputable section

variable {x : Space} {f g : Space → ℝ}

private theorem first_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (v : Space) :
    directional (f * g) v x = directional f v x * g x + f x * directional g v x := by
  unfold directional
  rw [fderiv_mul hf hg]
  simp
  ring

private theorem second_mul (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (v : Space) :
    fderiv ℝ (fderiv ℝ (f * g)) x v v =
      fderiv ℝ (fderiv ℝ f) x v v * g x + f x * fderiv ℝ (fderiv ℝ g) x v v +
      2 * directional f v x * directional g v x := by
  have germ : directional (f * g) v =ᶠ[𝓝 x] directional f v * g + f * directional g v := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y a b
    exact first_mul (a.differentiableAt (by norm_num)) (b.differentiableAt (by norm_num)) v
  have df := hf.differentiableAt (by norm_num)
  have dg := hg.differentiableAt (by norm_num)
  have df' : DifferentiableAt ℝ (directional f v) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have dg' : DifferentiableAt ℝ (directional g v) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  rw [← Ratio.directional_twice v (show ContDiffAt ℝ 2 (f * g) x from hf.mul hg), ← Ratio.directional_twice v hf,
    ← Ratio.directional_twice v hg, directional, germ.fderiv_eq,
    fderiv_add (df'.mul dg) (df.mul dg'), add_apply]
  change directional (directional f v * g) v x + directional (f * directional g v) v x = _
  rw [first_mul df' dg, first_mul df dg']
  ring

theorem laplacian_mul (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (e : OrthonormalBasis (Fin 3) ℝ Space) :
    (Δ (f * g)) x = (Δ f) x * g x + f x * (Δ g) x +
      ∑ i, 2 * directional f (e i) x * directional g (e i) x := by
  simp_rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,
    iteratedFDeriv_two_apply]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => second_mul hf hg (e i)

end
end Max.Hypotheses.PolyMax.Energy
