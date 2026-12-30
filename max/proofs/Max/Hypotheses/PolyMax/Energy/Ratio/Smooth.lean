import Max.Hypotheses.PolyMax.Energy.Ratio.Identity
import Max.Hypotheses.PolyMax.Energy.Ratio.Test

/-! # A smooth approximation at field zeros

Replace ρ by √(ρ² + δ) with δ positive. On the set where the field
is nonzero the chain rule produces a nonnegative extra term. At the
remaining points use continuity or local constancy, without assumptions
on the size of the zero set.
-/

namespace Max.Hypotheses.PolyMax.Energy.Ratio

open Electrostatics Filter Topology Laplacian
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {δ : ℝ}

def smoothNorm (δ t : ℝ) : ℝ := Real.sqrt (t^2 + δ)

def factor (δ t : ℝ) : ℝ := t / smoothNorm δ t

theorem smoothNorm_pos (hδ : 0 < δ) (t : ℝ) : 0 < smoothNorm δ t :=
  Real.sqrt_pos_of_pos (by positivity)

theorem smoothNorm_deriv (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (smoothNorm δ) (factor δ t) t := by
  have d := ((hasDerivAt_pow 2 t).add_const δ).sqrt (by positivity)
  convert! d using 1
  simp [factor,smoothNorm]
  ring

theorem factor_deriv (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (factor δ) (δ / smoothNorm δ t ^ 3) t := by
  have nz := (smoothNorm_pos hδ t).ne'
  have eq : smoothNorm δ t ^ 2 = t^2 + δ := Real.sq_sqrt (by positivity)
  convert! (hasDerivAt_id' t).fun_div (smoothNorm_deriv hδ t) nz using 1
  rw [factor]
  field_simp
  linarith

theorem compose_gradient {f : Space → ℝ} {v : Space} {g : ℝ → ℝ} {a : ℝ}
    (hg : HasDerivAt g a (f x)) (hf : HasGradientAt f v x) :
    HasGradientAt (g ∘ f) (a • v) x := by
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! hg.comp_hasFDerivAt x hf.hasFDerivAt using 1
  ext w
  simp

def approx (p : Fin n → Space) (q : Fin n → ℝ) (δ : ℝ) : Space → ℝ :=
  smoothNorm δ ∘ ratio p q

theorem smooth (away : ∀ i, x ≠ p i) (hv : Kelvin.potential p q x ≠ 0)
    (hδ : 0 < δ) : ContDiffAt ℝ 2 (approx p q δ) x := by
  have V : ContDiffAt ℝ 2 (Kelvin.potential p q) x := by
    apply ContDiffAt.sum
    exact fun i _ => contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const (away i))
      (dist_ne_zero.mpr (away i))
  have F : ContDiffAt ℝ 2 (field p q) x := (analyticAt_field away q).contDiffAt
  simp only [approx, Function.comp_def, smoothNorm, ratio, div_pow]
  apply (((F.norm_sq ℝ).div (V.pow 2) (pow_ne_zero _ hv)).add contDiffAt_const).sqrt
  exact (add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) (sq_nonneg _)) hδ).ne'

theorem laplacian_lower (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0)
    (hv : Kelvin.potential p q x ≠ 0) (hδ : 0 < δ) :
    factor δ (ratio p q x) * (Δ (ratio p q)) x ≤ (Δ (approx p q δ)) x := by
  let g (y) := ratio p q y • slope p q y
  have hg : ∀ᶠ y in 𝓝 x, HasGradientAt (ratio p q) (g y) y :=
    (regular_near away nz hv).mono fun _ h => gradient h.1.1 h.1.2 h.2
  have dg : DifferentiableAt ℝ g x :=
    hg.self_of_nhds.differentiableAt.smul (diff_slope away nz hv)
  have df := compose_gradient (factor_deriv hδ _) hg.self_of_nhds
  have da : ∀ᶠ y in 𝓝 x, HasGradientAt (approx p q δ) ((factor δ ∘ ratio p q) y • g y) y :=
    hg.mono fun _ h => compose_gradient (smoothNorm_deriv hδ _) h
  rw [laplacian_gradient hg dg, laplacian_gradient da (df.differentiableAt.smul dg),
    trace_smul df dg, Function.comp_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right (mul_nonneg
    (div_nonneg hδ.le (pow_nonneg (smoothNorm_pos hδ _).le _)) (sq_nonneg _))

theorem laplacian_nonneg [NeZero n] (hq : ∀ i, 0 < q i) (away : ∀ i, x ≠ p i)
    (hδ : 0 < δ) : 0 ≤ (Δ (approx p q δ)) x := by
  by_contra! neg
  have c := laplacian_continuousAt (smooth away (potential_pos hq away).ne' hδ)
  have flat : approx p q δ =ᶠ[𝓝 x] fun _ => smoothNorm δ 0 := by
    filter_upwards [c.eventually (gt_mem_nhds neg),
      eventually_all.mpr fun i => eventually_ne_nhds (away i)] with y hy off
    by_cases zero : field p q y = 0
    · simp [approx,ratio,zero]
    have pos := potential_pos hq off
    have nonneg := mul_nonneg (div_nonneg (ratio_nonneg p hq y)
      (smoothNorm_pos hδ (ratio p q y)).le)
      (laplacian_ratio_nonneg off zero pos)
    exact False.elim (hy.not_ge (nonneg.trans (laplacian_lower off zero pos.ne' hδ)))
  rw [(InnerProductSpace.laplacian_congr_nhds flat).eq_of_nhds,
    InnerProductSpace.laplacian_const, Pi.zero_apply] at neg
  exact lt_irrefl _ neg

end
end Max.Hypotheses.PolyMax.Energy.Ratio
