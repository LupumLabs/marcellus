import Max.Hypotheses.PolyMax.Energy.Mean.Harmonic.Field
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-! # Interior estimates for scalar harmonic germs

We use the compactly supported average from `Energy.Mean`. Its shift
estimate controls a derivative by the supremum of the scalar function
itself. No separate bounds for the individual sources are needed.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Directional

open Filter Topology Laplacian Index Energy Energy.Mean InnerProductSpace
open MeasureTheory
open scoped Real

set_option autoImplicit false
noncomputable section

/-- Harmonic with derivatives of all orders available near the test point. -/
structure Harm (f : Space → ℝ) (x : Space) : Prop where
  smooth : ContDiffAt ℝ ⊤ f x
  harmonic : HarmonicAt f x

namespace Harm

variable {x y : Space} {R B : ℝ} {f g : Space → ℝ}

theorem eventually (h : Harm f x) : ∀ᶠ y in 𝓝 x, Harm f y := by
  filter_upwards [h.smooth.eventually (by simp), h.harmonic.eventually] with y a b
  exact ⟨a,b⟩

theorem lap (h : Harm f x) : (Δ f) x = 0 := h.harmonic.2.eq_of_nhds

private theorem Dsmooth (h : ContDiffAt ℝ ⊤ f x) (v : Space) :
    ContDiffAt ℝ ⊤ (directional f v) x :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem swap (h : ContDiffAt ℝ ⊤ f x) (v w : Space) :
    directional (directional f v) w x = directional (directional f w) v x := by
  let A := (fderiv ℝ (fderiv ℝ f) x)
  have d := (h.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have eq (a b : Space) : directional (directional f a) b x = A b a :=
    DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp x
      d.hasFDerivAt).fderiv) b
  rw [eq, eq, h.isSymmSndFDerivAt_of_omega.eq w v]

private abbrev frame := EuclideanSpace.basisFun (Fin 3) ℝ

private theorem lap_eq (h : ContDiffAt ℝ ⊤ f x) :
    (Δ f) x = ∑ i, directional (directional f (frame i)) (frame i) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp_rw [iteratedFDeriv_two_apply, Ratio.directional_twice _ (h.of_le (show (2:WithTop ℕ∞) ≤ ⊤ from le_top))]
  rfl

private theorem lap_D (h : Harm f x) (v : Space) : (Δ (directional f v)) x = 0 := by
  let g (i : Fin 3) := directional (directional f (frame i)) (frame i)
  have dg (i) : DifferentiableAt ℝ (g i) x :=
    (Dsmooth (Dsmooth h.smooth _) _).differentiableAt (by simp)
  have germ : (fun z => ∑ i, g i z) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h.eventually] with z hz
    exact (lap_eq hz.smooth).symm.trans hz.lap
  rw [lap_eq (Dsmooth h.smooth v)]
  calc
    _ = ∑ i, directional (g i) v x := by
      apply Finset.sum_congr rfl
      intro i _
      have e : directional (directional f v) (frame i) =ᶠ[𝓝 x]
          directional (directional f (frame i)) v :=
        h.eventually.mono fun _ hz => swap hz.smooth ..
      exact (DFunLike.congr_fun e.fderiv_eq _).trans (swap (Dsmooth h.smooth _) _ _)
    _ = 0 := by
      have e := germ.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_fun_sum (fun i _ => dg i), fderiv_fun_const] at e
      simpa [directional, sum_apply] using DFunLike.congr_fun e v

theorem deriv (h : Harm f x) (v : Space) : Harm (directional f v) x := by
  have d := Dsmooth h.smooth v
  exact ⟨d, d.of_le le_top, h.eventually.mono fun _ hz => lap_D hz v⟩

theorem shift (hr : 0 < R) (h : ∀ z, dist x z ≤ R → Harm f z)
    (small : ∀ z, dist x z ≤ R → |f z| ≤ B) (hy : dist x y ≤ R/6) :
    ‖f y - f x‖ ≤ 256 * (dist x y / R) * B := by
  have pos : 0 < R/3 := by positivity
  have hb := (abs_nonneg _).trans (small x (by rw [dist_self]; positivity))
  have avg (a : Space) (ha : dist x a ≤ R/6) : average f a (R/3) = f a :=
    average_harmonic pos (fun z hz => (h z (by linarith [dist_triangle x a z])).harmonic.1)
      (fun z hz => (h z (by linarith [dist_triangle x a z])).lap)
  have int (a : Space) (ha : dist x a ≤ R/6) :
      Integrable (fun z => f z * weight a (R/3) z) :=
    average_integrable_of_continuous pos fun z hz =>
      (h z (by linarith [dist_triangle x a z])).smooth.continuousAt
  have hx : dist x x ≤ R/6 := by rw [dist_self]; positivity
  have eq : f y - f x = (∫ z, f z * (weight y (R/3) z - weight x (R/3) z)) / (4 * π) := by
    simp_rw [mul_sub]
    rw [integral_sub (int y hy) (int x hx), sub_div, ← avg y hy, ← avg x hx]
    rfl
  have cmp (z : Space) : ‖f z * (weight y (R/3) z - weight x (R/3) z)‖ ≤
      (256 * (dist x y / R) * B) * weight x R z := by
    by_cases hz : dist x z ≤ R/2
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_mul (small z (by linarith)) (weight_shift hr hy z)
        (abs_nonneg _) hb).trans_eq (by ring)
    rw [weight_shift_zero hr hy (le_of_not_ge hz), mul_zero, norm_zero]
    exact mul_nonneg (by positivity) (weight_nonneg x hr z)
  have e := norm_integral_le_of_norm_le
    ((weight_integrable x hr).const_mul (256 * (dist x y / R) * B))
    (Eventually.of_forall cmp)
  rw [integral_const_mul, weight_mass x hr] at e
  rw [eq, norm_div, Real.norm_eq_abs (4 * π), abs_of_pos (by positivity)]
  exact (div_le_iff₀ (by positivity : 0 < 4 * π)).mpr e

theorem bound (hr : 0 < R) (h : ∀ z, dist x z ≤ R → Harm f z)
    (small : ∀ z, dist x z ≤ R → |f z| ≤ B) (v : Space) :
    |directional f v x| ≤ 256 * ‖v‖ / R * B := by
  have hb := (abs_nonneg _).trans (small x (by rw [dist_self]; positivity))
  have hx := h x (by rw [dist_self]; positivity)
  have d : ‖fderiv ℝ f x‖ ≤ 256 / R * B := by
    apply (hx.smooth.differentiableAt (by simp)).hasFDerivAt.le_of_lip' (by positivity)
    filter_upwards [Metric.closedBall_mem_nhds x (by positivity : 0 < R/6)] with y hy
    have le := Metric.mem_closedBall.mp hy
    rw [dist_comm] at le
    refine (shift hr h small le).trans_eq ?_
    rw [dist_comm, dist_eq_norm]
    ring
  rw [directional, ← Real.norm_eq_abs]
  exact ((fderiv ℝ f x).le_of_opNorm_le d v).trans_eq (by ring)

end Harm
end
end Max.Hypotheses.PolyMax.Conditioned.Directional
