import Navier.FreeSurfaceResponse.CatalogueObservation.Pointwise
import Navier.Semantics.FreeSurfaceHorizontalRealization

/-! Positive normalized full-torus means. The lower normal bound follows by
integrating a proved supporting line; the error bound uses the positivity of
the mean-square functional. These are deterministic finite-acquisition facts. -/

namespace Navier.FreeSurfaceResponse.CatalogueObservation

open MeasureTheory
open Navier.Semantics.FreeSurfaceHorizontalRealization

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private theorem inner_continuous {f : Horizontal → ℝ} (hf : Continuous f) :
    Continuous (fun u : ℝ => period⁻¹ * ∫ v in (0 : ℝ)..period, f ![u, v]) := by
  apply Continuous.const_mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hf.comp (by fun_prop)

theorem mean_mono {f g : Horizontal → ℝ} (hf : Continuous f) (hg : Continuous g)
    (pointwise : ∀ x, f x ≤ g x) : patchMean f ≤ patchMean g := by
  unfold patchMean
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr period_pos.le)
  apply intervalIntegral.integral_mono_on period_pos.le
    ((inner_continuous hf).intervalIntegrable _ _) ((inner_continuous hg).intervalIntegrable _ _)
  intro u _
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr period_pos.le)
  apply intervalIntegral.integral_mono_on period_pos.le
    ((hf.comp (by fun_prop : Continuous (fun v : ℝ => ![u,v]))).intervalIntegrable _ _)
    ((hg.comp (by fun_prop : Continuous (fun v : ℝ => ![u,v]))).intervalIntegrable _ _)
  intro v _
  exact pointwise _

theorem mean_nonnegative {f : Horizontal → ℝ} (hf : Continuous f) (nonnegative : ∀ x, 0 ≤ f x) :
    0 ≤ patchMean f := by
  simpa only [patchMean_const] using mean_mono continuous_const hf nonnegative

theorem mean_affine {f : Horizontal → ℝ} (hf : Continuous f) (a b : ℝ) :
    patchMean (fun x => a * f x + b) = a * patchMean f + b := by
  change patchMean (a • f + fun _ => b) = _
  rw [patchMean_add (f := a • f) (g := fun _ => b) (hf.const_smul a) continuous_const,
    patchMean_smul, patchMean_const]

theorem mean_sub {f g : Horizontal → ℝ} (hf : Continuous f) (hg : Continuous g) :
    patchMean (fun x => f x - g x) = patchMean f - patchMean g := by
  have representation : (fun x => f x - g x) = f + (-1 : ℝ) • g := by
    funext x
    simp [sub_eq_add_neg]
  rw [representation, patchMean_add (f := f) (g := (-1 : ℝ) • g) hf (hg.const_smul (-1 : ℝ)), patchMean_smul]
  ring

theorem mean_centered_square {f : Horizontal → ℝ} (hf : Continuous f) (c : ℝ) :
    patchMean (fun x => (f x - c) ^ 2) = patchMean (fun x => f x ^ 2) - 2 * c * patchMean f + c ^ 2 := by
  have representation : (fun x => (f x - c) ^ 2) =
      ((fun x => f x ^ 2) + (-2 * c) • f) + (fun _ => c ^ 2) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [representation,
    patchMean_add (f := (fun x => f x ^ 2) + (-2 * c) • f) (g := fun _ => c ^ 2)
      ((hf.pow 2).add (hf.const_smul (-2 * c))) continuous_const,
    patchMean_add (f := fun x => f x ^ 2) (g := (-2 * c) • f) (hf.pow 2) (hf.const_smul (-2 * c)),
    patchMean_smul, patchMean_const]
  ring

theorem mean_square_ge {f : Horizontal → ℝ} (hf : Continuous f) :
    patchMean f ^ 2 ≤ patchMean (fun x => f x ^ 2) := by
  have nonnegative := mean_nonnegative ((hf.sub continuous_const).pow 2)
    (fun x => sq_nonneg (f x - patchMean f))
  rw [mean_centered_square hf] at nonnegative
  nlinarith

theorem abs_mean_le_root_square {f : Horizontal → ℝ} (hf : Continuous f) :
    |patchMean f| ≤ Real.sqrt (patchMean (fun x => f x ^ 2)) := by
  have nonnegative := mean_nonnegative (hf.pow 2) (fun x => sq_nonneg (f x))
  apply abs_le_of_sq_le_sq
  · rw [Real.sq_sqrt nonnegative]
    exact mean_square_ge hf
  · exact Real.sqrt_nonneg _

theorem mean_invRoot_lower {t : Horizontal → ℝ} (ht : Continuous t) (nonnegative : ∀ x, 0 ≤ t x) :
    invRoot (patchMean t) ≤ patchMean (fun x => invRoot (t x)) := by
  let v := patchMean t
  let d := 2 * Real.sqrt (1 + v) ^ 3
  have vNonnegative : 0 ≤ v := mean_nonnegative ht nonnegative
  have normalContinuous : Continuous (fun x => invRoot (t x)) := by
    unfold invRoot
    apply Continuous.inv₀
    · exact Real.continuous_sqrt.comp (continuous_const.add ht)
    · intro x
      exact (Real.sqrt_pos.2 (by linarith [nonnegative x])).ne'
  have supportContinuous : Continuous (fun x => invRoot v - (t x - v) / d) := by fun_prop
  have supportMean : patchMean (fun x => invRoot v - (t x - v) / d) = invRoot v := by
    have representation : (fun x => invRoot v - (t x - v) / d) =
        fun x => (-d⁻¹) * t x + (invRoot v + v / d) := by
      funext x
      ring
    rw [representation, mean_affine ht]
    dsimp only [v]
    ring
  have compared := mean_mono supportContinuous normalContinuous
    (fun x => invRoot_support (t x) v (nonnegative x) vNonnegative)
  simpa only [supportMean] using compared

theorem mean_normal_bounds {x y : Horizontal → ℝ} (hx : Continuous x) (hy : Continuous y) :
    invRoot (patchMean (fun p => x p ^ 2 + y p ^ 2)) ≤
        patchMean (fun p => normalZ (x p) (y p)) ∧
      patchMean (fun p => normalZ (x p) (y p)) ≤ 1 := by
  refine ⟨mean_invRoot_lower ((hx.pow 2).add (hy.pow 2)) (fun p => by positivity), ?_⟩
  have bound := mean_mono (continuous_normalZ_comp hx hy) continuous_const
    (fun p => (normalZ_range (x p) (y p)).2)
  simpa only [patchMean_const] using bound

theorem mean_normal_nonnegative {x y : Horizontal → ℝ} (hx : Continuous x) (hy : Continuous y) :
    0 ≤ patchMean (fun p => normalZ (x p) (y p)) :=
  mean_nonnegative (continuous_normalZ_comp hx hy) (fun p => (normalZ_range (x p) (y p)).1.le)

/-- Full normalized torus error bound for the scalar vertical normal mean.
The omitted slope mean-square remains an explicit, matching acquisition. -/
theorem mean_normal_difference {x y u v : Horizontal → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hu : Continuous u) (hv : Continuous v) :
    |patchMean (fun p => normalZ (x p) (y p)) - patchMean (fun p => normalZ (u p) (v p))| ≤
      min 1 (Real.sqrt (patchMean (fun p => (x p - u p) ^ 2 + (y p - v p) ^ 2))) := by
  have hn := continuous_normalZ_comp hx hy
  have hm := continuous_normalZ_comp hu hv
  have hdiff := hn.sub hm
  apply le_min
  · have firstRange := mean_normal_bounds hx hy
    have secondRange := mean_normal_bounds hu hv
    have firstNonnegative := mean_normal_nonnegative hx hy
    have secondNonnegative := mean_normal_nonnegative hu hv
    apply abs_le.mpr
    constructor <;> linarith
  · rw [← mean_sub hn hm]
    apply (abs_mean_le_root_square hdiff).trans
    apply Real.sqrt_le_sqrt
    exact mean_mono (hdiff.pow 2) (((hx.sub hu).pow 2).add ((hy.sub hv).pow 2))
      (fun p => normalZ_difference_square (x p) (y p) (u p) (v p))

end
end Navier.FreeSurfaceResponse.CatalogueObservation
