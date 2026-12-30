import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # A Jacobian integral with one compactly supported row

Expand a three-dimensional determinant along its first row. The cofactor
vector has zero divergence by symmetry of the second derivatives. The
integral of each directional derivative of a compactly supported function
vanishes by integration by parts against the constant function one.
-/

namespace Max.Hypotheses.PolyMax.Index

open MeasureTheory

set_option autoImplicit false
noncomputable section

def directional (f : Space → ℝ) (u x : Space) := fderiv ℝ f x u

private theorem null_directional {f : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (u : Space) :
    Integrable (directional f u) ∧ ∫ x, directional f u x = 0 := by
  have cs : HasCompactSupport (directional f u) :=
    (hc.fderiv ℝ).comp_left (g := fun L : Space →L[ℝ] ℝ => L u) rfl
  have cont : Continuous (directional f u) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := cont.integrable_of_hasCompactSupport (μ := volume) cs
  refine ⟨h, ?_⟩
  have eq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1 : ℝ)) (g := f) (v := u) (by simp)
    (by simpa using! h)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
  simpa [directional] using eq

private theorem smooth_directional {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (u : Space) :
    ContDiff ℝ 1 (directional f u) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem commute {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (u v x : Space) :
    directional (directional f u) v x = directional (directional f v) u x := by
  have df := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have symm := hf.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)
  unfold directional
  simp only [fderiv_clm_apply df (differentiableAt_const _), fderiv_const_apply,
    add_apply, ContinuousLinearMap.comp_apply, zero_apply,
    map_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact symm v u

def minor (g h : Space → ℝ) (v w : Space) :=
  directional g v * directional h w - directional g w * directional h v

private theorem smooth_minor {g h : Space → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (v w : Space) : ContDiff ℝ 1 (minor g h v w) :=
  ((smooth_directional hg v).mul (smooth_directional hh w)).sub
    ((smooth_directional hg w).mul (smooth_directional hh v))

private theorem product {f g : Space → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (u x : Space) :
    directional (f * g) u x = directional f u x * g x + f x * directional g u x := by
  unfold directional
  rw [fderiv_mul (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
  simp
  ring

private theorem minor_deriv {g h : Space → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (u v w x : Space) :
    directional (minor g h v w) u x =
      directional (directional g v) u x * directional h w x +
        directional g v x * directional (directional h w) u x -
      (directional (directional g w) u x * directional h v x +
        directional g w x * directional (directional h v) u x) := by
  rw [← product (smooth_directional hg v) (smooth_directional hh w),
    ← product (smooth_directional hg w) (smooth_directional hh v)]
  have h₁ := ((smooth_directional hg v).mul (smooth_directional hh w)).differentiable one_ne_zero x
  have h₂ := ((smooth_directional hg w).mul (smooth_directional hh v)).differentiable one_ne_zero x
  exact congrArg (fun L : Space →L[ℝ] ℝ => L u) (fderiv_sub h₁ h₂)

private theorem piola {g h : Space → ℝ} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (u v w x : Space) :
    directional (minor g h v w) u x + directional (minor g h w u) v x +
      directional (minor g h u v) w x = 0 := by
  rw [minor_deriv hg hh, minor_deriv hg hh, minor_deriv hg hh,
    commute hg u v, commute hg v w, commute hg w u,
    commute hh u v, commute hh v w, commute hh w u]
  ring

/-- The Jacobian determinant in directions `u,v,w` with scalar rows `f,g,h`. -/
def triple (u v w : Space) (f g h : Space → ℝ) (x : Space) :=
  directional f u x * minor g h v w x + directional f v x * minor g h w u x +
    directional f w x * minor g h u v x

theorem null_triple {f g h : Space → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (u v w : Space) :
    Integrable (triple u v w f g h) ∧ ∫ x, triple u v w f g h x = 0 := by
  have eq : triple u v w f g h = directional (f * minor g h v w) u +
      directional (f * minor g h w u) v + directional (f * minor g h u v) w := by
    ext x
    simp only [triple, Pi.add_apply, product hf (smooth_minor hg hh _ _)]
    linear_combination -f x * piola hg hh u v w x
  have first := null_directional (f := f * minor g h v w) (hf.mul (smooth_minor hg hh v w)) hc.mul_right u
  have second := null_directional (f := f * minor g h w u) (hf.mul (smooth_minor hg hh w u)) hc.mul_right v
  have third := null_directional (f := f * minor g h u v) (hf.mul (smooth_minor hg hh u v)) hc.mul_right w
  rw [eq]
  refine ⟨(first.1.add second.1).add third.1, ?_⟩
  rw [integral_add' (first.1.add second.1) third.1, integral_add' first.1 second.1,
    first.2, second.2, third.2, add_zero, add_zero]

private theorem directional_sub {f g : Space → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (u x : Space) :
    directional (f - g) u x = directional f u x - directional g u x :=
  congrArg (fun L : Space →L[ℝ] ℝ => L u)
    (fderiv_sub (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x))

/-- Changing the scalar rows on compact sets preserves the integral of the
Jacobian. Rotate each changed row into the first position. -/
theorem triple_invariant {a b c f g h : Space → ℝ} (u v w : Space)
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hc : ContDiff ℝ 2 c)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (ca : HasCompactSupport (a - f)) (cb : HasCompactSupport (b - g))
    (cc : HasCompactSupport (c - h)) (hi : Integrable (triple u v w f g h)) :
    Integrable (triple u v w a b c) ∧
      ∫ x, triple u v w a b c x = ∫ x, triple u v w f g h x := by
  have eq : triple u v w a b c = triple u v w f g h + triple u v w (a-f) b c +
      triple u v w (b-g) c f + triple u v w (c-h) f g := by
    ext x
    simp only [triple, minor, Pi.add_apply, Pi.mul_apply, Pi.sub_apply,
      directional_sub ha hf, directional_sub hb hg, directional_sub hc hh]
    ring
  have first := null_triple (f := a - f) ((ha.sub hf).of_le (by norm_num)) ca hb hc u v w
  have second := null_triple (f := b - g) ((hb.sub hg).of_le (by norm_num)) cb hc hf u v w
  have third := null_triple (f := c - h) ((hc.sub hh).of_le (by norm_num)) cc hf hg u v w
  rw [eq]
  refine ⟨((hi.add first.1).add second.1).add third.1, ?_⟩
  rw [integral_add' ((hi.add first.1).add second.1) third.1,
    integral_add' (hi.add first.1) second.1, integral_add' hi first.1,
    first.2, second.2, third.2, add_zero, add_zero, add_zero]

end
end Max.Hypotheses.PolyMax.Index
