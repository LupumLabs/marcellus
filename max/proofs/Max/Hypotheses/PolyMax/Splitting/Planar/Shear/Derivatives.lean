import Max.Hypotheses.PolyMax.Splitting.Planar.Shear.Field
import Max.Hypotheses.PolyMax.Splitting.Planar.Shear.Direction

/-! # Derivatives in the translated and transverse directions

The two scalar tests are the components of the pullback of the field
as a one-form. Symmetry of its spatial derivative gives the mixed
derivative identity. The iterated x derivatives are ordinary spatial
jets applied repeatedly to the common direction.
-/

namespace Max.Hypotheses.PolyMax.Shear.Chart

open Electrostatics Filter Topology Energy.RootTest Germ
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {E : Submodule ℝ Space} {a v : Space} {f : Space → Space} {z : ℝ × ℝ}
  {u : ℝ → Space} (C : Chart E a v)

private def test (u : ℝ → Space) (f : Space → Space) (z : ℝ × ℝ) :=
  ⟪u z.2,f (C.point z)⟫

private theorem test_an (good : AnalyticAt ℝ C.h z.2) (hu : AnalyticAt ℝ u z.2)
    (an : AnalyticAt ℝ f (C.point z)) : AnalyticAt ℝ (C.test u f) z :=
  ((hu.comp analyticAt_snd).contDiffAt.inner ℝ
    (an.comp (C.point_analytic good)).contDiffAt).analyticAt

theorem analytic_first (an : AnalyticAt ℝ f a) : AnalyticAt ℝ (C.first f) 0 :=
  C.test_an (z := 0) C.analytic (analyticAt_const (v := v)) (by rwa [point_zero])

theorem analytic_second (an : AnalyticAt ℝ f a) : AnalyticAt ℝ (C.second f) 0 :=
  C.test_an (z := 0) C.analytic (C.tangent_analytic C.analytic) (by rwa [point_zero])

private theorem dx_test (good : AnalyticAt ℝ C.h z.2) (hu : AnalyticAt ℝ u z.2)
    (an : AnalyticAt ℝ f (C.point z)) :
    dx (C.test u f) z = C.test u (direction f v) z := by
  let path (t : ℝ) : ℝ × ℝ := (z.1+t,z.2)
  have dp : HasDerivAt path (1,0) 0 :=
    ((hasDerivAt_id' _).const_add z.1).prodMk (hasDerivAt_const _ z.2)
  have start : path 0 = z := by simp [path]
  have lhs := (show AnalyticAt ℝ (C.test u f) (path 0) by rw [start]; exact C.test_an good hu an)
    |>.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 dp
  rw [start] at lhs
  have d : HasDerivAt (C.point ∘ path) v 0 := by
    simpa only [Function.comp_def,path,point_add,one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (C.point z))
  have g : AnalyticAt ℝ f ((C.point ∘ path) 0) := by simpa only [Function.comp_apply,start]
  have rhs := (hasDerivAt_const (0:ℝ) (u z.2)).inner ℝ
    (g.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d)
  simp only [Function.comp_apply,start,inner_zero_left,add_zero] at rhs
  exact lhs.unique rhs

private theorem dy_first (good : AnalyticAt ℝ C.h z.2) (an : AnalyticAt ℝ f (C.point z)) :
    dy (C.first f) z = ⟪v,fderiv ℝ f (C.point z) (C.tangent z.2)⟫ := by
  let path (t : ℝ) : ℝ × ℝ := (z.1,t)
  have dp : HasDerivAt path (0,1) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
  have lhs := (C.test_an good (analyticAt_const (v := v)) an).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt _ dp
  have d : HasDerivAt (C.point ∘ path) (C.tangent z.2) z.2 := by
    simpa only [Function.comp_def,path,point,tangent,one_smul,add_comm C.w] using!
      ((((good.differentiableAt.hasDerivAt.const_add z.1).smul_const v).const_add a).add
        ((hasDerivAt_id' z.2).smul_const C.w))
  have rhs := (hasDerivAt_const z.2 v).inner ℝ
    (an.differentiableAt.hasFDerivAt.comp_hasDerivAt z.2 d)
  simp only [inner_zero_left,add_zero] at rhs
  exact lhs.unique rhs

theorem cross {n : ℕ} {p : Fin n → Space} (off : ∀ i, a ≠ p i) (q : Fin n → ℝ) :
    ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), dy (C.first (field p q)) z = dx (C.second (field p q)) z := by
  have near : ∀ᶠ y in 𝓝 a, ∀ i, y ≠ p i := eventually_all.mpr fun i => eventually_ne_nhds (off i)
  filter_upwards [C.point_tendsto.eventually near,
    (continuous_snd.tendsto (0 : ℝ × ℝ)).eventually C.analytic.eventually_analyticAt] with z hz good
  have an := analyticAt_field hz q
  rw [C.dy_first good an]
  exact (symmetric_fderiv_field hz q v (C.tangent z.2)).symm.trans
    ((real_inner_comm _ _).trans (C.dx_test good (C.tangent_analytic good) an).symm)

private theorem iterate_test (good : AnalyticAt ℝ C.h z.2) (hu : AnalyticAt ℝ u z.2)
    (an : AnalyticAt ℝ f (C.point z)) (i : ℕ) :
    (dx^[i]) (C.test u f) z =
      ⟪u z.2,iteratedFDeriv ℝ i f (C.point z) (fun _ => v)⟫ := by
  induction i generalizing f z with
  | zero => simp [test]
  | succ i ih =>
    have df : AnalyticAt ℝ (direction f v) (C.point z) :=
      ((ContinuousLinearMap.apply ℝ Space v).analyticAt _).comp an.fderiv
    have eq : dx (C.test u f) =ᶠ[𝓝 z] C.test u (direction f v) := by
      filter_upwards [(C.point_analytic good).continuousAt.tendsto.eventually an.eventually_analyticAt,
        (continuous_snd.tendsto z).eventually good.eventually_analyticAt,
        (continuous_snd.tendsto z).eventually hu.eventually_analyticAt] with x hx g b
      exact C.dx_test g b hx
    have eq' : ∀ n : ℕ, (dx^[n]) (dx (C.test u f)) =ᶠ[𝓝 z]
        (dx^[n]) (C.test u (direction f v)) := by
      intro n
      induction n with
      | zero => exact eq
      | succ n hn =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
        filter_upwards [hn.eventuallyEq_nhds] with x he
        exact DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) _
    rw [Function.iterate_succ_apply,(eq' i).eq_of_nhds,ih good hu df]
    rw [direction,ContinuousLinearMap.iteratedFDeriv_comp_left _ an.fderiv.contDiffAt
      (i := i) le_rfl,iteratedFDeriv_succ_apply_right]
    rfl

theorem dx_first (good : AnalyticAt ℝ C.h z.2) (an : AnalyticAt ℝ f (C.point z)) (i : ℕ) :
    (dx^[i]) (C.first f) z = ⟪v,iteratedFDeriv ℝ i f (C.point z) (fun _ => v)⟫ :=
  C.iterate_test good (analyticAt_const (v := v)) an i

theorem dx_second (good : AnalyticAt ℝ C.h z.2) (an : AnalyticAt ℝ f (C.point z)) (i : ℕ) :
    (dx^[i]) (C.second f) z =
      ⟪C.tangent z.2,iteratedFDeriv ℝ i f (C.point z) (fun _ => v)⟫ :=
  C.iterate_test good (C.tangent_analytic good) an i

end
end Max.Hypotheses.PolyMax.Shear.Chart
