import Max.Hypotheses.PolyMax.Splitting.Planar.Shear.Derivatives
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # Removing one coefficient by an analytic shear

At a zero of order k, the (k−1)-st x derivative of the first component
has nonzero x derivative at the origin. Solve its zero equation for x
on the original chart. The new chart incorporates the resulting shift.
-/

namespace Max.Hypotheses.PolyMax.Shear

open Electrostatics Filter Topology Germ
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private theorem solve {F : ℝ × ℝ → ℝ} (an : AnalyticAt ℝ F 0)
    (zero : F 0 = 0) (ne : dx F 0 ≠ 0) :
    ∃ h : ℝ → ℝ, h 0 = 0 ∧ AnalyticAt ℝ h 0 ∧ ∀ᶠ y in 𝓝 (0:ℝ), F (h y,y) = 0 := by
  let S := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  let T := F ∘ S
  have a : AnalyticAt ℝ F (S 0) := by rwa [map_zero]
  have ct : ContDiffAt ℝ ⊤ T 0 := (a.comp (S.analyticAt _)).contDiffAt
  let D := fderiv ℝ T 0 ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have live : D 1 ≠ 0 := by
    have d : fderiv ℝ T 0 = fderiv ℝ F 0 ∘L S.toContinuousLinearMap := by
      simpa only [map_zero] using (a.differentiableAt.hasFDerivAt.comp 0 S.hasFDerivAt).fderiv
    unfold D
    rw [d]
    exact ne
  have ker : LinearMap.ker D.toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun t ht => ?_
    have hz : t • D 1 = 0 := by rw [← map_smul,smul_eq_mul,mul_one]; exact ht
    exact (smul_eq_zero.mp hz).resolve_right live
  have reg : D.IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective D ker (LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker))),rfl⟩
  let h := ct.implicitFunction WithTop.top_ne_zero reg
  exact ⟨h,ct.implicitFunction_apply_self _ _,(ct.contDiffAt_implicitFunction _ _).analyticAt,
    (ct.eventually_apply_implicitFunction WithTop.top_ne_zero reg).mono fun _ eq => eq.trans zero⟩

variable {E : Submodule ℝ Space} {a v : Space} {f H : Space → Space} {k : ℕ}

theorem Chart.leading (C : Chart E a v) (h : Principal f a H k) (an : AnalyticAt ℝ f a)
    (ne : ⟪v,H v⟫ ≠ 0) : (dx^[k]) (C.first f) 0 ≠ 0 := by
  have g : AnalyticAt ℝ f (C.point 0) := by rwa [C.point_zero]
  rw [C.dx_first C.analytic g,C.point_zero,diagonal h an,real_inner_smul_right]
  exact mul_ne_zero (by positivity) ne

theorem Chart.vanish (C : Chart E a v) (h : Principal f a H k) (an : AnalyticAt ℝ f a)
    (zero : f a = 0) {i : ℕ} (lt : i < k) :
    (dx^[i]) (C.first f) 0 = 0 ∧ (dx^[i]) (C.second f) 0 = 0 := by
  have g : AnalyticAt ℝ f (C.point 0) := by rwa [C.point_zero]
  have flat : iteratedFDeriv ℝ i f a = 0 :=
    by_contra fun nz => lt.not_ge (h.order_le_of_jet an zero nz)
  rw [C.dx_first C.analytic g,C.dx_second C.analytic g,C.point_zero,flat]
  simp

theorem exists_chart (b : Frame E v) (h : Principal f a H k) (an : AnalyticAt ℝ f a)
    (zero : f a = 0) (ne : ⟪v,H v⟫ ≠ 0) :
    ∃ C : Chart E a v, ∀ᶠ y in 𝓝 (0:ℝ), coef (C.first f) (k-1) y = 0 := by
  let raw : Chart E a v := ⟨b,fun _ => 0,rfl,analyticAt_const⟩
  have lt : k-1 < k := Nat.sub_lt h.pos Nat.one_pos
  have live : dx ((dx^[k-1]) (raw.first f)) 0 ≠ 0 := by
    rw [← Function.iterate_succ_apply' dx (k-1) (raw.first f),show (k-1).succ = k by omega]
    exact raw.leading h an ne
  obtain ⟨g,start,good,branch⟩ := solve (analytic_iterate_dx (raw.analytic_first an) (k-1))
    (raw.vanish h an zero lt).1 live
  let C : Chart E a v := ⟨b,g,start,good⟩
  refine ⟨C,?_⟩
  have tend : Tendsto (fun y : ℝ => C.point (0,y)) (𝓝 0) (𝓝 a) :=
    C.point_tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  filter_upwards [branch,good.eventually_analyticAt,tend.eventually an.eventually_analyticAt]
    with y eq gy atpoint
  have same : raw.point (g y,y) = C.point (0,y) := by simp [raw,C,Chart.point]
  have at_raw : AnalyticAt ℝ f (raw.point (g y,y)) := by rw [same]; exact atpoint
  rw [raw.dx_first (z := (g y,y)) analyticAt_const at_raw,same] at eq
  rw [coef,C.dx_first (z := (0,y)) gy atpoint,eq,zero_div]

end
end Max.Hypotheses.PolyMax.Shear
