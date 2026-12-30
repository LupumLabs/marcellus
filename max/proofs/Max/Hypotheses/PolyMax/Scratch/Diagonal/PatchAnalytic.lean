import Max.Hypotheses.PolyMax.Scratch.Diagonal.Barrier

/-! # Real analyticity of the cleared physical kernel

The variable observation ranges over three-space minus the finitely
many sites. This domain is connected. All radius sums against a fixed
physical column are positive there. This supplies a continuation
principle for local linear relations without introducing signed radii.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.PatchAnalytic

open Finset Coordinates Filter Topology
set_option autoImplicit false
noncomputable section

theorem radius {a x : Space} (ne : x ≠ a) :
    AnalyticAt ℝ (fun z => ‖z-a‖) x := by
  have pos : 0 < ‖x-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have sqr : AnalyticAt ℝ (fun z => ‖z-a‖^2) x := by
    simp only [EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply]
    exact analyticAt_fun_sum univ fun i _ =>
      (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).analyticAt x).fun_sub
        analyticAt_const).fun_pow 2
  have log : AnalyticAt ℝ (fun z => Real.log (‖z-a‖^2)) x :=
    (analyticAt_id.log (pow_pos pos 2)).comp (f := fun z : Space => ‖z-a‖^2) sqr
  refine (log.fun_mul (analyticAt_const (v := (1/2:ℝ)))).rexp'.congr ?_
  have h : ∀ᶠ z in 𝓝 x, 0 < ‖z-a‖ :=
    (continuousAt_id.sub continuousAt_const).norm.eventually (lt_mem_nhds pos)
  filter_upwards [h] with z hz
  rw [Real.log_pow]
  push_cast
  rw [mul_assoc,show (2:ℝ) * (Real.log ‖z-a‖ * (1/2)) = Real.log ‖z-a‖ by ring,
    Real.exp_log hz]

theorem atom {a x y : Space} (hx : x ≠ a) (hy : y ≠ a) (i j : Index) :
    AnalyticAt ℝ (fun z => entry Secant.slope (z-a) (y-a) i j) x := by
  have h := radius hx
  have f := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have g := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have m : AnalyticAt ℝ (fun z => Secant.mean ‖z-a‖ ‖y-a‖) x := by
    unfold Secant.mean
    exact ((analyticAt_const.fun_div (h.fun_pow 3) (by positivity)).fun_add
      analyticAt_const).fun_div analyticAt_const (by norm_num)
  have c : AnalyticAt ℝ (fun z => Secant.slope ‖z-a‖ ‖y-a‖) x := by
    unfold Secant.slope
    exact (((h.fun_pow 2).fun_add (h.fun_mul analyticAt_const)).fun_add analyticAt_const).fun_div
      (((analyticAt_const.fun_mul (h.fun_add analyticAt_const)).fun_mul
        (h.fun_pow 3)).fun_mul analyticAt_const) (by positivity)
  have d (k : Index) : AnalyticAt ℝ (fun z => (z-a+(y-a)) k) x :=
    (((EuclideanSpace.proj k : Space →L[ℝ] ℝ).analyticAt x).fun_sub
      analyticAt_const).fun_add analyticAt_const
  exact (analyticAt_const.fun_mul m).fun_sub (c.fun_mul ((d i).fun_mul (d j)))

variable {I : Type*} [Fintype I] {p : I → Space}

def full (p : I → Space) (q : I → ℝ) (x y : Space) :=
  Partial.weight p univ x y * (assemble p q (fun _ => Secant.slope) x y).det

theorem physical (q : I → ℝ) (x y : Roots.Domain p) :
    full p q x.val y.val = Barrier.joint p q x y := by
  rw [full,true_det]
  rfl

theorem analytic (q : I → ℝ) (y : Roots.Domain p) {x : Space} (hx : ∀ i, x ≠ p i) :
    AnalyticAt ℝ (fun z => full p q z y.val) x := by
  have h (i j : Index) :
      AnalyticAt ℝ (fun z => assemble p q (fun _ => Secant.slope) z y.val i j) x :=
    analyticAt_fun_sum univ fun k _ =>
      analyticAt_const.fun_mul (atom (hx k) (y.property k) i j)
  have weight : AnalyticAt ℝ (fun z => Partial.weight p univ z y.val) x :=
    analyticAt_fun_prod univ fun k _ => (radius (hx k)).fun_add analyticAt_const
  refine weight.fun_mul ?_
  simp only [Matrix.det_fin_three]
  fun_prop

theorem connected (p : I → Space) : IsConnected (Set.range p)ᶜ := by
  apply (Set.finite_range p).countable.isConnected_compl_of_one_lt_rank
  rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
  norm_num

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.PatchAnalytic
