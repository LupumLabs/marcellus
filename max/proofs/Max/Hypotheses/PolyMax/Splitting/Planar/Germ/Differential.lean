import Max.Hypotheses.PolyMax.Splitting.Planar.Germ.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp

/-! # Relations between the two Taylor expansions

Commuting the two partial derivatives determines the orders of
the first component's low coefficients from the second component.
The shear deletes one coefficient and isolation guarantees another.
-/

namespace Max.Hypotheses.PolyMax.Germ

open Filter Topology

set_option autoImplicit false
noncomputable section

variable {F B : ℝ × ℝ → ℝ} {k K : ℕ}

@[simp] theorem coef_zero (F : ℝ × ℝ → ℝ) (y : ℝ) : coef F 0 y = F (0,y) := by
  simp [coef]

theorem analytic_coef (h : AnalyticAt ℝ F 0) (i : ℕ) : AnalyticAt ℝ (coef F i) 0 := by
  let j := ContinuousLinearMap.inr ℝ ℝ ℝ
  have a : AnalyticAt ℝ ((dx^[i]) F) (j 0) := by
    rw [map_zero]; exact analytic_iterate_dx h i
  exact (a.comp (j.analyticAt 0)).div analyticAt_const
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private theorem commute {z : ℝ × ℝ} (h : AnalyticAt ℝ F z) : dy (dx F) z = dx (dy F) z := by
  have d (u : ℝ × ℝ) :=
    ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp z
      h.fderiv.differentiableAt.hasFDerivAt).fderiv
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ × ℝ)) ∘ fderiv ℝ F) z (0,1) =
    fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)) ∘ fderiv ℝ F) z (1,0)
  rw [d,d]
  exact h.contDiffAt.isSymmSndFDerivAt_of_omega.eq (0,1) (1,0)

private theorem Prepared.cross_iterate (h : Prepared F B k K) (i : ℕ) :
    dy ((dx^[i]) F) =ᶠ[𝓝 0] (dx^[i+1]) B := by
  induction i with
  | zero => exact h.cross
  | succ i ih =>
    filter_upwards [(analytic_iterate_dx h.first i).eventually_analyticAt,ih.eventuallyEq_nhds]
      with z hz eq
    rw [Function.iterate_succ_apply' dx i F,commute hz,Function.iterate_succ_apply' dx (i+1) B]
    exact DFunLike.congr_fun eq.fderiv_eq (1,0)

/-- Mixed partials, expressed solely in the coefficient functions. -/
theorem Prepared.deriv_coef (h : Prepared F B k K) (i : ℕ) :
    deriv (coef F i) =ᶠ[𝓝 0] fun y => (i+1 : ℝ) * coef B (i+1) y := by
  have lim : Tendsto (fun y : ℝ => ((0 : ℝ),y)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [lim.eventually (h.cross_iterate i),
    lim.eventually (analytic_iterate_dx h.first i).eventually_analyticAt] with y eq an
  have curve : HasDerivAt (fun t : ℝ => ((0 : ℝ),t)) (0,1) y :=
    (hasDerivAt_const y (0 : ℝ)).prodMk (hasDerivAt_id' y)
  have de : HasDerivAt (coef F i) (dy ((dx^[i]) F) (0,y) / i.factorial) y :=
    (an.differentiableAt.hasFDerivAt.comp_hasDerivAt y curve).div_const _
  rw [de.deriv,eq,coef,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

theorem Prepared.gap (h : Prepared F B k K) : ∀ᶠ y in 𝓝 0, coef B k y = 0 := by
  have ne : (k : ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have deriv := (show coef F (k-1) =ᶠ[𝓝 0] fun _ => (0:ℝ) from h.missing).deriv
  filter_upwards [deriv,h.deriv_coef (k-1)] with y zero eq
  rw [zero,deriv_const',Nat.sub_add_cancel h.pos,← Nat.cast_add_one,Nat.sub_add_cancel h.pos] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left ne

/-- A low coefficient of the first component has exactly one higher
order than its partner, including infinite order. -/
theorem Prepared.order (h : Prepared F B k K) {i : ℕ} (hi : i < k) :
    analyticOrderAt (coef F i) 0 = analyticOrderAt (coef B (i+1)) 0 + 1 := by
  have aux := (analytic_coef h.first i).analyticOrderAt_deriv_add_one
  simp only [(h.vanish i hi).1,sub_zero] at aux
  rw [← aux,analyticOrderAt_congr (h.deriv_coef i)]
  have ne : (i+1 : ℝ) ≠ 0 := by positivity
  change analyticOrderAt ((fun _ => (i+1 : ℝ)) * coef B (i+1)) 0 + 1 = _
  rw [analyticOrderAt_mul (analyticAt_const (v := (i+1 : ℝ))) (analytic_coef h.second (i+1)),
    analyticAt_const.analyticOrderAt_eq_zero.mpr ne,zero_add]

theorem Prepared.some_finite (h : Prepared F B k K) :
    ∃ i < 2, analyticOrderAt (coef B i) 0 ≠ ⊤ := by
  by_contra! all
  have f := h.order h.pos
  rw [all 1 (by decide),top_add] at f
  have iso : ∀ᶠ y in 𝓝 (0 : ℝ), y = 0 := by
    filter_upwards [h.iso,analyticOrderAt_eq_top.mp f,
      analyticOrderAt_eq_top.mp (all 0 (by decide))] with y iso zeroF zeroB
    exact iso (by simpa using zeroF) (by simpa using zeroB)
  have near : ∀ᶠ y in 𝓝[≠] (0:ℝ), y ≠ 0 := self_mem_nhdsWithin
  obtain ⟨y,ne,eq⟩ := (near.and (iso.filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0))).exists
  exact ne eq

end
end Max.Hypotheses.PolyMax.Germ
