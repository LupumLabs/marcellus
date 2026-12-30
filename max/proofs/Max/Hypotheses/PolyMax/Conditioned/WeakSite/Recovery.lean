import Max.Hypotheses.PolyMax.Conditioned.WeakSite.Kernel

/-! # Recovering one position with the other sources fixed -/

namespace Max.Hypotheses.PolyMax.Conditioned.WeakSite

open Electrostatics Finset Function Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {a x : Space}

/-- The field required of site i to cancel the other sites. -/
def target (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) : Space :=
  -∑ j ∈ univ.erase i, source (q j) (x - p j)

theorem split (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (a x : Space) :
    field (update p i a) q x = source (q i) (x-a) - target p q i x := by
  have h (j) (hj : j ∈ univ.erase i) :
      source (q j) (x - update p i a j) = source (q j) (x - p j) := by
    rw [update_of_ne (mem_erase.mp hj).1]
  have eq : field (update p i a) q x = ∑ j, source (q j) (x - update p i a j) := by
    simp only [field, weight, source, dist_eq_norm]
  rw [eq, ← sum_erase_add _ _ (mem_univ i), sum_congr rfl h, update_self, target,
    sub_neg_eq_add, add_comm]

/-- The position site i must occupy for x to be an equilibrium. -/
def recover (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) : Space :=
  x - inverse (q i) (target p q i x)

theorem measurable_recover (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) :
    Measurable (recover p q i) := by
  unfold recover inverse target source
  fun_prop

theorem recover_eq (hi : q i ≠ 0) (root : Equilibrium (update p i a) q x) :
    recover p q i x = a := by
  have ne := root.1 i
  rw [update_self] at ne
  have e := root.2
  rw [split, sub_eq_zero] at e
  rw [recover, ← e, inverse_source hi (sub_ne_zero.mpr ne), sub_sub_cancel]

/-- Holding the recovered site fixed gives the physical Jacobian.
Letting it vary instead gives the constant zero field. -/
theorem recover_deriv (hi : q i ≠ 0) (root : Equilibrium (update p i a) q x) :
    DifferentiableAt ℝ (recover p q i) x ∧
    ∀ v, jacobian (update p i a) q x v =
      derivative (q i) (x-a) (fderiv ℝ (recover p q i) x v) := by
  have ne := root.1 i
  rw [update_self] at ne
  have e := root.2
  rw [split, sub_eq_zero] at e
  have nz : target p q i x ≠ 0 := by
    rw [← e, ← norm_ne_zero_iff, norm_source _ (sub_ne_zero.mpr ne)]
    exact div_ne_zero (abs_ne_zero.mpr hi) (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne)))
  have ds := hasFDerivAt_source (q i) (sub_ne_zero.mpr ne)
  have dx := hasFDerivAt_id (𝕜 := ℝ) x
  have dt := (ds.comp x (dx.sub_const a)).sub
    (hasStrictFDerivAt_field (q := q) root.1).hasFDerivAt
  have eq : (source (q i) ∘ fun y => id y - a) - field (update p i a) q = target p q i := by
    funext y
    simp only [Pi.sub_apply, comp_apply, id_eq, split, sub_sub_cancel]
  rw [eq] at dt
  have dr : DifferentiableAt ℝ (recover p q i) x := by
    have diff := dt.differentiableAt
    have pos := norm_pos_iff.mpr nz
    have h : DifferentiableAt ℝ (fun y => |q i| / ‖target p q i y‖) x := by
      simp only [div_eq_mul_inv]
      exact ((diff.norm ℝ nz).inv pos.ne').const_mul |q i|
    have r := h.sqrt (div_ne_zero (abs_ne_zero.mpr hi) pos.ne')
    unfold recover inverse
    simp only [div_eq_mul_inv] at r ⊢
    exact differentiableAt_id.sub (((r.pow 3).mul_const (q i)⁻¹).smul diff)
  refine ⟨dr, fun v => ?_⟩
  have src : HasFDerivAt (source (q i)) (derivative (q i) (x-a))
      (id x - recover p q i x) := by rw [recover_eq hi root]; exact ds
  have d := src.comp x (dx.sub dr.hasFDerivAt)
  have same : target p q i =ᶠ[𝓝 x] source (q i) ∘ (id - recover p q i) := by
    filter_upwards [dt.continuousAt.eventually_ne nz] with y hy
    simp only [comp_apply, Pi.sub_apply, id_eq, recover, sub_sub_cancel, source_inverse hi hy]
  have ident := congrArg (fun T : Space →L[ℝ] Space => T v)
    (dt.unique (d.congr_of_eventuallyEq same))
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_sub] at ident
  exact sub_right_inj.mp ident

end
end Max.Hypotheses.PolyMax.Conditioned.WeakSite
