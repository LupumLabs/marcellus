import Max.Hypotheses.PolyMax.Annulus.Dominant.Background

/-! # Reconstructing the displacement from a weak site

At a fixed point, the field of the weak site is precisely the target field.
Control the derivative of the inverse by differentiating this identity.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Dominant

open Electrostatics Finset Metric Conditioned.WeakSite Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {o i : Fin n} {M : ℝ} {x : Space}

/-- Displacement from the weak site that would cancel the background at x. -/
def step (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) : Space :=
  inverse (q i) (target p q i x)

theorem split_field (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) :
    field p q x = source (q i) (x - p i) - target p q i x := by
  simpa only [Function.update_eq_self] using Conditioned.WeakSite.split p q i (p i) x

private theorem upper (b : ℝ) {z : Space} (hz : z ≠ 0) (v : Space) :
    ‖derivative b z v‖ ≤ 4 * (|b| / ‖z‖^3 * ‖v‖) := by
  simpa [jacobian_apply, Conditioned.slope, derivative_apply] using
    jacobian_bound (p := fun _ : Fin 1 => (0 : Space)) (fun _ => b) (x := z) (fun _ => hz) v

private theorem target_bound (large : 4 ≤ M) (size : (n:ℝ) ≤ M)
    (leading : ∀ j, |q j| ≤ |q o|) (sep : ∀ j, j ≠ i → 1/M < dist x (p j)) :
    ∃ D : Space →L[ℝ] Space, HasFDerivAt (target p q i) D x ∧
      ∀ v, ‖D v‖ ≤ M^5 * |q o| * ‖v‖ := by
  have hm : 0 < M := by linarith
  have far (j) (hj : j ∈ univ.erase i) := sep j (mem_erase.mp hj).1
  have nz (j) (hj : j ∈ univ.erase i) : x - p j ≠ 0 :=
    sub_ne_zero.mpr (dist_pos.mp <| lt_trans (by positivity) (far j hj))
  let D := fun j => derivative (q j) (x - p j)
  have d (j) (hj : j ∈ univ.erase i) :
      HasFDerivAt (fun z => source (q j) (z - p j)) (D j) x := by
    exact (hasFDerivAt_source (q j) (nz j hj)).comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (p j))
  refine ⟨_, (HasFDerivAt.fun_sum d).neg, fun v => ?_⟩
  rw [neg_apply, norm_neg, _root_.sum_apply]
  have b (j) (hj : j ∈ univ.erase i) : ‖D j v‖ ≤ 4 * (|q o| / (1/M)^3 * ‖v‖) := by
    apply (upper _ (nz j hj) _).trans
    rw [← dist_eq_norm]
    have hdist := far j hj
    have hq := leading j
    gcongr 4 * (?_ / ?_^3 * _)
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum b).trans
  rw [sum_const, nsmul_eq_mul]
  have card : ((univ.erase i).card : ℝ) ≤ M :=
    le_trans (by exact_mod_cast (card_le_univ (univ.erase i)).trans_eq (Fintype.card_fin n)) size
  calc
    _ ≤ M * (M * (|q o| / (1/M)^3 * ‖v‖)) := by gcongr
    _ = _ := by field_simp

namespace Background

variable {r : ℝ} (h : Background p q o i M r)

include h

theorem target_ne (hx : x ∈ closedBall (p i) r) :
    target p q i x ≠ 0 :=
  norm_pos_iff.mp <| lt_of_lt_of_le (div_pos (abs_pos.mpr h.active) (pow_pos h.pos 4))
    (h.target_lower hx)

theorem target_deriv (hx : x ∈ closedBall (p i) r) :
    ∃ D : Space →L[ℝ] Space, HasFDerivAt (target p q i) D x ∧
      ∀ v, ‖D v‖ ≤ M^5 * |q o| * ‖v‖ :=
  target_bound h.large h.size h.leading (h.separated hx)

theorem step_source (nz : q i ≠ 0) (hx : x ∈ closedBall (p i) r) :
    source (q i) (step p q i x) = target p q i x :=
  source_inverse nz (h.target_ne hx)

theorem step_ne (nz : q i ≠ 0) (hx : x ∈ closedBall (p i) r) :
    step p q i x ≠ 0 := by
  intro e
  have a := h.step_source nz hx
  rw [e, source, smul_zero] at a
  exact h.target_ne hx a.symm

theorem step_small (nz : q i ≠ 0) (hx : x ∈ closedBall (p i) r) :
    ‖step p q i x‖ ≤ 1 / M^10 := by
  have hm := h.pos
  have ho := abs_pos.mpr h.active
  have hs := norm_pos_iff.mpr (h.step_ne nz hx)
  have a := h.target_lower hx
  rw [← h.step_source nz hx, norm_source _ (h.step_ne nz hx),
    div_le_div_iff₀ (by positivity) (by positivity)] at a
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ ho
  apply a.trans
  field_simp
  linarith only [h.weak]

theorem step_deriv (nz : q i ≠ 0) (hx : x ∈ closedBall (p i) r) :
    ∃ D : Space →L[ℝ] Space, HasFDerivAt (step p q i) D x ∧
      ∀ v, ‖D v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
  obtain ⟨L, d, bd⟩ := h.target_deriv hx
  have ne := h.target_ne hx
  have diff : DifferentiableAt ℝ (step p q i) x := by
    unfold step inverse
    have ht := d.differentiableAt
    have hw := norm_ne_zero_iff.mpr ne
    have dr : DifferentiableAt ℝ (fun y => |q i| / ‖target p q i y‖) x := by
      simp only [div_eq_mul_inv]
      exact ((ht.norm ℝ ne).inv hw).const_mul _
    have r := dr.sqrt (div_ne_zero (abs_ne_zero.mpr nz) hw)
    simp only [div_eq_mul_inv] at r ⊢
    exact (((r.pow 3).mul_const (q i)⁻¹).smul ht)
  let D := fderiv ℝ (step p q i) x
  refine ⟨D, diff.hasFDerivAt, fun v => ?_⟩
  have eq : target p q i =ᶠ[𝓝 x] source (q i) ∘ step p q i := by
    filter_upwards [d.continuousAt.eventually_ne ne] with y hy
    exact (source_inverse nz hy).symm
  have neu := h.step_ne nz hx
  have e : derivative (q i) (step p q i x) (D v) = L v :=
    congrArg (fun T : Space →L[ℝ] Space => T v)
      ((((hasFDerivAt_source (q i) neu).comp x diff.hasFDerivAt).congr_of_eventuallyEq eq).unique d)
  have hm := h.pos
  have ho := abs_pos.mpr h.active
  have hu := norm_pos_iff.mpr neu
  have coef : M^6 * |q o| ≤ |q i| / ‖step p q i x‖^3 := by
    have a := h.target_lower hx
    rw [← h.step_source nz hx, norm_source _ neu] at a
    calc
      _ = (|q o| / M^4) / (1/M^10) := by field_simp
      _ ≤ (|q i| / ‖step p q i x‖^2) / ‖step p q i x‖ := by
        have b := h.step_small nz hx
        gcongr
      _ = _ := by field_simp
  have u := derivative_lower (q i) neu (D v)
  rw [e] at u
  have c := (mul_le_mul_of_nonneg_right coef (norm_nonneg (D v))).trans (u.trans (bd v))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < M^6 * |q o|)
  apply c.trans
  have b := mul_le_mul_of_nonneg_right h.large (by positivity : 0 ≤ M^5 * |q o| * ‖v‖)
  linarith only [b, show 0 ≤ M^5 * |q o| * ‖v‖ by positivity]

end Background

variable (h : Dominant p q o M)

include h

theorem target_ne (hi : i ≠ o) (hx : x ∈ closedBall (p i) (1/M)) :
    target p q i x ≠ 0 :=
  (h.background hi).target_ne hx

theorem target_deriv (hx : x ∈ closedBall (p i) (1/M)) :
    ∃ D : Space →L[ℝ] Space, HasFDerivAt (target p q i) D x ∧
      ∀ v, ‖D v‖ ≤ M^5 * |q o| * ‖v‖ :=
  target_bound h.large h.size h.leading (h.separated hx)

theorem step_source (hi : i ≠ o) (nz : q i ≠ 0) (hx : x ∈ closedBall (p i) (1/M)) :
    source (q i) (step p q i x) = target p q i x :=
  (h.background hi).step_source nz hx

theorem step_ne (hi : i ≠ o) (nz : q i ≠ 0) (hx : x ∈ closedBall (p i) (1/M)) :
    step p q i x ≠ 0 :=
  (h.background hi).step_ne nz hx

theorem step_small (hi : i ≠ o) (nz : q i ≠ 0) (hx : x ∈ closedBall (p i) (1/M)) :
    ‖step p q i x‖ ≤ 1 / M^10 :=
  (h.background hi).step_small nz hx

theorem step_deriv (hi : i ≠ o) (nz : q i ≠ 0) (hx : x ∈ closedBall (p i) (1/M)) :
    ∃ D : Space →L[ℝ] Space, HasFDerivAt (step p q i) D x ∧
      ∀ v, ‖D v‖ ≤ (1 / 2 : ℝ) * ‖v‖ :=
  (h.background hi).step_deriv nz hx

end
end Max.Hypotheses.PolyMax.Annulus.Dominant
