import Max.Hypotheses.PolyMax.Discrete.Dilation
import Mathlib.Tactic.FieldSimp

/-! # Exterior dominance for a tilted Coulomb energy

Write t = 1 / ‖x‖ and u = t • x. The ratio of the Jacobian norm to
the field norm at x for sites p is t times the corresponding ratio
at u for sites t • p. For neutral strengths, both rescaled
quantities vanish at t = 0. The field has nonzero first variation in
the dipole case, while continuity suffices for the Jacobian.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {u : Space} {ε : ℝ}

private def scaled (p : Fin n → Space) (q : Fin n → ℝ) (z : ℝ × Space) :=
  field (z.1 • p) q z.2

private theorem scaled_zero (p : Fin n → Space) (q : Fin n → ℝ) (u : Space) :
    scaled p q (0,u) = ((∑ i, q i) / ‖u‖ ^ 3) • u := by
  simp [scaled, field, weight, ← Finset.sum_smul, Finset.sum_div]

private theorem expansion (p : Fin n → Space) (q : Fin n → ℝ) (hu : ‖u‖ = 1) :
    ∃ L : ℝ × Space →L[ℝ] Space, HasStrictFDerivAt (scaled p q) L (0,u) ∧
      L (1,0) = (3 * ⟪u,∑ i, q i • p i⟫) • u - ∑ i, q i • p i := by
  have delta (i) := (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := ((0:ℝ),u))).sub
    (hasStrictFDerivAt_fst.smul_const (p i))
  have term (i) := (hasStrictFDerivAt_field (p := fun _ : Unit => (0:Space))
    (q := fun _ => q i) (x := u - (0:ℝ) • p i)
    (fun _ => by simp [norm_ne_zero_iff.mp (show ‖u‖ ≠ 0 by simp [hu])])).comp (0,u) (delta i)
  have d := HasStrictFDerivAt.fun_sum (u := Finset.univ) fun i _ => term i
  simp only [field, weight, dist_eq_norm, sub_zero, Fintype.sum_unique, Pi.sub_apply] at d
  unfold scaled
  simp only [field, weight, dist_eq_norm, Pi.smul_apply]
  refine ⟨_,d,?_⟩
  rw [sum_apply, inner_sum, Finset.mul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [jacobian_apply, hu, real_inner_smul_right, mul_assoc, sub_eq_add_neg, add_comm]

private theorem jacobian_zero (p : Fin n → Space) (mass : ∑ i, q i = 0) (hu : ‖u‖ = 1) :
    jacobian ((0:ℝ) • p) q u = 0 := by
  ext v
  simp [jacobian_apply, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_mul,
    ← Finset.mul_sum, hu, mass]

private theorem linear_lower (mass : ∑ i, q i = 0) (dip : (∑ i, q i • p i) ≠ 0)
    (hu : ‖u‖ = 1) : ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ z in 𝓝 ((0:ℝ),u), δ * ‖z.1‖ ≤ ‖scaled p q z‖ := by
  obtain ⟨L,d,eq⟩ := expansion p q hu
  have nz : L (1,0) ≠ 0 := by
    rw [eq, sub_ne_zero]
    intro e
    have dot := congrArg (fun v : Space => ⟪u,v⟫) e
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at dot
    rw [show ⟪u,∑ i, q i • p i⟫ = 0 by linarith, mul_zero, zero_smul] at e
    exact dip e.symm
  have pos := half_pos (norm_pos_iff.mpr nz)
  -- Compare (t,v) with (0,v) so the error is small relative to t alone.
  have pair : ContinuousAt (fun z : ℝ × Space => (z,((0:ℝ),z.2))) (0,u) :=
    continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_snd)
  refine ⟨_,pos,?_⟩
  filter_upwards [pair.eventually (d.isLittleO.def pos)] with z hz
  have eval : L (z.1,0) = z.1 • L (1,0) := by rw [← map_smul]; simp
  simp only [Prod.sub_def, sub_self, sub_zero, eval, Prod.norm_mk, norm_zero,
    max_eq_left (norm_nonneg _), scaled_zero, mass, zero_div, zero_smul] at hz
  have lower := norm_sub_norm_le (z.1 • L (1,0)) (scaled p q z)
  rw [norm_sub_rev, norm_smul] at lower
  linarith

private theorem local_bound (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0) (he : 0 < ε)
    (hu : ‖u‖ = 1) :
    ∀ᶠ z : ℝ × Space in 𝓝 (0,u), 0 < z.1 →
      z.1 * ‖jacobian (z.1 • p) q z.2‖ < ε * ‖scaled p q z‖ := by
  have jc := (scaled_jacobian_continuousAt p q hu).norm
  by_cases mass : ∑ i, q i = 0
  · obtain ⟨δ,pos,lower⟩ := linear_lower mass (far.resolve_left (not_not.mpr mass)) hu
    have small := jc.eventually (gt_mem_nhds (show ‖jacobian ((0:ℝ) • p) q u‖ < ε * δ by
      rw [jacobian_zero p mass hu, norm_zero]
      exact mul_pos he pos))
    filter_upwards [small,lower] with z hz low ht
    rw [Real.norm_of_nonneg ht.le] at low
    exact (mul_lt_mul_of_pos_left hz ht).trans_le (by
      rw [mul_comm z.1, mul_assoc]
      exact mul_le_mul_of_nonneg_left low he.le)
  obtain ⟨_,d,_⟩ := expansion p q hu
  have pos : 0 < ε * ‖scaled p q (0,u)‖ := by
    rw [scaled_zero,hu,norm_smul,hu]
    exact mul_pos he (by simpa using abs_pos.mpr mass)
  have near := (continuousAt_fst.mul jc).eventually_lt
    (continuousAt_const.mul d.hasFDerivAt.continuousAt.norm)
    (show (0:ℝ) * ‖jacobian ((0:ℝ) • p) q u‖ < ε * ‖scaled p q (0,u)‖ by rwa [zero_mul])
  exact near.mono fun _ h _ => h

private theorem unscale {t : ℝ} (ht : 0 < t) (x : Space)
    (small : t * ‖jacobian (t • p) q (t • x)‖ < ε * ‖scaled p q (t,t • x)‖) :
    ‖jacobian p q x‖ < ε * ‖field p q x‖ := by
  have eq : scaled p q (t,t • x) = (1 / t ^ 2) • field p q x := by
    simpa [scaled] using field_dilate p q x ht 1
  calc
    ‖jacobian p q x‖ = t ^ 2 * (t * ‖jacobian (t • p) q (t • x)‖) := by
      rw [← unscale_jacobian p q x ht, norm_smul, Real.norm_of_nonneg (by positivity),
        ← mul_assoc, ← pow_succ]
    _ < t ^ 2 * (ε * ‖scaled p q (t,t • x)‖) := mul_lt_mul_of_pos_left small (by positivity)
    _ = ε * ‖field p q x‖ := by
      rw [eq, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp

/-- For nonzero total charge or dipole, the Jacobian is uniformly
smaller than any given positive multiple of the field outside a ball. -/
theorem jacobian_small (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0) (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Space, R ≤ ‖x‖ → ‖jacobian p q x‖ < ε * ‖field p q x‖ := by
  have near : ∀ᶠ t : ℝ in 𝓝 0, ∀ u ∈ Metric.sphere (0:Space) 1, 0 < t →
      t * ‖jacobian (t • p) q u‖ < ε * ‖scaled p q (t,u)‖ := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    exact fun u hu => local_bound far he (by simpa using hu)
  obtain ⟨δ,pos,good⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨δ⁻¹ + 1, by positivity, fun x hx => ?_⟩
  have hn : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx
  have ht := inv_pos.mpr hn
  apply unscale ht
  apply good _ _ _ ht
  · rw [dist_zero_right, Real.norm_of_nonneg ht.le]
    exact inv_lt_of_inv_lt₀ pos (by linarith)
  · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le,
      inv_mul_cancel₀ hn.ne']

/-- Far from the sites a nonzero tilt gives a strictly positive
component in the direction of that tilt. -/
theorem exterior (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0)
    {a : Space} (ha : a ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Space, R ≤ ‖x‖ →
      0 < ⟪jacobian p q x (field p q x) + ‖field p q x‖ ^ 2 • a, a⟫ := by
  have pos := norm_pos_iff.mpr ha
  obtain ⟨R,hR,small⟩ := jacobian_small far pos
  refine ⟨R,hR,fun x hx => ?_⟩
  let A := jacobian p q x
  let F := field p q x
  have lt : ‖A‖ < ‖a‖ * ‖F‖ := small x hx
  have nz := pos_of_mul_pos_right ((norm_nonneg A).trans_lt lt) pos.le
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ← neg_lt_iff_pos_add']
  calc
    -⟪A F,a⟫ ≤ |⟪A F,a⟫| := neg_le_abs _
    _ ≤ ‖A F‖ * ‖a‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖A‖ * ‖F‖ * ‖a‖ := mul_le_mul_of_nonneg_right (A.le_opNorm F) pos.le
    _ < ‖a‖ * ‖F‖ * ‖F‖ * ‖a‖ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right lt nz) pos
    _ = ‖F‖ ^ 2 * ‖a‖ ^ 2 := by ring

end
end Max.Hypotheses.PolyMax.Energy
