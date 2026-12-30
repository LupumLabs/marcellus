import Max.Hypotheses.PolyMax.LocalSlice.Sharp.Transfer

/-! # Ruling out roots at intermediate scales

At an observation radius r, the lower modes of the perturbed field
acquire powers of the perturbation scale divided by r. Compactness of
the unit sphere therefore excludes all sufficiently small ratios.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice.Sharp

open Realization Electrostatics HarmonicJet Filter Topology Polynomial Finset

set_option autoImplicit false
noncomputable section

variable {k n : ℕ} {β : ℝ}

namespace Rule

variable (R : Rule k n β)

private theorem charge_split (P : ℝ[X]) (r t : ℝ) (i : Fin n) :
    R.charge P (r*t) i = ∑ j ∈ range (k+1),
      (P.coeff j * t^(k-j)) * R.charge (X^j) r i := by
  unfold charge
  refine sum_congr rfl fun j hj => ?_
  rw [sum_eq_single_of_mem j hj (fun l _ hl => by simp [coeff_X_pow, hl])]
  rw [coeff_X_pow_self, mul_pow]
  ring

private theorem field_split (P : ℝ[X]) (r t : ℝ) (x : Space) :
    field R.p (R.charge P (r*t)) x = ∑ j ∈ range (k+1),
      (P.coeff j * t^(k-j)) • field R.p (R.charge (X^j) r) x := by
  simp only [field, weight, R.charge_split P, sum_div, Finset.sum_smul, Finset.smul_sum,
    smul_smul, mul_div_assoc]
  rw [sum_comm]

private def combined (P : ℝ[X]) (z : (ℝ × ℝ) × V) : Space :=
  ∑ j ∈ range (k+1), (P.coeff j * z.1.2^(k-j)) • pack (R.grad (X^j) z.1.1 z.2)

private theorem combined_continuous (P : ℝ[X]) (u : V) :
    ContinuousAt (R.combined P) ((0,0),u) := by
  suffices h : ContDiffAt ℝ 1 (R.combined P) ((0,0),u) from h.continuousAt
  apply ContDiffAt.sum
  intro j _
  have lift : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × V => (z.1.1, z.2)) ((0,0),u) := by fun_prop
  exact (contDiffAt_const.mul (contDiffAt_fst.snd.pow _)).smul
    (pack.contDiff.contDiffAt.comp _
      ((R.grad_smooth (X^j) u).comp ((0,0),u) (f := fun z : (ℝ × ℝ) × V => (z.1.1,z.2)) lift))

private theorem combined_zero {P : ℝ[X]} (lead : P.coeff k = 1) (u : V) :
    R.combined P ((0,0),u) = pack (model β (X^k) u) := by
  rw [combined, sum_range_succ, lead, Nat.sub_self, pow_zero, one_mul, one_smul,
    R.grad_zero (by simp : (X^k : ℝ[X]).natDegree = k)]
  rw [sum_eq_zero, zero_add]
  intro j hj
  simp [zero_pow (Nat.sub_pos_of_lt (mem_range.mp hj)).ne']

private theorem exclude (P : ℝ[X]) (lead : P.coeff k = 1)
    (nz : ∀ x, model β (X^k) x = 0 → x = 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), ∀ u ∈ Metric.sphere (0 : V) 1, z.1 ≠ 0 →
      field R.p (R.charge P (z.1*z.2)) (point z.1 u) ≠ 0 := by
  apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
  intro u hu
  have h : R.combined P ((0,0),u) ≠ 0 := by
    rw [R.combined_zero lead, ne_eq, pack.map_eq_zero_iff]
    exact fun he => by simp [nz u he] at hu
  have lift : Tendsto (fun z : (ℝ × ℝ) × V => (z.1.1,z.2)) (𝓝 ((0,0),u)) (𝓝 (0,u)) :=
    continuousAt_fst.fst.prodMk_nhds continuousAt_snd
  have modes : ∀ᶠ z : (ℝ × ℝ) × V in 𝓝 ((0,0),u), ∀ j ∈ range (k+1), z.1.1 ≠ 0 →
      field R.p (R.charge (X^j) z.1.1) (point z.1.1 z.2) =
        -(z.1.1^k) • pack (R.grad (X^j) z.1.1 z.2) :=
    (eventually_all_finset _).mpr fun j _ => lift.eventually (R.compare (X^j) u)
  filter_upwards [modes, (R.combined_continuous P u).eventually_ne h] with z hz nonzero hr
  rw [R.field_split]
  have eq (j) (hj : j ∈ range (k+1)) :
      (P.coeff j * z.1.2^(k-j)) • field R.p (R.charge (X^j) z.1.1) (point z.1.1 z.2) =
        -(z.1.1^k) • (P.coeff j * z.1.2^(k-j)) • pack (R.grad (X^j) z.1.1 z.2) := by
    rw [hz j hj hr, smul_comm]
  rw [sum_congr rfl eq, ← Finset.smul_sum]
  exact smul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hr)) nonzero

/-- A physical zero in a fixed small ball must be within a bounded
multiple of the perturbation scale. -/
theorem bounded (P : ℝ[X]) (lead : P.coeff k = 1) (nz : ∀ x, model β (X^k) x = 0 → x = 0) :
    ∃ δ M : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → ∀ y ∈ Metric.ball (0 : Space) δ,
      field R.p (R.charge P s) y = 0 → ∃ v ∈ Metric.closedBall (0 : V) M, point s v = y := by
  obtain ⟨c,hc,h⟩ := Metric.mem_nhds_iff.mp (R.exclude P lead nz)
  have cont : ContinuousAt (fun y : Space => ‖pack.symm y‖) 0 := pack.symm.continuous.norm.continuousAt
  obtain ⟨δ,pos,hd⟩ := Metric.mem_nhds_iff.mp (cont.eventually
    (gt_mem_nhds (show ‖pack.symm 0‖ < c by simpa using hc)))
  refine ⟨δ, c⁻¹, pos, fun s hs y hy zero => ⟨s⁻¹ • pack.symm y, ?_, ?_⟩⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hs.le,
      inv_mul_le_iff₀ hs, ← div_eq_mul_inv]
    by_contra! big
    let r := ‖pack.symm y‖
    have hr : 0 < r := (div_pos hs hc).trans big
    have lc : s/r < c := (div_lt_iff₀ hr).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hc).mp big)
    have small : (r,s/r) ∈ Metric.ball (0,0) c := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_of_nonneg hr.le,
        Real.norm_of_nonneg (div_pos hs hr).le, max_lt_iff]
      exact ⟨hd hy,lc⟩
    have unit : r⁻¹ • pack.symm y ∈ Metric.sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
      exact inv_mul_cancel₀ hr.ne'
    have no := h small _ unit hr.ne'
    apply no
    change field R.p (R.charge P (r*(s/r))) (point r (r⁻¹ • pack.symm y)) = 0
    rw [mul_div_cancel₀ _ hr.ne', point, map_smul, pack.apply_symm_apply, smul_inv_smul₀ hr.ne', zero]
  · rw [point, map_smul, pack.apply_symm_apply, smul_inv_smul₀ hs.ne']

end Rule
end
end Max.Hypotheses.PolyMax.LocalSlice.Sharp
