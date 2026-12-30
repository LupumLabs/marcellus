import Max.Hypotheses.PolyMax.Index.Signed.Infinity

/-! # A uniform outer radius for a neutral configuration

Use the inverted scalar test with coefficient three. Its constant and
linear terms both vanish. At an equilibrium its absolute value equals
twice the norm of the inverted moment divided by the observation radius.
Near a nonzero dipole these facts are incompatible at large radii.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Index.Infinity Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {N : ℕ} {p : Fin N → Space} {q : Fin N → ℝ}

private theorem joint_kernel (p : Fin N → Space) (i : Fin N) :
    ContDiffAt ℝ 1 (fun z : (Fin N → Space) × Space => kernel (z.1 i) z.2) (p,0) := by
  have h : ContDiffAt ℝ 1 (fun z : (Fin N → Space) × Space => z.1 i) (p,0) := by fun_prop
  have d : ContDiffAt ℝ 1 (fun z : (Fin N → Space) × Space =>
      1 - 2 * ⟪z.1 i,z.2⟫ + ‖z.1 i‖^2 * ‖z.2‖^2) (p,0) :=
    (contDiffAt_const.sub (contDiffAt_const.mul (h.inner ℝ contDiffAt_snd))).add
      ((h.norm_sq ℝ).mul (contDiffAt_snd.norm_sq ℝ))
  exact ((d.sqrt (by simp)).pow 3).inv (by simp)

private theorem joint_moment (p : Fin N → Space) (q : Fin N → ℝ) :
    ContinuousAt (fun z : (Fin N → Space) × Space => moment z.1 q z.2) (p,0) := by
  suffices ContDiffAt ℝ 1 (fun z : (Fin N → Space) × Space => moment z.1 q z.2) (p,0) from
    this.continuousAt
  refine ContDiffAt.sum fun i _ => (contDiffAt_const.mul (joint_kernel p i)).smul ?_
  fun_prop

private theorem uniform_test (p : Fin N → Space) (mass : ∑ i, q i = 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z : (Fin N → Space) × Space in 𝓝 (p,0), ‖testValue z.1 q 3 z.2‖ ≤ ε * ‖z.2‖ := by
  let f (z : (Fin N → Space) × Space) := testValue z.1 q 3 z.2
  have smooth : ContDiffAt ℝ 1 f (p,0) := by
    refine ContDiffAt.sum fun i _ => contDiffAt_const.mul
      ((contDiffAt_const.sub (contDiffAt_const.mul
        (ContDiffAt.inner ℝ ?_ contDiffAt_snd))).mul (joint_kernel p i))
    fun_prop
  have strict := smooth.hasStrictFDerivAt one_ne_zero
  have zero (y : Space) : fderiv ℝ f (p,0) (0,y) = 0 := by
    have inc := (hasFDerivAt_const (𝕜 := ℝ) p (0 : Space)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) (0 : Space))
    have eq := (strict.hasFDerivAt.comp 0 inc).unique (test_deriv p q 3)
    simpa using DFunLike.congr_fun eq y
  have pair : ContinuousAt (fun z : (Fin N → Space) × Space => (z,(z.1,(0 : Space)))) (p,0) :=
    continuousAt_id.prodMk (continuousAt_fst.prodMk continuousAt_const)
  filter_upwards [pair.eventually (strict.isLittleO.def he)] with z hz
  simp only [Prod.sub_def, sub_self, sub_zero, zero, Prod.norm_mk, norm_zero,
    max_eq_right (norm_nonneg _)] at hz
  simpa [f, mass] using hz

private theorem root_test {x : Space} (hx : x ≠ 0) (root : Equilibrium p q x) :
    ‖testValue p q 3 (invert x)‖ * ‖x‖ = 2 * ‖moment p q (invert x)‖ := by
  have radial : testValue p q 1 (invert x) = 0 := by
    have h := (radial_test p q hx).symm
    rw [root.2, smul_zero, inner_zero_right] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  have rel : testValue p q 3 (invert x) =
      3 * testValue p q 1 (invert x) - 2 * ∑ i, q i * kernel (p i) (invert x) := by
    simp only [testValue, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  have eq := field_invert p q hx
  rw [root.2, smul_zero, eq_comm, sub_eq_zero] at eq
  rw [rel, radial, mul_zero, zero_sub, norm_neg, norm_mul, Real.norm_of_nonneg (by norm_num),
    ← eq, norm_smul, mul_assoc]

/-- With fixed neutral strengths and a nonzero dipole at the base sites,
a common ball contains every equilibrium for all nearby configurations. -/
theorem neutral_exclusion (mass : ∑ i, q i = 0) (dip : (∑ i, q i • p i) ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ u in 𝓝 p, ∀ x, Equilibrium u q x → ‖x‖ ≤ R := by
  let ε := ‖∑ i, q i • p i‖
  have he : 0 < ε := norm_pos_iff.mpr dip
  have near : ∀ᶠ z : (Fin N → Space) × Space in 𝓝 (p,0), ε < 2 * ‖moment z.1 q z.2‖ :=
    (continuousAt_const.mul (joint_moment p q).norm).eventually
      (lt_mem_nhds (by simp only [Pi.mul_apply, moment_zero]; change ε < 2 * ε; linarith))
  obtain ⟨δ, pos, good⟩ := Metric.eventually_nhds_iff.mp ((uniform_test p mass he).and near)
  refine ⟨δ⁻¹, inv_pos.mpr pos, ?_⟩
  filter_upwards [Metric.ball_mem_nhds p pos] with u hu x hx
  by_contra! far
  have nz := norm_pos_iff.mp ((inv_pos.mpr pos).trans far)
  obtain ⟨small, big⟩ := good (y := (u, invert x)) (by
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right, norm_invert nz]
    exact ⟨hu, inv_lt_of_inv_lt₀ pos far⟩)
  have h := mul_le_mul_of_nonneg_right small (norm_nonneg x)
  rw [root_test nz hx, norm_invert nz, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz),
    mul_one] at h
  exact big.not_ge h

end
end Max.Hypotheses.PolyMax
