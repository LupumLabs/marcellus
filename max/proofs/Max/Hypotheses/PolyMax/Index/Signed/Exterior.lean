import Max.Hypotheses.PolyMax.Index.Signed.Infinity

/-! # Exterior sign tests for signed Coulomb fields

All estimates are uniform in the direction. In the neutral case the
dipole test has a positive constant term and a nonnegative angular square.
-/

namespace Max.Hypotheses.PolyMax.Index

open Electrostatics Filter Topology Infinity
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

private theorem beyond (p : Fin n → Space) {S : Space → Prop} (h : ∀ᶠ y in 𝓝 0, S y) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Space, R ≤ ‖x‖ → x ≠ 0 ∧ (∀ i, x ≠ p i) ∧ S (invert x) := by
  obtain ⟨ε, he, good⟩ := Metric.eventually_nhds_iff.mp h
  have hs : 0 ≤ ∑ i, ‖p i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(∑ i, ‖p i‖) + ε⁻¹ + 1, by positivity, fun x hx => ?_⟩
  have lt : ε⁻¹ < ‖x‖ := by linarith
  have hn := (inv_pos.mpr he).trans lt
  refine ⟨norm_pos_iff.mp hn, fun i eq => ?_, good ?_⟩
  · have hi : ‖p i‖ ≤ ∑ j, ‖p j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (p j)) (Finset.mem_univ i)
    rw [eq] at hx
    linarith [inv_pos.mpr he]
  · rw [dist_zero_right, norm_invert (norm_pos_iff.mp hn), inv_lt_iff_one_lt_mul₀ hn, mul_comm]
    exact (inv_lt_iff_one_lt_mul₀ he).mp lt

/-- For nonzero mass, scalar multiplication by that mass makes the
cleared field strictly outward beyond a ball. -/
theorem radial_exterior (p : Fin n → Space) (mass : (∑ i, q i) ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ ‖x‖ → 0 < ⟪x, (∑ i, q i) • cleared p q x⟫ := by
  have h : ∀ᶠ y in 𝓝 0, 0 < (∑ i, q i) * testValue p q 1 y :=
    (continuousAt_const.mul (test_deriv p q 1).continuousAt).eventually
      (lt_mem_nhds (by rw [Pi.mul_apply, test_zero]; exact mul_self_pos.mpr mass))
  obtain ⟨R, pos, good⟩ := beyond p h
  refine ⟨R, pos, fun x hx => ?_⟩
  obtain ⟨hn, away, ht⟩ := good x hx
  have hm := mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hn)) ht
  rw [mul_left_comm, ← radial_test p q hn, real_inner_smul_right, mul_left_comm] at hm
  rw [cleared_eq q away, real_inner_smul_right, real_inner_smul_right, mul_left_comm]
  exact mul_pos (factor_pos away)
    (pos_of_mul_pos_right hm (pow_nonneg (norm_nonneg _) _))

private theorem dipole_near {P : Space} (eq : P = ∑ i, q i • p i)
    (mass : ∑ i, q i = 0) (hp : P ≠ 0) :
    ∀ᶠ y in 𝓝 0, |testValue p q 2 y - ⟪P, y⟫| ≤ ‖P‖ / 2 * ‖y‖ ∧
      ‖P‖ ^ 2 / 2 < ⟪P, moment p q y⟫ := by
  have hd : HasFDerivAt (testValue p q 2) (innerSL ℝ P) 0 := by
    simpa [eq, show (3 : ℝ) - 2 = 1 by norm_num] using test_deriv p q 2
  have hn := norm_pos_iff.mpr hp
  have base : ‖P‖ ^ 2 / 2 < ⟪P, moment p q 0⟫ := by
    rw [moment_zero, ← eq, real_inner_self_eq_norm_sq]
    linarith [sq_pos_of_pos hn]
  have cont : ContinuousAt (fun y => ⟪P, moment p q y⟫) 0 :=
    continuousAt_const.inner (continuous_moment p q)
  refine Eventually.and ?_ (cont.eventually (lt_mem_nhds base))
  simpa only [test_zero, mass, sub_zero, innerSL_apply_apply, Real.norm_eq_abs] using
    hd.isLittleO.def (half_pos hn)

private theorem dipole_angle {x P : Space} (hx : x ≠ 0) (t : ℝ)
    (err : |t - ⟪P, invert x⟫| ≤ ‖P‖ / 2 * ‖invert x‖) :
    -(‖P‖ ^ 2 / 2) ≤ ⟪x, P⟫ * t := by
  have h : |⟪x, P⟫ * (t - ⟪P, invert x⟫)| ≤ ‖P‖ ^ 2 / 2 := by
    rw [abs_mul]
    refine (mul_le_mul (abs_real_inner_le_norm _ _) err (abs_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
    have hn := norm_ne_zero_iff.mpr hx
    rw [norm_invert hx]
    field_simp
  have sq : 0 ≤ ⟪x, P⟫ * ⟪P, invert x⟫ := by
    rw [invert, real_inner_smul_right, real_inner_comm x P, mul_left_comm, ← pow_two]
    positivity
  linarith [(abs_le.mp h).1]

/-- At zero mass a nonzero dipole supplies the half-turn test outside a ball. -/
theorem dipole_exterior (mass : ∑ i, q i = 0) (dipole : (∑ i, q i • p i) ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ ‖x‖ → 0 < ⟪turn x (∑ i, q i • p i), cleared p q x⟫ := by
  obtain ⟨R, pos, good⟩ := beyond p (dipole_near rfl mass dipole)
  refine ⟨R, pos, fun x hx => ?_⟩
  obtain ⟨hn, away, err, gt⟩ := good x hx
  let P := ∑ i, q i • p i
  have h : 0 < ⟪turn x P, ‖x‖ ^ 3 • field p q x⟫ := by
    rw [dipole_test p q P hn]
    refine mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hn)) ?_
    exact neg_lt_iff_pos_add.mp ((neg_lt_neg gt).trans_le (dipole_angle hn _ err))
  rw [real_inner_smul_right] at h
  rw [cleared_eq q away, real_inner_smul_right]
  exact mul_pos (factor_pos away) (pos_of_mul_pos_right h (pow_nonneg (norm_nonneg _) _))

end
end Max.Hypotheses.PolyMax.Index
