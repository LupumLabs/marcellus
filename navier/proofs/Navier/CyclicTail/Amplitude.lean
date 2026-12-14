import Navier.CyclicTail.WeightedTest
import Navier.CyclicTail.StrongInverse

/-! A single finite test controls both signs of the amplitude, even past twenty. -/

namespace Navier.CyclicTail.Lattice.StrongTest

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

variable {S : Lattice →L[ℝ] Lattice} {a : ℝ}

private theorem energy (ha : 0 ≤ a) (x : Lattice) :
    (1 - 103849 / 2000000 * a) * ‖x‖ ^ 2 ≤ ⟪atAmplitude a x, x⟫_ℝ := by
  have b := five_perturbed_floor 1 a 0 x
  rw [norm_zero, sub_zero, abs_of_nonneg ha, perturbed, one_smul, add_zero] at b
  exact b

/-- Test the defect against S* p. This transfers the small negative energy
at twenty to S itself, without a second finite witness or an inverse of S. -/
theorem Record.core_floor (h : Record S) (p : Lattice) :
    -(119 / 1000) * ‖p‖ ^ 2 ≤ ⟪core 5 S p, p⟫_ℝ := by
  let z := adjoint (core 5 S) p
  have hz : inside 5 z = z := by
    have hz' : exterior 5 z = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [exterior_inner, exterior_idem]
      unfold z
      rw [adjoint_inner_left]
      simp [core, inside, exterior_idem]
    simp [inside, hz']
  have weight : ‖z‖ ≤ 7 / 4 * ‖p‖ := by
    refine ((adjoint (core 5 S)).le_opNorm p).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [adjoint.norm_map]
    exact h.norm
  let D := (core 5 S).comp ((atAmplitude 20).comp (inside 5)) - inside 5
  have d := (abs_real_inner_le_norm (D z) p).trans
    (mul_le_mul_of_nonneg_right ((le_opNorm _ z).trans
      (mul_le_mul_of_nonneg_right h.defect (norm_nonneg z))) (norm_nonneg p))
  unfold D at d
  rw [sub_apply, comp_apply, comp_apply, hz, inner_sub_left, ← adjoint_inner_right] at d
  rw [← adjoint_inner_right, real_inner_comm]
  change -(119 / 1000) * ‖p‖ ^ 2 ≤ ⟪z, p⟫_ℝ
  change |⟪atAmplitude 20 z, z⟫_ℝ - ⟪z, p⟫_ℝ| ≤ _ at d
  linarith only [energy (a := 20) (by norm_num) z, (abs_le.mp d).2,
    pow_le_pow_left₀ (norm_nonneg _) weight 2, mul_le_mul_of_nonneg_right weight (norm_nonneg p),
    sq_nonneg ‖p‖]

private theorem test_at_zero (h : Record S) (x : Lattice) :
    -(119 / 1000) * ‖inside 5 x‖ ^ 2 + ‖exterior 5 x‖ ^ 2 ≤ ⟪test 5 S x, x⟫_ℝ := by
  have p := h.core_floor (inside 5 x)
  rw [core_inside, inside, sub_apply, id_apply, inner_sub_right, ← exterior_inner,
    core_support, inner_zero_left, sub_zero] at p
  have q : ⟪exterior 5 x, x⟫_ℝ = ‖exterior 5 x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← exterior_inner, exterior_idem]
  rw [test, add_apply, inner_add_left, q]
  exact add_le_add p le_rfl

/-- The certificate interpolates tested pairings, never minimum moduli. -/
private theorem tested_interval (h : Record S) (ha : a ∈ Set.Icc 14 20) (x : Lattice) :
    (245199 / 1000000 : ℝ) ^ 2 * ‖x‖ ^ 2 +
      (5 / 27 : ℝ) ^ 2 * ((7 / 4) ^ 2 * ‖inside 5 x‖ ^ 2 + ‖exterior 5 x‖ ^ 2) ≤
      2 * (5 / 27) * ⟪test 5 S (atAmplitude a x), x⟫_ℝ := by
  let r : ℝ := 5 / 27
  let m : ℝ := 245199 / 1000000
  let M : ℝ := 7 / 4
  let p := ‖inside 5 x‖
  let q := ‖exterior 5 x‖
  let cost := m ^ 2 * ‖x‖ ^ 2 + r ^ 2 * (M ^ 2 * p ^ 2 + q ^ 2)
  have b := h.bounds (a := 20) (by constructor <;> norm_num)
  have at20 : cost ≤ 2 * r * ⟪test 5 S (atAmplitude 20 x), x⟫_ℝ :=
    b.weighted_form (by norm_num [r]) (by constructor <;> norm_num [r, M, m]) x
  have c : Comparison
      (2 * r * (7 / 10 * (9999 / 10000) - 3 / 10 * (119 / 1000)) - r ^ 2 * M ^ 2)
      (2 * r * (7 / 10 * (43 / 75) + 3 / 10) - r ^ 2)
      (2 * r * (7 / 10 * (21 / 50))) (m ^ 2) := by
    constructor <;> norm_num [r, m, M]
  have at14 : cost ≤ 2 * r * (7 / 10 * ⟪test 5 S (atAmplitude 20 x), x⟫_ℝ +
      3 / 10 * ⟪test 5 S x, x⟫_ℝ) := by
    have lower := c.lower p q
    unfold cost
    rw [split_mass 5 x]
    dsimp only [p, q, m, r, M] at lower ⊢
    linarith only [lower, b.form x, test_at_zero h x]
  rw [affine, map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left,
    real_inner_smul_left]
  change cost ≤ 2 * r * _
  have comb := add_le_add (mul_le_mul_of_nonneg_left at14 (show 0 ≤ 20 - a by linarith only [ha.2]))
    (mul_le_mul_of_nonneg_left at20 (show 0 ≤ a - 14 by linarith only [ha.1]))
  linarith only [comb]

theorem Record.weighted_uniform (h : Record S) (ha : a ∈ Set.Icc 0 20) (x : Lattice) :
    245199 / 1000000 * ‖x‖ ≤ ‖atAmplitude a x‖ := by
  rcases le_total a 14 with low | high
  · have b : 245199 / 1000000 * ‖x‖ ^ 2 ≤ ⟪atAmplitude a x, x⟫_ℝ :=
      (mul_le_mul_of_nonneg_right (by linarith only [low]) (sq_nonneg _)).trans (energy ha.1 x)
    simpa only [div_one] using lower_of_floor (H := atAmplitude a)
      (R := ContinuousLinearMap.id ℝ Lattice) norm_id_le zero_lt_one x b
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow]
    exact le_of_add_le_add_right ((tested_interval h ⟨high, ha.2⟩ x).trans
      (test_cost h.norm (by norm_num) _ _))

/-- Extrapolate from twenty by the reverse triangle inequality. -/
private theorem extrapolate (h : Record S) (ha : 20 ≤ a) (x : Lattice) :
    (1 - 754801 / 20000000 * a) * ‖x‖ ≤ ‖atAmplitude a x‖ := by
  have aa : 0 ≤ a / 20 := by linarith
  have bound := norm_sub_norm_le ((a / 20) • atAmplitude 20 x) ((a / 20 - 1) • x)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg aa,
    Real.norm_of_nonneg (show 0 ≤ a / 20 - 1 by linarith)] at bound
  rw [affine, ← neg_sub (a / 20) 1, neg_smul, ← sub_eq_add_neg]
  linarith only [bound, mul_le_mul_of_nonneg_left (h.weighted_endpoint x) aa]

/-- Uniform for every real amplitude in a symmetric enclosure. -/
theorem Record.enclosed (h : Record S) {A : ℝ} (ha : |a| ≤ A) (x : Lattice) :
    min (245199 / 1000000) (1 - 754801 / 20000000 * A) * ‖x‖ ≤ ‖atAmplitude a x‖ := by
  have pos (y : Lattice) :
      min (245199 / 1000000) (1 - 754801 / 20000000 * A) * ‖y‖ ≤ ‖atAmplitude |a| y‖ := by
    rcases le_total |a| 20 with low | high
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
        (h.weighted_uniform ⟨abs_nonneg _, low⟩ y)
    · exact (mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (by linarith only [ha])) (norm_nonneg _)).trans
        (extrapolate h high y)
  rcases le_total 0 a with hp | hn
  · simpa only [abs_of_nonneg hp] using pos x
  · simpa only [abs_of_nonpos hn, ← checker_amplitude, checker.norm_map] using pos (checker x)

theorem Record.enclosed_inverse (h : Record S) {A : ℝ} (ha : |a| ≤ A)
    (hA : A < 20000000 / 754801) :
    ∃ H : Lattice ≃L[ℝ] Lattice, H.toContinuousLinearMap = atAmplitude a ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ (min (245199 / 1000000) (1 - 754801 / 20000000 * A))⁻¹ := by
  have hc : Continuous atAmplitude := by unfold atAmplitude; fun_prop
  have start : IsUnit (atAmplitude 0) := by
    simp only [atAmplitude, zero_div, zero_smul, add_zero]
    exact isUnit_one
  refine inverse_on_path (s := Set.Icc (-A) A) isPreconnected_Icc hc.continuousOn
    (lt_min (by norm_num) (by linarith only [hA])) (fun _ hb => h.enclosed (abs_le.mpr hb))
    ?_ (abs_le.mp ha) start
  exact abs_le.mp (by rw [abs_zero]; exact (abs_nonneg _).trans ha)

theorem Record.uniform_inverse (h : Record S) (ha : |a| ≤ 20) :
    ∃ H : Lattice ≃L[ℝ] Lattice, H.toContinuousLinearMap = atAmplitude a ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ 1000000 / 245199 := by
  obtain ⟨H, hH, bound⟩ := h.enclosed_inverse ha (by norm_num)
  exact ⟨H, hH, bound.trans (by norm_num)⟩

end
end Navier.CyclicTail.Lattice.StrongTest

/-- info: 'Navier.CyclicTail.Lattice.StrongTest.Record.enclosed_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.StrongTest.Record.enclosed_inverse
