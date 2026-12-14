import Max.Hypotheses.Electrostatics.ProfilePairsGeometry

/-! # Realizing a scalar profile by seven Coulomb sites

On the unit sphere the two potentials in each pair cancel, as do the
weighted position vectors. The remaining scalar weights are precisely
the terms of the profile. In the converse direction, independence forces
each pair's position coefficient to vanish separately.
-/

namespace Max.Hypotheses.Electrostatics.ProfilePairs

open EuclideanGeometry FourCaps
set_option autoImplicit false
noncomputable section

variable {b : Fin 3 → Point} {A : Fin 3 → ℝ} {h : ℝ} {v x : Point}

theorem distance_law (hv : v ≠ 0) (hx : ‖x‖ = 1) :
    dist x (outside v) = dist x (inside v) / ‖inside v‖ := by
  have hmem : x ∈ Metric.sphere (0 : Point) 1 := by simpa using hx
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero)
  have eq := dist_inversion_inversion hn (inside_ne_zero hv) 1
  rw [inversion_of_mem_sphere hmem, dist_zero_right, dist_zero_right, hx] at eq
  simpa [outside, div_eq_mul_inv, mul_comm] using eq

private theorem scaled_distance (hu : ‖v‖ < 1) (hx : ‖x‖ = 1) :
    dist x (inside v) = Real.sqrt 2 / Real.sqrt (1 + gap v) *
      Real.sqrt (1 - inner ℝ v x) := by
  have hd : dist x (inside v) ^ 2 = 2 / (1 + gap v) * (1 - inner ℝ v x) := by
    rw [dist_eq_norm, norm_sub_sq_real, inside_sq hu, hx, inside, real_inner_smul_right,
      real_inner_comm v]
    field_simp [(gap_add_pos v).ne']
    ring
  rw [← Real.sqrt_sq (dist_nonneg (x := x) (y := inside v)), hd,
    Real.sqrt_mul (div_nonneg zero_le_two (gap_add_pos v).le), Real.sqrt_div zero_le_two]

private theorem scaled_strength (hu : ‖v‖ < 1) (a : ℝ) :
    strength v a * (1 - ‖inside v‖ ^ 2) =
      a * (Real.sqrt 2 / Real.sqrt (1 + gap v)) ^ 3 := by
  have hg := gap_pos hu
  have hs := Real.sqrt_pos.mpr (gap_add_pos v)
  rw [strength, inside_sq hu]
  field_simp
  rw [Real.sq_sqrt (gap_add_pos v).le, Real.sq_sqrt zero_le_two]
  ring

theorem pair_weight (hv : v ≠ 0) (hu : ‖v‖ < 1) (hx : ‖x‖ = 1) (a : ℝ) :
    -strength v a / ‖inside v‖ / dist x (outside v) ^ 3 +
    strength v a / dist x (inside v) ^ 3 =
      a / Real.sqrt (1 - inner ℝ v x) ^ 3 := by
  have hr := norm_ne_zero_iff.mpr (inside_ne_zero hv)
  have hs := Real.sqrt_pos.mpr (gap_add_pos v)
  calc
    _ = strength v a * (1 - ‖inside v‖ ^ 2) / dist x (inside v) ^ 3 := by
      rw [distance_law hv hx, div_pow, div_div_eq_mul_div, ← add_div]
      congr 1
      field_simp
      ring
    _ = _ := by
      rw [scaled_strength hu, scaled_distance hu hx, mul_pow, mul_comm a]
      exact mul_div_mul_left _ _ (by positivity)

theorem potential (hb : LinearIndependent ℝ b) (hx : ‖x‖ = 1) (A : Fin 3 → ℝ) (h : ℝ) :
    Kelvin.potential (sites b) (charges b A h) x = h := by
  rw [Kelvin.potential, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [sites, charges, dist_zero_right, hx, div_one, Fintype.sum_bool]
  rw [add_eq_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hr := norm_ne_zero_iff.mpr (inside_ne_zero (hb.ne_zero i))
  rw [distance_law (hb.ne_zero i) hx, div_div_eq_mul_div, div_mul_cancel₀ _ hr, neg_div]
  exact neg_add_cancel _

theorem weight_sum (hb : LinearIndependent ℝ b) (hu : ∀ i, ‖b i‖ < 1)
    (hx : ‖x‖ = 1) (A : Fin 3 → ℝ) (h : ℝ) :
    ∑ i, weight (sites b) (charges b A h) x i = h + profile b A x := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [weight, sites, charges, dist_zero_right, hx, one_pow, div_one, Fintype.sum_bool]
  exact congrArg (h + ·) (Finset.sum_congr rfl fun i _ =>
    pair_weight (hb.ne_zero i) (hu i) hx (A i))

/-- Coefficient of the interior position in the weighted position sum. -/
private def coefficient (v : Point) (a : ℝ) (x : Point) : ℝ :=
  -strength v a / ‖inside v‖ / dist x (outside v) ^ 3 * (‖inside v‖ ^ 2)⁻¹ +
    strength v a / dist x (inside v) ^ 3

private theorem moment (b : Fin 3 → Point) (A : Fin 3 → ℝ) (h : ℝ) (x : Point) :
    ∑ i, weight (sites b) (charges b A h) x i • sites b i =
      ∑ i, coefficient (b i) (A i) x • inside (b i) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [sites, charges, weight, Fintype.sum_bool, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coefficient, outside_eq, smul_smul, add_smul]

private theorem coefficient_zero (hv : v ≠ 0) (hx : ‖x‖ = 1) (a : ℝ) :
    coefficient v a x = 0 := by
  have hr := norm_ne_zero_iff.mpr (inside_ne_zero hv)
  rw [coefficient, distance_law hv hx, div_pow, div_div_eq_mul_div, div_mul_eq_mul_div,
    ← add_div]
  apply div_eq_zero_iff.mpr
  left
  field_simp
  ring

theorem field_on_sphere (hb : LinearIndependent ℝ b) (hu : ∀ i, ‖b i‖ < 1)
    (hx : ‖x‖ = 1) (A : Fin 3 → ℝ) (h : ℝ) :
    field (sites b) (charges b A h) x = (h + profile b A x) • x := by
  rw [field_eq, weight_sum hb hu hx, moment]
  simp [coefficient_zero (hb.ne_zero _) hx]

theorem equilibrium_iff (hb : LinearIndependent ℝ b) (hu : ∀ i, ‖b i‖ < 1)
    (hx : ‖x‖ = 1) :
    Equilibrium (sites b) (charges b A h) x ↔ profile b A x = -h := by
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero)
  rw [Equilibrium, and_iff_right (away hb hu hx), field_on_sphere hb hu hx, smul_eq_zero,
    or_iff_left hn, add_comm, add_eq_zero_iff_eq_neg]

private theorem sphere_of_distance (hv : v ≠ 0) (hu : ‖v‖ < 1)
    (hd : ‖inside v‖ * dist x (outside v) = dist x (inside v)) : ‖x‖ = 1 := by
  have hr := norm_ne_zero_iff.mpr (inside_ne_zero hv)
  have eq := congrArg (fun z : ℝ => z ^ 2) hd
  rw [mul_pow, dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real,
    outside_norm, outside_eq, real_inner_smul_right, inv_pow, mul_add, mul_inv_cancel₀
      (pow_ne_zero 2 hr), mul_sub, mul_left_comm (‖inside v‖ ^ 2) (2 : ℝ),
    ← mul_assoc (‖inside v‖ ^ 2) _ (inner ℝ x (inside v)),
    mul_inv_cancel₀ (pow_ne_zero 2 hr), one_mul] at eq
  have hh : (1 - ‖inside v‖ ^ 2) * (‖x‖ ^ 2 - 1) = 0 := by linear_combination -eq
  have hr' : 0 < 1 - ‖inside v‖ ^ 2 := by nlinarith [inside_lt hu, norm_nonneg (inside v)]
  have hx := (mul_eq_zero.mp hh).resolve_left hr'.ne'
  nlinarith [norm_nonneg x]

private theorem sphere_of_coefficient {a : ℝ} (hv : v ≠ 0) (hu : ‖v‖ < 1) (ha : a ≠ 0)
    (hi : x ≠ inside v) (ho : x ≠ outside v) (he : coefficient v a x = 0) : ‖x‖ = 1 := by
  apply sphere_of_distance hv hu
  rw [← (Odd.pow_inj (by decide : Odd 3)), mul_pow]
  have hr := norm_ne_zero_iff.mpr (inside_ne_zero hv)
  have hs := strength_ne_zero hu ha
  have hd := dist_ne_zero.mpr hi
  have hd' := dist_ne_zero.mpr ho
  unfold coefficient at he
  field_simp at he
  apply mul_left_cancel₀ hs
  linear_combination he

/-- No infinitude hypothesis is needed. Even one exceptional point makes
the three position coefficients vanish and hence lies on the unit sphere. -/
theorem exceptional_iff (hb : LinearIndependent ℝ b) (hu : ∀ i, ‖b i‖ < 1)
    (hA : ∀ i, A i ≠ 0) :
    Exceptional (sites b) (charges b A h) x ↔ ‖x‖ = 1 ∧ profile b A x = -h := by
  constructor
  · intro he
    obtain ⟨hne, _, hm⟩ :=
      (Max.Hypotheses.Electrostatics.exceptional_iff ..).mp he
    rw [moment] at hm
    have hc := Fintype.linearIndependent_iff.mp (inside_independent hb)
      (fun i => coefficient (b i) (A i) x) hm 0
    have hx := sphere_of_coefficient (hb.ne_zero 0) (hu 0) (hA 0)
      (hne (some (0, false))) (hne (some (0, true))) hc
    exact ⟨hx, (equilibrium_iff hb hu hx).mp he.1⟩
  · rintro ⟨hx, he⟩
    refine ⟨(equilibrium_iff hb hu hx).mpr he, ?_⟩
    rw [weight_sum hb hu hx, he, add_neg_cancel]

end
end Max.Hypotheses.Electrostatics.ProfilePairs
