import Max.Remeshing.CurvedSlabGeometry

/-! Physical Gram matrices and sharp bounds for the curved slab omission. -/

namespace Max.CurvedSlabMetrics

open Aeneas Aeneas.Std Matrix MeasureTheory Set
open Max.CurvedSlabGeometry Max.MaskedPairing Max.MixedPairing
open scoped BigOperators InnerProductSpace

set_option autoImplicit false

noncomputable section

def currentMetric : Matrix (Fin 1) (Fin 1) ℝ := !![8 / 3]

def volumeMetric : Matrix (Fin 2) (Fin 2) ℝ := !![88 / 45, -1 / 3; -1 / 3, 2 / 3]

def fieldMetric : Matrix (Fin 2) (Fin 2) ℝ := !![88 / 45, -1 / 3; -1 / 3, 8 / 3]

def restrictedCurrentMetric : Matrix (Fin 1) (Fin 1) ℝ := !![4 / 3]

def restrictedFieldMetric : Matrix (Fin 2) (Fin 2) ℝ :=
  !![131 / 180, 1 / 12; 1 / 12, 1 / 3]

private theorem symmetric_energy (d₀ cross d₁ : ℝ) (e : Fin 2 → ℝ) :
    energy (!![d₀, cross; cross, d₁] : Matrix (Fin 2) (Fin 2) ℝ) e =
      d₀ * (e 0)^2 + 2 * cross * e 0 * e 1 + d₁ * (e 1)^2 := by
  simp [mixed, dotProduct, mulVec, Fin.sum_univ_two]
  ring

theorem current_metric_eq (i : Fin 1 → ℝ) : energy currentMetric i = (8 / 3) * (i 0)^2 := by
  simp [currentMetric, mixed, dotProduct, mulVec]
  ring

theorem volume_metric_eq (e : Fin 2 → ℝ) :
    energy volumeMetric e = (88 / 45) * (e 0)^2 - (2 / 3) * e 0 * e 1 + (2 / 3) * (e 1)^2 := by
  rw [volumeMetric, symmetric_energy]
  ring

theorem field_metric_eq (e : Fin 2 → ℝ) :
    energy fieldMetric e = (88 / 45) * (e 0)^2 - (2 / 3) * e 0 * e 1 + (8 / 3) * (e 1)^2 := by
  rw [fieldMetric, symmetric_energy]
  ring

theorem mask_coordinates (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed RetainedBoxPhysical.mask i e = -(i 0 * (e 0 + e 1)) / 2 := by
  simp [RetainedBoxPhysical.mask, mixed, dotProduct, mulVec, Fin.sum_univ_two]
  ring

/-- The strong squared bound leaves a perfect square in the two field coordinates. -/
theorem volume_mask_bound : UniformBound RetainedBoxPhysical.mask currentMetric volumeMetric
    (333 / 1288) := by
  intro i e
  rw [mask_coordinates, current_metric_eq, volume_metric_eq]
  have slack : (333 / 1288 : ℝ) * ((8 / 3) * (i 0)^2) *
      ((88 / 45) * (e 0)^2 - (2 / 3) * e 0 * e 1 + (2 / 3) * (e 1)^2) -
      (-(i 0 * (e 0 + e 1)) / 2)^2 = (i 0 * (103 * e 0 - 45 * e 1))^2 / 9660 := by
    ring
  exact sub_nonneg.mp (slack.symm ▸ (div_nonneg (sq_nonneg _) (by norm_num)))

/-- The graph energy includes the exact unit-length curl charge. -/
theorem graph_mask_bound : UniformBound RetainedBoxPhysical.mask currentMetric fieldMetric
    (1071 / 11024) := by
  intro i e
  rw [mask_coordinates, current_metric_eq, field_metric_eq]
  have slack : (1071 / 11024 : ℝ) * ((8 / 3) * (i 0)^2) *
      ((88 / 45) * (e 0)^2 - (2 / 3) * e 0 * e 1 + (8 / 3) * (e 1)^2) -
      (-(i 0 * (e 0 + e 1)) / 2)^2 = (i 0 * (103 * e 0 - 135 * e 1))^2 / 41340 := by
    ring
  exact sub_nonneg.mp (slack.symm ▸ (div_nonneg (sq_nonneg _) (by norm_num)))

theorem volume_sharp :
    (mixed RetainedBoxPhysical.mask ![1] ![45, 103])^2 =
      (333 / 1288 : ℝ) * energy currentMetric ![1] * energy volumeMetric ![45, 103] := by
  norm_num [mask_coordinates, current_metric_eq, volume_metric_eq]

theorem graph_sharp :
    (mixed RetainedBoxPhysical.mask ![1] ![135, 103])^2 =
      (1071 / 11024 : ℝ) * energy currentMetric ![1] * energy fieldMetric ![135, 103] := by
  norm_num [mask_coordinates, current_metric_eq, field_metric_eq]


/-- The positive strong energy product lets the probe reject every smaller budget. -/
theorem volume_optimal {boundSq : ℝ}
    (checked : UniformBound RetainedBoxPhysical.mask currentMetric volumeMetric boundSq) :
    333 / 1288 ≤ boundSq := by
  apply le_of_mul_le_mul_right _ (show 0 < energy currentMetric ![1] *
    energy volumeMetric ![45, 103] by norm_num [current_metric_eq, volume_metric_eq])
  simpa only [volume_sharp, mul_assoc] using checked ![1] ![45, 103]

theorem graph_optimal {boundSq : ℝ}
    (checked : UniformBound RetainedBoxPhysical.mask currentMetric fieldMetric boundSq) :
    1071 / 11024 ≤ boundSq := by
  apply le_of_mul_le_mul_right _ (show 0 < energy currentMetric ![1] *
    energy fieldMetric ![135, 103] by norm_num [current_metric_eq, field_metric_eq])
  simpa only [graph_sharp, mul_assoc] using checked ![1] ![135, 103]

private theorem vector_norm_sq (x y z : ℝ) : ‖!₂[x, y, z]‖^2 = x^2 + y^2 + z^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

private def monomial (n : ℕ × ℕ × ℕ) (p : RetainedBoxPhysical.Point) : ℝ :=
  p.1^n.1 * (p.2.1^n.2.1 * (p.2.2 - 1)^n.2.2)

private def centeredMoment (n : ℕ) (c d : ℝ) : ℝ :=
  ((d - 1)^(n + 1) - (c - 1)^(n + 1)) / ((n : ℝ) + 1)

private def cellMoment (n : ℕ × ℕ × ℕ) (c d : ℝ) : ℝ :=
  (1 / ((n.1 : ℝ) + 1)) * ((1 / ((n.2.1 : ℝ) + 1)) * centeredMoment n.2.2 c d)

private theorem integral_monomial (n : ℕ × ℕ × ℕ) {c d : ℝ} (hz : c ≤ d) :
    (∫ p in RetainedBoxPhysical.cell c d, monomial n p) = cellMoment n c d := by
  change (∫ p in Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc c d),
    p.1^n.1 * (p.2.1^n.2.1 * (p.2.2 - 1)^n.2.2) ∂(volume.prod volume)) = _
  rw [setIntegral_prod_mul (fun x : ℝ => x^n.1)
    (fun p : ℝ × ℝ => p.1^n.2.1 * (p.2 - 1)^n.2.2), Measure.volume_eq_prod,
    setIntegral_prod_mul (fun y : ℝ => y^n.2.1) (fun z : ℝ => (z - 1)^n.2.2)]
  have shifted := intervalIntegral.integral_comp_sub_right (a := c) (b := d)
    (fun z : ℝ => z^n.2.2) 1
  simp only [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le hz, shifted, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero, cellMoment, centeredMoment]

private theorem cell_integrable {f : RetainedBoxPhysical.Point → ℝ} (hf : Continuous f) (c d : ℝ) :
    IntegrableOn f (RetainedBoxPhysical.cell c d) := by
  apply (hf.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
  exact Set.prod_mono Ioc_subset_Icc_self (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem integrate_moments {ι : Type*} [Fintype ι]
    (coeff : ι → ℝ) (powers : ι → ℕ × ℕ × ℕ) {c d : ℝ} (hz : c ≤ d) :
    (∫ p in RetainedBoxPhysical.cell c d, ∑ k, coeff k * monomial (powers k) p) =
      ∑ k, coeff k * cellMoment (powers k) c d := by
  have h k : Continuous (monomial (powers k)) := by
    unfold monomial
    exact (continuous_fst.pow _).mul
      ((continuous_snd.fst.pow _).mul ((continuous_snd.snd.sub continuous_const).pow _))
  have integrable (k : ι) : IntegrableOn (fun p => coeff k * monomial (powers k) p)
      (RetainedBoxPhysical.cell c d) :=
    cell_integrable (continuous_const.mul (h k)) c d
  rw [integral_finsetSum Finset.univ (fun k _ => integrable k)]
  simp_rw [integral_const_mul, integral_monomial _ hz]

private theorem current_cell_energy (i : Fin 1 → ℝ) {c d : ℝ} (hz : c ≤ d) :
    (∫ p : RetainedBoxPhysical.Point in RetainedBoxPhysical.cell c d, ‖!₂[i 0, 0, p.2.1 * i 0]‖^2) =
      (4 / 3) * (d - c) * (i 0)^2 := by
  let powers : Fin 2 → ℕ × ℕ × ℕ := ![(0, 0, 0), (0, 2, 0)]
  let coeff : Fin 2 → ℝ := ![(i 0)^2, (i 0)^2]
  have density (p : RetainedBoxPhysical.Point) :
      ‖!₂[i 0, 0, p.2.1 * i 0]‖^2 = ∑ k, coeff k * monomial (powers k) p := by
    rw [vector_norm_sq]
    simp [coeff, powers, monomial, Fin.sum_univ_two]
    ring
  simp_rw [density]
  rw [integrate_moments coeff powers hz]
  norm_num [coeff, powers, cellMoment, centeredMoment, Fin.sum_univ_two]
  ring

private theorem field_cell_energy (e : Fin 2 → ℝ) {c d : ℝ} (hz : c ≤ d) :
    (∫ p : RetainedBoxPhysical.Point in RetainedBoxPhysical.cell c d,
      ‖!₂[e 0 * (p.2.2 - 1) + e 1 * p.2.1 - e 0 * p.1 * p.2.1,
        -e 0 * p.1^2, e 0 * p.1]‖^2) =
      (e 0)^2 * (centeredMoment 2 c d + (29 / 45) * centeredMoment 0 c d -
        centeredMoment 1 c d / 2) +
      e 0 * e 1 * (centeredMoment 1 c d - centeredMoment 0 c d / 3) +
      (e 1)^2 * centeredMoment 0 c d / 3 := by
  let powers : Fin 8 → ℕ × ℕ × ℕ :=
    ![(0, 0, 2), (2, 2, 0), (4, 0, 0), (2, 0, 0), (1, 1, 1), (0, 1, 1), (1, 2, 0), (0, 2, 0)]
  let coeff : Fin 8 → ℝ :=
    ![(e 0)^2, (e 0)^2, (e 0)^2, (e 0)^2, -2 * (e 0)^2, 2 * e 0 * e 1, -2 * e 0 * e 1, (e 1)^2]
  have density (p : RetainedBoxPhysical.Point) :
      ‖!₂[e 0 * (p.2.2 - 1) + e 1 * p.2.1 - e 0 * p.1 * p.2.1,
        -e 0 * p.1^2, e 0 * p.1]‖^2 =
        ∑ k, coeff k * monomial (powers k) p := by
    rw [vector_norm_sq]
    simp [powers, coeff, monomial, Fin.sum_univ_succ]
    ring
  simp_rw [density]
  rw [integrate_moments coeff powers hz]
  norm_num [powers, coeff, cellMoment, Fin.sum_univ_succ]
  ring

/-- The full current Gram is the ambient physical energy on the sheared conductor. -/
theorem current_metric_physical (i : Fin 1 → ℝ) :
    energy currentMetric i = volumeEnergy (volume.restrict physicalDomain) (current i) := by
  rw [current_metric_eq, volumeEnergy, physicalDomain, integral_chart, RetainedBoxPhysical.domain]
  simp_rw [current_chart]
  rw [current_cell_energy i (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem restricted_current_metric_physical (i : Fin 1 → ℝ) :
    energy restrictedCurrentMetric i = volumeEnergy (volume.restrict physicalOmitted) (current i) := by
  rw [volumeEnergy, physicalOmitted, integral_chart, RetainedBoxPhysical.omitted]
  simp_rw [current_chart]
  rw [current_cell_energy i (by norm_num : (1 : ℝ) ≤ 2)]
  simp [restrictedCurrentMetric, mixed, dotProduct, mulVec]
  ring

theorem volume_metric_physical (e : Fin 2 → ℝ) :
    energy volumeMetric e = volumeEnergy (volume.restrict physicalDomain) (field e) := by
  rw [volume_metric_eq, volumeEnergy, physicalDomain, integral_chart, RetainedBoxPhysical.domain]
  simp_rw [field_chart]
  rw [field_cell_energy e (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [centeredMoment]
  ring

/-- The field energy on the actual upper-slab defect support has positive cross term. -/
theorem restricted_field_metric_physical (e : Fin 2 → ℝ) :
    energy restrictedFieldMetric e = volumeEnergy (volume.restrict physicalOmitted) (field e) := by
  rw [restrictedFieldMetric, symmetric_energy, volumeEnergy, physicalOmitted, integral_chart,
    RetainedBoxPhysical.omitted]
  simp_rw [field_chart]
  rw [field_cell_energy e (by norm_num : (1 : ℝ) ≤ 2)]
  norm_num [centeredMoment]
  ring

private theorem curl_energy (e : Fin 2 → ℝ) :
    volumeEnergy (volume.restrict physicalDomain) (curl e) = 2 * (e 1)^2 := by
  rw [volumeEnergy, physicalDomain, integral_chart]
  simp only [curl_chart, vector_norm_sq, zero_pow (by decide : 2 ≠ 0), zero_add, neg_sq]
  rw [setIntegral_const, smul_eq_mul, RetainedBoxPhysical.domain,
    RetainedBoxPhysical.cell_volume (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem field_metric_physical (e : Fin 2 → ℝ) :
    energy fieldMetric e = graphEnergy (volume.restrict physicalDomain) 1 (field e) (curl e) := by
  rw [graphEnergy, ← volume_metric_physical, curl_energy, field_metric_eq, volume_metric_eq]
  ring

end

end Max.CurvedSlabMetrics

/-- info: 'Max.CurvedSlabMetrics.volume_mask_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabMetrics.volume_mask_bound

/-- info: 'Max.CurvedSlabMetrics.graph_mask_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabMetrics.graph_mask_bound

/-- info: 'Max.CurvedSlabMetrics.volume_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabMetrics.volume_sharp

/-- info: 'Max.CurvedSlabMetrics.graph_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabMetrics.graph_sharp

/-- info: 'Max.CurvedSlabMetrics.volume_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabMetrics.volume_optimal

/-- info: 'Max.CurvedSlabMetrics.graph_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabMetrics.graph_optimal

/-- info: 'Max.CurvedSlabMetrics.current_metric_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabMetrics.current_metric_physical

/-- info: 'Max.CurvedSlabMetrics.restricted_current_metric_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabMetrics.restricted_current_metric_physical

/-- info: 'Max.CurvedSlabMetrics.volume_metric_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabMetrics.volume_metric_physical

/-- info: 'Max.CurvedSlabMetrics.restricted_field_metric_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabMetrics.restricted_field_metric_physical

/-- info: 'Max.CurvedSlabMetrics.field_metric_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabMetrics.field_metric_physical
