import Navier.Semantics.CoupledAffine
import Navier.Semantics.AffineTail
import Mathlib.Tactic.FinCases

/-! Constant modes, signed forcing, endpoint remainders and a curvature consumer. -/

namespace Navier.Semantics.AffineExamples

open HybridModel FieldSampling CoupledAmount
open scoped NNReal

noncomputable section

private theorem primitive_constant {cells : ℕ} (c : Coefficients) (v t : ℝ) :
    AffineField.primitive c (fun _ : Fin cells => v) t = fun _ => t * v := by
  simp [AffineField.primitive, evolve_constant]
  rfl

private theorem secondPrimitive_constant {cells : ℕ} (c : Coefficients) (v t : ℝ) :
    AffineField.secondPrimitive c (fun _ : Fin cells => v) t = fun _ => t ^ 2 / 2 * v := by
  unfold AffineField.secondPrimitive
  simp_rw [primitive_constant]
  change (∫ u in (0 : ℝ)..t, u • (fun _ : Fin cells => v)) = _
  rw [intervalIntegral.integral_smul_const, integral_id]
  simp
  rfl

private theorem constant_value {cells : ℕ} (c : Coefficients) (n q v t : ℝ) :
    (⟨c, fun _ => n, fun _ => q, fun _ => v⟩ : AffineField cells).value t =
      fun _ => n + t * q + t ^ 2 / 2 * v := by
  have velocity : (⟨c, fun _ => n, fun _ => q, fun _ => v⟩ : AffineField cells).initialDerivative =
      fun _ => q := by
    ext j
    simp [AffineField.initialDerivative, generator_apply]
    ring
  simp only [AffineField.value, velocity, primitive_constant, secondPrimitive_constant]
  rfl

theorem constant_mode_retains_affine_source (c : Coefficients) (t : ℝ) :
    (⟨c, fun _ => 2, fun _ => 3, fun _ => -2⟩ : AffineField 2).value t =
      fun _ => 2 + 3 * t - t ^ 2 := by
  rw [constant_value]
  ext j
  ring

private theorem norm_two (r : Fin 2 → ℝ) : ‖r‖ = max |r 0| |r 1| := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg ((abs_nonneg (r 0)).trans (le_max_left _ _))).mpr
    intro j
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (norm_le_pi_norm r 0) (norm_le_pi_norm r 1)

private def signed : AffineField 2 where
  transport := ⟨1, 1, 0⟩
  initial j := if j = 0 then 1 else -1
  constant j := if j = 0 then -1 else 1
  slope j := if j = 0 then 2 else -2

private def weight : Field 2 := fun j => if j = 0 then 1 else 0

theorem signed_forcing_retains_second_derivative :
    HasDerivAt (fun t => sample weight (signed.first t)) 22 0 := by
  have derivative := signed.sample_second weight 0
  norm_num [AffineField.second, AffineField.initialSecond, AffineField.initialDerivative,
    evolve_zero, signed, weight, sample, generator_apply, Fin.sum_univ_succ,
    show (1 : Fin 2) + 1 = 0 from rfl,
    show (-1 - 1 : Fin 2) = 0 from rfl] at derivative ⊢
  exact derivative

theorem signed_forcing_caps : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 8),
    |sample weight (signed.first t)| ≤ 21 / 4 ∧ |sample weight (signed.second t)| ≤ 22 := by
  intro t ht
  have nonneg : ∀ j, 0 ≤ weight j := by intro j; dsimp [weight]; split <;> norm_num
  have total : ∑ j, weight j = 1 := by norm_num [weight, Fin.sum_univ_succ]
  have first := signed.sample_first_bound nonneg total ht
  have second := signed.sample_second_bound nonneg total ht.1
  norm_num [norm_two, signed, AffineField.initialDerivative, AffineField.initialSecond,
    generator_apply, show (1 : Fin 2) + 1 = 0 from rfl,
    show (-1 - 1 : Fin 2) = 0 from rfl] at first second
  exact ⟨first, second⟩

private def bath : Model 1 Unit where
  transport := ⟨0, 0, 0⟩
  weight _ _ := 1
  weight_nonneg _ _ := by norm_num
  weight_sum _ := by simp
  inverseVolume := ⟨1, by norm_num⟩
  saturation := 1
  conductance _ s := s ^ (1 / 3 : ℝ)

private def data : AffineData bath where
  initialField _ := 0
  initialStock _ := 1
  left _ := 1 / 4
  slope _ := 1 / 4

private theorem field_value (t : ℝ) : data.field.value t = fun _ => t / 4 + t ^ 2 / 8 := by
  have field : data.field = (⟨bath.transport, fun _ => 0, fun _ => 1 / 4, fun _ => 1 / 4⟩ : AffineField 1) := by
    simp [AffineData.field, data, bath]
  rw [field, constant_value]
  ext j
  ring

private def admitted : data.Admissible 1 where
  coefficient _ := 1
  law _ _ := by simp [bath]
  floor _ := ⟨5 / 8, by norm_num⟩
  upper _ := 1
  stocks _ t ht := by
    change t ∈ Set.Icc (0 : ℝ) 1 at ht
    have square : t ^ 2 ≤ t := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    change (5 / 8 : ℝ) ≤ 1 - t * (1 / 4) - t ^ 2 / 2 * (1 / 4) ∧
      1 - t * (1 / 4) - t ^ 2 / 2 * (1 / 4) ≤ 1
    constructor <;> nlinarith [ht.1, ht.2, sq_nonneg t]
  gap _ t ht := by
    change t ∈ Set.Icc (0 : ℝ) 1 at ht
    have square : t ^ 2 ≤ t := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    change 0 ≤ 1 - (1 : ℝ) * (∑ j : Fin 1, 1 * data.field.value t j) ∧
      1 - (1 : ℝ) * (∑ j : Fin 1, 1 * data.field.value t j) ≤ 1
    rw [field_value]
    simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
    constructor <;> nlinarith [ht.1, ht.2, sq_nonneg t]

private theorem zero_generator {cells : ℕ} (r : Field cells) : generator cells ⟨0, 0, 0⟩ r = 0 := by
  ext j
  simp [generator_apply]

theorem concrete_curvature_consumer :
    admitted.diffusionBounds.firstMax () = 1 / 2 ∧
      admitted.diffusionBounds.secondMax () = 1 / 4 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |(data.reconstruction 1).mismatch t ()| ≤
          admitted.diffusionBounds.curvature.envelope () t := by
  refine ⟨?_, ?_, fun t ht => admitted.diffusionBounds.curvature.mismatch_bound (by norm_num) () ht⟩
  · apply NNReal.coe_injective
    norm_num [AffineData.Admissible.diffusionBounds, AffineData.firstCap, AffineData.field,
      AffineField.initialDerivative, data, bath, zero_generator]
    rfl
  · apply NNReal.coe_injective
    norm_num [AffineData.Admissible.diffusionBounds, AffineData.secondCap, AffineData.field,
      AffineField.initialSecond, AffineField.initialDerivative, data, bath, zero_generator]
    rfl

private def decreasing : AffineData bath :=
  { data with left := fun _ => 2, slope := fun _ => -4 }

theorem decreasing_rate_crosses_zero :
    decreasing.rateCap 1 () = 2 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |2 - 4 * t| ≤ 2 := by
  constructor
  · norm_num [AffineData.rateCap, decreasing]
  · intro t ht
    have bound := decreasing.rate_bound 1 ht ()
    norm_num [decreasing, AffineData.rateCap] at bound
    convert! bound using 1
    congr 1
    ring

private def zeroAdmission : data.Admissible 0 where
  coefficient _ := 1
  law _ _ := by simp [bath]
  floor _ := ⟨1, by norm_num⟩
  upper _ := 1
  stocks _ t ht := by
    have time : t = 0 := le_antisymm ht.2 ht.1
    subst t
    norm_num [AffineData.reconstruction, Reconstruction.state, data]
  gap _ t ht := by
    have time : t = 0 := le_antisymm ht.2 ht.1
    subst t
    rw [data.initial]
    norm_num [Model.sample, bath, data]

theorem zero_duration_retains_initial_state :
    (data.reconstruction 0).state 0 = (fun p => Sum.elim data.initialField data.initialStock p) ∧
      zeroAdmission.diffusionBounds.curvature.budget () 0 = 0 := by
  exact ⟨data.initial 0, ResidualQuadrature.budget_zero _ _ _ _⟩

theorem heat_endpoint_degree_twelve {cells : ℕ} (rate : ℝ≥0)
    (initial constant slope : Field cells) {h : ℝ} (duration : 0 ≤ h)
    (admitted : (4 * (rate : ℝ)) * h / 14 < 1) :
    let p : AffineField cells := ⟨⟨rate, rate, 0⟩, initial, constant, slope⟩
    ‖p.value h - p.endpoint 11 h‖ ≤
      (AmountComparison.amount p.initialSecond * (4 * (rate : ℝ)) ^ 11 * h ^ 13 /
        Nat.factorial 13) / (1 - 4 * (rate : ℝ) * h / 14) := by
  dsimp only
  let p : AffineField cells := ⟨⟨rate, rate, 0⟩, initial, constant, slope⟩
  have cap : AffineField.generatorBound p.transport = 4 * (rate : ℝ) := by
    dsimp [AffineField.generatorBound, p]
    ring
  have bound := p.endpoint_error_geometric 11 duration (by
    norm_num [cap]
    exact admitted)
  norm_num [cap] at bound
  exact bound

theorem constant_mode_endpoint_exact (c : Coefficients) {h : ℝ} (duration : 0 ≤ h) :
    let p : AffineField 2 := ⟨c, fun _ => 2, fun _ => 3, fun _ => -2⟩
    p.value h = p.endpoint 1 h := by
  dsimp only
  let p : AffineField 2 := ⟨c, fun _ => 2, fun _ => 3, fun _ => -2⟩
  have second : p.initialSecond = fun _ => -2 := by
    ext j
    simp [p, AffineField.initialSecond, AffineField.initialDerivative, generator_apply]
    ring
  have annihilates : generator 2 p.transport p.initialSecond = 0 := by
    rw [second]
    ext j
    simp [generator_apply]
    ring
  have bound := p.endpoint_error 1 duration
  simpa only [pow_one, annihilates, norm_zero, zero_mul, zero_div,
    norm_le_zero_iff, sub_eq_zero] using bound

theorem signed_forcing_quadratic_endpoint {h : ℝ} (duration : 0 ≤ h) :
    ‖signed.value h - signed.endpoint 1 h‖ ≤ 88 * h ^ 3 / 6 := by
  have cap : ‖generator 2 signed.transport signed.initialSecond‖ = 88 := by
    norm_num [norm_two, signed, AffineField.initialSecond, AffineField.initialDerivative,
      generator_apply, show (1 : Fin 2) + 1 = 0 from rfl,
      show (-1 - 1 : Fin 2) = 0 from rfl]
  convert signed.endpoint_error 1 duration using 1
  norm_num [cap, Nat.factorial]

theorem pilot_tail_ratio {cells : ℕ} (grid : cells ≤ 32) {h : ℝ}
    (duration : 0 ≤ h) (cap : h ≤ 1 / 64) :
    4 * ((cells : ℝ) ^ 2 / 256) * h / 14 ≤ 1 / 56 := by
  have size : (cells : ℝ) ≤ 32 := by exact_mod_cast grid
  have square : (cells : ℝ) ^ 2 ≤ 1024 := by nlinarith [Nat.cast_nonneg (α := ℝ) cells]
  nlinarith [mul_le_mul_of_nonneg_right square duration]

theorem geometric_boundary_refused :
    ¬ (AffineField.generatorBound ⟨1, 1, 0⟩ * (7 / 2) / 14 < 1) := by
  norm_num [AffineField.generatorBound]

end
end Navier.Semantics.AffineExamples

/-- info: 'Navier.Semantics.AffineExamples.constant_mode_retains_affine_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineExamples.constant_mode_retains_affine_source

/-- info: 'Navier.Semantics.AffineExamples.signed_forcing_retains_second_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineExamples.signed_forcing_retains_second_derivative

/-- info: 'Navier.Semantics.AffineExamples.signed_forcing_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineExamples.signed_forcing_caps

/-- info: 'Navier.Semantics.AffineExamples.concrete_curvature_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineExamples.concrete_curvature_consumer

/-- info: 'Navier.Semantics.AffineExamples.decreasing_rate_crosses_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineExamples.decreasing_rate_crosses_zero

/-- info: 'Navier.Semantics.AffineExamples.zero_duration_retains_initial_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineExamples.zero_duration_retains_initial_state

/-- info: 'Navier.Semantics.AffineExamples.heat_endpoint_degree_twelve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineExamples.heat_endpoint_degree_twelve

/-- info: 'Navier.Semantics.AffineExamples.constant_mode_endpoint_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineExamples.constant_mode_endpoint_exact

/-- info: 'Navier.Semantics.AffineExamples.signed_forcing_quadratic_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineExamples.signed_forcing_quadratic_endpoint

/-- info: 'Navier.Semantics.AffineExamples.pilot_tail_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineExamples.pilot_tail_ratio

/-- info: 'Navier.Semantics.AffineExamples.geometric_boundary_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineExamples.geometric_boundary_refused
