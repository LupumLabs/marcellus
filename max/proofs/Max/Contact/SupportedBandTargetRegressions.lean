import Max.Contact.SupportedBandTarget
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An exact supported-band example with a coupled metric and singular endpoints. -/

namespace Max.SupportedBandTarget.Regressions

set_option autoImplicit false

open BandResidualTarget Matrix Polynomial
open scoped Matrix

noncomputable section

private def shape : ℚ[X] := X * (1 - X)

private def shapeAt (t : ℝ) : ℝ := t * (1 - t)

@[simp] private theorem eval_shape (t : ℝ) : evalAt t shape = shapeAt t := by
  simp [shape, shapeAt]

private def model : Model (Fin 2) (Fin 2) (Fin 1) where
  lower := 0
  upper := 1
  residual := !![1, 0; 0, shape]
  target := !![1 + X, C (4 / 5) * shape]
  residualMetric := !![1, 3 / 5; 3 / 5, 1]
  targetMetric := !![1]

private theorem residual_at (t : ℝ) (x : Fin 2 → ℝ) :
    model.residualAt t x = ![x 0, shapeAt t * x 1] := by
  funext i
  fin_cases i <;>
    simp [model, Model.residualAt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, shape, shapeAt]

private theorem target_at (t : ℝ) (x : Fin 2 → ℝ) :
    model.targetAt t x = ![(1 + t) * x 0 + (4 / 5) * shapeAt t * x 1] := by
  funext i
  fin_cases i
  norm_num [model, Model.targetAt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, shape, shapeAt]

private theorem residual_form (x y : Fin 2 → ℝ) : metricForm ℝ model.residualMetric x y =
    (x 0 + (3 / 5) * x 1) * (y 0 + (3 / 5) * y 1) +
      ((4 / 5) * x 1) * ((4 / 5) * y 1) := by
  norm_num [model, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem target_form (x y : Fin 1 → ℝ) :
    metricForm ℝ model.targetMetric x y = x 0 * y 0 := by
  simp [model, Matrix.mulVec, dotProduct]

private theorem metrics : model.HasMetrics ℝ where
  residual :=
    { symm := ⟨fun x y => by rw [residual_form, residual_form]; ring⟩
      pos := by
        intro x hx
        rw [residual_form]
        by_cases h1 : x 1 = 0
        · have h0 : x 0 ≠ 0 := by
            intro h0
            apply hx
            funext i
            fin_cases i <;> assumption
          simpa [h1] using mul_self_pos.mpr h0
        · have h : (4 / 5 : ℝ) * x 1 ≠ 0 := mul_ne_zero (by norm_num) h1
          exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h) }
  target :=
    { symm := ⟨fun x y => by rw [target_form, target_form, mul_comm]⟩
      pos := by
        intro x hx
        rw [target_form]
        apply mul_self_pos.mpr
        intro h0
        apply hx
        funext i
        simpa only [Fin.eq_zero i, Pi.zero_apply] using h0 }

private theorem band_eq : model.band ℝ = Set.Icc 0 1 := by
  norm_num [model, Model.band]

private def load (p : ℚ[X]) : Fin 2 → ℚ[X] := ![1, p]

private theorem load_at (p : ℚ[X]) (t : ℝ) : evalAt t ∘ load p = ![1, evalAt t p] := by
  funext i
  fin_cases i <;> simp [load]

private def lift (p : ℚ[X]) : GenericLift model (load p) where
  denominator := shape
  numerator := ![shape, p]
  nonzero := by
    apply mul_ne_zero X_ne_zero
    intro h
    have eq := congrArg (evalAt (0 : ℝ)) h
    norm_num at eq
  identity := by
    funext i
    fin_cases i <;> simp [model, load, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul]

private def endpoints : Fin 2 → ℝ := ![0, 1]

private theorem coverage (p : ℚ[X]) (t : ℝ) (_ : t ∈ model.band ℝ)
    (root : evalAt t (lift p).denominator = 0) : t ∈ Set.range endpoints := by
  have eq : t * (1 - t) = 0 := by simpa [lift, shapeAt] using root
  rcases mul_eq_zero.mp eq with h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, (sub_eq_zero.mp h)⟩

private theorem endpoint_mem (i : Fin 2) : endpoints i ∈ model.band ℝ := by
  rw [band_eq]
  fin_cases i <;> norm_num [endpoints]

private def endpointField : Fin 2 → ℝ := ![1, 0]

private theorem endpoint_solution (i : Fin 2) :
    model.residualAt (endpoints i) endpointField = evalAt (endpoints i) ∘ load shape := by
  rw [residual_at, load_at, eval_shape]
  fin_cases i <;> simp [endpoints, endpointField, shapeAt]

private theorem solve_modulo_shape :
    model.residual *ᵥ (![1, 0] : Fin 2 → ℚ[X]) - load shape =
      shape • (![0, -1] : Fin 2 → ℚ[X]) := by
  funext i
  fin_cases i <;> simp [model, load, smul_eq_mul]

private def omitted : Fin 2 → ℝ := ![0, 1]

private theorem endpoint_kernel (i : Fin 2) : omitted ≠ 0 ∧
    model.residualAt (endpoints i) omitted = 0 := by
  refine ⟨fun h => by simpa [omitted] using congrFun h 1, ?_⟩
  funext j
  fin_cases i <;> fin_cases j <;> simp [residual_at, omitted, endpoints, shapeAt]

private theorem bad_solve_before_right (t : ℝ) (ht : t < 1) :
    evalAt t ∘ load X ∈ LinearMap.range (model.residualAt t) := by
  by_cases zero : t = 0
  · subst t
    refine ⟨endpointField, ?_⟩
    rw [residual_at, load_at, evalAt_X]
    simp [endpointField, shapeAt]
  · have nonzero : shapeAt t ≠ 0 := mul_ne_zero zero (sub_ne_zero.mpr ht.ne')
    refine ⟨![1, t / shapeAt t], ?_⟩
    rw [residual_at, load_at, evalAt_X]
    simp [mul_div_cancel₀ _ nonzero]

private theorem bad_right_incompatible :
    evalAt (1 : ℝ) ∘ load X ∉ LinearMap.range (model.residualAt (1 : ℝ)) := by
  rintro ⟨y, h⟩
  rw [residual_at, load_at, evalAt_X] at h
  have eq := congrFun h 1
  norm_num [shapeAt] at eq

private def middle : ℝ := 1 / 2

private theorem middle_mem : middle ∈ model.band ℝ := by
  rw [band_eq]
  norm_num [middle]

private def sharpDirection : Fin 2 → ℝ := ![-3 / 5, 4]

private def factor : Factor (Fin 2) (Fin 1) where
  retained := {0}
  entries := fun _ _ => 1 + X

private theorem factor_matrix : factor.matrix = !![1 + X, 0] := by
  ext i j
  fin_cases i
  fin_cases j <;> simp [Factor.matrix, factor]

private theorem retained_at (x : Fin 2 → ℝ) : factor.retainAt ℝ x = ![x 0, 0] := by
  funext i
  fin_cases i <;> simp [Factor.retainAt_apply, factor]

private theorem remainder_matrix : (factor.tailModel model).target = !![0, C (4 / 5) * shape] := by
  change model.target - factor.matrix * model.residual = _
  rw [factor_matrix]
  ext i j
  fin_cases i
  fin_cases j <;> simp [model]

private theorem coefficient_squares :
    C (4 / 5 : ℚ) * C (4 / 5 : ℚ) + C (3 / 5 : ℚ) * C (3 / 5 : ℚ) = 1 := by
  rw [← map_mul, ← map_mul, ← map_add, show (4 / 5 : ℚ) * (4 / 5) + (3 / 5) * (3 / 5) = 1 by
    norm_num, map_one]

private def certificate : TailCertificate model factor 1 where
  plainCount := 1
  intervalCount := 0
  plainWeights := fun _ => 1
  intervalWeights := 0
  plainRows := !![1, C (3 / 5) * shape]
  intervalRows := 0
  gainNonneg := by norm_num
  plainNonneg := by intro i; norm_num
  intervalNonneg := fun i => Fin.elim0 i
  identity := by
    simp only [Model.slack, remainder_matrix, weightedSquares, Matrix.mul_zero,
      smul_zero, add_zero, map_one, one_smul]
    change model.residualᵀ * model.residualMetric.map C * model.residual -
      _ * model.targetMetric.map C * _ = _
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [model, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_fin_one] <;> ring_nf
    calc
      _ = (1 - C (4 / 5) * C (4 / 5)) * shape ^ 2 := by ring
      _ = (C (3 / 5) * C (3 / 5)) * shape ^ 2 := by rw [← coefficient_squares]; ring
      _ = _ := by ring

private theorem remainder_at (t : ℝ) (x : Fin 2 → ℝ) :
    LocalResidualTarget.remainder (model.residualAt t) (model.targetAt t) (factor.factorAt t) x =
      ![(4 / 5) * shapeAt t * x 1] := by
  rw [← factor.tailModel_targetAt]
  funext i
  fin_cases i
  norm_num [Model.targetAt, remainder_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    shape, shapeAt]

/-- Both singular endpoints are covered by the explicit original-equation solves. -/
theorem accepts_singular_endpoints :
    HasCorrection model factor ℝ 1 (load shape) ∧
      ∀ i, omitted ≠ 0 ∧ model.residualAt (endpoints i) omitted = 0 ∧
        (∃! value, ∃ y, model.residualAt (endpoints i) y = evalAt (endpoints i) ∘ load shape ∧
          model.targetAt (endpoints i) y = value) ∧
        ∀ y, model.residualAt (endpoints i) y = evalAt (endpoints i) ∘ load shape →
          model.targetAt (endpoints i) y = ![1 + endpoints i] := by
  have accepted := HasCorrection.of_events certificate metrics (lift shape) endpoints
    (coverage shape) (fun i => ⟨endpointField, endpoint_solution i⟩)
  refine ⟨accepted, fun i => ?_⟩
  have unique := accepted.unique_target (endpoint_mem i)
  refine ⟨(endpoint_kernel i).1, (endpoint_kernel i).2, unique, fun y solution => ?_⟩
  have exactValue : model.targetAt (endpoints i) endpointField = ![1 + endpoints i] := by
    rw [target_at]
    simp [endpointField]
  exact unique.unique ⟨y, solution, rfl⟩ ⟨endpointField, endpoint_solution i, exactValue⟩

/-- A covering power and a single polynomial solve also cover both endpoints. -/
theorem accepts_compressed_endpoint_solves : HasCorrection model factor ℝ 1 (load shape) :=
  HasCorrection.of_compressed_events certificate metrics (lift shape)
    (h := shape) (cofactor := 1) (k := 1) (by decide) (by simp [lift]) solve_modulo_shape

private theorem sharp_tail_energy :
    let e := LocalResidualTarget.remainder (model.residualAt middle) (model.targetAt middle)
      (factor.factorAt middle) sharpDirection
    metricForm ℝ model.targetMetric e e = 16 / 25 := by
  dsimp only
  rw [remainder_at, target_form]
  norm_num [middle, shapeAt, sharpDirection]

private theorem sharp_residual_energy :
    let r := model.residualAt middle sharpDirection
    metricForm ℝ model.residualMetric r r = 16 / 25 := by
  dsimp only
  rw [residual_at, residual_form]
  norm_num [middle, shapeAt, sharpDirection]

/-- The two nonzero energies agree at the midpoint, making squared gain one sharp. -/
theorem original_metric_gain_sharp :
    HasTail model factor ℝ 1 ∧ ∀ g, HasTail model factor ℝ g → 1 ≤ g := by
  refine ⟨TailCertificate.sound certificate metrics, fun g tail => ?_⟩
  have bound := (HasTail.at tail middle_mem).bound sharpDirection
  change _ ≤ (g : ℝ) * _ at bound
  rw [sharp_tail_energy, sharp_residual_energy] at bound
  apply (Rat.cast_le (K := ℝ)).mp
  norm_num
  linarith only [bound]

private def middleField : Fin 2 → ℝ := ![1, 1]

private theorem solve_middle : model.residualAt middle middleField = evalAt middle ∘ load shape := by
  rw [residual_at, load_at, eval_shape]
  simp [middleField]

/-- The corrected estimate attains the certified bound for a nonzero original load. -/
theorem correction_attains_bound :
    let b := evalAt middle ∘ load shape
    let estimate := middleField + sharpDirection
    let direct : Fin 1 → ℝ := ![7]
    let error := LocalResidualTarget.corrected (model.residualAt middle) (model.targetAt middle)
      (factor.factorAt middle) b estimate direct - (direct + model.targetAt middle middleField)
    let residual := model.residualAt middle estimate - b
    metricForm ℝ model.targetMetric error error ≤ metricForm ℝ model.residualMetric residual residual ∧
      metricForm ℝ model.targetMetric error error = 16 / 25 ∧
      metricForm ℝ model.residualMetric residual residual = 16 / 25 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Rat.cast_one, one_mul] using
      accepts_singular_endpoints.1.corrected_error_le middle_mem solve_middle
        (middleField + sharpDirection) ![7]
  · rw [LocalResidualTarget.corrected_error_eq solve_middle, ← map_sub, add_sub_cancel_left]
    exact sharp_tail_energy
  · rw [← solve_middle, ← map_sub, add_sub_cancel_left]
    exact sharp_residual_energy

private theorem euclidean_form (x : Fin 2 → ℝ) :
    metricForm ℝ (1 : Matrix (Fin 2) (Fin 2) ℚ) x x = x 0 ^ 2 + x 1 ^ 2 := by
  simp [Matrix.one_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_two]

/-- The Euclidean squared gain `16/25` is too small in the submitted metric. -/
theorem euclidean_gain_does_not_transfer :
    (∀ (t : ℝ) (x : Fin 2 → ℝ),
      let e := LocalResidualTarget.remainder (model.residualAt t) (model.targetAt t)
        (factor.factorAt t) x
      let r := model.residualAt t x
      metricForm ℝ model.targetMetric e e ≤ (16 / 25) *
        metricForm ℝ (1 : Matrix (Fin 2) (Fin 2) ℚ) r r) ∧
      ¬ HasTail model factor ℝ (16 / 25) := by
  constructor
  · intro t x
    dsimp only
    rw [remainder_at, target_form, residual_at, euclidean_form]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      _ = (16 / 25 : ℝ) * ((shapeAt t * x 1) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by norm_num)
  · intro tooSmall
    exact (by norm_num : ¬ (1 : ℚ) ≤ 16 / 25) (original_metric_gain_sharp.2 _ tooSmall)

/-- The omitted coordinate has nonzero tail energy although its retained residual is zero. -/
theorem retained_residual_cannot_bound_tail :
    ¬ ∃ g : ℝ, ∀ t ∈ model.band ℝ, ∀ x,
      let e := LocalResidualTarget.remainder (model.residualAt t) (model.targetAt t)
        (factor.factorAt t) x
      let projected := factor.retainAt ℝ (model.residualAt t x)
      metricForm ℝ model.targetMetric e e ≤ g * metricForm ℝ model.residualMetric projected projected := by
  rintro ⟨g, bound⟩
  have inequality := bound middle middle_mem omitted
  dsimp only at inequality
  have zero : factor.retainAt ℝ (model.residualAt middle omitted) = 0 := by
    rw [residual_at, retained_at]
    funext i
    fin_cases i <;> simp [omitted]
  rw [zero, remainder_at, target_form] at inequality
  norm_num [middle, shapeAt, omitted] at inequality

/-- Solving the retained equation at the right endpoint leaves the original load incompatible. -/
theorem retained_solve_without_original_compatibility :
    HasTail model factor ℝ 1 ∧ Nonempty (GenericLift model (load X)) ∧
      (∀ t ∈ model.band ℝ, t < 1 → evalAt t ∘ load X ∈ LinearMap.range (model.residualAt t)) ∧
      (∃ y, factor.retainAt ℝ (model.residualAt (1 : ℝ) y) =
        factor.retainAt ℝ (evalAt (1 : ℝ) ∘ load X)) ∧
      (evalAt (1 : ℝ) ∘ load X ∉ LinearMap.range (model.residualAt (1 : ℝ))) ∧
      ¬ ∃ g, HasCorrection model factor ℝ g (load X) := by
  refine ⟨TailCertificate.sound certificate metrics, ⟨lift X⟩,
    fun t _ ht => bad_solve_before_right t ht, ⟨endpointField, ?_⟩, bad_right_incompatible, ?_⟩
  · rw [residual_at, load_at, evalAt_X, retained_at, retained_at]
    simp [endpointField]
  · rintro ⟨_, correction⟩
    exact bad_right_incompatible (correction.compatible 1 (endpoint_mem 1))

end

end Max.SupportedBandTarget.Regressions

/-- info: 'Max.SupportedBandTarget.Regressions.accepts_singular_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SupportedBandTarget.Regressions.accepts_singular_endpoints

/-- info: 'Max.SupportedBandTarget.Regressions.accepts_compressed_endpoint_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SupportedBandTarget.Regressions.accepts_compressed_endpoint_solves

/-- info: 'Max.SupportedBandTarget.Regressions.original_metric_gain_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SupportedBandTarget.Regressions.original_metric_gain_sharp

/-- info: 'Max.SupportedBandTarget.Regressions.correction_attains_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SupportedBandTarget.Regressions.correction_attains_bound

/-- info: 'Max.SupportedBandTarget.Regressions.euclidean_gain_does_not_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SupportedBandTarget.Regressions.euclidean_gain_does_not_transfer

/-- info: 'Max.SupportedBandTarget.Regressions.retained_residual_cannot_bound_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SupportedBandTarget.Regressions.retained_residual_cannot_bound_tail

/-- info: 'Max.SupportedBandTarget.Regressions.retained_solve_without_original_compatibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SupportedBandTarget.Regressions.retained_solve_without_original_compatibility
