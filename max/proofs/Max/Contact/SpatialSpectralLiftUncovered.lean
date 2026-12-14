import Max.Contact.SpatialSpectralLift
import Max.BackwardEuler.RecurrentStepCertificateRegressions
import Max.BackwardEuler.VariableStepStability

/-! # A physical mode outside the alternating certificate's interval

Two electric and two magnetic coordinates have identity masses. The diagonal curl has
singular frequencies 1 and 7/4. Each frozen edge has strict CFL slack even on the
second pair, but successive legal unit/half cycles amplify a fixed physical unit state.
-/

namespace Max.SpatialSpectralLiftUncovered

open RecurrentStepCertificate RecurrentStepCertificateRegressions SpatialSpectralLift
open scoped Matrix

set_option autoImplicit false

noncomputable section

abbrev AxisSpace := EuclideanSpace ℝ (Fin 2)

def curl : AxisSpace →ₗ[ℝ] AxisSpace := (Matrix.diagonal ![1, (7 / 4 : ℝ)]).toEuclideanLin

def axis (i : Fin 2) : AxisSpace := PiLp.single 2 i (1 : ℝ)

private theorem norm_axis (i : Fin 2) : ‖axis i‖ = 1 := by simp [axis]

private theorem adjoint_curl : curl.adjoint = curl := by
  unfold curl
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp

private theorem curl_axis (i : Fin 2) : curl (axis i) = (![1, (7 / 4 : ℝ)] i) • axis i := by
  apply PiLp.ext
  intro j
  change ((Matrix.diagonal ![1, (7 / 4 : ℝ)]) *ᵥ WithLp.ofLp (axis i)) j = _
  by_cases h : i = j
  · subst j
    simp [Matrix.mulVec_diagonal, axis]
  · simp [Matrix.mulVec_diagonal, axis, Ne.symm h]

/-- A genuine eigenpair of the mass-weighted stiffness lies outside the certified interval. -/
theorem uncovered : ¬ Covers curl (Set.Icc 0 1) := by
  intro cover
  have hi : axis 1 ≠ 0 := norm_pos_iff.mp (by rw [norm_axis]; norm_num)
  have h : curl.adjoint (curl (axis 1)) = (7 / 4 : ℝ) ^ 2 • axis 1 := by
    rw [adjoint_curl, curl_axis, map_smul, curl_axis, smul_smul, pow_two]
    rfl
  have := (cover (7 / 4) (by norm_num) ⟨axis 1, hi, h⟩).2
  norm_num at this

abbrev label (v w : Phase) (e : AlternatingEdge v w) : ℝ := e.label

/-- Every frozen step has at least the stated strict CFL margin in both modes. -/
theorem frozen_slack {v w : Phase} (e : AlternatingEdge v w) (i : Fin 2) :
    (15 / 64 : ℝ) ≤ 1 - (e.label * (![1, (7 / 4 : ℝ)] i)) ^ 2 / 4 := by
  cases e <;> fin_cases i <;> norm_num [AlternatingEdge.label]

/-- The mass-relative CFL inequality also holds for arbitrary mixtures of the two modes. -/
theorem physical_frozen_slack {v w : Phase} (e : AlternatingEdge v w) :
    VariableStepStability.CFL (innerₗ AxisSpace) (innerₗ AxisSpace) curl e.label (15 / 64) := by
  intro x
  simp only [StaggeredLeapfrog.stiffness_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hc (i : Fin 2) : (curl x) i = (![1, (7 / 4 : ℝ)] i) * x i :=
    Matrix.mulVec_diagonal ![1, (7 / 4 : ℝ)] (WithLp.ofLp x) i
  rw [hc, hc]
  cases e <;> norm_num [AlternatingEdge.label] <;> nlinarith only [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- The first physical pair inherits the gain of the certificate on the full interval. -/
theorem covered_pair_bound {v w : Phase} (p : Path AlternatingEdge v w) (z : ModalState) :
    ‖p.propagate (fieldEdge curl label) (modeEmbed (axis 0) (axis 0) z)‖ ≤
      (8 / 7 : ℝ) * ‖modeEmbed (axis 0) (axis 0) z‖ := by
  have hu : curl (axis 0) = (1 : ℝ) • axis 0 := curl_axis 0
  have hb : curl.adjoint (axis 0) = (1 : ℝ) • axis 0 := by rw [adjoint_curl]; exact hu
  rw [propagate_modeEmbed curl label hu hb, norm_modeEmbed (norm_axis _) (norm_axis _),
    norm_modeEmbed (norm_axis _) (norm_axis _)]
  exact alternating_path_bound_on_unit_interval 1 (by constructor <;> norm_num) p z

def cycles : ℕ → Path AlternatingEdge .beforeUnit .beforeUnit
  | 0 => .nil
  | n + 1 => ((cycles n).snoc .unit).snoc .half

def cycleMatrix : LeapfrogNeutralContact.Mat :=
  LeapfrogNeutralContact.step (1 / 2) (7 / 4) * LeapfrogNeutralContact.step 1 (7 / 4)

/-- The half-step acts on the left after the unit step. -/
theorem cycle_matrix_exact :
    cycleMatrix = !![-2813 / 4096, 315 / 512; 8043 / 65536, -12829 / 8192] := by
  norm_num [cycleMatrix, LeapfrogNeutralContact.step_matrix, Matrix.mul_fin_two]

theorem cycle_trace : cycleMatrix.trace = -18455 / 8192 ∧ cycleMatrix.trace < -2 := by
  norm_num [cycle_matrix_exact, Matrix.trace_fin_two]

theorem cycle_matrix_action (n : ℕ) (z : ModalState) :
    (cycles (n + 1)).propagate (alternatingStep (7 / 4)) z =
      cycleMatrix.toEuclideanLin ((cycles n).propagate (alternatingStep (7 / 4)) z) := by
  change modalStep ((1 / 2) * (7 / 4)) (modalStep (1 * (7 / 4)) _) = _
  rw [modalStep_eq_word_step, modalStep_eq_word_step]
  simp only [cycleMatrix, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private def orbit (n : ℕ) : ModalState :=
  (cycles n).propagate (alternatingStep (7 / 4)) (axis 1)

private theorem orbit_succ (n : ℕ) :
    (orbit (n + 1)) 0 = (-2813 / 4096) * (orbit n) 0 + (315 / 512) * (orbit n) 1 ∧
    (orbit (n + 1)) 1 = (8043 / 65536) * (orbit n) 0 + (-12829 / 8192) * (orbit n) 1 := by
  unfold orbit
  rw [cycle_matrix_action]
  simp [cycle_matrix_exact, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
    Fin.sum_univ_two]

private def signed (n : ℕ) : ℝ × ℝ :=
  (-((-1 : ℝ) ^ n) * (orbit n) 0, (-1 : ℝ) ^ n * (orbit n) 1)

private theorem signed_succ (n : ℕ) : signed (n + 1) =
    ((2813 / 4096) * (signed n).1 + (315 / 512) * (signed n).2,
     (8043 / 65536) * (signed n).1 + (12829 / 8192) * (signed n).2) := by
  obtain ⟨he, hb⟩ := orbit_succ n
  apply Prod.ext <;> simp only [signed, pow_succ, he, hb] <;> ring

private theorem signed_growth (n : ℕ) :
    0 ≤ (signed n).1 ∧ (12829 / 8192 : ℝ) ^ n ≤ (signed n).2 := by
  induction n with
  | zero => norm_num [signed, orbit, cycles, axis, PiLp.single_apply]
  | succ n ih =>
    rw [signed_succ, pow_succ]
    have hb := (pow_nonneg (by norm_num : (0 : ℝ) ≤ 12829 / 8192) n).trans ih.2
    constructor
    · exact add_nonneg (mul_nonneg (by norm_num) ih.1) (mul_nonneg (by norm_num) hb)
    · change _ ≤ 8043 / 65536 * (signed n).1 + 12829 / 8192 * (signed n).2
      rw [mul_comm ((12829 / 8192 : ℝ) ^ n)]
      exact (mul_le_mul_of_nonneg_left ih.2 (by norm_num)).trans
        (le_add_of_nonneg_left (mul_nonneg (by norm_num) ih.1))

private theorem modal_growth (n : ℕ) : (12829 / 8192 : ℝ) ^ n ≤ ‖orbit n‖ := by
  calc
    _ ≤ (signed n).2 := (signed_growth n).2
    _ ≤ |(signed n).2| := le_abs_self _
    _ = |(orbit n) 1| := by simp [signed, abs_mul, abs_pow]
    _ ≤ ‖orbit n‖ := PiLp.norm_apply_le (orbit n) 1

def initial : FieldState AxisSpace AxisSpace := modeEmbed (axis 1) (axis 1) (axis 1)

theorem initial_unit : ‖initial‖ = 1 := by
  rw [initial, norm_modeEmbed (norm_axis _) (norm_axis _), norm_axis]

/-- Growth in the full physical mass norm on the genuine path containing `2*n` edges. -/
theorem physical_growth (n : ℕ) :
    (12829 / 8192 : ℝ) ^ n ≤ ‖(cycles n).propagate (fieldEdge curl label) initial‖ := by
  have hu : curl (axis 1) = (7 / 4 : ℝ) • axis 1 := curl_axis 1
  have hb : curl.adjoint (axis 1) = (7 / 4 : ℝ) • axis 1 := by rw [adjoint_curl]; exact hu
  rw [initial, propagate_modeEmbed curl label hu hb, norm_modeEmbed (norm_axis _) (norm_axis _)]
  exact modal_growth n

/-- Even a bound valid on the whole proposed interval cannot certify this physical curl. -/
theorem physical_gain_unbounded (L : ℝ) :
    ∃ n, L * ‖initial‖ < ‖(cycles n).propagate (fieldEdge curl label) initial‖ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt L (by norm_num : (1 : ℝ) < 12829 / 8192)
  exact ⟨n, by rw [initial_unit, mul_one]; exact hn.trans_le (physical_growth n)⟩

end
end Max.SpatialSpectralLiftUncovered

/-- info: 'Max.SpatialSpectralLiftUncovered.uncovered' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SpatialSpectralLiftUncovered.uncovered

/-- info: 'Max.SpatialSpectralLiftUncovered.physical_frozen_slack' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SpatialSpectralLiftUncovered.physical_frozen_slack

/-- info: 'Max.SpatialSpectralLiftUncovered.covered_pair_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SpatialSpectralLiftUncovered.covered_pair_bound

/-- info: 'Max.SpatialSpectralLiftUncovered.cycle_trace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SpatialSpectralLiftUncovered.cycle_trace

/-- info: 'Max.SpatialSpectralLiftUncovered.cycle_matrix_action' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SpatialSpectralLiftUncovered.cycle_matrix_action

/-- info: 'Max.SpatialSpectralLiftUncovered.physical_gain_unbounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SpatialSpectralLiftUncovered.physical_gain_unbounded
