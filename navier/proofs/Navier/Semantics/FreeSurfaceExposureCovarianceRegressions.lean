import Navier.Semantics.FreeSurfaceExposureCovarianceEnclosure
import Navier.Semantics.FreeSurfaceExposureCovarianceCells

/-! Exact finite witnesses against the tempting forms of the exposure covariance calculus.
`U2` is the uniform two-point space, `Z4` the uniform four-point torus, and `W` its window
`{0, 1}` as the conditional weights `(1/2, 1/2, 0, 0)`. -/

namespace Navier.Semantics.FreeSurfaceExposureCovarianceRegressions

open Set FreeSurfaceExposureCovariance
open scoped BigOperators

set_option autoImplicit false

noncomputable section

def U2 : Weights (Fin 2) where
  p _ := 1 / 2
  nonneg _ := by norm_num
  total := by norm_num

def Z4 : Weights (Fin 4) where
  p _ := 1 / 4
  nonneg _ := by norm_num
  total := by norm_num

def W : Weights (Fin 4) where
  p := ![1 / 2, 1 / 2, 0, 0]
  nonneg i := by fin_cases i <;> norm_num
  total := by
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    norm_num

theorem U2_mean (f : Fin 2 → ℝ) : U2.mean f = (f 0 + f 1) / 2 := by
  simp only [Weights.mean, U2, Fin.sum_univ_two]
  ring

theorem Z4_mean (f : Fin 4 → ℝ) : Z4.mean f = (f 0 + f 1 + f 2 + f 3) / 4 := by
  simp only [Weights.mean, Z4, Fin.sum_univ_four]
  ring

theorem W_mean (f : Fin 4 → ℝ) : W.mean f = (f 0 + f 1) / 2 := by
  simp only [Weights.mean, W, Fin.sum_univ_four, Matrix.cons_val]
  ring

/-! ### S1: torus orthogonality does not give a nonnegative window change -/

def s1Retained : Fin 4 → ℝ := ![1, 0, -1, 0]

def s1Omitted : Fin 4 → ℝ := ![-1 / 2, 1 / 2, -1 / 2, 1 / 2]

theorem s1_torus_orthogonal :
    Z4.mean s1Retained = 0 ∧ Z4.mean s1Omitted = 0 ∧
      Z4.mean (fun i => s1Retained i * s1Omitted i) = 0 := by
  simp only [Z4_mean, s1Retained, s1Omitted, Matrix.cons_val]
  norm_num

theorem s1_window_moments :
    W.cov s1Retained s1Retained = 1 / 4 ∧ W.cov s1Omitted s1Omitted = 1 / 4 ∧
      W.cov s1Retained s1Omitted = -1 / 4 := by
  simp only [Weights.cov, W_mean, s1Retained, s1Omitted]
  norm_num

theorem s1_window_change : W.change s1Retained s1Omitted = -1 / 4 := by
  rw [Weights.change, s1_window_moments.2.2, s1_window_moments.2.1]
  norm_num

/-- The universal floor `ΔV ≥ -v` is attained. -/
theorem s1_window_floor_attained :
    W.change s1Retained s1Omitted = -W.cov s1Retained s1Retained := by
  rw [s1_window_change, s1_window_moments.1]
  norm_num

theorem torus_orthogonality_is_not_window_nonnegativity :
    ¬ ∀ r s : Fin 4 → ℝ, Z4.mean r = 0 → Z4.mean s = 0 → Z4.mean (fun i => r i * s i) = 0 →
      0 ≤ W.change r s := by
  intro h
  obtain ⟨hr, hs, hrs⟩ := s1_torus_orthogonal
  have := h s1Retained s1Omitted hr hs hrs
  rw [s1_window_change] at this
  norm_num at this

/-! ### S2: the verdict is not a function of `(v, t, eps)` -/

def s2Retained : Fin 2 → ℝ := ![0, 1]

def s2Plus : Fin 2 → ℝ := ![0, 1]

def s2Minus : Fin 2 → ℝ := ![0, -1]

theorem s2_energies :
    U2.cov s2Retained s2Retained = 1 / 4 ∧ U2.cov s2Plus s2Plus = 1 / 4 ∧
      U2.cov s2Minus s2Minus = 1 / 4 := by
  simp only [Weights.cov, U2_mean, s2Retained, s2Plus, s2Minus]
  norm_num

theorem s2_changes :
    U2.change s2Retained s2Plus = 3 / 4 ∧ U2.change s2Retained s2Minus = -1 / 4 := by
  simp only [Weights.change, Weights.cov, U2_mean, s2Retained, s2Plus, s2Minus]
  norm_num

theorem s2_verdicts :
    verdict (3 / 4) (3 / 4) (1 / 2) = .violation ∧ verdict (-1 / 4) (-1 / 4) (1 / 2) = .accept :=
  ⟨verdict_violation_iff.mpr ⟨⟨le_rfl, by norm_num⟩, Or.inr (by norm_num)⟩,
    verdict_accept_iff.mpr ⟨⟨le_rfl, by norm_num⟩, by norm_num, by norm_num⟩⟩

theorem verdict_is_not_function_of_energies :
    ¬ ∃ F : ℝ → ℝ → ℝ → Verdict, ∀ r s : Fin 2 → ℝ,
      F (U2.cov r r) (U2.cov s s) (1 / 2) = verdict (U2.change r s) (U2.change r s) (1 / 2) := by
  rintro ⟨F, hF⟩
  have hp := hF s2Retained s2Plus
  have hm := hF s2Retained s2Minus
  rw [s2_energies.1, s2_energies.2.1, s2_changes.1, s2_verdicts.1] at hp
  rw [s2_energies.1, s2_energies.2.2, s2_changes.2, s2_verdicts.2] at hm
  rw [hp] at hm
  exact Verdict.noConfusion hm

/-! ### S4: dropped between-cell term and wrong masses -/

def s4Retained : Fin 2 → ℝ := ![0, 1]

def s4Omitted : Fin 2 → ℝ := ![0, -1 / 2]

theorem s4_change : U2.change s4Retained s4Omitted = -3 / 16 := by
  simp only [Weights.change, Weights.cov, U2_mean, s4Retained, s4Omitted]
  norm_num

/-- Singleton cells have zero conditional covariance. -/
theorem U2_atom_cov (c : Fin 2) (f g : Fin 2 → ℝ) : U2.cellCov id c f g = 0 := by
  have hfilter : (Finset.univ.filter fun i : Fin 2 => id i = c) = {c} := by
    ext i
    simp
  simp only [Weights.cellCov, Weights.cellMean, Weights.cellMass, hfilter,
    Finset.sum_singleton, U2]
  norm_num
  left
  ring

theorem s4_cell_average :
    ∑ c, U2.cellMass id c * U2.cellChange id c s4Retained s4Omitted = 0 := by
  simp only [Weights.cellChange, U2_atom_cov]
  norm_num

theorem cell_average_is_not_exposure_change :
    ¬ ∀ r s : Fin 2 → ℝ, U2.change r s = ∑ c, U2.cellMass id c * U2.cellChange id c r s := by
  intro h
  have := h s4Retained s4Omitted
  rw [s4_change, s4_cell_average] at this
  norm_num at this

theorem s4_cell_average_verdict :
    verdict (-3 / 16) (-3 / 16) (1 / 8) = .violation ∧ verdict 0 0 (1 / 8) = .accept :=
  ⟨verdict_violation_iff.mpr ⟨⟨le_rfl, by norm_num⟩, Or.inl (by norm_num)⟩,
    verdict_accept_iff.mpr ⟨⟨le_rfl, by norm_num⟩, by norm_num, by norm_num⟩⟩

/-- The original durations `(1/4, 3/4)` in place of the clipped masses `(1/2, 1/2)`. -/
def unclipped : Weights (Fin 2) where
  p := ![1 / 4, 3 / 4]
  nonneg i := by fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_two]

theorem s4_mass_changes :
    U2.change s2Retained s2Plus = 3 / 4 ∧ unclipped.change s2Retained s2Plus = 9 / 16 := by
  refine ⟨s2_changes.1, ?_⟩
  simp only [Weights.change, Weights.cov, Weights.mean, unclipped, Fin.sum_univ_two,
    s2Retained, s2Plus]
  norm_num

theorem unclipped_masses_are_not_cell_masses :
    ¬ ∀ r s : Fin 2 → ℝ,
      verdict (U2.change r s) (U2.change r s) (5 / 8) =
        verdict (unclipped.change r s) (unclipped.change r s) (5 / 8) := by
  intro h
  have := h s2Retained s2Plus
  rw [s4_mass_changes.1, s4_mass_changes.2,
    verdict_violation_iff.mpr ⟨⟨le_rfl, by norm_num⟩, Or.inr (by norm_num)⟩,
    verdict_accept_iff.mpr ⟨⟨le_rfl, by norm_num⟩, by norm_num, by norm_num⟩] at this
  exact Verdict.noConfusion this

/-! ### S9: acceptance is inherited neither by sub- nor by super-windows -/

def s9Omitted : Fin 4 → ℝ := ![0, 1 / 2, 0, -1 / 2]

def s9Converse : Fin 4 → ℝ := ![1 / 2, 1 / 2, -1 / 2, -1 / 2]

theorem s9_changes :
    Z4.change s1Retained s9Omitted = 1 / 8 ∧ W.change s1Retained s9Omitted = -3 / 16 := by
  simp only [Weights.change, Weights.cov, Z4_mean, W_mean, s1Retained, s9Omitted,
    Matrix.cons_val]
  norm_num

theorem s9_converse_changes :
    W.change s1Retained s9Converse = 0 ∧ Z4.change s1Retained s9Converse = 3 / 4 := by
  simp only [Weights.change, Weights.cov, Z4_mean, W_mean, s1Retained, s9Converse,
    Matrix.cons_val]
  norm_num

theorem accept_is_not_inherited_by_subwindow :
    ¬ ∀ r s : Fin 4 → ℝ, verdict (Z4.change r s) (Z4.change r s) (1 / 8) = .accept →
      verdict (W.change r s) (W.change r s) (1 / 8) = .accept := by
  intro h
  have hz : verdict (Z4.change s1Retained s9Omitted) (Z4.change s1Retained s9Omitted) (1 / 8) =
      .accept := by
    rw [s9_changes.1]
    exact verdict_accept_iff.mpr ⟨⟨le_rfl, by norm_num⟩, by norm_num, le_rfl⟩
  have := (verdict_accept_iff.mp (h _ _ hz)).2.1
  rw [s9_changes.2] at this
  norm_num at this

theorem accept_is_not_inherited_by_superwindow :
    ¬ ∀ r s : Fin 4 → ℝ, verdict (W.change r s) (W.change r s) (1 / 8) = .accept →
      verdict (Z4.change r s) (Z4.change r s) (1 / 8) = .accept := by
  intro h
  have hw : verdict (W.change s1Retained s9Converse) (W.change s1Retained s9Converse) (1 / 8) =
      .accept := by
    rw [s9_converse_changes.1]
    exact verdict_accept_iff.mpr ⟨⟨le_rfl, by norm_num⟩, by norm_num, by norm_num⟩
  have := (verdict_accept_iff.mp (h _ _ hw)).2.2
  rw [s9_converse_changes.2] at this
  norm_num at this

/-! ### S10: violation completeness needs a closed interval of consistent values -/

/-- The two-source class `{s+, s-}` on `U2` has consistent values `{3/4, -1/4}`. -/
theorem s10_class_values :
    ({U2.change s2Retained s2Plus, U2.change s2Retained s2Minus} : Set ℝ) = {3 / 4, -1 / 4} := by
  rw [s2_changes.1, s2_changes.2]

theorem s10_class_facts :
    (∀ x ∈ ({3 / 4, -1 / 4} : Set ℝ), 1 / 5 < |x|) ∧
      IsLeast ({3 / 4, -1 / 4} : Set ℝ) (-1 / 4) ∧ IsGreatest ({3 / 4, -1 / 4} : Set ℝ) (3 / 4) ∧
      verdict (-1 / 4) (3 / 4) (1 / 5) = .unresolved := by
  refine ⟨?_, ⟨by simp, ?_⟩, ⟨by simp, ?_⟩, ?_⟩
  · intro x hx
    rcases hx with rfl | rfl
    · rw [abs_of_pos (by norm_num)]; norm_num
    · rw [abs_of_neg (by norm_num)]; norm_num
  · rintro x (rfl | hx)
    · norm_num
    · rw [Set.mem_singleton_iff.mp hx]
  · rintro x (rfl | hx)
    · exact le_rfl
    · rw [Set.mem_singleton_iff.mp hx]; norm_num
  · refine verdict_unresolved_iff.mpr ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · rintro ⟨_, h⟩; norm_num at h
    · rintro (h | h) <;> norm_num at h

theorem violation_is_not_complete_on_disconnected_class :
    ¬ ∀ (S : Set ℝ) (L U eps : ℝ), IsLeast S L → IsGreatest S U → 0 ≤ eps →
      (∀ x ∈ S, eps < |x|) → verdict L U eps = .violation := by
  intro h
  obtain ⟨hbad, hL, hU, hv⟩ := s10_class_facts
  have := h _ _ _ (1 / 5) hL hU (by norm_num) hbad
  rw [hv] at this
  exact Verdict.noConfusion this

/-- The ladder's interval form also needs the endpoints: a half-open class fails. -/
theorem violation_is_not_complete_on_open_interval :
    ¬ ∀ (S : Set ℝ) (L U eps : ℝ), S.OrdConnected → IsGLB S L → IsLUB S U → 0 ≤ eps →
      (∀ x ∈ S, eps < |x|) → verdict L U eps = .violation := by
  intro h
  have hbad : ∀ x ∈ Ico (-1 : ℝ) (-1 / 2), 1 / 2 < |x| := by
    intro x hx
    rw [abs_of_neg (by linarith [hx.2])]
    linarith [hx.2]
  have := h (Ico (-1) (-1 / 2)) (-1) (-1 / 2) (1 / 2) inferInstance (isGLB_Ico (by norm_num))
    (isLUB_Ico (by norm_num)) (by norm_num) hbad
  have hv := (verdict_violation_iff.mp this).2
  rcases hv with hv | hv <;> norm_num at hv

/-! ### S11: uniqueness needs completeness or a restriction to the strictness variants -/

theorem strictness_variants_fire_both_ways_on_reversed_input (a b : Bool) :
    acceptRaw a 2 0 1 ∧ violationRaw b 2 0 1 := by
  cases a <;> cases b <;> norm_num [acceptRaw, violationRaw]

theorem strict_rule_sound : (thresholdRule true true).Sound := by
  intro L U eps hw
  constructor
  · intro h x hx
    unfold thresholdRule at h
    split_ifs at h with h1 h2
    obtain ⟨hL, hU⟩ := h2
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro h
    unfold thresholdRule at h
    split_ifs at h with h1 h2 h3
    exact violation_sound (verdict_violation_iff.mpr ⟨hw, h3⟩)

theorem strict_rule_at_boundary :
    thresholdRule true true 1 1 1 = .unresolved ∧ verdict 1 1 1 = .accept :=
  ⟨by norm_num [thresholdRule, acceptRaw, violationRaw],
    verdict_accept_iff.mpr ⟨⟨le_rfl, by norm_num⟩, by norm_num, le_rfl⟩⟩

/-- S11 as stated: other sound rules exist, since disjointness is automatic for a function. -/
theorem intake_is_not_unique_sound_rule : ¬ ∀ R : Rule, R.Sound → R = verdict := by
  intro h
  have := congrFun (congrFun (congrFun (h _ strict_rule_sound) 1) 1) 1
  rw [strict_rule_at_boundary.1, strict_rule_at_boundary.2] at this
  exact Verdict.noConfusion this

open Classical in
/-- Decides point intervals, defers every proper interval. -/
def pointsOnly : Rule := fun L U eps =>
  if L = U then verdict L U eps else if U < L ∨ eps < 0 then .rejected else .unresolved

theorem pointsOnly_sound : pointsOnly.Sound := by
  intro L U eps _
  constructor
  · intro h
    unfold pointsOnly at h
    split_ifs at h with h1
    exact accept_sound h
  · intro h
    unfold pointsOnly at h
    split_ifs at h with h1
    exact violation_sound h

theorem pointsOnly_decides_points : pointsOnly.DecidesPoints := by
  intro x eps he
  simp only [pointsOnly, if_true]
  exact verdict_decides_points x eps he

theorem point_decision_is_not_uniqueness :
    ¬ ∀ R : Rule, R.Sound → R.DecidesPoints →
      ∀ L U eps, WellFormed L U eps → R L U eps = verdict L U eps := by
  intro h
  have := h pointsOnly pointsOnly_sound pointsOnly_decides_points 0 1 2 ⟨by norm_num, by norm_num⟩
  have hp : pointsOnly 0 1 2 = .unresolved := by norm_num [pointsOnly]
  rw [hp, verdict_accept_iff.mpr ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩] at this
  exact Verdict.noConfusion this

end
end Navier.Semantics.FreeSurfaceExposureCovarianceRegressions

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.U2_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.U2_mean

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.Z4_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.Z4_mean

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.W_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.W_mean

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s1_torus_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s1_torus_orthogonal

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s1_window_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s1_window_moments

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s1_window_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s1_window_change

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s1_window_floor_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s1_window_floor_attained

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.torus_orthogonality_is_not_window_nonnegativity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.torus_orthogonality_is_not_window_nonnegativity

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s2_energies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s2_energies

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s2_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s2_changes

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s2_verdicts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s2_verdicts

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.verdict_is_not_function_of_energies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.verdict_is_not_function_of_energies

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s4_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s4_change

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.U2_atom_cov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.U2_atom_cov

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s4_cell_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s4_cell_average

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.cell_average_is_not_exposure_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.cell_average_is_not_exposure_change

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s4_cell_average_verdict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s4_cell_average_verdict

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s4_mass_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s4_mass_changes

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.unclipped_masses_are_not_cell_masses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.unclipped_masses_are_not_cell_masses

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s9_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s9_changes

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s9_converse_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s9_converse_changes

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.accept_is_not_inherited_by_subwindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.accept_is_not_inherited_by_subwindow

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.accept_is_not_inherited_by_superwindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.accept_is_not_inherited_by_superwindow

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s10_class_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s10_class_values

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s10_class_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.s10_class_facts

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.violation_is_not_complete_on_disconnected_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.violation_is_not_complete_on_disconnected_class

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.violation_is_not_complete_on_open_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.violation_is_not_complete_on_open_interval

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.strictness_variants_fire_both_ways_on_reversed_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.strictness_variants_fire_both_ways_on_reversed_input

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.strict_rule_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.strict_rule_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.strict_rule_at_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.strict_rule_at_boundary

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.intake_is_not_unique_sound_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.intake_is_not_unique_sound_rule

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.pointsOnly_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.pointsOnly_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.pointsOnly_decides_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.pointsOnly_decides_points

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.point_decision_is_not_uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRegressions.point_decision_is_not_uniqueness
