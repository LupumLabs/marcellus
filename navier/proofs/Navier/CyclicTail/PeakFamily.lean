import Navier.CyclicTail.PeakCurvature
import Navier.CyclicTail.SwitchedRelaxation

/-!
# Amplitude reduction for the transient peak

, Checkerboard and variable amplitude. At equal absolute exposure,
only the scalar damping depends on the elapsed time.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

private theorem exp_semiconj {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] {j x y : E} (h : SemiconjBy j x y) :
    SemiconjBy j (NormedSpace.exp x) (NormedSpace.exp y) := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  exact SemiconjBy.tsum_right j (NormedSpace.expSeries_summable' x)
    (NormedSpace.expSeries_summable' y) fun n => (h.pow_right n).smul_right _

private theorem norm_neg_le (t a : ℝ) :
    ‖NormedSpace.exp (t • (-atAmplitude a))‖ ≤
      ‖NormedSpace.exp (t • (-atAmplitude (-a)))‖ := by
  have h : SemiconjBy checker.toContinuousLinearMap (t • (-atAmplitude a))
      (t • (-atAmplitude (-a))) := by
    unfold SemiconjBy
    apply ContinuousLinearMap.ext
    intro x
    simp only [mul_apply_eq_comp, smul_apply, neg_apply,
      LinearIsometry.coe_toContinuousLinearMap, map_smul, map_neg, checker_amplitude]
  refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have eq := DFunLike.congr_fun (exp_semiconj h).eq x
  simp only [mul_apply_eq_comp, LinearIsometry.coe_toContinuousLinearMap] at eq
  rw [← checker.norm_map (NormedSpace.exp (t • (-atAmplitude a)) x), eq]
  simpa only [checker.norm_map] using
    (NormedSpace.exp (t • (-atAmplitude (-a)))).le_opNorm (checker x)

/-- Exact comparison at the time needed by amplitude twenty. -/
theorem family_norm (t a : ℝ) :
    ‖Real.exp (t / 20) • NormedSpace.exp (t • (-atAmplitude a))‖ =
      Real.exp (-(19 / 20) * (t - t * |a| / 20)) * ‖weightedFlow (t * |a| / 20)‖ := by
  have sign : ‖NormedSpace.exp (t • (-atAmplitude a))‖ =
      ‖NormedSpace.exp (t • (-atAmplitude |a|))‖ := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    exact le_antisymm (norm_neg_le t a) (by simpa only [neg_neg] using norm_neg_le t (-a))
  rw [weightedFlow, norm_smul, sign, exposureFlow_const, exposureFlow_const,
    show t * |a| / 20 * 20 = t * |a| by ring]
  simp only [exposureFlow, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem family_le {t a : ℝ} (ht : 0 ≤ t) (ha : |a| ≤ 20) :
    ‖Real.exp (t / 20) • NormedSpace.exp (t • (-atAmplitude a))‖ ≤
      ‖weightedFlow (t * |a| / 20)‖ := by
  rw [family_norm]
  apply mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left ha ht]

theorem family_bound {c : ℝ} (endpoint : ∀ t : ℝ, 0 ≤ t → ‖weightedFlow t‖ ≤ c)
    {t a : ℝ} (ht : 0 ≤ t) (ha : |a| ≤ 20) :
    ‖Real.exp (t / 20) • NormedSpace.exp (t • (-atAmplitude a))‖ ≤ c :=
  (family_le ht ha).trans (endpoint _ (by positivity))

/-- The two collections of norms are cofinal. -/
theorem family_sup :
    sSup {v : ℝ | ∃ t a : ℝ, 0 ≤ t ∧ |a| ≤ 20 ∧
      ‖Real.exp (t / 20) • NormedSpace.exp (t • (-atAmplitude a))‖ = v} =
    sSup {v : ℝ | ∃ t : ℝ, 0 ≤ t ∧ ‖weightedFlow t‖ = v} := by
  apply csSup_eq_csSup_of_forall_exists_le
  · rintro _ ⟨t, a, ht, ha, rfl⟩
    exact ⟨_, ⟨t * |a| / 20, by positivity, rfl⟩, family_le ht ha⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t, 20, ht, by norm_num, rfl⟩, le_rfl⟩

theorem weightedFlow_pos (s : ℝ) : 0 < ‖weightedFlow s‖ := by
  haveI : Nontrivial Lattice := by
    obtain ⟨v, hv⟩ := exists_ne (0 : Vec)
    refine ⟨lp.single 2 (0 : Wave) v, 0, fun h => hv ?_⟩
    simpa using congrArg (fun x : Lattice => x 0) h
  have hu : IsUnit (NormedSpace.exp (s • (-atAmplitude 20))) :=
    NormedSpace.isUnit_exp_of_mem_ball (𝕂 := ℝ) (by simp [NormedSpace.expSeries_radius_eq_top])
  rw [weightedFlow, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hu.ne_zero)

/-- At positive time, an interior amplitude cannot attain the peak. -/
theorem family_lt {t a : ℝ} (ht : 0 < t) (ha : |a| < 20) :
    ‖Real.exp (t / 20) • NormedSpace.exp (t • (-atAmplitude a))‖ <
      ‖weightedFlow (t * |a| / 20)‖ := by
  rw [family_norm]
  apply mul_lt_of_lt_one_left (weightedFlow_pos _) (Real.exp_lt_one_iff.mpr ?_)
  linarith only [mul_lt_mul_of_pos_left ha ht]

/-- A positive-time maximizer uses an endpoint at the same maximizing time. -/
theorem family_peak_iff {c : ℝ} (endpoint : ∀ s : ℝ, 0 ≤ s → ‖weightedFlow s‖ ≤ c)
    {t a : ℝ} (ht : 0 < t) (ha : |a| ≤ 20) :
    ‖Real.exp (t / 20) • NormedSpace.exp (t • (-atAmplitude a))‖ = c ↔
      |a| = 20 ∧ ‖weightedFlow t‖ = c := by
  rcases ha.eq_or_lt with h | h
  · rw [family_norm, h, show t * 20 / 20 = t by ring]
    simp
  · have lt := (family_lt ht h).trans_le (endpoint _ (by positivity))
    simp only [lt.ne, h.ne, false_and]

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.family_norm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.family_norm

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.family_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.family_le

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.family_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.family_bound

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.family_sup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.family_sup

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.family_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.family_lt

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.family_peak_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.family_peak_iff

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_pos
