import Navier.FreeSurfaceResponse.ExposureMoments.Model
import Navier.Semantics.FreeSurfacePhaseGeometry
import Navier.FreeSurface.PhaseEvaluation

/-! Interface for the phase evaluator. `EvaluatorSound` requires that
both Q48 intervals enclose `√2 (cos, sin)` of the lattice angle `dotAngle`, with endpoints
below `2^49`. `phaseEvaluator` is the integer model `PhaseModel.centers ± 64`. `phaseEvaluator_sound` discharges
the interface by `FreeSurfacePhaseGeometry.centers_error` and `reducedPhase_trig` (the content
of `FreeSurfacePhaseEnclosure.endpoints_bounds`), and `phaseEvaluator_captured` identifies it with the
captured `free_surface.phase.evaluate` by `PhaseSource.evaluate_total`. -/

namespace Navier.FreeSurfaceResponse.ExposureMoments

open Navier.FreeSurface Navier.Semantics

set_option autoImplicit false

noncomputable section

/-- `x` lies in the word interval over `2^q`. -/
def InWords (q : ℕ) (interval : Interval) (x : ℝ) : Prop :=
  (interval.1 : ℝ) / 2 ^ q ≤ x ∧ x ≤ interval.2 / 2 ^ q

/-- The lattice angle `2π (k · x) / 2^64`. -/
def latticeAngle (k : ℤ × ℤ) (x : ℕ × ℕ) : ℝ := FreeSurfacePhaseGeometry.dotAngle k.1 k.2 x.1 x.2

/-- The producer uses this enclosure over all naturals as its specification for `evaluate`. Its
link to the Rust evaluator, `phaseEvaluator_captured`, is on captured `u64` turn words. The
producer evaluates only at `centre`, reduced below `TURN = 2^64`. -/
structure EvaluatorSound (evaluate : Evaluator) : Prop where
  cosine : ∀ k x, InWords 48 (evaluate k x).1 (Real.sqrt 2 * Real.cos (latticeAngle k x))
  sine : ∀ k x, InWords 48 (evaluate k x).2 (Real.sqrt 2 * Real.sin (latticeAngle k x))
  bounded : ∀ k x, |(evaluate k x).1.1| < 2 ^ 49 ∧ |(evaluate k x).1.2| < 2 ^ 49 ∧
    |(evaluate k x).2.1| < 2 ^ 49 ∧ |(evaluate k x).2.2| < 2 ^ 49

end

/-- `PhaseModel.centers ± 64` at the reduced phase: the evaluator's integer model. -/
def phaseEvaluator : Evaluator := fun k x =>
  let c := PhaseModel.centers (PhaseModel.reducedPhase k.1 k.2 x.1 x.2)
  ((c.1 - 64, c.1 + 64), (c.2 - 64, c.2 + 64))

theorem reducedPhase_lt (k : ℤ × ℤ) (x : ℕ × ℕ) :
    PhaseModel.reducedPhase k.1 k.2 x.1 x.2 < PhaseModel.period := by
  unfold PhaseModel.reducedPhase
  have h0 : (0 : ℤ) ≤ (k.1 * x.1 + k.2 * x.2) % (PhaseModel.period : ℤ) :=
    Int.emod_nonneg _ (by norm_num [PhaseModel.period])
  have h1 : (k.1 * x.1 + k.2 * x.2) % (PhaseModel.period : ℤ) < PhaseModel.period :=
    Int.emod_lt_of_pos _ (by norm_num [PhaseModel.period])
  omega

private theorem centre_window {c : ℤ} {v : ℝ} (h : |(c : ℝ) / 2 ^ 48 - v| < 64 / 2 ^ 48) :
    InWords 48 (c - 64, c + 64) v := by
  have h' := abs_lt.mp h
  have e1 : ((c - 64 : ℤ) : ℝ) / 2 ^ 48 = (c : ℝ) / 2 ^ 48 - 64 / 2 ^ 48 := by push_cast; ring
  have e2 : ((c + 64 : ℤ) : ℝ) / 2 ^ 48 = (c : ℝ) / 2 ^ 48 + 64 / 2 ^ 48 := by push_cast; ring
  unfold InWords
  rw [e1, e2]
  constructor <;> linarith [h'.1, h'.2]

private theorem centre_bound {c : ℤ} {v : ℝ} (hv : |v| ≤ Real.sqrt 2)
    (h : |(c : ℝ) / 2 ^ 48 - v| < 64 / 2 ^ 48) : |c - 64| < 2 ^ 49 ∧ |c + 64| < 2 ^ 49 := by
  have hs : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h' := abs_lt.mp h
  have hv' := abs_le.mp hv
  have hp : (0 : ℝ) < 2 ^ 48 := by positivity
  have up : (c : ℝ) / 2 ^ 48 < 3 / 2 + 64 / 2 ^ 48 := by linarith [h'.2, hv'.2]
  have dn : -(3 / 2) - 64 / 2 ^ 48 < (c : ℝ) / 2 ^ 48 := by linarith [h'.1, hv'.1]
  have up' : (c : ℝ) < 3 * 2 ^ 47 + 64 := by
    have := mul_lt_mul_of_pos_right up hp
    rwa [div_mul_cancel₀ _ hp.ne', show (3 / 2 + 64 / 2 ^ 48 : ℝ) * 2 ^ 48 = 3 * 2 ^ 47 + 64 by
      norm_num] at this
  have dn' : -(3 * 2 ^ 47) - 64 < (c : ℝ) := by
    have := mul_lt_mul_of_pos_right dn hp
    rwa [div_mul_cancel₀ _ hp.ne', show (-(3 / 2) - 64 / 2 ^ 48 : ℝ) * 2 ^ 48 = -(3 * 2 ^ 47) - 64 by
      norm_num] at this
  have u : c < 3 * 2 ^ 47 + 64 := by exact_mod_cast up'
  have d : -(3 * 2 ^ 47) - 64 < c := by exact_mod_cast dn'
  constructor <;> rw [abs_lt] <;> constructor <;> omega

theorem abs_sqrt_two_mul_cos_le (θ : ℝ) : |Real.sqrt 2 * Real.cos θ| ≤ Real.sqrt 2 := by
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one θ)

theorem abs_sqrt_two_mul_sin_le (θ : ℝ) : |Real.sqrt 2 * Real.sin θ| ≤ Real.sqrt 2 := by
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one θ)

/-- The integer model of the phase evaluator satisfies the interface. -/
theorem phaseEvaluator_sound : EvaluatorSound phaseEvaluator := by
  have errors (k : ℤ × ℤ) (x : ℕ × ℕ) := by
    have e := FreeSurfacePhaseGeometry.centers_error _ (reducedPhase_lt k x)
    have t := FreeSurfacePhaseGeometry.reducedPhase_trig k.1 k.2 x.1 x.2
    rw [t.1, t.2] at e
    have hT : ((PhaseModel.scale : ℕ) : ℝ) = 2 ^ 48 := by norm_num [PhaseModel.scale]
    rw [hT] at e
    exact e
  refine ⟨fun k x => ?_, fun k x => ?_, fun k x => ?_⟩
  · exact centre_window (by simpa [latticeAngle] using (errors k x).1)
  · exact centre_window (by simpa [latticeAngle] using (errors k x).2)
  · have c := centre_bound (abs_sqrt_two_mul_cos_le _) (errors k x).1
    have s := centre_bound (abs_sqrt_two_mul_sin_le _) (errors k x).2
    exact ⟨c.1, c.2, s.1, s.2⟩

open Aeneas Aeneas.Std Result in
/-- The captured `phase::evaluate` returns `phaseEvaluator`. -/
theorem phaseEvaluator_captured (mode : Array Std.I32 2#usize)
    (coordinates : Array PhaseSource.Coordinate 2#usize) :
    ∃ returned, NavierFreeSurfacePhaseSource.free_surface.phase.evaluate mode coordinates = ok returned ∧
      let e := phaseEvaluator ((PhaseSource.arrayWord mode 0).val, (PhaseSource.arrayWord mode 1).val)
        ((PhaseSource.arrayWord coordinates 0).word.val, (PhaseSource.arrayWord coordinates 1).word.val)
      returned.cosine.lower.val = e.1.1 ∧ returned.cosine.upper.val = e.1.2 ∧
        returned.sine.lower.val = e.2.1 ∧ returned.sine.upper.val = e.2.2 := by
  obtain ⟨returned, called, endpoints⟩ := PhaseSource.evaluate_total mode coordinates
  exact ⟨returned, called, endpoints⟩

end Navier.FreeSurfaceResponse.ExposureMoments

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.reducedPhase_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.reducedPhase_lt

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.abs_sqrt_two_mul_cos_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.abs_sqrt_two_mul_cos_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.abs_sqrt_two_mul_sin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.abs_sqrt_two_mul_sin_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.phaseEvaluator_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.phaseEvaluator_sound

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.phaseEvaluator_captured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.phaseEvaluator_captured
