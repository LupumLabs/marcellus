import Navier.Analysis.ShearHalfTurn
import Navier.Analysis.ShearPairingDerivative

/-!
# The normalized fixed-time optimum

Define the value by the supremum over weak paths. At zero, fill in
the linear gain. A signed mild pair realizes this same function even
when the amplitude parameter is negative.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

def optimum (t ε : ℝ) :=
  sSup (energies (competitors forms t ε) reading t)

def normalized (p : ℝ × ℝ) :=
  if p.2 = 0 then G p.1 else optimum p.1 |p.2| / p.2^2

theorem normalized_even (t e : ℝ) : normalized (t,-e) = normalized (t,e) := by
  simp [normalized]

theorem normalized_zero (t : ℝ) : normalized (t,0) = G t := if_pos rfl

theorem normalized_physical (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ε^2 * normalized (t,ε) = optimum t ε := by
  simp only [normalized, if_neg he.ne', abs_of_pos he]
  field_simp

variable {T ε : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7)

def detectorCLM : Trajectory T →L[ℝ] ℝ :=
  (innerSL ℝ (observe (heatTime hT true) (seed hT).p)).comp
    ((observe (heatTime hT true)).mkContinuous 1 fun x => by
      rw [one_mul]; exact readout_le _ x.val)

theorem detectorCLM_apply (x : Trajectory T) :
    detectorCLM hT x = (coeff (1,1) x.val (heatTime hT true) 0).re := by
  change ⟪readout _ (detectorPath hT), readout _ x.val⟫_ℝ = _
  rw [real_inner_comm, readout_detector _ _ _ x.property.1 (detectorPath_terminal hT)]

structure Realizes (ε : ℝ) (z : Trajectory T × Trajectory T) : Prop where
  mem : (system hT).InRealBall z
  solves : (system hT).Solves ε z
  value : normalized (T,ε) = (detectorCLM hT z.1)^2

theorem realizes_nonneg (he : 0 ≤ ε) (checks : MildSystem.RealChecks ε) :
    ∃ z, Realizes hT ε z := by
  rcases he.eq_or_lt with rfl | pos
  · obtain ⟨z,⟨hz,hsol,_⟩,_⟩ := existsUnique hT le_rfl checks
    refine ⟨z,hz,hsol,?_⟩
    have ⟨hx,hy⟩ := hsol
    simp only [system, zero_smul, add_zero] at hx hy
    rw [normalized_zero, detectorCLM_apply, hx, hy, launch_gain]
  obtain ⟨z,⟨hz,sol,_,m⟩,_⟩ := maximum hT pos checks
  refine ⟨z,hz,sol,?_⟩
  have ht : 0 < T := by linarith [hT.1]
  have eq := m.physical.csSup_eq
  rw [← sensor_eq_reading ht m.selected.witness (right_mem_Icc.mpr ht.le), m.aligned,
    path_reading] at eq
  change optimum T ε =
    (coeff (1,1) (ε • z.1.val) (heatTime hT true) 0).re ^ 2 at eq
  rw [map_smul, ContinuousMap.smul_apply, PiLp.smul_apply, Complex.real_smul,
    Complex.re_ofReal_mul] at eq
  rw [normalized, if_neg pos.ne', abs_of_pos pos, eq, detectorCLM_apply]
  field_simp

theorem realizes (checks : MildSystem.RealChecks |ε|) : ∃ z, Realizes hT ε z := by
  obtain ⟨z,hz⟩ := realizes_nonneg hT (abs_nonneg _) checks
  rcases le_total 0 ε with he | he
  · rw [abs_of_nonneg he] at hz
    exact ⟨z,hz⟩
  rw [abs_of_nonpos he] at hz
  refine ⟨(halfTurn z.1,halfTurn z.2), turn_mem hT hz.mem, ?_, ?_⟩
  · simpa only [neg_neg] using turn_solves hT hz.solves
  · rw [← normalized_even, hz.value, detectorCLM_apply, detectorCLM_apply, halfTurn_reading]

end
end Navier.Shear.Nonlinear.Fourier


/-- info: 'Navier.Shear.Nonlinear.Fourier.normalized_physical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.normalized_physical

/-- info: 'Navier.Shear.Nonlinear.Fourier.realizes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.realizes
