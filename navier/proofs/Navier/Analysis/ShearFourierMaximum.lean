import Navier.Analysis.ShearFourierEvolution
import Navier.Analysis.ShearFourierPhase

/-!
# Attainment and rigidity for the physical Fourier detector

Fix the observation time before optimizing. The two-dimensional
reference competes against every three-dimensional weak path in the
energy ball. A single translation aligns a tying path on the whole slab.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {T ε : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7)

def terminal : FullEnergy := eval hT T (seed hT).p

private theorem terminal_plane (k : K) :
    terminal hT (0,k) = (Real.sqrt 2)⁻¹ • detector k := by
  change lift (insert (clamp hT T) (seed hT).p) (0,k) = _
  rw [lift_insert_plane, readout_apply, clamp_terminal]
  exact congrArg ((Real.sqrt 2)⁻¹ • ·) (detectorPath_terminal hT k)

theorem terminal_reading (x : FullEnergy) : ⟪terminal hT, x⟫_ℝ = (sensor x).re := by
  have plane := plane_sum _ (lp.hasSum_inner (𝕜 := ℝ) (terminal hT) x) fun l hl => by
    change ⟪lift (insert (clamp hT T) (seed hT).p) l, x l⟫_ℝ = _
    rw [lift_insert_off _ _ l hl, inner_zero_left]
  rw [← plane.tsum_eq, tsum_eq_sum (s := {(1, 1), (-1, -1)})]
  · have dot (v : Vec) : ⟪(!₂[1,0,0] : Vec), v⟫_ℝ = (v 0).re := by
      simp [PiLp.inner_apply, Fin.sum_univ_three]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton, terminal_plane, terminal_plane,
      detector, detector, if_pos (Or.inl rfl), if_pos (Or.inr rfl),
      real_inner_smul_left, real_inner_smul_left, dot, dot]
    simp [sensor, div_eq_mul_inv]
    rw [show (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 by
      apply inv_eq_of_mul_eq_one_right
      rw [← mul_div_assoc, ← sq, Real.sq_sqrt (by norm_num)]
      norm_num]
    ring
  · intro k hk
    rw [terminal_plane, detector, if_neg (by simpa using hk), smul_zero, inner_zero_left]

def path (y : Trajectory T) (s : ℝ) := eval hT s y

theorem path_reading (y : Trajectory T) :
    sensor (path hT y T) = coeff (1,1) y.val (heatTime hT true) 0 := by
  change sensor (lift (insert (clamp hT T) y)) = _
  rw [sensor_physical, insert_apply, if_pos rfl, clamp_terminal]

/-- A scalar maximizer also realizes the modulus optimum. Every modulus
tie is a translated copy of the same trajectory through time T. -/
structure Maximum (ε : ℝ) (W : ℝ → FullEnergy) : Prop where
  selected : Selected forms T ε (terminal hT) W
  aligned : ‖sensor (W T)‖ = (sensor (W T)).re
  attained : IsGreatest (energies (competitors forms T ε) sensor T) (‖sensor (W T)‖^2)
  rigid : ∀ v ∈ competitors forms T ε, ‖sensor (v T)‖^2 = ‖sensor (W T)‖^2 →
    ∃ q : Circle, EqOn (fun s => translateEnergy q (v s)) W (Icc 0 T)

theorem maximum_of_selected {W : ℝ → FullEnergy} (hε : 0 < ε)
    (sel : Selected forms T ε (terminal hT) W) : Maximum hT ε W := by
  have phase (v) (hv : v ∈ competitors forms T ε) :
      ∃ u ∈ competitors forms T ε, ‖sensor (v T)‖ = ⟪terminal hT, u T⟫_ℝ := by
    simp_rw [terminal_reading]
    exact align v hv
  have bound : ‖sensor (W T)‖ = (sensor (W T)).re := by
    obtain ⟨u,hu,eq⟩ := phase W sel.witness
    apply le_antisymm _ (Complex.re_le_norm _)
    rw [← terminal_reading hT]
    exact (sel.greatest hε).2 ⟨u,hu,eq.symm⟩
  refine ⟨sel, bound, ?_, ?_⟩
  · rw [bound, ← terminal_reading hT]
    exact sel.modulus hε (terminal_reading hT) phase
  · intro v hv tie
    obtain ⟨q,hq⟩ := choose_phase (sensor (v T))
    refine ⟨q, sel.unique (translate_competitor q v hv) ?_⟩
    rw [terminal_reading, terminal_reading, sensor_translate, ← hq,
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp tie, bound]

theorem maximum (hε : 0 < ε) (checks : MildSystem.RealChecks ε) :
    ∃! z, (system hT).InRealBall z ∧ (system hT).Solves ε z ∧
      Coupled hT ε (ε • z.1) z.2 ∧ Maximum hT ε (path hT (ε • z.1)) := by
  obtain ⟨z, ⟨hz, sol, pair⟩, unique⟩ := existsUnique hT hε.le checks
  refine ⟨z, ⟨hz, sol, pair, maximum_of_selected hT hε ?_⟩, ?_⟩
  · have slab : T ∈ Icc (0 : ℝ) 0.7 := ⟨by linarith [hT.1], hT.2⟩
    exact (evolution hT).select slab hε.le checks (z := z)
      (by rw [system_eq]; exact hz) (by rw [system_eq]; exact sol)
  · exact fun y hy => unique y ⟨hy.1, hy.2.1, hy.2.2.1⟩

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.terminal_reading' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.terminal_reading

/-- info: 'Navier.Shear.Nonlinear.Fourier.maximum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.maximum
