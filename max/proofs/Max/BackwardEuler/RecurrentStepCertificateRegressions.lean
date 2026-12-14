import Max.BackwardEuler.LeapfrogModalStep
import Max.BackwardEuler.RecurrentStepCertificate

/-! # Exact controls for recurrent step certificates

The alternating control uses synchronized electric and magnetic amplitudes
in one mass-orthonormal mode. Its interval hypotheses concern that mode's
frequency. A physical residual must first be converted to a state defect
using `VariableStepDefect.state_defect_eq` or an equivalent state estimate.
-/

namespace Max.RecurrentStepCertificateRegressions

set_option autoImplicit false

open Max.RecurrentStepCertificate
open scoped BigOperators Matrix

noncomputable section

export Max.LeapfrogModalStep
  (ModalState modalStep modalStep_eq_word_step modalStep_coords modalStep_is_step modal_state_defect)

private theorem modal_norm_sq (z : ModalState) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

inductive Phase where
  | beforeUnit
  | beforeHalf

inductive AlternatingEdge : Phase → Phase → Type where
  | unit : AlternatingEdge .beforeUnit .beforeHalf
  | half : AlternatingEdge .beforeHalf .beforeUnit

def AlternatingEdge.label {v w : Phase} : AlternatingEdge v w → ℝ
  | .unit => 1
  | .half => 1 / 2

def alternatingStep (s : ℝ) (v w : Phase) (e : AlternatingEdge v w) :
    ModalState →ₗ[ℝ] ModalState :=
  modalStep (e.label * s)

private def phaseDenom (s : ℝ) : ℝ := 1 - s ^ 2 / 4

private def phaseDiag (s : ℝ) : ℝ := 1 - 7 * s ^ 2 / 16 + s ^ 4 / 32

private def phaseCross (s : ℝ) : Phase → ℝ
  | .beforeUnit => s ^ 3 / 32
  | .beforeHalf => -(s ^ 3 / 32)

/-- The report's `R₊` and `R₋`, at the vertices before the unit and half steps. -/
def alternatingEnergy (s : ℝ) (v : Phase) (z : ModalState) : ℝ :=
  (phaseDiag s * z 0 ^ 2 + 2 * phaseCross s v * z 0 * z 1 + phaseDenom s * z 1 ^ 2) /
    phaseDenom s

theorem alternating_energy_eq (s : ℝ) {v w : Phase} (e : AlternatingEdge v w) (z : ModalState) :
    alternatingEnergy s w (alternatingStep s v w e z) = alternatingEnergy s v z := by
  obtain ⟨he, hb⟩ := modalStep_coords (e.label * s) z
  simp only [alternatingStep, alternatingEnergy, he, hb]
  congr 1
  cases e <;> simp only [AlternatingEdge.label, phaseCross, phaseDiag, phaseDenom] <;> ring

private theorem quad_nonneg (a c d x y : ℝ) (hd : 0 < d) (hdet : 0 ≤ a * d - c ^ 2) :
    0 ≤ a * x ^ 2 + 2 * c * x * y + d * y ^ 2 := by
  apply nonneg_of_mul_nonneg_right ?_ hd
  rw [show d * (a * x ^ 2 + 2 * c * x * y + d * y ^ 2) =
    (d * y + c * x) ^ 2 + (a * d - c ^ 2) * x ^ 2 by ring]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))

theorem alternating_energy_bounds_on_unit_interval (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (v : Phase) (z : ModalState) :
    (7 / 9 : ℝ) * ‖z‖ ^ 2 ≤ alternatingEnergy s v z ∧
      alternatingEnergy s v z ≤ (64 / 63 : ℝ) * ‖z‖ ^ 2 := by
  have hs2 : s ^ 2 ≤ 1 := by
    simpa using (sq_le_sq₀ hs.1 zero_le_one).2 hs.2
  have hgap : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr hs2
  have hd : 0 < phaseDenom s := by dsimp [phaseDenom]; linarith
  have hlo : 0 ≤ (phaseDiag s - (7 / 9) * phaseDenom s) *
      (phaseDenom s - (7 / 9) * phaseDenom s) - (phaseCross s v) ^ 2 := by
    -- Exact determinant numerator expanded in the nonnegative variable `1 - s²`.
    rw [show (phaseDiag s - (7 / 9) * phaseDenom s) *
        (phaseDenom s - (7 / 9) * phaseDenom s) - (phaseCross s v) ^ 2 =
      (63 + 2787 * (1 - s ^ 2) + 1021 * (1 - s ^ 2) ^ 2 + 225 * (1 - s ^ 2) ^ 3) / 82944 by
      cases v <;> simp only [phaseDiag, phaseDenom, phaseCross] <;> ring]
    positivity
  have hhi : 0 ≤ ((64 / 63) * phaseDenom s - phaseDiag s) *
      ((64 / 63) * phaseDenom s - phaseDenom s) - (-phaseCross s v) ^ 2 := by
    rw [show ((64 / 63) * phaseDenom s - phaseDiag s) *
        ((64 / 63) * phaseDenom s - phaseDenom s) - (-phaseCross s v) ^ 2 =
      (1024 + 3143 * s ^ 2 + 4976 * s ^ 2 * (1 - s ^ 2) +
        3465 * s ^ 2 * (1 - s ^ 2) * (1 + s ^ 2)) / 4064256 by
      cases v <;> simp only [phaseDiag, phaseDenom, phaseCross] <;> ring]
    positivity
  have lo := quad_nonneg _ _ _ (z 0) (z 1) (by linarith only [hd]) hlo
  have hi := quad_nonneg _ _ _ (z 0) (z 1) (by linarith only [hd]) hhi
  rw [modal_norm_sq, alternatingEnergy]
  exact ⟨(le_div_iff₀ hd).2 (by nlinarith only [lo]), (div_le_iff₀ hd).2 (by nlinarith only [hi])⟩

/-- Both edges are exact isometries in their respective phase metrics. -/
def alternatingCertificateOnUnitInterval (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Certificate (alternatingStep s) (7 / 9) (64 / 63) where
  energy := alternatingEnergy s
  lower_pos := by norm_num
  lower_le_upper := by norm_num
  lower v z := (alternating_energy_bounds_on_unit_interval s hs v z).1
  upper v z := (alternating_energy_bounds_on_unit_interval s hs v z).2
  edge_le e z := (alternating_energy_eq s e z).le

/-- The same gain applies from either phase for any number of edges. -/
theorem alternating_path_bound_on_unit_interval (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {v w : Phase} (p : Path AlternatingEdge v w) (z : ModalState) :
    ‖p.propagate (alternatingStep s) z‖ ≤ (8 / 7 : ℝ) * ‖z‖ :=
  (alternatingCertificateOnUnitInterval s hs).norm_propagate_le (by norm_num) (by norm_num) p z

theorem alternating_defect_bound_on_unit_interval (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {v w : Phase} (p : Path AlternatingEdge v w) (d : Fin p.length → ModalState)
    {z : ModalState} {initial total : ℝ} (hz : ‖z‖ ≤ initial) (hd : (∑ j, ‖d j‖) ≤ total) :
    ‖p.evolve (alternatingStep s) d z‖ ≤ (8 / 7 : ℝ) * (initial + total) :=
  Path.norm_evolve_le_radius (alternatingStep s) (by norm_num)
    (alternating_path_bound_on_unit_interval s hs) p d z hz hd

private theorem unit_interval_of_half_le {s : ℝ} (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1) :
    s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(show (0 : ℝ) ≤ 1 / 2 by norm_num).trans hs.1, hs.2⟩

theorem alternating_energy_bounds (s : ℝ) (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1)
    (v : Phase) (z : ModalState) :
    (7 / 9 : ℝ) * ‖z‖ ^ 2 ≤ alternatingEnergy s v z ∧
      alternatingEnergy s v z ≤ (64 / 63 : ℝ) * ‖z‖ ^ 2 :=
  alternating_energy_bounds_on_unit_interval s (unit_interval_of_half_le hs) v z

/-- Both edges are exact isometries in their respective phase metrics. -/
def alternatingCertificate (s : ℝ) (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1) :
    Certificate (alternatingStep s) (7 / 9) (64 / 63) :=
  alternatingCertificateOnUnitInterval s (unit_interval_of_half_le hs)

/-- The same gain applies from either phase for any number of edges. -/
theorem alternating_path_bound (s : ℝ) (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1)
    {v w : Phase} (p : Path AlternatingEdge v w) (z : ModalState) :
    ‖p.propagate (alternatingStep s) z‖ ≤ (8 / 7 : ℝ) * ‖z‖ :=
  alternating_path_bound_on_unit_interval s (unit_interval_of_half_le hs) p z

theorem alternating_defect_bound (s : ℝ) (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1)
    {v w : Phase} (p : Path AlternatingEdge v w) (d : Fin p.length → ModalState)
    {z : ModalState} {initial total : ℝ} (hz : ‖z‖ ≤ initial) (hd : (∑ j, ‖d j‖) ≤ total) :
    ‖p.evolve (alternatingStep s) d z‖ ≤ (8 / 7 : ℝ) * (initial + total) :=
  alternating_defect_bound_on_unit_interval s (unit_interval_of_half_le hs) p d hz hd

private def twoStep : Path AlternatingEdge .beforeUnit .beforeUnit :=
  (Path.nil.snoc AlternatingEdge.unit).snoc AlternatingEdge.half

private def twoStepDefects (offPhase final : ModalState) : Fin twoStep.length → ModalState :=
  fun j => Fin.cases (motive := fun _ => ModalState) offPhase (fun _ => final) j

/-- The first defect starts at the half-step phase. The final one has an empty suffix. -/
theorem two_step_defects (s : ℝ) (offPhase final : ModalState) :
    twoStep.evolve (alternatingStep s) (twoStepDefects offPhase final) 0 =
      modalStep ((1 / 2) * s) offPhase + final := by
  simp [twoStep, twoStepDefects, Path.evolve, alternatingStep, AlternatingEdge.label]
  rfl

theorem off_phase_injection :
    ‖twoStep.evolve (alternatingStep 1) (twoStepDefects (WithLp.toLp 2 ![0, 1]) 0) 0‖ ^ 2 =
      (65 / 64 : ℝ) := by
  rw [two_step_defects, add_zero, modal_norm_sq]
  obtain ⟨he, hb⟩ := modalStep_coords ((1 / 2) * 1) (WithLp.toLp 2 ![0, 1])
  rw [he, hb]
  norm_num [WithLp.toLp]

private def StationaryEdge (_ _ : Unit) := Unit

private def stationaryStep (v w : Unit) (_ : StationaryEdge v w) : ℝ →ₗ[ℝ] ℝ := LinearMap.id

private def stationaryPath : ℕ → Path StationaryEdge () ()
  | 0 => .nil
  | n + 1 => (stationaryPath n).snoc ()

private theorem stationary_length (n : ℕ) : (stationaryPath n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [stationaryPath, Path.length, ih]

private theorem stationary_evolve (n : ℕ) (δ : ℝ) :
    (stationaryPath n).evolve stationaryStep (fun _ => δ) 0 = (n : ℝ) * δ := by
  induction n with
  | zero => simp [stationaryPath, Path.evolve]
  | succ n ih =>
    simp [stationaryPath, Path.evolve, stationaryStep, Function.comp_def, ih, Nat.cast_succ, add_mul]

/-- A stationary mode attains arbitrarily large error at a fixed total squared budget. -/
theorem squared_budget_counterexample (k : ℕ) (hk : 0 < k) :
    let p := stationaryPath (k ^ 2)
    let d : Fin p.length → ℝ := fun _ => 1 / (k : ℝ)
    (∑ j, ‖d j‖ ^ 2) = 1 ∧ p.evolve stationaryStep d 0 = (k : ℝ) := by
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  dsimp only
  constructor
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, stationary_length, nsmul_eq_mul,
      Nat.cast_pow, Real.norm_of_nonneg (div_nonneg zero_le_one hk₀.le)]
    field_simp
  · rw [stationary_evolve, Nat.cast_pow]
    field_simp

end

end Max.RecurrentStepCertificateRegressions

/-- info: 'Max.RecurrentStepCertificateRegressions.alternating_defect_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RecurrentStepCertificateRegressions.alternating_defect_bound

/-- info: 'Max.RecurrentStepCertificateRegressions.off_phase_injection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RecurrentStepCertificateRegressions.off_phase_injection

/-- info: 'Max.RecurrentStepCertificateRegressions.squared_budget_counterexample' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RecurrentStepCertificateRegressions.squared_budget_counterexample
