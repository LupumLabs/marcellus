import Navier.Semantics.RadauHistoryContraction.DampedAccuracy
import Navier.Semantics.RadauReserveTail.StageBudget
import Navier.Semantics.RadauReserveTail.UniformBudget

/-! Time-uniform funding for the actual frozen-predictor Radau stages. -/

namespace Navier.Semantics.RadauReserveTail

set_option autoImplicit false

open RadauHistoryContraction

noncomputable section

section Source

variable {L R P : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The frozen cross-port inputs and the outputs of the three accepted local solves. -/
def smallStepWaves (A : Port L P) (B : Port R P) (h : ℝ) (Y : CoupledHistory L R P) :
    WindowWaves P where
  incomingL := coarseWave B.output Y
  incomingR := fineWave A.output Y
  outgoingL i := A.output (coarseStages A B h Y i)
  outgoingR i := B.output (fineStages A B h Y i)

/-- Reserve the full frozen proposal and deposit the accepted outgoing work. -/
def smallStepSource (A : Port L P) (B : Port R P) (h : ℝ) (hh : 0 ≤ h) :
    Source (CoupledHistory L R P) ℝ where
  next := macroStep A B h
  reserve Y := (smallStepWaves A B h Y).reserve h
  deposit Y := (smallStepWaves A B h Y).deposit h
  reserve_nonneg Y := (smallStepWaves A B h Y).reserve_nonneg hh
  deposit_nonneg Y := (smallStepWaves A B h Y).deposit_nonneg hh

theorem smallStepSource_state (A : Port L P) (B : Port R P) (h : ℝ) (hh : 0 ≤ h)
    (x : L × R) (n : ℕ) :
    (smallStepSource A B h hh).state (startupHistory A B h x) n = numericalHistory A B h x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change macroStep A B h ((smallStepSource A B h hh).state (startupHistory A B h x) n) = _
    rw [ih, numericalHistory_succ]

end Source

variable {L R P : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup R] [InnerProductSpace ℝ R] [CompleteSpace R]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

private theorem observed_reference_quadratic (A : Port L P) (B : Port R P) (x : L × R)
    (C : (L × R) →L[ℝ] P) (contract : ∀ y, ‖C y‖ ≤ ‖y‖) {t h U : ℝ}
    (ht : 0 ≤ t) (hh : 0 ≤ h) (hs : h ≤ 1 / 1024)
    (hU : 0 ≤ U) (size : Real.exp (-t) * ‖x‖ ≤ U) :
    ∃ p : Quadratic, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      |‖C (reference A B x (t + θ * h))‖ ^ 2 - p.eval θ| ≤ 40 * U ^ 2 * h ^ 3 := by
  let z := reference A B x t
  let v := generator A B z
  let a := generator A B v
  have hz : ‖z‖ ≤ U := (reference_norm_le A B x ht).trans size
  have hv : ‖v‖ ≤ 3 * U :=
    (generator_bound A B z).trans (mul_le_mul_of_nonneg_left hz (by norm_num))
  have ha : ‖C a‖ ≤ 9 * U := calc
    _ ≤ ‖a‖ := contract a
    _ ≤ 3 * ‖v‖ := generator_bound A B v
    _ ≤ 3 * (3 * U) := mul_le_mul_of_nonneg_left hv (by norm_num)
    _ = _ := by ring
  have hc : ‖(1 / 2 : ℝ) • C a‖ ≤ 9 / 2 * U := by
    rw [norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith only [ha]
  refine ⟨sqNormQuadratic h (C z) (C v) ((1 / 2 : ℝ) • C a), ?_⟩
  intro θ hθ
  let δ := h * θ
  have hδ : 0 ≤ δ := mul_nonneg hh hθ.1
  have hδh : δ ≤ h := mul_le_of_le_one_right hh hθ.2
  rw [mul_comm θ h]
  apply sqNormQuadratic_error hU hh hs hθ ((contract z).trans hz) ((contract v).trans hv) hc
  have taylor := reference_taylor2_of_nonneg A B x ht hδ
  change ‖reference A B x (t + δ) - (z + δ • v + (δ ^ 2 / 2) • a)‖ ≤
    (27 * δ ^ 3 / 6) * (Real.exp (-t) * ‖x‖) at taylor
  have hδ3 : 27 * δ ^ 3 / 6 ≤ 5 * h ^ 3 := by
    linarith only [pow_le_pow_left₀ hδ hδh 3, pow_nonneg hh 3]
  calc
    _ = ‖C (reference A B x (t + δ) - (z + δ • v + (δ ^ 2 / 2) • a))‖ := by
      change ‖C (reference A B x (t + δ)) - (C z + δ • C v + δ ^ 2 • ((1 / 2 : ℝ) • C a))‖ = _
      simp only [map_sub, map_add, map_smul, smul_smul, div_eq_mul_inv, one_mul]
    _ ≤ ‖reference A B x (t + δ) - (z + δ • v + (δ ^ 2 / 2) • a)‖ := contract _
    _ ≤ (27 * δ ^ 3 / 6) * (Real.exp (-t) * ‖x‖) := taylor
    _ ≤ (5 * h ^ 3) * U := mul_le_mul hδ3 size (by positivity) (by positivity)
    _ = _ := by ring

private theorem reference_wave_energy_le (A : Port L P) (B : Port R P) (x : L × R)
    {t s M U : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hM : 0 ≤ M)
    (size : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 ≤ M ^ 2) (decay : Real.exp (-t) * M ≤ U) :
    ‖A.output (reference A B x s).1‖ ^ 2 + ‖B.output (reference A B x s).2‖ ^ 2 ≤ U ^ 2 := calc
  _ ≤ ‖(reference A B x s).1‖ ^ 2 + ‖(reference A B x s).2‖ ^ 2 :=
    add_le_add (pow_le_pow_left₀ (norm_nonneg _) (A.output_le _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (B.output_le _) 2)
  _ ≤ (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) * Real.exp (-2 * s) :=
    reference_energy_le A B x (ht.trans hts)
  _ ≤ M ^ 2 * Real.exp (-2 * t) :=
    mul_le_mul size (Real.exp_le_exp.mpr (by linarith only [hts])) (Real.exp_nonneg _) (sq_nonneg _)
  _ = (Real.exp (-t) * M) ^ 2 := by
    rw [show -2 * t = -t + -t by ring, Real.exp_add]
    ring
  _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _) hM) decay 2

private theorem small_step_envelopes (A : Port L P) (B : Port R P) (x : L × R)
    {h M : ℝ} (hh : 0 < h) (hs : h ≤ 1 / 1024) (hM : 0 ≤ M)
    (size : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 ≤ M ^ 2) (n : ℕ) :
    let s := smallStepSource A B h hh.le
    let Y := s.state (startupHistory A B h x) n
    s.reserve Y ≤ M ^ 2 * h * (1 + (171 / 8 + 4 * 2831) * h ^ 3 + 2 * 2831 ^ 2 * h ^ 6) ∧
      -(21032 * M ^ 2 * h ^ 4 * (1 - h / 2) ^ (2 * n)) ≤ s.work Y := by
  let t := (n : ℝ) * h
  let U := M * (1 - h / 2) ^ n
  let refL := fun θ : ℝ => A.output (reference A B x (t + θ * h)).1
  let refR := fun θ : ℝ => B.output (reference A B x (t + θ * h)).2
  let w := smallStepWaves A B h (numericalHistory A B h x n)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hq : 0 ≤ 1 - h / 2 := by linarith only [hs]
  have hq' : 1 - h / 2 ≤ 1 := by linarith only [hh.le]
  have hU : 0 ≤ U := mul_nonneg hM (pow_nonneg hq _)
  have hUM : U ≤ M := mul_le_of_le_one_right hM (pow_le_one₀ hq hq')
  have maxSize : ‖x‖ ≤ M := by
    rw [Prod.norm_def]
    exact max_le (le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans size) hM)
      (le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans size) hM)
  have expDecay : Real.exp (-t) ≤ (1 - h / 2) ^ n := by
    simpa only [t, neg_mul] using reference_decay_le hh.le hs n
  have decay : Real.exp (-t) * M ≤ U := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left expDecay hM
  have referenceSize : Real.exp (-t) * ‖x‖ ≤ U :=
    (mul_le_mul_of_nonneg_left maxSize (Real.exp_nonneg _)).trans decay
  have energy (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : ‖refL θ‖ ^ 2 + ‖refR θ‖ ^ 2 ≤ U ^ 2 :=
    reference_wave_energy_le A B x ht (le_add_of_nonneg_right (mul_nonneg hθ.1 hh.le)) hM size decay
  obtain ⟨pL, quadL⟩ := observed_reference_quadratic A B x
    (A.output.comp (ContinuousLinearMap.fst ℝ L R))
    (fun y => (A.output_le y.1).trans (le_max_left _ _)) ht hh.le hs hU referenceSize
  obtain ⟨pR, quadR⟩ := observed_reference_quadratic A B x
    (B.output.comp (ContinuousLinearMap.snd ℝ L R))
    (fun y => (B.output_le y.2).trans (le_max_right _ _)) ht hh.le hs hU referenceSize
  obtain ⟨inL, inR, outL, outR⟩ := damped_stage_errors A B x hh.le hs maxSize n
  have budgets := w.budget_bounds hU hh.le hs refL refR energy pL pR quadL quadR inL inR outL outR
  dsimp only
  rw [smallStepSource_state]
  change w.reserve h ≤ _ ∧ _ ≤ w.deposit h - w.reserve h
  constructor
  · let factor := h * (1 + (171 / 8 + 4 * 2831) * h ^ 3 + 2 * 2831 ^ 2 * h ^ 6)
    have factor_nonneg : 0 ≤ factor := by dsimp [factor]; positivity
    calc
      w.reserve h ≤ U ^ 2 * factor := budgets.1.trans_eq (by dsimp [factor]; ring)
      _ ≤ M ^ 2 * factor := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hU hUM 2) factor_nonneg
      _ = _ := by dsimp [factor]; ring
  · calc
      _ = -(21032 * U ^ 2 * h ^ 4) := by
        dsimp [U]
        rw [show 2 * n = n * 2 by omega, pow_mul, mul_pow]
        ring
      _ ≤ _ := (abs_le.mp budgets.2).1

/-- The opening reserve leaves a uniform margin before any solve in each window. -/
theorem small_step_margin (A : Port L P) (B : Port R P) (x : L × R)
    {h M : ℝ} (hh : 0 < h) (hs : h ≤ 1 / 1024) (hM : 0 ≤ M)
    (size : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 ≤ M ^ 2) (n : ℕ) :
    let s := smallStepSource A B h hh.le
    let initial := startupHistory A B h x
    M ^ 2 * h / 250 ≤ s.balance initial (41 * M ^ 2 * h / 40) n -
      s.reserve (s.state initial n) :=
  uniform_margin _ _ M h hh hs
    (fun k => (small_step_envelopes A B x hh hs hM size k).1)
    (fun k => (small_step_envelopes A B x hh hs hM size k).2) n

/-- One opening reserve funds every window of the Taylor-started unscaled trajectory. -/
theorem small_step_funded (A : Port L P) (B : Port R P) (x : L × R)
    {h M : ℝ} (hh : 0 < h) (hs : h ≤ 1 / 1024) (hM : 0 ≤ M)
    (size : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 ≤ M ^ 2) :
    (smallStepSource A B h hh.le).Funds (startupHistory A B h x) Set.univ (41 * M ^ 2 * h / 40) := by
  refine ⟨by positivity, fun n _ => ?_⟩
  exact sub_nonneg.mp ((show 0 ≤ M ^ 2 * h / 250 by positivity).trans
    (small_step_margin A B x hh hs hM size n))

/-- info: 'Navier.Semantics.RadauReserveTail.small_step_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms small_step_margin

/-- info: 'Navier.Semantics.RadauReserveTail.small_step_funded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms small_step_funded

end

end Navier.Semantics.RadauReserveTail
