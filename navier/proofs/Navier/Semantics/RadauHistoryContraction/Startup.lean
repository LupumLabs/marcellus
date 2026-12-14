import Navier.Semantics.RadauHistoryContraction.Coupled

/-! Model-derived Taylor startup waves and unscaled numerical input amplitudes. -/

namespace Navier.Semantics.RadauHistoryContraction

set_option autoImplicit false

noncomputable section

variable {L R P : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The ideal undelayed linear generator, used only to obtain the startup derivatives. -/
def generator (A : Port L P) (B : Port R P) (x : L × R) : L × R :=
  ((-2 : ℝ) • x.1 + A.input (B.output x.2), (-2 : ℝ) • x.2 + B.input (A.output x.1))

private theorem damped_bound (x v : L) {M : ℝ} (hx : ‖x‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖(-2 : ℝ) • x + v‖ ≤ 3*M := by
  have hd : ‖(-2 : ℝ) • x‖ = 2*‖x‖ := by rw [norm_smul, Real.norm_eq_abs]; norm_num
  exact (norm_add_le _ _).trans (by rw [hd]; linarith)

theorem generator_bound (A : Port L P) (B : Port R P) (x : L × R) :
    ‖generator A B x‖ ≤ 3*‖x‖ :=
  max_le (damped_bound _ _ (le_max_left _ _)
      ((A.input_le _).trans ((B.output_le _).trans (le_max_right _ _))))
    (damped_bound _ _ (le_max_right _ _)
      ((B.input_le _).trans ((A.output_le _).trans (le_max_left _ _))))

def taylorSample (A : Port L P) (B : Port R P) (x : L × R) (t : ℝ) : P × P :=
  observation A B x + t • observation A B (generator A B x) +
    (t^2/2) • observation A B (generator A B (generator A B x))

/-- Actual initial state, actual initial output, and the two virtual samples at
`-h` and `-2h`. These fields carry no credited work. -/
def startupHistory (A : Port L P) (B : Port R P) (h : ℝ) (x : L × R) : CoupledHistory L R P :=
  ⟨x, observation A B x - taylorSample A B x (-h),
    taylorSample A B x (-h) - taylorSample A B x (-2*h)⟩

private theorem taylor_difference_bound (h k M : ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (u v : L) (hu : ‖u‖ ≤ 3*M) (hv : ‖v‖ ≤ 9*M) :
    ‖h • u - (k*h^2/2) • v‖ ≤ (3*h+9*k*h^2/2)*M := by
  have ha : 0 ≤ k*h^2/2 := by positivity
  calc
    _ ≤ h * ‖u‖ + (k*h^2/2) * ‖v‖ := by
      apply (norm_sub_le _ _).trans_eq
      rw [norm_smul h u, norm_smul (k*h^2/2) v, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hh, abs_of_nonneg ha]
    _ ≤ h * (3*M) + (k*h^2/2) * (9*M) :=
      add_le_add (mul_le_mul_of_nonneg_left hu hh) (mul_le_mul_of_nonneg_left hv ha)
    _ = _ := by ring

theorem startupHistory_bound (A : Port L P) (B : Port R P) {h : ℝ} (hh : 0 ≤ h)
    (hs : h ≤ 1/64) (x : L × R) : (startupHistory A B h x).weightedNorm ≤ ‖x‖ := by
  let u := observation A B (generator A B x)
  let v := observation A B (generator A B (generator A B x))
  have hu : ‖u‖ ≤ 3*‖x‖ := (observation_le A B _).trans (generator_bound A B _)
  have hv : ‖v‖ ≤ 9*‖x‖ := (observation_le A B _).trans ((generator_bound A B _).trans
    (by linarith only [generator_bound A B x]))
  have hd : (startupHistory A B h x).recent = h • u - (1*h^2/2) • v := by
    dsimp [startupHistory, taylorSample, u, v]; module
  have he : (startupHistory A B h x).older = h • u - (3*h^2/2) • v := by
    dsimp [startupHistory, taylorSample, u, v]; module
  have hsmall := mul_nonneg hh (sub_nonneg.mpr hs)
  have cd : 16*(3*h+9*1*h^2/2) ≤ 1 := by nlinarith
  have ce : 8*(3*h+9*3*h^2/2) ≤ 1 := by nlinarith
  refine max_le le_rfl (max_le ?_ ?_)
  · rw [hd]
    calc
      _ ≤ 16*((3*h+9*1*h^2/2)*‖x‖) := mul_le_mul_of_nonneg_left
        (taylor_difference_bound _ _ _ hh (by norm_num) u v hu hv) (by norm_num)
      _ ≤ _ := by rw [← mul_assoc]; simpa only [one_mul] using mul_le_mul_of_nonneg_right cd (norm_nonneg x)
  · rw [he]
    calc
      _ ≤ 8*((3*h+9*3*h^2/2)*‖x‖) := mul_le_mul_of_nonneg_left
        (taylor_difference_bound _ _ _ hh (by norm_num) u v hu hv) (by norm_num)
      _ ≤ _ := by rw [← mul_assoc]; simpa only [one_mul] using mul_le_mul_of_nonneg_right ce (norm_nonneg x)

private theorem frozen_bound {θ M : ℝ} (hθ : 0 ≤ θ ∧ θ ≤ 1) (a d e : P)
    (ha : ‖a‖ ≤ M) (hd : 16*‖d‖ ≤ M) (he : 8*‖e‖ ≤ M) :
    ‖frozen θ a d e‖ ≤ (5/4)*M := by
  obtain ⟨hα, hα', hβ, hβ'⟩ := predictor_bounds hθ.1 hθ.2
  have ha' := mul_le_mul_of_nonneg_right hα' (norm_nonneg d)
  have hb' := mul_le_mul_of_nonneg_right hβ' (norm_nonneg e)
  have ht := (norm_sub_le (a + alpha θ • d) (beta θ • e)).trans
    (add_le_add_left (norm_add_le a (alpha θ • d)) _)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα, abs_of_nonneg hβ] at ht
  unfold frozen
  linarith

theorem numerical_input_bound (A : Port L P) (B : Port R P) (Y : CoupledHistory L R P) :
    (∀ i, ‖coarseWave B.output Y i‖ ≤ (5/4)*Y.weightedNorm) ∧
    (∀ j, ‖fineWave A.output Y j‖ ≤ (5/4)*Y.weightedNorm) := by
  have bound (θ : ℝ) (hθ : 0 ≤ θ ∧ θ ≤ 1) :
      ‖frozen θ (observation A B Y.state) Y.recent Y.older‖ ≤ (5/4)*Y.weightedNorm :=
    frozen_bound hθ _ _ _ ((observation_le A B _).trans Y.components_le.1)
      Y.components_le.2.1 Y.components_le.2.2
  constructor
  · intro i
    exact (le_max_right _ _).trans (bound _ (coarseNode_interval i))
  · intro j
    exact (le_max_left _ _).trans (bound _ (fineNode_interval j))

/-- Every frozen stage input of the unscaled trajectory with Taylor startup
has the uniform amplitude envelope `5/4 · qⁿ · ‖x₀‖`. -/
theorem initialized_input_decay (A : Port L P) (B : Port R P) {h : ℝ} (hh : 0 ≤ h)
    (hs : h ≤ 1/64) (x : L × R) (n : ℕ) :
    let Y := (macroStep A B h)^[n] (startupHistory A B h x)
    (∀ i, ‖coarseWave B.output Y i‖ ≤ (5/4)*(1-h/2)^n*‖x‖) ∧
    (∀ j, ‖fineWave A.output Y j‖ ≤ (5/4)*(1-h/2)^n*‖x‖) := by
  let Y := (macroStep A B h)^[n] (startupHistory A B h x)
  have hY : Y.weightedNorm ≤ (1-h/2)^n*‖x‖ := (macroStep_iterate A B hh hs _ n).trans
    (mul_le_mul_of_nonneg_left (startupHistory_bound A B hh hs x) (pow_nonneg (by linarith) _))
  have step : (5/4)*Y.weightedNorm ≤ (5/4)*(1-h/2)^n*‖x‖ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hY (by norm_num)
  obtain ⟨hc, hf⟩ := numerical_input_bound A B Y
  exact ⟨fun i => (hc i).trans step, fun j => (hf j).trans step⟩

end
end Navier.Semantics.RadauHistoryContraction
