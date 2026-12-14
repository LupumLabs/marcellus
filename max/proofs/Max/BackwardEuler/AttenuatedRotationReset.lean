import Max.BackwardEuler.NeutralQuadraticEnvelopeDynamics

/-! # The registered damped rotation and reset

The neutral and damped models share the physical coordinates and reset.
The damping factor scales only the rotating plane.
-/

namespace Max.AttenuatedRotationReset

open NeutralQuadraticEnvelope (State Label generator reset energy envelope)

noncomputable section
set_option autoImplicit false

def rotate (ρ : ℝ) (x : State) : State := ((ρ : ℂ) * (generator : ℂ) * x.1, x.2)

def step (ρ : ℝ) : Label → State → State
  | .rotation => rotate ρ
  | .reset => reset

def run (ρ : ℝ) : List Label → State → State
  | [], x => x
  | l :: ls, x => run ρ ls (step ρ l x)

def turns (ρ : ℝ) (n : ℕ) (x : State) : State :=
  (((ρ : ℂ) * (generator : ℂ)) ^ n * x.1, x.2)

def rowAdvance (ρ : ℝ) (s : ℂ) : ℂ := ((ρ : ℂ) * star (generator : ℂ)) * s

def rowValue (s : ℂ) (x : State) : ℝ := x.2 + (star s * x.1).re

@[simp] theorem step_axis (ρ : ℝ) (l : Label) (t : ℝ) : step ρ l (0, t) = (0, t) := by
  cases l <;> simp [step, rotate, reset, NeutralQuadraticEnvelope.resetWith]

@[simp] theorem run_axis (ρ : ℝ) (p : List Label) (t : ℝ) : run ρ p (0, t) = (0, t) := by
  induction p with
  | nil => rfl
  | cons l p ih => simpa [run] using ih

theorem run_append (ρ : ℝ) (p q : List Label) (x : State) :
    run ρ (p ++ q) x = run ρ q (run ρ p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons l p ih => simp [run, ih]

@[simp] theorem turns_zero (ρ : ℝ) (x : State) : turns ρ 0 x = x := by
  simp [turns]

theorem turns_succ (ρ : ℝ) (n : ℕ) (x : State) :
    turns ρ (n + 1) x = turns ρ n (rotate ρ x) := by
  simp [turns, rotate, pow_succ, mul_assoc]

theorem run_rotations (ρ : ℝ) (n : ℕ) (x : State) :
    run ρ (List.replicate n .rotation) x = turns ρ n x := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih => simp [List.replicate_succ, run, ih, step, turns_succ]

theorem word_normal_form (ρ : ℝ) (p : List Label) :
    (∃ n, run ρ p = turns ρ n) ∨ (∃ n, run ρ p = reset ∘ turns ρ n) := by
  induction p with
  | nil => exact Or.inl ⟨0, by funext x; simp [run]⟩
  | cons l p ih =>
    cases l with
    | reset =>
      refine Or.inr ⟨0, ?_⟩
      funext x
      simp [run, step, reset, NeutralQuadraticEnvelope.resetWith]
    | rotation =>
      rcases ih with ⟨n, hn⟩ | ⟨n, hn⟩
      · exact Or.inl ⟨n + 1, by funext x; simp [run, step, hn, turns_succ]⟩
      · exact Or.inr ⟨n + 1, by funext x; simp [run, step, hn, turns_succ]⟩

theorem row_advance (ρ : ℝ) (s : ℂ) (x : State) :
    rowValue (rowAdvance ρ s) x = rowValue s (rotate ρ x) := by
  unfold rowAdvance rowValue rotate
  congr 2
  have real : star (ρ : ℂ) = (ρ : ℂ) := Complex.conj_ofReal ρ
  simp only [star_mul, star_star, real]
  ring

theorem anchor_value (x : State) :
    energy (reset x) = rowValue (1 / 4) x ^ 2 := by
  simp [energy, rowValue, reset, NeutralQuadraticEnvelope.resetWith, Complex.mul_re]

theorem rotate_coordinates (ρ : ℝ) (x : State) :
    rotate ρ x =
      (⟨ρ * ((3 * x.1.re - 4 * x.1.im) / 5), ρ * ((4 * x.1.re + 3 * x.1.im) / 5)⟩, x.2) := by
  refine Prod.ext ?_ rfl
  rw [rotate, NeutralQuadraticEnvelope.generator_coordinates]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private theorem norm_rotate_le (ρ : ℝ) (x : State) (hρ : |ρ| ≤ 1) :
    ‖(rotate ρ x).1‖ ≤ ‖x.1‖ := by
  simp only [rotate, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) hρ

theorem energy_rotate (ρ : ℝ) (x : State) (hρ : |ρ| ≤ 1) :
    energy (rotate ρ x) ≤ energy x := by
  change ‖(rotate ρ x).1‖ ^ 2 + x.2 ^ 2 ≤ ‖x.1‖ ^ 2 + x.2 ^ 2
  exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (norm_rotate_le ρ x hρ) 2) _

theorem radial_rotate (ρ : ℝ) (x : State) (hρ : |ρ| ≤ 1) :
    envelope (rotate ρ x) ≤ envelope x := by
  have h := norm_rotate_le ρ x hρ
  unfold envelope
  apply max_le_max (energy_rotate ρ x hρ)
  apply pow_le_pow_left₀ (by positivity)
  change |x.2| + ‖(rotate ρ x).1‖ / 4 ≤ |x.2| + ‖x.1‖ / 4
  linarith

theorem radial_run (ρ : ℝ) (hρ : |ρ| ≤ 1) (p : List Label) (x : State) :
    envelope (run ρ p x) ≤ envelope x := by
  induction p generalizing x with
  | nil => exact le_rfl
  | cons l p ih =>
    refine (ih (step ρ l x)).trans ?_
    cases l with
    | rotation => exact radial_rotate ρ x hρ
    | reset => exact NeutralQuadraticEnvelope.envelope_reset x

/-- The immediate reset is a maximizing word at every admitted damping. -/
theorem sharp_squared_gain (ρ : ℝ) (hρ : |ρ| ≤ 1) (g : ℝ) :
    (∀ p x, energy (run ρ p x) ≤ g * energy x) ↔ 17 / 16 ≤ g := by
  constructor
  · intro h
    have one := h [Label.reset] ((1 / 4 : ℂ), 1)
    change energy (NeutralQuadraticEnvelope.run [.reset] ((1 / 4 : ℂ), 1)) ≤ _ at one
    rw [NeutralQuadraticEnvelope.reset_attains_gain.2] at one
    exact le_of_mul_le_mul_right one NeutralQuadraticEnvelope.reset_attains_gain.1
  · intro hg p x
    exact (le_max_left ..).trans ((radial_run ρ hρ p x).trans
      ((NeutralQuadraticEnvelope.envelope_le_gain x).trans
        (mul_le_mul_of_nonneg_right hg (by unfold energy; positivity))))

end
end Max.AttenuatedRotationReset

/-- info: 'Max.AttenuatedRotationReset.word_normal_form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRotationReset.word_normal_form

/-- info: 'Max.AttenuatedRotationReset.sharp_squared_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedRotationReset.sharp_squared_gain
