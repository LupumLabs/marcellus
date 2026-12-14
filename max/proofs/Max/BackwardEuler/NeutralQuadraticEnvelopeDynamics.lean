import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.NumberTheory.Niven
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic

/-! # The rational rotation and delayed reset

The complex coordinate represents the real plane. Energy uses its Euclidean norm
and the Euclidean norm of the real axial coordinate. Words are in execution order.
-/

namespace Max.NeutralQuadraticEnvelope

noncomputable section
set_option autoImplicit false

abbrev State := ℂ × ℝ

def turn (d : Circle) (x : State) : State := ((d : ℂ) * x.1, x.2)

private def angle : ℝ := Real.arccos (3 / 5)

def generator : Circle := Circle.exp angle

theorem generator_coordinates : (generator : ℂ) = ⟨3 / 5, 4 / 5⟩ := by
  have hc : Real.cos angle = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hs : Real.sin angle = 4 / 5 := by
    rw [angle, Real.sin_arccos]
    norm_num
  rw [generator, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    hc, hs]
  apply Complex.ext <;> norm_num

def rotate : State → State := turn generator

theorem rotate_coordinates (x : State) :
    rotate x = (⟨(3 * x.1.re - 4 * x.1.im) / 5, (4 * x.1.re + 3 * x.1.im) / 5⟩, x.2) := by
  refine Prod.ext ?_ rfl
  rw [rotate, turn, generator_coordinates]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

def resetWith (a : ℝ) (x : State) : State := (0, x.2 + a * x.1.re)

def reset : State → State := resetWith (1 / 4)

inductive Label where
  | rotation
  | reset
  deriving DecidableEq

def step : Label → State → State
  | .rotation => rotate
  | .reset => reset

def run : List Label → State → State
  | [], x => x
  | l :: ls, x => run ls (step l x)

def energy (x : State) : ℝ := ‖x.1‖ ^ 2 + x.2 ^ 2

/-- The radical cross term uses the norm of the entire rotating plane. -/
def envelope (x : State) : ℝ := max (energy x) ((|x.2| + ‖x.1‖ / 4) ^ 2)

@[simp] theorem turn_one (x : State) : turn 1 x = x := by simp [turn]

theorem turn_mul (d e : Circle) (x : State) :
    turn (d * e) x = turn d (turn e x) := by simp [turn, mul_assoc]

theorem generator_dense : DenseRange (fun n : ℕ => generator ^ n) := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  letI : CompactSpace Real.Angle := AddCircle.compactSpace (2 * Real.pi)
  have irr : Irrational (angle / (2 * Real.pi)) := by
    rintro ⟨r, hr⟩
    have hθ : angle = ((2 * r : ℚ) : ℝ) * Real.pi := by
      have := (eq_div_iff (by positivity : (2 * Real.pi) ≠ 0)).mp hr
      push_cast
      linarith
    have hc : Real.cos angle = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
    have nivenValues := niven ⟨_, hθ⟩ ⟨3 / 5, by norm_num [hc]⟩
    norm_num [hc] at nivenValues
  have den : DenseRange (fun n : ℕ => n • (angle : Real.Angle)) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr irr)
  have mapped := AddCircle.homeomorphCircle'.surjective.denseRange.comp den
    AddCircle.homeomorphCircle'.continuous
  convert mapped using 1
  funext n
  change generator ^ n = (n • (angle : Real.Angle)).toCircle
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, Real.Angle.toCircle_add, ← ih, pow_succ]; rfl

/-- Nonincrease under the rational generator forces full circle invariance. -/
theorem invariant_of_rotation_descent (W : State → ℝ) (hc : Continuous W)
    (hA : ∀ x, W (rotate x) ≤ W x) (d : Circle) (x : State) : W (turn d x) = W x := by
  have le (e : Circle) (y : State) : W (turn e y) ≤ W y := by
    refine generator_dense.induction_on e (isClosed_le (hc.comp ?_) continuous_const) ?_
    · unfold turn
      fun_prop
    · intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', turn_mul]
        exact (hA _).trans ih
  refine le_antisymm (le d x) ?_
  simpa [← turn_mul] using le d⁻¹ (turn d x)

private theorem exists_turn_to {z w : ℂ} (h : ‖z‖ = ‖w‖) : ∃ d : Circle, (d : ℂ) * w = z := by
  by_cases hw : w = 0
  · simp [hw] at h
    exact ⟨1, by simp [h, hw]⟩
  let d : Circle := ⟨z / w, mem_sphere_zero_iff_norm.mpr (by simp [h, hw])⟩
  exact ⟨d, div_mul_cancel₀ z hw⟩

theorem invariant_of_equal_radius (W : State → ℝ) (hc : Continuous W)
    (hA : ∀ x, W (rotate x) ≤ W x) {z w : ℂ} (h : ‖z‖ = ‖w‖) (t : ℝ) :
    W (z, t) = W (w, t) := by
  obtain ⟨d, hd⟩ := exists_turn_to h
  simpa [turn, hd] using invariant_of_rotation_descent W hc hA d (w, t)

@[simp] theorem step_axis (l : Label) (t : ℝ) : step l (0, t) = (0, t) := by
  cases l <;> simp [step, rotate, turn, reset, resetWith]

@[simp] theorem run_axis (p : List Label) (t : ℝ) : run p (0, t) = (0, t) := by
  induction p with
  | nil => rfl
  | cons l p ih => simpa [run] using ih

private theorem run_append (p q : List Label) (x : State) : run (p ++ q) x = run q (run p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons l p ih => simp [run, ih]

private theorem run_rotations (n : ℕ) (x : State) :
    run (List.replicate n .rotation) x = turn (generator ^ n) x := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih => simp [List.replicate_succ, run, ih, step, rotate, pow_succ, turn_mul]

/-- Every whole word is a rotation power or a rotation power followed by its first reset. -/
theorem word_normal_form (p : List Label) :
    (∃ n : ℕ, run p = turn (generator ^ n)) ∨
    (∃ n : ℕ, run p = reset ∘ turn (generator ^ n)) := by
  induction p with
  | nil => exact Or.inl ⟨0, by funext x; simp [run]⟩
  | cons l p ih =>
    cases l with
    | reset =>
      refine Or.inr ⟨0, ?_⟩
      funext x
      simp [run, step, reset, resetWith]
    | rotation =>
      rcases ih with ⟨n, hn⟩ | ⟨n, hn⟩
      · exact Or.inl ⟨n + 1, by funext x; simp [run, step, rotate, hn, pow_succ, turn_mul]⟩
      · exact Or.inr ⟨n + 1, by funext x; simp [run, step, rotate, hn, pow_succ, turn_mul]⟩

theorem envelope_continuous : Continuous envelope := by unfold envelope energy; fun_prop

theorem energy_positive (x : State) (hx : x ≠ 0) : 0 < energy x := by
  by_contra! h
  have hz : ‖x.1‖ = 0 := by
    unfold energy at h
    nlinarith [sq_nonneg x.2]
  have ht : x.2 = 0 := by simpa [energy, hz] using h
  exact hx (Prod.ext (norm_eq_zero.mp hz) ht)

theorem envelope_positive (x : State) (hx : x ≠ 0) : 0 < envelope x :=
  (energy_positive x hx).trans_le (le_max_left ..)

theorem envelope_homogeneous (a : ℝ) (x : State) : envelope (a • x) = a ^ 2 * envelope x := by
  simp only [envelope, energy, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
    smul_eq_mul, abs_mul, mul_pow, sq_abs]
  rw [mul_max_of_nonneg _ _ (sq_nonneg a)]
  congr 1
  · ring
  · rw [show |a| * |x.2| + |a| * ‖x.1‖ / 4 = |a| * (|x.2| + ‖x.1‖ / 4) by ring,
      mul_pow, sq_abs]

@[simp] theorem envelope_turn (d : Circle) (x : State) : envelope (turn d x) = envelope x := by
  simp [envelope, energy, turn]

@[simp] theorem envelope_axis (t : ℝ) : envelope (0, t) = t ^ 2 := by simp [envelope, energy]

theorem envelope_reset (x : State) : envelope (reset x) ≤ envelope x := by
  change envelope (0, x.2 + (1 / 4) * x.1.re) ≤ _
  rw [envelope_axis, ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) ?_ 2).trans (le_max_right ..)
  calc
    |x.2 + (1 / 4) * x.1.re| ≤ |x.2| + |(1 / 4 : ℝ) * x.1.re| := abs_add_le ..
    _ ≤ |x.2| + ‖x.1‖ / 4 := by
      rw [abs_mul]
      norm_num
      linarith [Complex.abs_re_le_norm x.1]

theorem envelope_word (p : List Label) (x : State) : envelope (run p x) ≤ envelope x := by
  induction p generalizing x with
  | nil => exact le_rfl
  | cons l p ih =>
    refine (ih (step l x)).trans ?_
    cases l with
    | rotation => exact (envelope_turn generator x).le
    | reset => exact envelope_reset x

/-- For each initial state the radical expression is the least upper bound of the energies
at all finite stopping words. Density supplies the optimal orientation before a reset. -/
theorem envelope_isLUB (x : State) :
    IsLUB (Set.range (fun p : List Label => energy (run p x))) (envelope x) := by
  constructor
  · rintro _ ⟨p, rfl⟩
    exact (le_max_left ..).trans (envelope_word p x)
  · intro b hb
    refine max_le (hb ⟨[], rfl⟩) ?_
    have bound (d : Circle) : energy (reset (turn d x)) ≤ b := by
      refine generator_dense.induction_on d (isClosed_le ?_ continuous_const) ?_
      · unfold energy reset resetWith turn
        fun_prop
      · intro n
        exact hb ⟨List.replicate n .rotation ++ [.reset],
          by simp [run_append, run_rotations, run, step]⟩
    have atRe (t : ℝ) (ht : |t| = ‖x.1‖) : (x.2 + (1 / 4) * t) ^ 2 ≤ b := by
      obtain ⟨d, hd⟩ := exists_turn_to (z := (t : ℂ)) (by simpa using ht)
      simpa [energy, reset, resetWith, turn, hd] using bound d
    by_cases hz : 0 ≤ x.2
    · rw [abs_of_nonneg hz]
      calc
        (x.2 + ‖x.1‖ / 4) ^ 2 = (x.2 + (1 / 4) * ‖x.1‖) ^ 2 := by ring
        _ ≤ b := atRe ‖x.1‖ (abs_of_nonneg (norm_nonneg _))
    · rw [abs_of_neg (lt_of_not_ge hz)]
      calc
        (-x.2 + ‖x.1‖ / 4) ^ 2 = (x.2 + (1 / 4) * (-‖x.1‖)) ^ 2 := by ring
        _ ≤ b := atRe (-‖x.1‖) (by simp)

theorem envelope_le_gain (x : State) : envelope x ≤ (17 / 16) * energy x := by
  unfold envelope energy
  refine max_le ?_ ?_
  · nlinarith [sq_nonneg ‖x.1‖, sq_nonneg x.2]
  · nlinarith [sq_nonneg (‖x.1‖ - |x.2| / 4), sq_abs x.2]

theorem energy_word_le (p : List Label) (x : State) :
    energy (run p x) ≤ (17 / 16) * energy x :=
  (le_max_left ..).trans ((envelope_word p x).trans (envelope_le_gain x))

/-- The single reset attains the squared gain at planar coordinate one quarter and height one. -/
theorem reset_attains_gain :
    let x : State := (1 / 4, 1)
    0 < energy x ∧ energy (run [.reset] x) = (17 / 16) * energy x := by
  norm_num [run, step, energy, reset, resetWith, norm_div]

/-- Exactly the constants at least seventeen sixteenths bound all stopping words. -/
theorem sharp_squared_gain (g : ℝ) :
    (∀ p x, energy (run p x) ≤ g * energy x) ↔ 17 / 16 ≤ g := by
  constructor
  · intro h
    have one := h [Label.reset] ((1 / 4 : ℂ), 1)
    rw [reset_attains_gain.2] at one
    exact le_of_mul_le_mul_right one reset_attains_gain.1
  · intro hg p x
    exact (energy_word_le p x).trans (mul_le_mul_of_nonneg_right hg (by unfold energy; positivity))

/-- Removing only the feed makes the Euclidean quadratic descend under both operations. -/
theorem zero_feed_control (x : State) :
    energy (rotate x) = energy x ∧ energy (resetWith 0 x) ≤ energy x := by
  constructor
  · simp [rotate, turn, energy]
  · simp [resetWith, energy]

end
end Max.NeutralQuadraticEnvelope

/-- info: 'Max.NeutralQuadraticEnvelope.generator_coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.generator_coordinates

/-- info: 'Max.NeutralQuadraticEnvelope.rotate_coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.rotate_coordinates

/-- info: 'Max.NeutralQuadraticEnvelope.turn_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.turn_one

/-- info: 'Max.NeutralQuadraticEnvelope.turn_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.turn_mul

/-- info: 'Max.NeutralQuadraticEnvelope.generator_dense' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.generator_dense

/-- info: 'Max.NeutralQuadraticEnvelope.invariant_of_rotation_descent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.invariant_of_rotation_descent

/-- info: 'Max.NeutralQuadraticEnvelope.invariant_of_equal_radius' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.invariant_of_equal_radius

/-- info: 'Max.NeutralQuadraticEnvelope.step_axis' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.step_axis

/-- info: 'Max.NeutralQuadraticEnvelope.run_axis' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.run_axis

/-- info: 'Max.NeutralQuadraticEnvelope.word_normal_form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.word_normal_form

/-- info: 'Max.NeutralQuadraticEnvelope.envelope_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.envelope_continuous

/-- info: 'Max.NeutralQuadraticEnvelope.energy_positive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.energy_positive

/-- info: 'Max.NeutralQuadraticEnvelope.envelope_positive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.envelope_positive

/-- info: 'Max.NeutralQuadraticEnvelope.envelope_homogeneous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.envelope_homogeneous

/-- info: 'Max.NeutralQuadraticEnvelope.envelope_turn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.envelope_turn

/-- info: 'Max.NeutralQuadraticEnvelope.envelope_axis' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.envelope_axis

/-- info: 'Max.NeutralQuadraticEnvelope.envelope_reset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.envelope_reset

/-- info: 'Max.NeutralQuadraticEnvelope.envelope_word' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.envelope_word

/-- info: 'Max.NeutralQuadraticEnvelope.envelope_isLUB' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.envelope_isLUB

/-- info: 'Max.NeutralQuadraticEnvelope.envelope_le_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.envelope_le_gain

/-- info: 'Max.NeutralQuadraticEnvelope.energy_word_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.energy_word_le

/-- info: 'Max.NeutralQuadraticEnvelope.reset_attains_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.reset_attains_gain

/-- info: 'Max.NeutralQuadraticEnvelope.sharp_squared_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.sharp_squared_gain

/-- info: 'Max.NeutralQuadraticEnvelope.zero_feed_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NeutralQuadraticEnvelope.zero_feed_control
