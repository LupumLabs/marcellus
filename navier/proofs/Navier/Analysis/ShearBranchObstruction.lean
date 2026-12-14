import Navier.Analysis.ShearRelative
import Navier.Analysis.ShearNonlinear
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Obstructions to selection by a stationary adjoint

The three real coordinates obey x' = 2 y², y' = 2 z - 2 x y, z' = 2 y.
The quadratic transport preserves energy and the linear part can supply
energy. This is a finite-dimensional test of the comparison argument.
It makes no assertion of a competing solution to the shear PDE.
-/

namespace Navier.Shear.Nonlinear.BranchObstruction

open Real Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)

private def coord (i : Fin 3) : Space →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj i).toLinearMap

/-- The second argument rotates in the xy plane at twice the first argument's y coordinate. -/
def model : EnergyForms Space Space where
  lift := LinearMap.id
  L := (coord 2).smulRight ((2 : ℝ) • coord 1) + (coord 1).smulRight ((2 : ℝ) • coord 2)
  B := (coord 1).smulRight ((coord 1).smulRight ((2 : ℝ) • coord 0) -
    (coord 0).smulRight ((2 : ℝ) • coord 1))
  skew := by
    intro a b c
    simp only [LinearMap.smulRight_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring

private theorem linear (a b : Space) :
    model.L a b = a 2 * (2 * b 1) + a 1 * (2 * b 2) := rfl

private theorem transport (a b c : Space) :
    model.B a b c = a 1 * (b 1 * (2 * c 0) - b 0 * (2 * c 1)) := rfl

private theorem dot (a b : Space) :
    ⟪a, b⟫_ℝ = b 0 * a 0 + b 1 * a 1 + b 2 * a 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply]
  ring

private theorem norm_sq (a : Space) : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

def reference (_ : ℝ) : Space := !₂[1, 0, 0]

def orbit (a s : ℝ) : Space := !₂[2 * s + a, 1, 2 * s + a]

/-- The state equation in every test direction, with no time restriction. -/
def Solution (u : ℝ → Space) : Prop :=
  ∀ s : ℝ, ∀ x : Space, HasDerivAt (fun r => ⟪u r, x⟫_ℝ) (model.drift (u s) x) s

theorem solutions : Solution reference ∧ ∀ a, Solution (orbit a) := by
  constructor
  · intro s x
    simp [EnergyForms.drift, linear, transport, reference]
    exact hasDerivAt_const _ _
  · intro a s x
    have d := ((hasDerivAt_id' s).const_mul 2).add_const a
    simp [EnergyForms.drift, linear, transport, dot, orbit]
    convert! (((d.const_mul (x 0)).add_const (x 1)).add (d.const_mul (x 2))) using 1
    ring

/-- The actual quadratic stress in the reference direction. -/
def stress (_ : ℝ) : Space →ₗ[ℝ] Space →ₗ[ℝ] ℝ :=
  (coord 1).smulRight ((2 : ℝ) • coord 1)

private theorem stress_apply (s : ℝ) (a b : Space) :
    stress s a b = a 1 * (2 * b 1) := rfl

theorem adjoint (s : ℝ) (x a b : Space) :
    stress s a b = model.B a b (reference s) ∧
    HasDerivAt (fun r => ⟪reference r, x⟫_ℝ)
      (-(model.L x (reference s) + stress s (reference s) x + stress s x (reference s))) s := by
  simp [transport, linear, stress_apply, reference]
  exact ⟨Or.inl (mul_comm _ _), hasDerivAt_const _ _⟩

/-- Two exact solutions suffice to refute selection. The set is not meant
to exhaust the initial ball. -/
def paths : Set (ℝ → Space) := {reference, orbit 0}

private theorem cases_paths {u : ℝ → Space} (hu : u ∈ paths) : u = reference ∨ u = orbit 0 := hu

theorem energy {u : ℝ → Space} (hu : u ∈ paths) :
    EnergyTests model u reference u reference 0 1 := by
  refine ⟨?_, Filter.Eventually.of_forall fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    rcases cases_paths hu with rfl | rfl <;>
      simp [dot, orbit, reference] <;> fun_prop
  · rcases cases_paths hu with rfl | rfl <;>
      simp [EnergyForms.drift, linear, transport, orbit, reference]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  · simp [EnergyForms.drift, linear, transport, reference]
  · rcases cases_paths hu with rfl | rfl <;>
      simp [EnergyForms.drift, linear, transport, orbit, reference]
  · apply Filter.Eventually.of_forall
    intro t
    rcases cases_paths hu with rfl | rfl <;>
      simp [EnergyForms.drift, linear, transport, orbit, reference, norm_sq, dot]
    have e (x : ℝ) : 2 * x * 2 + 2 * (2 * x) + (2 * (2 * x) - 2 * x * 2) = 8 * x := by ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, integral_id]
    exact ⟨by linarith, mul_comm _ _⟩

private theorem balance {u : ℝ → Space} (hu : u ∈ paths) :
    WeakBalance u reference 0 stress 1 := by
  refine ⟨?_, ⟨3, ?_⟩, ?_, ?_⟩
  · intro x
    rcases cases_paths hu with rfl | rfl <;>
      simp [dot, orbit, reference] <;> fun_prop
  · intro s hs
    apply le_of_sq_le_sq _ (by norm_num)
    rcases cases_paths hu with rfl | rfl <;> simp [norm_sq, orbit, reference]
    nlinarith [hs.1, hs.2]
  · rcases cases_paths hu with rfl | rfl <;> simp [stress_apply, orbit, reference]
  · apply Filter.Eventually.of_forall
    intro t
    rcases cases_paths hu with rfl | rfl <;>
      simp [stress_apply, dot, orbit, reference, smul_eq_mul]
    exact mul_comm _ _

theorem testing {u : ℝ → Space} (hu : u ∈ paths) :
    AdjointTesting u reference reference 0 stress 1 := by
  refine ⟨continuousOn_const, balance hu, balance (by simp [paths]), ?_⟩
  apply Filter.Eventually.of_forall
  intro s x
  simp [stress_apply, reference]

theorem comparison {u : ℝ → Space} (hu : u ∈ paths) :
    AdjointComparison u reference reference 1 (fun _ => 250) (fun s => exp (11 * s)) := by
  refine (energy hu).adjoint le_rfl ?_ ?_ (testing hu) ?_
  · intro x
    change model.L x x ≤ 5 * ‖x‖ ^ 2
    rw [linear, norm_sq]
    linarith [sq_nonneg (x 0), sq_nonneg (x 1 - x 2), sq_nonneg (x 1), sq_nonneg (x 2)]
  · apply Filter.Eventually.of_forall
    intro s x
    simp [transport, reference]
    linarith only [sq_nonneg ‖model.lift x‖, sq_nonneg (x 1)]
  · apply Filter.Eventually.of_forall
    intro s
    refine ⟨by norm_num, fun a b => ?_⟩
    rw [stress_apply, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ha : |a 1| ≤ ‖a‖ := PiLp.norm_apply_le a 1
    have hb : |b 1| ≤ ‖b‖ := PiLp.norm_apply_le b 1
    linarith only [mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _),
      mul_nonneg (norm_nonneg a) (norm_nonneg b)]

def detector (x : Space) : ℂ := x 0

private theorem unit {u : ℝ → Space} (hu : u ∈ paths) : ‖u 0‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rcases cases_paths hu with rfl | rfl <;> simp [norm_sq, reference, orbit]

/-- Both paths satisfy the stationary comparison interface.
The amplitude here is one, outside the small-amplitude theorem. -/
theorem stationary : Stationary paths detector 1 1 reference reference := by
  have href : reference ∈ paths := by simp [paths]
  refine ⟨href, ?_, ?_, ⟨reference 0, 1, (one_smul ℝ _).symm, unit href,
    (one_smul ℝ _).symm, by norm_num⟩, ?_, fun _ hu => comparison hu⟩
  · intro x
    simp [dot, detector, reference]
  · intro u hu
    refine ⟨u, hu, ?_⟩
    rcases cases_paths hu with rfl | rfl <;>
      simp [dot, detector, reference, orbit, norm_sq]
  · intro u hu
    exact ⟨u 0, (one_smul ℝ _).symm, (unit hu).le⟩

/-- Equal initial budgets and strict improvement of both scalar and
squared readings with the exact full adjoint. The stress integral is
twice the magnitude of the radial deficit. -/
theorem stationary_beaten :
    Stationary paths detector 1 1 reference reference ∧
    ‖orbit 0 0‖ = ‖reference 0‖ ∧
    ⟪reference 0, orbit 0 0 - reference 0⟫_ℝ = -1 ∧
    (∫ s in (0 : ℝ)..1, stress s (orbit 0 s - reference s) (orbit 0 s - reference s)) = 2 ∧
    ⟪reference 1, reference 1⟫_ℝ < ⟪reference 1, orbit 0 1⟫_ℝ ∧
    ¬ IsGreatest (energies paths detector 1) (⟪reference 1, reference 1⟫_ℝ ^ 2) := by
  refine ⟨stationary, (unit (by simp [paths])).trans (unit (by simp [paths])).symm,
    ?_, ?_, ?_, ?_⟩
  · simp [dot, reference, orbit]
  · norm_num [reference, orbit, stress_apply]
  · simp [dot, reference, orbit, norm_sq]
  · intro h
    have le := h.2 (show ‖detector (orbit 0 1)‖ ^ 2 ∈ energies paths detector 1 from
      ⟨orbit 0, by simp [paths], rfl⟩)
    simp [detector, reference, orbit, norm_sq] at le

/-- The least two-sided endpoint cost on the two displayed paths is t.
This is the exact comparison price, distinct from a strain majorant. -/
theorem sharp_price {t Q : ℝ} (ht : 0 ≤ t) :
    (∀ u ∈ paths, |⟪reference t, u t - reference t⟫_ℝ -
      ⟪reference 0, u 0 - reference 0⟫_ℝ| ≤ Q * ‖u 0 - reference 0‖ ^ 2) ↔ t ≤ Q := by
  have exact_price :
      |⟪reference t, orbit 0 t - reference t⟫_ℝ -
        ⟪reference 0, orbit 0 0 - reference 0⟫_ℝ| = 2 * t ∧
      ‖orbit 0 0 - reference 0‖ ^ 2 = 2 := by
    simp [dot, norm_sq, reference, orbit, abs_of_nonneg ht]
    norm_num
  constructor
  · intro h
    have cost := h (orbit 0) (by simp [paths])
    rw [exact_price.1, exact_price.2] at cost
    linarith
  · intro h u hu
    rcases cases_paths hu with rfl | rfl
    · simp
    · rw [exact_price.1, exact_price.2]
      linarith

/-- The branch ties a distinct input at half time, then loses.
The multiplier and initial radius both equal one. -/
theorem selection_threshold (t : ℝ) :
    ((∀ u ∈ paths, ⟪reference t, u t⟫_ℝ ≤ ⟪reference t, reference t⟫_ℝ) ↔ t ≤ 1 / 2) ∧
    (⟪reference t, orbit 0 t⟫_ℝ = ⟪reference t, reference t⟫_ℝ ↔ t = 1 / 2) ∧
    orbit 0 0 ≠ reference 0 := by
  have ne : orbit 0 0 ≠ reference 0 := by
    intro h
    have e := congrArg (fun x : Space => x 0) h
    simp [orbit, reference] at e
  refine ⟨?_, ?_, ne⟩
  · simp [paths, dot, orbit, reference, norm_sq]
    constructor <;> intro h <;> linarith
  · simp [dot, orbit, reference, norm_sq]
    constructor <;> intro h <;> linarith

/-- A backward test around orbit 1 that keeps only B(x,W). -/
def partialTest (s : ℝ) : Space :=
  !₂[0, (2 * s + 1) * exp (2 * s ^ 2 + 2 * s), -exp (2 * s ^ 2 + 2 * s)]

theorem partial_adjoint (s : ℝ) (x : Space) :
    HasDerivAt (fun r => ⟪partialTest r, x⟫_ℝ)
      (-(model.L x (partialTest s) + model.B x (orbit 1 s) (partialTest s))) s := by
  have d := hasDerivAt_id' s
  have e := (((d.pow 2).const_mul 2).add (d.const_mul 2)).exp
  simp [dot, partialTest, linear, transport, orbit]
  convert! ((((d.const_mul 2).add_const 1).mul e).const_mul (x 1)).add
    (e.neg.const_mul (x 2)) using 1
  · funext r
    simp
  · simp
    ring

/-- The discarded mixed term leaves a first-order endpoint error
even though the entire quadratic remainder vanishes identically. -/
theorem partial_defect (δ : ℝ) :
    let d := fun s => orbit (1 - δ) s - orbit 1 s
    ‖d 0‖ ^ 2 = 2 * δ ^ 2 ∧
    (∀ s, model.B (d s) (d s) (partialTest s) = 0) ∧
    (∀ s, model.B (orbit 1 s) (d s) (partialTest s) =
      2 * δ * (2 * s + 1) * exp (2 * s ^ 2 + 2 * s)) ∧
    ⟪partialTest 1, d 1⟫_ℝ - ⟪partialTest 0, d 0⟫_ℝ = δ * (exp 4 - 1) := by
  intro d
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [norm_sq, d, orbit]
    ring
  · intro s
    simp [transport, d, orbit]
  · intro s
    simp [transport, d, orbit, partialTest]
    ring
  · simp [dot, d, orbit, partialTest]
    ring_nf

/-- No finite one-sided quadratic price works for the shortened adjoint,
even on solutions inside the initial energy ball of the reference. -/
theorem no_quadratic_price (Q : ℝ) :
    ∃ u, Solution u ∧ ‖u 0‖ ≤ ‖orbit 1 0‖ ∧
      (∀ s, model.B (u s - orbit 1 s) (u s - orbit 1 s) (partialTest s) = 0) ∧
      ⟪partialTest 0, u 0 - orbit 1 0⟫_ℝ + Q * ‖u 0 - orbit 1 0‖ ^ 2 <
        ⟪partialTest 1, u 1 - orbit 1 1⟫_ℝ := by
  let δ := (|Q| + 1)⁻¹
  have pos : 0 < δ := by unfold δ; positivity
  have eq : (|Q| + 1) * δ = 1 := mul_inv_cancel₀ (by positivity)
  have small : δ ≤ 1 := by linarith [mul_nonneg (abs_nonneg Q) pos.le]
  obtain ⟨dist, zero, _, defect⟩ := partial_defect δ
  refine ⟨orbit (1 - δ), solutions.2 _, ?_, zero, ?_⟩
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    simp [norm_sq, orbit]
    nlinarith
  · rw [dist, ← lt_sub_iff_add_lt', defect]
    have paid : 2 * Q * δ < exp 4 - 1 := by
      linarith only [add_one_le_exp (4 : ℝ), eq,
        mul_le_mul_of_nonneg_right (le_abs_self Q) pos.le, pos]
    linarith only [mul_lt_mul_of_pos_left paid pos]

end
end Navier.Shear.Nonlinear.BranchObstruction

/-- info: 'Navier.Shear.Nonlinear.BranchObstruction.solutions' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.BranchObstruction.solutions

/-- info: 'Navier.Shear.Nonlinear.BranchObstruction.adjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.BranchObstruction.adjoint

/-- info: 'Navier.Shear.Nonlinear.BranchObstruction.energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.BranchObstruction.energy

/-- info: 'Navier.Shear.Nonlinear.BranchObstruction.testing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.BranchObstruction.testing

/-- info: 'Navier.Shear.Nonlinear.BranchObstruction.comparison' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.BranchObstruction.comparison

/-- info: 'Navier.Shear.Nonlinear.BranchObstruction.stationary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.BranchObstruction.stationary

/-- info: 'Navier.Shear.Nonlinear.BranchObstruction.stationary_beaten' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.BranchObstruction.stationary_beaten

/-- info: 'Navier.Shear.Nonlinear.BranchObstruction.sharp_price' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.BranchObstruction.sharp_price

/-- info: 'Navier.Shear.Nonlinear.BranchObstruction.selection_threshold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.BranchObstruction.selection_threshold

/-- info: 'Navier.Shear.Nonlinear.BranchObstruction.partial_adjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.BranchObstruction.partial_adjoint

/-- info: 'Navier.Shear.Nonlinear.BranchObstruction.partial_defect' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.BranchObstruction.partial_defect

/-- info: 'Navier.Shear.Nonlinear.BranchObstruction.no_quadratic_price' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.BranchObstruction.no_quadratic_price
