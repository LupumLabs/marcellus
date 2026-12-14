import Max.BackwardEuler.StaggeredLeapfrog
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Int.Basic

/-! # Defects and centered conductivity in staggered leapfrog

The Ampère load is a signed impulse, as in `StaggeredLeapfrog`. The raw Faraday
residual also enters the electric defect because Ampère uses the updated magnetic field.
The centered formulas require that two be invertible in the scalar field.
-/

namespace Max.LeapfrogDefect

set_option autoImplicit false

open LinearMap (BilinForm)
open Module (Dual)

variable {K E B : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup B] [Module K B]

/-- The electric midpoint of a step. -/
def electricAverage [NeZero (2 : K)] (e e' : E) : E := (2 : K)⁻¹ • (e' + e)

/-- The mass solved in the electric update with centered conductivity. -/
def effectiveMass [NeZero (2 : K)] (mass loss : BilinForm K E) (τ : K) : BilinForm K E :=
  mass + (τ / 2) • loss

/-- The raw Faraday residual of a candidate magnetic successor. -/
def faradayResidual (curl : E →ₗ[K] B) (τ : K) (e : E) (b b' : B) : B :=
  b' - (b - τ • curl e)

/-- The raw Ampère residual uses the candidate magnetic successor and the electric midpoint. -/
def ampereResidual [NeZero (2 : K)] (mass : BilinForm K E) (magnetic : BilinForm K B)
    (loss : BilinForm K E) (curl : E →ₗ[K] B) (τ : K) (e e' : E) (b' : B)
    (load : Dual K E) : Dual K E :=
  mass (e' - e) + τ • loss (electricAverage (K := K) e e') - τ • (magnetic b').comp curl - load

variable {mass loss : BilinForm K E} {magnetic : BilinForm K B} {curl : E →ₗ[K] B} {τ : K}
  {e : E} {b : B} {load : Dual K E}

/-- Subtracting the exact step identifies the magnetic defect and the effective-mass action on
the electric defect. Both residuals are computed from the same submitted step. -/
theorem state_defect [NeZero (2 : K)] {e₁ : E} {b₁ : B} (e' : E) (b' : B)
    (faraday : b₁ = b - τ • curl e)
    (ampere : ampereResidual mass magnetic loss curl τ e e₁ b₁ load = 0) :
    b' - b₁ = faradayResidual curl τ e b b' ∧
      effectiveMass mass loss τ (e' - e₁) = ampereResidual mass magnetic loss curl τ e e' b' load +
        τ • (magnetic (faradayResidual curl τ e b b')).comp curl := by
  have magneticDefect : b' - b₁ = faradayResidual curl τ e b b' := by
    rw [faradayResidual, faraday]
  refine ⟨magneticDefect, ?_⟩
  rw [← magneticDefect]
  ext v
  have balance := LinearMap.congr_fun ampere v
  simp only [ampereResidual, effectiveMass, electricAverage, div_eq_mul_inv, map_sub, map_add,
    map_smul, LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, smul_eq_mul] at balance ⊢
  linear_combination -balance

/-- A left inverse of the effective mass recovers the actual state defect from the coupled
residual. In the lossless case the effective mass is the original electric mass. -/
theorem state_defect_eq [NeZero (2 : K)] {e₁ : E} {b₁ : B} (e' : E) (b' : B) (solve : Dual K E → E)
    (solves : Function.LeftInverse solve (effectiveMass mass loss τ))
    (faraday : b₁ = b - τ • curl e)
    (ampere : ampereResidual mass magnetic loss curl τ e e₁ b₁ load = 0) :
    (e' - e₁, b' - b₁) =
      (solve (ampereResidual mass magnetic loss curl τ e e' b' load +
        τ • (magnetic (faradayResidual curl τ e b b')).comp curl),
        faradayResidual curl τ e b b') := by
  obtain ⟨magneticDefect, electricDefect⟩ := state_defect e' b' faraday ampere
  exact Prod.ext ((solves _).symm.trans (congrArg solve electricDefect)) magneticDefect

/-- Modified energy of the electric field and the preceding magnetic half-step. -/
def stateEnergy [NeZero (2 : K)] (mass : BilinForm K E) (magnetic : BilinForm K B)
    (curl : E →ₗ[K] B) (τ : K) (e : E) (b : B) : K :=
  (mass e e + magnetic (b - τ • curl e) b) / 2

/-- Centered conductivity contributes the negative midpoint loss to the Poynting identity. -/
theorem centered_energy_identity [NeZero (2 : K)] (massSymm : mass.IsSymm)
    (magneticSymm : magnetic.IsSymm) {e' : E} {b' : B} (faraday : b' = b - τ • curl e)
    (ampere : ampereResidual mass magnetic loss curl τ e e' b' load = 0) :
    stateEnergy mass magnetic curl τ e' b' - stateEnergy mass magnetic curl τ e b =
      load (electricAverage (K := K) e e') -
        τ * loss (electricAverage (K := K) e e') (electricAverage (K := K) e e') := by
  have balance := LinearMap.congr_fun ampere (e' + e)
  simp only [ampereResidual, LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.add_apply, smul_eq_mul] at balance
  rw [faraday] at balance ⊢
  have step : mass (e' - e) (e' + e) = τ * magnetic (b - τ • curl e) (curl (e' + e)) +
      (load (e' + e) - τ * loss (electricAverage (K := K) e e') (e' + e)) := by
    linear_combination balance
  have energy := StaggeredLeapfrog.energy_identity massSymm magneticSymm curl τ e e' b _ step
  unfold stateEnergy
  simp only [electricAverage, map_smul, LinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv] at energy ⊢
  linear_combination (2 : K)⁻¹ * energy

/-- Nonnegative centered conductivity cannot increase the unforced modified energy. -/
theorem centered_energy_nonincreasing [LinearOrder K] [IsStrictOrderedRing K]
    (massSymm : mass.IsSymm) (magneticSymm : magnetic.IsSymm) (lossNonnegative : loss.IsPosSemidef)
    (stepNonnegative : 0 ≤ τ) {e' : E} {b' : B} (faraday : b' = b - τ • curl e)
    (ampere : ampereResidual mass magnetic loss curl τ e e' b' 0 = 0) :
    stateEnergy mass magnetic curl τ e' b' ≤ stateEnergy mass magnetic curl τ e b := by
  apply sub_nonpos.mp
  rw [centered_energy_identity massSymm magneticSymm faraday ampere]
  simp only [LinearMap.zero_apply, zero_sub, neg_nonpos]
  exact mul_nonneg stepNonnegative (lossNonnegative.isNonneg.nonneg _)

open LeapfrogEnergy.Marginal (unit unit_apply)

/-- At the zero state, a magnetic residual of one and an Ampère residual of zero still give a
nonzero electric defect. The uncoupled effective-mass equation rejects this exact example. -/
theorem uncoupled_defect_counterexample :
    faradayResidual (LinearMap.id : ℚ →ₗ[ℚ] ℚ) 1 0 0 1 = 1 ∧
      ampereResidual unit unit (2 • unit) LinearMap.id 1 0 (1 / 2) 1 0 = 0 ∧
      effectiveMass unit (2 • unit) 1 (1 / 2) ≠ 0 := by
  refine ⟨by norm_num [faradayResidual], ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    norm_num [ampereResidual, electricAverage, smul_eq_mul, unit_apply]
    ring
  · intro zero
    have invalid := LinearMap.congr_fun zero 1
    norm_num [effectiveMass, smul_eq_mul, unit_apply] at invalid

section StableMode

private def scaledAmplitude : ℕ → ℤ
  | 0 => 1
  | 1 => 3
  | n + 2 => 7 * scaledAmplitude (n + 1) - 16 * scaledAmplitude n

private theorem scaledAmplitude_odd (n : ℕ) : Odd (scaledAmplitude n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0, by decide⟩
  | one => exact ⟨1, by decide⟩
  | more n _ next =>
    obtain ⟨k, hk⟩ := next
    refine ⟨7 * k + 3 - 8 * scaledAmplitude n, ?_⟩
    rw [scaledAmplitude, hk]
    ring

/-- The stable mode with squared step times eigenvalue `1/4` and zero initial magnetic field
has denominator `4^n` at step `n`. The recurrence is the electric component of that mode. -/
theorem stable_mode_denominator (a : ℕ → ℚ) (start : a 0 = 1) (next : a 1 = 3 / 4)
    (step : ∀ n, a (n + 2) = 7 / 4 * a (n + 1) - a n) (n : ℕ) : (a n).den = 4 ^ n := by
  have repr (k : ℕ) : a k = (scaledAmplitude k : ℚ) / (4 : ℚ) ^ k := by
    induction k using Nat.twoStepInduction with
    | zero => simpa [scaledAmplitude] using start
    | one => simpa [scaledAmplitude] using next
    | more k previous current =>
      rw [step, previous, current, scaledAmplitude]
      push_cast
      rw [pow_add (4 : ℚ) k 2, pow_succ]
      field_simp
      ring
  have coprime : IsCoprime (scaledAmplitude n) (4 : ℤ) := by
    obtain ⟨k, hk⟩ := scaledAmplitude_odd n
    refine ⟨scaledAmplitude n, -(k ^ 2 + k), ?_⟩
    rw [hk]
    ring
  have reduced := Rat.den_div_eq_of_coprime (by positivity : 0 < (4 : ℤ) ^ n)
    (Int.isCoprime_iff_nat_coprime.mp coprime.pow_right)
  apply Int.ofNat_inj.mp
  push_cast at reduced ⊢
  rwa [← repr n] at reduced

end StableMode

end Max.LeapfrogDefect

/--
info: 'Max.LeapfrogDefect.state_defect_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.LeapfrogDefect.state_defect_eq

/--
info: 'Max.LeapfrogDefect.centered_energy_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.LeapfrogDefect.centered_energy_identity

/--
info: 'Max.LeapfrogDefect.stable_mode_denominator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.LeapfrogDefect.stable_mode_denominator
