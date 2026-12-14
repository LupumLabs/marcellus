import Max.BackwardEuler.ImplicitEulerLossRelative
import Max.BackwardEuler.ImplicitEulerRowsProducer
import Max.BackwardEuler.ImplicitEulerPullbackHull
import Mathlib.Tactic.Module

/-! # Transfer forward hull rows to implicit Euler

An exact coefficient equation supplies the same right-closure row for the
resolvent, with the operator list and cap fixed.
-/

namespace Max.ImplicitEulerRows

open scoped BigOperators InnerProductSpace NNReal

set_option autoImplicit false

variable {J X Y : Type*} [Fintype J] [DecidableEq J]
variable [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- A finite coefficient identity gives the row of the resolvent at any point. -/
theorem resolvent_row (T : J → X →ₗ[ℝ] Y) (C B : X → X) (W V : J → J → ℝ)
    {γ : ℝ} (hγ : γ < 1)
    (forward : ∀ j x, T j (C x) = ∑ k, W j k • T k x)
    (coeff : ∀ j l, V j l - γ * ∑ k, V j k * W k l = if l = j then 1 - γ else 0)
    (backward : ∀ x, B x - γ • C (B x) = (1 - γ) • x) (j : J) (x : X) :
    T j (B x) = ∑ k, V j k • T k x := by
  have interchange (z : X) :
      ∑ k, V j k • T k (C z) = ∑ l, (∑ k, V j k * W k l) • T l z := by
    simp only [forward, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have image (k : J) : T k (B x) - γ • T k (C (B x)) = (1 - γ) • T k x := by
    simpa only [map_sub, map_smul] using congrArg (T k) (backward x)
  apply smul_right_injective Y (sub_pos.mpr hγ).ne'
  calc
    (1 - γ) • T j (B x) = ∑ l, (if l = j then 1 - γ else 0) • T l (B x) := by
      simp [ite_smul]
    _ = ∑ l, (V j l - γ * ∑ k, V j k * W k l) • T l (B x) := by simp_rw [coeff]
    _ = ∑ k, V j k • (T k (B x) - γ • T k (C (B x))) := by
      simp only [sub_smul, smul_sub, mul_smul, Finset.sum_sub_distrib]
      rw [← Finset.smul_sum, ← interchange, Finset.smul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      exact smul_comm _ _ _
    _ = (1 - γ) • ∑ k, V j k • T k x := by
      simp only [image, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k _
      exact smul_comm _ _ _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The physical implicit Euler solve supplies the required resolvent equation
for every nonnegative implicit duration and positive forward duration. -/
theorem euler_resolvent_equation {L : Matrix ι ι ℝ} (hL : L.PosSemidef) (τ : ℝ) (hτ : 0 < τ)
    (h : ℝ≥0) (x : EuclideanSpace ℝ ι) :
    let γ := (h : ℝ) / (τ + h)
    let z := Max.LossRelative.implicitEuler L h x
    z - γ • (z - τ • L.toEuclideanLin z) = (1 - γ) • x := by
  let z := Max.LossRelative.implicitEuler L h x
  have eq := (Max.LossRelative.implicitEuler_solve_iff hL h x z).2 rfl
  have one : (1 : Matrix ι ι ℝ).toEuclideanLin z = z := by simp [Matrix.toEuclideanLin]
  have solves : z + (h : ℝ) • L.toEuclideanLin z = x := by
    simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, one] using eq
  let γ := (h : ℝ) / (τ + h)
  have weight : γ * τ = (1 - γ) * h := by
    dsimp [γ]
    field_simp
    ring
  change z - γ • (z - τ • L.toEuclideanLin z) = (1 - γ) • x
  calc
    z - γ • (z - τ • L.toEuclideanLin z) = (1 - γ) • (z + (h : ℝ) • L.toEuclideanLin z) := by
      simp only [smul_sub, smul_smul, smul_add, weight, sub_smul, one_smul]
      abel
    _ = _ := by rw [solves]

/-- The actual backward Euler map satisfies the operator equality consumed by
the pullback hull, using the supplied finite rows. -/
theorem implicit_row {L : Matrix ι ι ℝ} (hL : L.PosSemidef) (τ : ℝ) (hτ : 0 < τ) (h : ℝ≥0)
    (T : J → Module.End ℝ (EuclideanSpace ℝ ι)) (W V : J → J → ℝ)
    (forward : ∀ j, (T j).comp (LinearMap.id - τ • L.toEuclideanLin) = ∑ k, W j k • T k)
    (coeff : ∀ j l, V j l - ((h : ℝ) / (τ + h)) * ∑ k, V j k * W k l =
      if l = j then 1 - ((h : ℝ) / (τ + h)) else 0) (j : J) :
    (T j).comp (Max.LossRelative.implicitEuler L h) = ∑ k, V j k • T k := by
  have hγ : (h : ℝ) / (τ + h) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have fwd (k : J) (x : EuclideanSpace ℝ ι) : T k (x - τ • L.toEuclideanLin x) =
      ∑ l, W k l • T l x := by
    simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
      LinearMap.smul_apply] using congrArg (fun U : Module.End ℝ _ => U x) (forward k)
  apply LinearMap.ext
  intro x
  simpa only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply] using
    resolvent_row T (fun z => z - τ • L.toEuclideanLin z) (Max.LossRelative.implicitEuler L h)
      W V hγ fwd coeff (euler_resolvent_equation hL τ hτ h) j x

/-- The produced rows extend the checked forward hull to words of implicit steps. -/
theorem read_sq_le_of_produced_rows {K : Type*} [Nonempty J]
    (T : J → Module.End ℝ (EuclideanSpace ℝ ι)) (g : EuclideanSpace ℝ ι)
    (loss : K → Matrix ι ι ℝ) (psd : ∀ k, (loss k).PosSemidef)
    (τ : ℝ) (hτ : 0 < τ) (duration : K → ℝ≥0) (input : K → Input J)
    (timing : ∀ k, ((input k).gamma : ℝ) = (duration k : ℝ) / (τ + duration k))
    (forward : ∀ k j, (T j).comp (LinearMap.id - τ • (loss k).toEuclideanLin) =
      ∑ l, ((input k).weight j l : ℝ) • T l)
    (anchor : J) (hanchor : T anchor = LinearMap.id) {c : ℝ}
    (cap : ∀ j x lam, ImplicitEulerPullbackHull.payoff g (T j x) lam ≤ ImplicitEulerPullbackHull.payoff g x lam + c * lam ^ 2)
    (w : List K) (x : EuclideanSpace ℝ ι) :
    let y := RemeshingQuadraticEnvelope.run (fun k z => Max.LossRelative.implicitEuler (loss k) (duration k) z) w x
    (⟪g, y⟫_ℝ - ⟪g, x⟫_ℝ) ^ 2 ≤ c * (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
  let step (k : K) := Max.LossRelative.implicitEuler (loss k) (duration k)
  let weights (k : K) (j l : J) : ℝ := (input k).coefficients j l
  refine ImplicitEulerPullbackHull.read_sq_le_of_rightClosure T g step anchor hanchor cap weights ?_ ?_ ?_ w x
  · intro k j l
    dsimp only [weights]
    exact_mod_cast (Matrix.nonneg_of_mem_rowStochastic (input k).coefficients_stochastic (i := j) (j := l))
  · intro k j
    dsimp only [weights]
    exact_mod_cast Matrix.sum_row_of_mem_rowStochastic (input k).coefficients_stochastic j
  · intro k j
    apply implicit_row (psd k) τ hτ (duration k) T (fun a b => (input k).weight a b)
      (weights k) (forward k) _ j
    intro a b
    rw [← timing k]
    by_cases hab : b = a <;>
      simpa only [weights, hab, if_pos, if_false, Rat.cast_sum, Rat.cast_sub, Rat.cast_mul,
        Rat.cast_one, Rat.cast_zero] using congrArg (fun q : ℚ => (q : ℝ))
        ((input k).coefficients_right_entry a b)

/-- info: 'Max.ImplicitEulerRows.implicit_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms implicit_row

/-- info: 'Max.ImplicitEulerRows.read_sq_le_of_produced_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms read_sq_le_of_produced_rows

end Max.ImplicitEulerRows
