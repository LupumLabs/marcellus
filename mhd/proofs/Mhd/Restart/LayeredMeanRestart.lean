import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Restarting a layered periodic shear from its spatial mean

For a linear step the unobserved subspace determines whether the next mean
can be obtained from the current mean. For periodic shear with distinct positive
conductivities and fixed nonnegative viscosity, the first `n` spatial means
distinguish every initial state at sufficiently large conductivity multipliers.
The rescaled limit is a weighted Vandermonde observation matrix. The dimension
bound applies to exact linear encoders with arbitrary decoders.
-/

namespace Mhd.LayeredMeanRestart

open Matrix Filter
open scoped Topology

noncomputable section

section Closure

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem exists_mean_one (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) : ∃ z, ℓ z = 1 := by
  obtain ⟨x, hx⟩ : ∃ x, ℓ x ≠ 0 := by
    by_contra! hz
    exact hℓ (LinearMap.ext hz)
  exact ⟨(ℓ x)⁻¹ • x, by simp [hx]⟩

/-- A scalar restart multiplier exists exactly when the invisible initial
states remain invisible after the step. -/
theorem mean_restart_iff_kernel (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (T : V →ₗ[ℝ] V) :
    (∃ a : ℝ, ∀ x, ℓ (T x) = a * ℓ x) ↔ ∀ x ∈ ℓ.ker, T x ∈ ℓ.ker := by
  constructor
  · rintro ⟨a, ha⟩ x hx
    rw [LinearMap.mem_ker, ha, LinearMap.mem_ker.mp hx, mul_zero]
  · intro hinv
    obtain ⟨z, hz⟩ := exists_mean_one ℓ hℓ
    refine ⟨ℓ (T z), fun x ↦ ?_⟩
    have hk : x - ℓ x • z ∈ ℓ.ker := by simp [LinearMap.mem_ker, hz]
    have he := LinearMap.mem_ker.mp (hinv _ hk)
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at he
    exact he.trans (mul_comm _ _)

/-- For a nonzero mean functional, a deterministic update that is exact for
all initial states must agree everywhere with scalar multiplication. -/
theorem deterministic_restart_is_linear (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (T : V →ₗ[ℝ] V)
    (f : ℝ → ℝ) (hf : ∀ x, ℓ (T x) = f (ℓ x)) : ∃ a : ℝ, ∀ t, f t = a * t := by
  obtain ⟨z, hz⟩ := exists_mean_one ℓ hℓ
  refine ⟨ℓ (T z), fun t ↦ ?_⟩
  have ht := hf (t • z)
  simpa only [map_smul, smul_eq_mul, hz, mul_one, one_mul, mul_comm t] using ht.symm

/-- Kernel invariance characterizes deterministic mean-only restarts as well. -/
theorem deterministic_restart_iff_kernel (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (T : V →ₗ[ℝ] V) :
    (∃ f : ℝ → ℝ, ∀ x, ℓ (T x) = f (ℓ x)) ↔ ∀ x ∈ ℓ.ker, T x ∈ ℓ.ker := by
  rw [← mean_restart_iff_kernel ℓ hℓ T]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨a, ha⟩ := deterministic_restart_is_linear ℓ hℓ T f hf
    exact ⟨a, fun x ↦ (hf x).trans (ha _)⟩
  · rintro ⟨a, ha⟩
    exact ⟨fun t ↦ a * t, ha⟩

end Closure

abbrev State (n : ℕ) := Fin n → ℝ
abbrev Operator (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

/-- The first `n` scalar observations, beginning with the source state. -/
def observability (w : State n) (T : Operator n) : Operator n :=
  fun j ↦ w ᵥ* T ^ j.val

theorem observability_mulVec (w : State n) (T : Operator n) (x : State n) (j : Fin n) :
    (observability w T *ᵥ x) j = w ⬝ᵥ ((T ^ j.val) *ᵥ x) :=
  (dotProduct_mulVec w (T ^ j.val) x).symm

private theorem observability_diagonal (w d : State n) :
    observability w (diagonal d) = (vandermonde d)ᵀ * diagonal w := by
  ext i j
  simp [observability, diagonal_pow, vecMul_diagonal, Matrix.mul_diagonal, vandermonde_apply,
    mul_comm]

private theorem observability_smul (w : State n) (a : ℝ) (T : Operator n) :
    observability w (a • T) =
      diagonal (fun i : Fin n ↦ a ^ i.val) * observability w T := by
  ext i j
  simp [observability, smul_pow, vecMul_smul, diagonal_mul]

private theorem continuous_observability (w : State n) : Continuous (observability w) := by
  apply continuous_matrix
  intro i j
  exact (continuous_apply j).comp (continuous_const.matrix_vecMul (continuous_id.pow i.val))

private theorem inverse_diagonal (σ : State n) (hσ : ∀ i, σ i ≠ 0) :
    (diagonal σ)⁻¹ = diagonal (fun i ↦ (σ i)⁻¹) := by
  apply inv_eq_right_inv
  rw [diagonal_mul_diagonal, ← diagonal_one']
  congr 1
  funext i
  exact mul_inv_cancel₀ (hσ i)

/-- With a fixed matrix `B`, distinct positive layer conductivities and
nonzero weights make the first `n` observations independent for all
sufficiently large conductivity multipliers. -/
theorem shifted_diagonal_eventually_observable (B : Operator n) (σ w : State n)
    (hσ : ∀ i, 0 < σ i) (hdistinct : Function.Injective σ) (hw : ∀ i, w i ≠ 0) :
    ∀ᶠ α : ℝ in atTop, IsUnit (observability w (B + α • diagonal σ)⁻¹) := by
  let F (ε : ℝ) := diagonal σ + ε • B
  have hF : Continuous F := continuous_const.add (continuous_id.smul continuous_const)
  have hdet : (F 0).det ≠ 0 := by
    simp only [F, zero_smul, add_zero, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hσ i).ne'
  have hI : ContinuousAt (fun ε ↦ (F ε)⁻¹) 0 := by
    apply (continuousAt_matrix_inv (F 0) ?_).comp hF.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  have hV : (observability w (F 0)⁻¹).det ≠ 0 := by
    simp only [F, zero_smul, add_zero, inverse_diagonal σ (fun i ↦ (hσ i).ne'),
      observability_diagonal, det_mul, det_transpose, det_diagonal]
    exact mul_ne_zero (det_vandermonde_ne_zero_iff.mpr (inv_injective.comp hdistinct))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hw i)
  have hO := ((continuous_observability w).matrix_det.continuousAt.comp hI).eventually_ne hV
  have hFdet := hF.matrix_det.continuousAt.eventually_ne hdet
  filter_upwards [tendsto_inv_atTop_zero hO, tendsto_inv_atTop_zero hFdet,
    eventually_gt_atTop (0 : ℝ)] with α ho hf ha
  have hscale : B + α • diagonal σ = α • F α⁻¹ := by
    simp only [F, smul_add, smul_smul, mul_inv_cancel₀ ha.ne', one_smul, add_comm]
  letI := invertibleOfNonzero ha.ne'
  rw [hscale, inv_smul _ α (isUnit_iff_ne_zero.mpr hf), invOf_eq_inv, observability_smul,
    isUnit_iff_isUnit_det, det_mul, det_diagonal, isUnit_iff_ne_zero]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (inv_ne_zero ha.ne')) ho

/-- Any linear state encoder from which an arbitrary decoder returns the first
`n` observed means must retain at least `n` real coordinates when those means
separate initial states. -/
theorem encoder_dimension_lower {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {w : State n} {T : Operator n} (hO : IsUnit (observability w T))
    (encode : State n →ₗ[ℝ] W) (decode : W → State n)
    (hread : ∀ x (j : Fin n), decode (encode x) j = w ⬝ᵥ ((T ^ j.val) *ᵥ x)) :
    n ≤ Module.finrank ℝ W := by
  have he : Function.Injective encode := by
    intro x y h
    apply (mulVec_injective_iff_isUnit.mpr hO)
    funext j
    simp only [observability_mulVec, ← hread, h]
  simpa only [Module.finrank_pi, Fintype.card_fin] using encode.finrank_le_finrank_of_injective he

/-- For any position in a full observation window there is an initial shear
with zero earlier readings and a unit reading at that position. Comparing it
with the zero state rules out even a nonlinear predictor from that prefix. -/
theorem invisible_prefix {w : State n} {T : Operator n} (hO : IsUnit (observability w T))
    (j : Fin n) : ∃ x : State n,
      (∀ i : Fin n, i < j → w ⬝ᵥ ((T ^ i.val) *ᵥ x) = 0) ∧ w ⬝ᵥ ((T ^ j.val) *ᵥ x) = 1 := by
  obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.mpr hO (Pi.single j 1)
  refine ⟨x, fun i hi ↦ ?_, ?_⟩
  · rw [← observability_mulVec, hx]
    exact Pi.single_eq_of_ne hi.ne _
  · rw [← observability_mulVec, hx, Pi.single_eq_same]

section Periodic

variable [NeZero n]

/-- The forward difference in each layer of a nonempty periodic grid with
unit spacing. For two layers the two oriented rows are opposite differences. -/
def cyclicDifference (n : ℕ) [NeZero n] : Operator n := fun i j ↦
  (if i = j then 1 else 0) - (if i + 1 = j then 1 else 0)

theorem cyclicDifference_action (x : State n) (i : Fin n) :
    (cyclicDifference n *ᵥ x) i = x i - x (i + 1) := by
  simp [cyclicDifference, mulVec, dotProduct, sub_mul, ite_mul, Finset.sum_sub_distrib]

/-- Every directed forward edge contributes to the viscous difference Gram.
This retains the duplicate neighbors when there are two layers. -/
def cyclicLaplacian (n : ℕ) [NeZero n] : Operator n := (cyclicDifference n)ᵀ * cyclicDifference n

theorem cyclicLaplacian_posSemidef (n : ℕ) [NeZero n] : (cyclicLaplacian n).PosSemidef := by
  simpa only [cyclicLaplacian, conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (cyclicDifference n)

/-- Unit-mass, unit-timestep shear system for a unit field in the x direction.
The velocity is a y-shear varying only in x. The z-directed current closes
periodically within each layer, with effective z-face conductivity `α * σᵢ`
giving the layerwise magnetic drag. -/
def shearSystem (σ : State n) (ν α : ℝ) : Operator n :=
  1 + ν • cyclicLaplacian n + α • diagonal σ

/-- The total inverse of the periodic shear system. For an invertible system it
is the backward-Euler velocity update. Mathlib's matrix inverse returns zero on
singular inputs. `shearSystem_posDef` gives invertibility for positive
conductivities and nonnegative viscosity and conductivity scale. -/
def shearStep (σ : State n) (ν α : ℝ) : Operator n := (shearSystem σ ν α)⁻¹

theorem shearSystem_posDef (σ : State n) (hσ : ∀ i, 0 < σ i) {ν α : ℝ} (hν : 0 ≤ ν)
    (hα : 0 ≤ α) : (shearSystem σ ν α).PosDef :=
  (PosDef.one.add_posSemidef ((cyclicLaplacian_posSemidef n).smul hν)).add_posSemidef
    ((posDef_diagonal_iff.mpr hσ).posSemidef.smul hα)

/-- An invertible shear system maps the computed endpoint back to its source. -/
theorem shearStep_solves {σ : State n} {ν α : ℝ} (hS : IsUnit (shearSystem σ ν α))
    (x : State n) : shearSystem σ ν α *ᵥ (shearStep σ ν α *ᵥ x) = x := by
  rw [mulVec_mulVec, shearStep,
    mul_nonsing_inv _ ((shearSystem σ ν α).isUnit_iff_isUnit_det.mp hS), one_mulVec]

/-- Distinct positive conductivities and nonzero observation weights give
independent rows for the periodic implicit step, for every fixed nonnegative
viscosity and all sufficiently large conductivity multipliers. -/
theorem shear_eventually_independent (σ w : State n) (hσ : ∀ i, 0 < σ i)
    (hdistinct : Function.Injective σ) (hw : ∀ i, w i ≠ 0) {ν : ℝ} (hν : 0 ≤ ν) :
    ∀ᶠ α : ℝ in atTop, (shearSystem σ ν α).PosDef ∧
      LinearIndependent ℝ (observability w (shearStep σ ν α)).row := by
  filter_upwards [shifted_diagonal_eventually_observable (1 + ν • cyclicLaplacian n) σ w
    hσ hdistinct hw, eventually_ge_atTop (0 : ℝ)] with α ho hα
  exact ⟨shearSystem_posDef σ hσ hν hα, linearIndependent_rows_iff_isUnit.mpr ho⟩

/-- The full-rank observation window for fixed layer data enforces the
dimension bound for every exact linear encoder with an arbitrary decoder. -/
theorem shear_encoder_dimension (σ w : State n) (hσ : ∀ i, 0 < σ i)
    (hdistinct : Function.Injective σ) (hw : ∀ i, w i ≠ 0) {ν : ℝ} (hν : 0 ≤ ν)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] :
    ∀ᶠ α : ℝ in atTop, ∀ (encode : State n →ₗ[ℝ] W) (decode : W → State n),
      (∀ x (j : Fin n), decode (encode x) j = w ⬝ᵥ ((shearStep σ ν α ^ j.val) *ᵥ x)) →
      n ≤ Module.finrank ℝ W := by
  filter_upwards [shear_eventually_independent σ w hσ hdistinct hw hν] with α ho
  exact fun encode decode ↦ encoder_dimension_lower (linearIndependent_rows_iff_isUnit.mp ho.2) encode decode

/-- Weights of the spatial mean on a nonempty grid of equal-volume layers. -/
def meanWeights (n : ℕ) : State n := fun _ ↦ (n : ℝ)⁻¹

def spatialMean (x : State n) : ℝ := meanWeights n ⬝ᵥ x

/-- For homogeneous conductivity the arithmetic mean does close. Viscosity
annihilates the constant test field exactly, including on one- and two-layer cycles. -/
theorem uniform_conductivity_restart {s ν α : ℝ} (hs : 0 < s) (hν : 0 ≤ ν) (hα : 0 ≤ α)
    (x : State n) :
    spatialMean (shearStep (fun _ ↦ s) ν α *ᵥ x) = spatialMean x / (1 + α * s) := by
  have hd : cyclicDifference n *ᵥ meanWeights n = 0 := by
    ext i
    simp [cyclicDifference_action, meanWeights]
  have hL (y : State n) : meanWeights n ⬝ᵥ (cyclicLaplacian n *ᵥ y) = 0 := by
    rw [cyclicLaplacian, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hd, zero_dotProduct]
  let S := shearSystem (fun _ : Fin n ↦ s) ν α
  have hmean (y : State n) : spatialMean (S *ᵥ y) = (1 + α * s) * spatialMean y := by
    dsimp only [S, shearSystem]
    rw [← smul_one_eq_diagonal]
    simp only [spatialMean, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hL]
    ring
  have he := hmean (shearStep (fun _ : Fin n ↦ s) ν α *ᵥ x)
  have hsolve : S *ᵥ (shearStep (fun _ : Fin n ↦ s) ν α *ᵥ x) = x :=
    shearStep_solves (shearSystem_posDef _ (fun _ ↦ hs) hν hα).isUnit x
  rw [hsolve] at he
  exact (eq_div_iff (show 1 + α * s ≠ 0 by positivity)).mpr ((mul_comm _ _).trans he.symm)

/-- For each positive layer count, the profile `σᵢ = i + 1` and the spatial mean
require at least `n` coordinates in any exact linear encoder for sufficiently
large multipliers. The decoder may be any function of the encoded state. -/
theorem spatial_mean_requires_all_layers (n : ℕ) [NeZero n] {ν : ℝ} (hν : 0 ≤ ν)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] :
    let σ : State n := fun i ↦ (i.val : ℝ) + 1
    ∀ᶠ α : ℝ in atTop, ∀ (encode : State n →ₗ[ℝ] W) (decode : W → State n),
      (∀ x (j : Fin n), decode (encode x) j = spatialMean ((shearStep σ ν α ^ j.val) *ᵥ x)) →
      n ≤ Module.finrank ℝ W := by
  let σ : State n := fun i ↦ (i.val : ℝ) + 1
  have hσ (i : Fin n) : 0 < σ i := by dsimp [σ]; positivity
  have hd : Function.Injective σ := by
    intro i j he
    apply Fin.ext
    exact_mod_cast add_right_cancel he
  have hw (i : Fin n) : meanWeights n i ≠ 0 := inv_ne_zero (by exact_mod_cast NeZero.ne n)
  exact shear_encoder_dimension σ (meanWeights n) hσ hd hw hν

end Periodic

namespace TwoLayers

def conductivity : State 2 := ![1, 3]
def shear : State 2 := ![1, -1]

/-- The two oriented cycle edges each contribute once. -/
theorem laplacian_eq : cyclicLaplacian 2 = !![2, -2; -2, 2] := by
  have hwrap : (1 : Fin 2) + 1 = 0 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cyclicLaplacian, cyclicDifference, mul_apply, Fin.sum_univ_two, hwrap]

/-- Exact positive-viscosity step for conductivity one and three. -/
theorem step_eq : shearStep conductivity (1 / 2) 1 = (1 / 14 : ℝ) • !![5, 1; 1, 3] := by
  unfold shearStep
  apply inv_eq_right_inv
  rw [shearSystem, laplacian_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [conductivity, mul_apply, Fin.sum_univ_two, diagonal, Matrix.one_apply]

/-- Opposite shears with the same zero initial mean have different next
means, even with a strictly positive viscosity. -/
theorem opposite_shears :
    let T := shearStep conductivity (1 / 2) 1
    spatialMean shear = 0 ∧ spatialMean (-shear) = 0 ∧
    T *ᵥ shear = ![2 / 7, -1 / 7] ∧
    spatialMean (T *ᵥ shear) = 1 / 14 ∧ spatialMean (T *ᵥ (-shear)) = -(1 / 14) := by
  dsimp only
  rw [step_eq]
  have he : ((1 / 14 : ℝ) • !![5, 1; 1, 3]) *ᵥ shear = ![2 / 7, -1 / 7] := by
    ext i
    fin_cases i <;> norm_num [shear, mulVec, dotProduct, Fin.sum_univ_two]
  rw [mulVec_neg, he]
  norm_num [shear, spatialMean, meanWeights, dotProduct, Fin.sum_univ_two]

theorem no_mean_only_restart :
    ¬ ∃ f : ℝ → ℝ, ∀ x : State 2,
      spatialMean (shearStep conductivity (1 / 2) 1 *ᵥ x) = f (spatialMean x) := by
  rintro ⟨f, hf⟩
  obtain ⟨hp, hn, _, ha, hb⟩ := opposite_shears
  have a := hf shear
  have b := hf (-shear)
  rw [hp, ha] at a
  rw [hn, hb] at b
  linarith

/-- Two consecutive mean readings suffice to continue every trajectory of
this particular two-layer system. -/
theorem mean_recurrence (x : State 2) (j : ℕ) :
    let T := shearStep conductivity (1 / 2) 1
    14 * spatialMean ((T ^ (j + 2)) *ᵥ x) - 8 * spatialMean ((T ^ (j + 1)) *ᵥ x) +
      spatialMean ((T ^ j) *ᵥ x) = 0 := by
  let T := shearStep conductivity (1 / 2) 1
  have step (v : State 2) :
      14 * spatialMean (T *ᵥ (T *ᵥ v)) - 8 * spatialMean (T *ᵥ v) + spatialMean v = 0 := by
    simp [T, step_eq, spatialMean, meanWeights, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  change 14 * spatialMean ((T ^ (j + 1 + 1)) *ᵥ x) - 8 * spatialMean ((T ^ (j + 1)) *ᵥ x) + _ = 0
  rw [pow_succ' T (j + 1), pow_succ' T j]
  simpa only [← mulVec_mulVec] using step (T ^ j *ᵥ x)

end TwoLayers

end

/-- info: 'Mhd.LayeredMeanRestart.mean_restart_iff_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mean_restart_iff_kernel

/-- info: 'Mhd.LayeredMeanRestart.deterministic_restart_is_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deterministic_restart_is_linear

/-- info: 'Mhd.LayeredMeanRestart.deterministic_restart_iff_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deterministic_restart_iff_kernel

/-- info: 'Mhd.LayeredMeanRestart.shifted_diagonal_eventually_observable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_diagonal_eventually_observable

/-- info: 'Mhd.LayeredMeanRestart.encoder_dimension_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encoder_dimension_lower

/-- info: 'Mhd.LayeredMeanRestart.invisible_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms invisible_prefix

/-- info: 'Mhd.LayeredMeanRestart.shearStep_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shearStep_solves

/-- info: 'Mhd.LayeredMeanRestart.shear_eventually_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shear_eventually_independent

/-- info: 'Mhd.LayeredMeanRestart.shear_encoder_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shear_encoder_dimension

/-- info: 'Mhd.LayeredMeanRestart.uniform_conductivity_restart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_conductivity_restart

/-- info: 'Mhd.LayeredMeanRestart.spatial_mean_requires_all_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spatial_mean_requires_all_layers

/-- info: 'Mhd.LayeredMeanRestart.TwoLayers.step_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TwoLayers.step_eq

/-- info: 'Mhd.LayeredMeanRestart.TwoLayers.opposite_shears' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TwoLayers.opposite_shears

/-- info: 'Mhd.LayeredMeanRestart.TwoLayers.no_mean_only_restart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TwoLayers.no_mean_only_restart

/-- info: 'Mhd.LayeredMeanRestart.TwoLayers.mean_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TwoLayers.mean_recurrence

end Mhd.LayeredMeanRestart
