import Max.Whitney.CoarseSplitDual
import Max.Whitney.CoarseSplitRank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Exact two-slab controls for the coarse split certificates

Coordinates are `x = (a, b, p, q)`: slab velocities and the potentials at `x = 1`
and `x = 2`, with `φ(0) = 0`. The collapsed strong rows are `p - a` and
`q - p - b` with `Q = I`, so contrast `κ` has energy
`a² + b² + κ ((p - a)² + (q - p - b)²)`. The patches are `(a, p)` and `(b, q)`.
Data are from `controls/fixtures.json` of the coarse split bundle. The fixture's slack
rows act on `(a, b, p - a, q - p - b)`; here they are composed back to `x`.

Matrix identities are replayed by kernel evaluation.
-/

namespace Max.CoarseSplitControls

open Matrix Max.MixedPairing Max.CoarseSplit
open scoped BigOperators

set_option autoImplicit false

section TwoSlab

/-- Collapsed strong rows `p - a` and `q - p - b`. -/
def slabRows : Matrix (Fin 2) (Fin 4) ℚ := !![-1, 0, 1, 0; 0, -1, -1, 1]

/-- Unit velocity mass `a² + b²`. -/
def slabMass : Matrix (Fin 4) (Fin 4) ℚ := diagonal ![1, 1, 0, 0]

/-- Penalty `B = Dᵀ Q D` with `Q = I`. -/
def slabPenalty : Matrix (Fin 4) (Fin 4) ℚ := slabRowsᵀ * (1 : Matrix (Fin 2) (Fin 2) ℚ) * slabRows

/-- Base `A₁ = M + B`. Contrast `κ` uses `A₁ + (κ - 1) B`. -/
def slabBase : Matrix (Fin 4) (Fin 4) ℚ := slabMass + slabPenalty

/-- Contrast-`κ` energy matrix. -/
abbrev slabEnergy (κ : ℚ) : Matrix (Fin 4) (Fin 4) ℚ := slabBase + (κ - 1) • slabPenalty

theorem slab_fixture :
    slabBase = !![2, 0, -1, 0; 0, 2, 1, -1; -1, 1, 2, -1; 0, -1, -1, 1] ∧
    slabPenalty = !![1, 0, -1, 0; 0, 1, 1, -1; -1, 1, 2, -1; 0, -1, -1, 1] := by
  decide +kernel

theorem slabRows_mulVec (x : Fin 4 → ℚ) : slabRows *ᵥ x = ![x 2 - x 0, x 3 - x 2 - x 1] := by
  ext i
  fin_cases i <;> simp [slabRows, mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem slab_penalty_energy (x : Fin 4 → ℚ) :
    energy slabPenalty x = (x 2 - x 0) ^ 2 + (x 3 - x 2 - x 1) ^ 2 := by
  rw [slabPenalty, energy_pullback, slabRows_mulVec]
  simp [mixed, dotProduct, Fin.sum_univ_two]
  ring

theorem slab_mass_energy (x : Fin 4 → ℚ) : energy slabMass x = x 0 ^ 2 + x 1 ^ 2 := by
  simp [slabMass, mixed, dotProduct, mulVec_diagonal, Fin.sum_univ_four]
  ring

theorem slab_energy (κ : ℚ) (x : Fin 4 → ℚ) :
    energy (slabEnergy κ) x = x 0 ^ 2 + x 1 ^ 2 + κ * ((x 2 - x 0) ^ 2 + (x 3 - x 2 - x 1) ^ 2) := by
  rw [slabEnergy, energy_family, slabBase, energy_add_matrix, slab_mass_energy,
    slab_penalty_energy]
  ring

theorem slab_penalty_nonneg : QuadraticNonnegative slabPenalty := fun x => by
  rw [slab_penalty_energy]
  positivity

theorem slab_base_nonneg : QuadraticNonnegative slabBase := fun x => by
  have h := slab_energy 1 x
  have e : slabEnergy 1 = slabBase := by simp [slabEnergy]
  rw [e] at h
  rw [h]
  positivity

theorem slab_energy_symm (κ : ℚ) : (slabEnergy κ).IsSymm := by
  have hb : slabBase.IsSymm := by unfold Matrix.IsSymm; decide +kernel
  have hp : slabPenalty.IsSymm := by unfold Matrix.IsSymm; decide +kernel
  exact hb.add (hp.smul _)

theorem slab_energy_nonneg {κ : ℚ} (hκ : 0 ≤ κ) : QuadraticNonnegative (slabEnergy κ) :=
  fun x => by
    rw [slab_energy]
    positivity

/-- Injections of the patches `(a, p)` and `(b, q)`. -/
def slabPatch : Fin 2 → Matrix (Fin 4) (Fin 2) ℚ :=
  ![!![1, 0; 0, 0; 0, 1; 0, 0], !![0, 0; 1, 0; 0, 0; 0, 1]]

def kernelK : Fin 4 → ℚ := ![1, 0, 1, 1]

def kernelL : Fin 4 → ℚ := ![0, 1, 0, 1]

theorem slabPatch_zero (y : Fin 2 → ℚ) : slabPatch 0 *ᵥ y = ![y 0, 0, y 1, 0] := by
  ext i
  fin_cases i <;> simp [slabPatch, mulVec, dotProduct, Fin.sum_univ_two]

theorem slabPatch_one (y : Fin 2 → ℚ) : slabPatch 1 *ᵥ y = ![0, y 0, 0, y 1] := by
  ext i
  fin_cases i <;> simp [slabPatch, mulVec, dotProduct, Fin.sum_univ_two]

/-- The global kernel is spanned by `k = (1, 0, 1, 1)` and `l = (0, 1, 0, 1)`. -/
theorem slab_kernel (x : Fin 4 → ℚ) : slabRows *ᵥ x = 0 ↔ x = x 0 • kernelK + x 1 • kernelL := by
  rw [slabRows_mulVec]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
    ext i
    fin_cases i <;> simp [kernelK, kernelL] <;> linarith
  · intro h
    rw [h]
    ext i
    fin_cases i <;> simp [kernelK, kernelL]

theorem slab_kernel_span :
    LinearMap.ker slabRows.mulVecLin = Submodule.span ℚ (Set.range ![kernelK, kernelL]) := by
  apply le_antisymm
  · intro x hx
    have hx' : slabRows *ᵥ x = 0 := by simpa using hx
    rw [(slab_kernel x).1 hx']
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] <;>
      decide +kernel

theorem slab_local_zero :
    (LinearMap.ker (slabRows * slabPatch 0).mulVecLin).map (slabPatch 0).mulVecLin ≤
      Submodule.span ℚ {kernelL} := by
  rintro _ ⟨y, hy, rfl⟩
  have hy' : (slabRows * slabPatch 0) *ᵥ y = 0 := by simpa using hy
  rw [← mulVec_mulVec, slabPatch_zero, slabRows_mulVec] at hy'
  have h0 := congrFun hy' 0
  have h1 := congrFun hy' 1
  simp at h0 h1
  refine Submodule.mem_span_singleton.mpr ⟨0, ?_⟩
  rw [Matrix.mulVecLin_apply, slabPatch_zero]
  ext j
  fin_cases j <;> simp [kernelL] <;> linarith

theorem slab_local_one :
    (LinearMap.ker (slabRows * slabPatch 1).mulVecLin).map (slabPatch 1).mulVecLin ≤
      Submodule.span ℚ {kernelL} := by
  rintro _ ⟨y, hy, rfl⟩
  have hy' : (slabRows * slabPatch 1) *ᵥ y = 0 := by simpa using hy
  rw [← mulVec_mulVec, slabPatch_one, slabRows_mulVec] at hy'
  have h1 := congrFun hy' 1
  simp at h1
  refine Submodule.mem_span_singleton.mpr ⟨y 0, ?_⟩
  rw [Matrix.mulVecLin_apply, slabPatch_one]
  ext j
  fin_cases j <;> simp [kernelL]
  linarith

/-- Each local kernel is `Jᵢ (ker D Jᵢ)`: zero on `(a, p)` and `span l` on `(b, q)`. -/
theorem slab_local_span : localKernelSpan slabRows slabPatch = Submodule.span ℚ {kernelL} := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    fin_cases i
    · exact slab_local_zero
    · exact slab_local_one
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine Submodule.mem_iSup_of_mem 1 (Submodule.mem_map.mpr ⟨![1, 1], ?_, ?_⟩)
    · simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      decide +kernel
    · simp only [Matrix.mulVecLin_apply]
      decide +kernel

/-- Kernel defect one: `dim K = 2` and the assembled local kernels have dimension one. -/
theorem slab_kernel_defect :
    Module.finrank ℚ (LinearMap.ker slabRows.mulVecLin) = 2 ∧
      Module.finrank ℚ (localKernelSpan slabRows slabPatch) = 1 ∧
      kernelK ∉ localKernelSpan slabRows slabPatch := by
  refine ⟨?_, ?_, ?_⟩
  · rw [slab_kernel_span, finrank_span_eq_card]
    · rfl
    · rw [LinearIndependent.pair_iff]
      intro s t h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [kernelK, kernelL] at h0 h1
      exact ⟨h0, h1⟩
  · rw [slab_local_span]
    exact finrank_span_singleton (by decide +kernel)
  · rw [slab_local_span, Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    simp [kernelK, kernelL] at h0

/-- Without a coarse space the split of `k` is unique and costs `1 + 2κ` against `1`. -/
theorem slab_split_cost (κ : ℚ) (y : Fin 2 → Fin 2 → ℚ)
    (hy : ∑ i, slabPatch i *ᵥ y i = kernelK) :
    ∑ i, energy (slabEnergy κ) (slabPatch i *ᵥ y i) = 1 + 2 * κ ∧
      energy (slabEnergy κ) kernelK = 1 := by
  rw [Fin.sum_univ_two, slabPatch_zero, slabPatch_one] at hy
  have h0 := congrFun hy 0
  have h1 := congrFun hy 1
  have h2 := congrFun hy 2
  have h3 := congrFun hy 3
  simp [kernelK] at h0 h1 h2 h3
  refine ⟨?_, ?_⟩
  · rw [Fin.sum_univ_two, slabPatch_zero, slabPatch_one, slab_energy, slab_energy]
    simp [h0, h1, h2, h3]
    ring
  · rw [slab_energy]
    simp [kernelK]

theorem unit_metric_nonneg : QuadraticNonnegative (1 : Matrix (Fin 2) (Fin 2) ℚ) := fun v => by
  simp only [mixed, one_mulVec, dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- The dual witness `ℓ = (0, -1, 1, 1)`, `r₁ = (0, -1)`, `r₂ = (0, 1)`. -/
def slabDual : Fin 4 → ℚ := ![0, -1, 1, 1]

def slabDualRows : Fin 2 → Fin 2 → ℚ := ![![0, -1], ![0, 1]]

theorem slab_dual_identities :
    (∀ i, slabDual ᵥ* slabPatch i = slabDualRows i ᵥ* (slabRows * slabPatch i)) ∧
      ∑ i, energy (1 : Matrix (Fin 2) (Fin 2) ℚ) (slabDualRows i) = 2 ∧
      slabDual ⬝ᵥ kernelK = 2 := by
  decide +kernel

/-- N2 on the two slabs: every split of `k` has penalty at least `(ℓ k)² / σ = 4 / 2 = 2`,
where `σ` is the summed squared dual norm of the rows `rᵢ`. The unique split attains it. -/
theorem slab_dual_bound (y : Fin 2 → Fin 2 → ℚ) (hy : ∑ i, slabPatch i *ᵥ y i = kernelK) :
    2 ≤ ∑ i, energy (1 : Matrix (Fin 2) (Fin 2) ℚ) (slabRows *ᵥ (slabPatch i *ᵥ y i)) := by
  obtain ⟨hFactor, hNorm, hValue⟩ := slab_dual_identities
  have h := dual_split_bound slabRows (Q := 1) (Qinv := 1) (by simp [Matrix.IsSymm])
    unit_metric_nonneg (Matrix.one_mul 1) slabPatch slabDual slabDualRows hFactor y hy
  rw [hNorm, hValue] at h
  linarith

/-- Finite N1 on the two slabs: `k` is a kernel vector outside the local kernels,
so no constant bounds its splits at every contrast. -/
theorem slab_no_uniform_bound (C : ℚ) :
    ∃ κ : ℚ, 1 ≤ κ ∧ ∀ y : Fin 2 → Fin 2 → ℚ, ∑ i, slabPatch i *ᵥ y i = kernelK →
      C * energy (slabEnergy κ) kernelK < ∑ i, energy (slabEnergy κ) (slabPatch i *ᵥ y i) := by
  refine ⟨|C| + 1, by linarith [abs_nonneg C], fun y hy => ?_⟩
  obtain ⟨hs, hk⟩ := slab_split_cost (|C| + 1) y hy
  rw [hs, hk]
  linarith [le_abs_self C, abs_nonneg C]

/-- The general finite N1 applied to the fixture: `k` lies in the global kernel but
not in the assembled local kernels, which alone forces unbounded split cost. -/
theorem slab_finite_n1 (C : ℚ) :
    ∃ s : ℚ, 0 ≤ s ∧ energy (slabMass + s • slabPenalty) kernelK = energy slabMass kernelK ∧
      ∀ y : Fin 2 → Fin 2 → ℚ, ∑ i, slabPatch i *ᵥ y i = kernelK →
        C * energy (slabMass + s • slabPenalty) kernelK <
          ∑ i, energy (slabMass + s • slabPenalty) (slabPatch i *ᵥ y i) := by
  have hK : slabRows *ᵥ kernelK = 0 := by decide +kernel
  have hM : QuadraticNonnegative slabMass := fun x => by
    rw [slab_mass_energy]
    positivity
  exact finite_kernel_obstruction slabMass slabRows hM (Q := 1) (Qinv := 1)
    (by simp [Matrix.IsSymm]) unit_metric_nonneg (Matrix.one_mul 1) slabPatch hK
    slab_kernel_defect.2.2 C

end TwoSlab

section Correction

/-- The patch spaces with the coarse span of `k` first. -/
def slabSpaces : Fin 3 → Submodule ℚ (Fin 4 → ℚ) :=
  ![Submodule.span ℚ {kernelK}, LinearMap.range (slabPatch 0).mulVecLin,
    LinearMap.range (slabPatch 1).mulVecLin]

/-- The lift with `c = (a + p) / 2`: `x₀ = c k`, `x₁ = (a - c, 0, p - c, 0)`,
`x₂ = (0, b, 0, q - c)`. -/
def slabLifts : Fin 3 → Matrix (Fin 4) (Fin 4) ℚ :=
  ![!![1/2, 0, 1/2, 0; 0, 0, 0, 0; 1/2, 0, 1/2, 0; 1/2, 0, 1/2, 0],
    !![1/2, 0, -1/2, 0; 0, 0, 0, 0; -1/2, 0, 1/2, 0; 0, 0, 0, 0],
    !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; -1/2, 0, -1/2, 1]]

/-- Base slack rows `(a - ρ₁/3, b, ρ₁ - 3ρ₂/2, ρ₂)` in `x` coordinates. -/
def baseFactor : Matrix (Fin 4) (Fin 4) ℚ :=
  !![4/3, 0, -1/3, 0; 0, 1, 0, 0; -1, 3/2, 5/2, -3/2; 0, -1, -1, 1]

def baseWeights : Fin 4 → ℚ := ![3/2, 3/2, 1/3, 3/4]

/-- Penalty slack rows `(ρ₁ - ρ₂, ρ₂)` in `x` coordinates. -/
def penaltyFactor : Matrix (Fin 2) (Fin 4) ℚ := !![-1, 1, 2, -1; 0, -1, -1, 1]

def penaltyWeights : Fin 2 → ℚ := ![1/2, 1/2]

/-- The checker replays of `(5/2) A₁ - Σ Lᵢᵀ A₁ Lᵢ` and `2 B - Σ Lᵢᵀ B Lᵢ`. -/
theorem slab_replays :
    slackReplay (5 / 2) slabBase slabLifts baseFactor baseWeights = true ∧
      slackReplay 2 slabPenalty slabLifts penaltyFactor penaltyWeights = true ∧
      ∑ i, slabLifts i = 1 := by
  decide +kernel

theorem slab_lifts_land (i : Fin 3) (x : Fin 4 → ℚ) : slabLifts i *ᵥ x ∈ slabSpaces i := by
  fin_cases i
  · refine Submodule.mem_span_singleton.mpr ⟨(x 0 + x 2) / 2, ?_⟩
    ext j
    fin_cases j <;> simp [slabLifts, kernelK, mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  · refine ⟨![(x 0 - x 2) / 2, (x 2 - x 0) / 2], ?_⟩
    rw [Matrix.mulVecLin_apply, slabPatch_zero]
    ext j
    fin_cases j <;> simp [slabLifts, mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  · refine ⟨![x 1, x 3 - (x 0 + x 2) / 2], ?_⟩
    rw [Matrix.mulVecLin_apply, slabPatch_one]
    ext j
    fin_cases j <;> simp [slabLifts, mulVec, dotProduct, Fin.sum_univ_four]
    ring

/-- The positive correction satisfies U1 with `C₀ = 5/2` and `C_S = 2`. -/
theorem slab_two_form : TwoFormLift slabBase slabPenalty slabSpaces slabLifts (5 / 2) 2 := by
  obtain ⟨hBase, hPen, hSum⟩ := slab_replays
  exact TwoFormLift.of_replays hSum slab_lifts_land hBase hPen

/-- U1 on the two slabs: one lift splits every state at every contrast `κ ≥ 1`
with constant `5/2`. -/
theorem slab_stable_split {κ : ℚ} (hκ : 1 ≤ κ) (x : Fin 4 → ℚ) :
    (∀ i, slabLifts i *ᵥ x ∈ slabSpaces i) ∧ ∑ i, slabLifts i *ᵥ x = x ∧
      ∑ i, energy (slabEnergy κ) (slabLifts i *ᵥ x) ≤ 5 / 2 * energy (slabEnergy κ) x := by
  have h := slab_two_form.stable_split slab_base_nonneg slab_penalty_nonneg
    (sub_nonneg.mpr hκ) x
  rwa [show max (5 / 2 : ℚ) 2 = 5 / 2 by norm_num] at h

/-- An understated `C₀ = 2` fails for this lift at `(1, 0, 3, 4)`: `14 > 2 · 6`. -/
theorem slab_understated :
    ∑ i, energy slabBase (slabLifts i *ᵥ ![1, 0, 3, 4]) = 14 ∧
      energy slabBase ![1, 0, 3, 4] = 6 ∧
      ¬ EnergyLe (liftGram slabBase slabLifts) ((2 : ℚ) • slabBase) := by
  have h₁ : ∑ i, energy slabBase (slabLifts i *ᵥ ![1, 0, 3, 4]) = 14 := by decide +kernel
  have h₂ : energy slabBase ![1, 0, 3, 4] = 6 := by decide +kernel
  refine ⟨h₁, h₂, fun h => ?_⟩
  have := split_le_of_energyLe h ![1, 0, 3, 4]
  rw [h₁, h₂] at this
  norm_num at this

/-- Summation two: arbitrary components in the three spaces assemble with
constant two at every contrast `κ ≥ 0`. -/
theorem slab_summation {κ : ℚ} (hκ : 0 ≤ κ) (z : Fin 3 → Fin 4 → ℚ)
    (hz : ∀ i, z i ∈ slabSpaces i) :
    energy (slabEnergy κ) (∑ i, z i) ≤ 2 * ∑ i, energy (slabEnergy κ) (z i) := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hz 0)
  obtain ⟨y, hy⟩ := hz 1
  obtain ⟨w, hw⟩ := hz 2
  change slabPatch 0 *ᵥ y = z 1 at hy
  change slabPatch 1 *ᵥ w = z 2 at hw
  rw [slabPatch_zero] at hy
  rw [slabPatch_one] at hw
  rw [Fin.sum_univ_three, Fin.sum_univ_three, ← hc, ← hy, ← hw]
  simp only [slab_energy]
  simp [kernelK]
  nlinarith [sq_nonneg (c - y 0), sq_nonneg (w 0), mul_nonneg hκ (sq_nonneg (y 1 - y 0)),
    mul_nonneg hκ (sq_nonneg (y 1 + w 1 - w 0))]

/-- Pointwise Rayleigh bounds behind condition at most five. For every state `x`,
contrast `κ ≥ 1` and exact local and coarse solves `xstar` of `x`, the form
`h(x) = Σ a(xstarᵢ)` lies between `(2/5) a(x)` and `2 a(x)`. The eigenvalue form,
`schwarz_eigen_bounds`, is not instantiated here. -/
theorem slab_condition_bound {κ : ℚ} (hκ : 1 ≤ κ) {x : Fin 4 → ℚ}
    {xstar : Fin 3 → Fin 4 → ℚ} (hstar : IsLocalSolve (slabEnergy κ) slabSpaces x xstar) :
    energy (slabEnergy κ) x ≤ 5 / 2 * ∑ i, energy (slabEnergy κ) (xstar i) ∧
      ∑ i, energy (slabEnergy κ) (xstar i) ≤ 2 * energy (slabEnergy κ) x := by
  have hκ0 : (0 : ℚ) ≤ κ := zero_le_one.trans hκ
  obtain ⟨hLand, hSum, hCost⟩ := slab_stable_split hκ x
  refine ⟨schwarz_lower (slab_energy_symm κ) (slab_energy_nonneg hκ0) hstar (by norm_num)
      _ hLand hSum hCost, ?_⟩
  exact schwarz_upper (slab_energy_symm κ) (slab_energy_nonneg hκ0) hstar (by norm_num)
    (slab_summation hκ0 xstar fun i => (hstar i).1)

end Correction

section Landing

/-- Penalty `b(x) = x₁²` on `ℚ²` with identity base form. -/
def toyPenalty : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![0, 1]

/-- The `A`-orthogonal projector onto `ker B = span e₀`. -/
def toyProjector : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![1, 0]

def toySpaces : Fin 2 → Submodule ℚ (Fin 2 → ℚ) :=
  ![Submodule.span ℚ {![1, 0]}, Submodule.span ℚ {![2, 1]}]

/-- Kernel lifts and complement lifts. The complement lift keeps `x - P x` whole. -/
def toyLift : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ := ![1, 0]

theorem toy_energy (x : Fin 2 → ℚ) :
    energy (1 : Matrix (Fin 2) (Fin 2) ℚ) x = x 0 ^ 2 + x 1 ^ 2 ∧
      energy toyPenalty x = x 1 ^ 2 := by
  constructor <;> simp [toyPenalty, mixed, dotProduct, mulVec_diagonal, Fin.sum_univ_two] <;> ring

theorem toy_projector_apply (x : Fin 2 → ℚ) :
    toyProjector *ᵥ x = ![x 0, 0] ∧ x - toyProjector *ᵥ x = ![0, x 1] := by
  constructor <;> ext i <;> fin_cases i <;> simp [toyProjector, mulVec_diagonal]

/-- Every premise of `kernel_complement_lift` except complement landing holds with
`c_K = c_A = β = 1`, so the claimed constant is `max (2 · 1) (1 / 1) = 2`. -/
theorem toy_premises :
    EnergyLe toyPenalty 1 ∧ toyPenalty * toyProjector = 0 ∧
    (∀ x, energy 1 (toyProjector *ᵥ x) + energy 1 (x - toyProjector *ᵥ x) ≤ energy 1 x) ∧
    (∀ x, 1 * energy 1 (x - toyProjector *ᵥ x) ≤ energy toyPenalty (x - toyProjector *ᵥ x)) ∧
    ∑ i, toyLift i * toyProjector = toyProjector ∧
    (∀ i, toyPenalty * (toyLift i * toyProjector) = 0) ∧
    (∀ i x, toyLift i *ᵥ (toyProjector *ᵥ x) ∈ toySpaces i) ∧
    (∀ x, ∑ i, energy 1 (toyLift i *ᵥ (toyProjector *ᵥ x)) ≤ 1 * energy 1 (toyProjector *ᵥ x)) ∧
    ∑ i, toyLift i * (1 - toyProjector) = 1 - toyProjector ∧
    (∀ x, ∑ i, energy 1 (toyLift i *ᵥ (x - toyProjector *ᵥ x)) ≤
      1 * energy 1 (x - toyProjector *ᵥ x)) := by
  have hm : toyPenalty * toyProjector = 0 ∧ ∑ i, toyLift i * toyProjector = toyProjector ∧
      (∀ i, toyPenalty * (toyLift i * toyProjector) = 0) ∧
      ∑ i, toyLift i * (1 - toyProjector) = 1 - toyProjector := by
    decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := hm
  have hsum (v : Fin 2 → ℚ) : ∑ i, energy 1 (toyLift i *ᵥ v) = energy 1 v := by
    simp [Fin.sum_univ_two, toyLift, mixed]
  refine ⟨fun x => ?_, h1, fun x => ?_, fun x => ?_, h2, h3, fun i x => ?_, fun x => ?_, h4,
    fun x => ?_⟩
  · rw [(toy_energy x).1, (toy_energy x).2]
    nlinarith [sq_nonneg (x 0)]
  · rw [(toy_projector_apply x).2, (toy_projector_apply x).1, (toy_energy _).1,
      (toy_energy _).1, (toy_energy x).1]
    simp
  · rw [(toy_projector_apply x).2, (toy_energy _).1, (toy_energy _).2]
    simp
  · rw [(toy_projector_apply x).1]
    fin_cases i
    · exact Submodule.mem_span_singleton.mpr ⟨x 0, by ext j; fin_cases j <;> simp [toyLift]⟩
    · simp [toyLift]
  · rw [hsum, one_mul]
  · rw [hsum, one_mul]

/-- The complement lift leaves the patch spaces. -/
theorem toy_complement_escapes :
    ¬ ∀ i x, toyLift i *ᵥ (x - toyProjector *ᵥ x) ∈ toySpaces i := by
  intro h
  have h₀ := h 0 ![0, 1]
  rw [(toy_projector_apply _).2] at h₀
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h₀
  have := congrFun hc 1
  simp [toyLift] at this

/-- Without complement landing the corollary's conclusion fails at `κ = 1`: every
split of `e₁` into the patch spaces costs `9`, above `2 · a(e₁) = 2`. -/
theorem toy_conclusion_fails (pieces : Fin 2 → Fin 2 → ℚ) (hp : ∀ i, pieces i ∈ toySpaces i)
    (hsum : ∑ i, pieces i = ![0, 1]) :
    ∑ i, energy (1 + ((1 : ℚ) - 1) • toyPenalty) (pieces i) = 9 ∧
      max (2 * max 1 1) (1 / 1) * energy (1 + ((1 : ℚ) - 1) • toyPenalty) ![0, 1] = 2 := by
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hp 0)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hp 1)
  rw [Fin.sum_univ_two, ← hs, ← ht] at hsum
  have h0 := congrFun hsum 0
  have h1 := congrFun hsum 1
  simp at h0 h1
  have hs' : s = -2 := by linarith
  simp only [sub_self, zero_smul, add_zero]
  refine ⟨?_, by decide +kernel⟩
  rw [Fin.sum_univ_two, ← hs, ← ht, (toy_energy _).1, (toy_energy _).1, hs', h1]
  norm_num

end Landing

end Max.CoarseSplitControls

/-- info: 'Max.CoarseSplitControls.slab_kernel_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.slab_kernel_defect

/-- info: 'Max.CoarseSplitControls.slab_split_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.slab_split_cost

/-- info: 'Max.CoarseSplitControls.slab_dual_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.slab_dual_bound

/-- info: 'Max.CoarseSplitControls.slab_no_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.slab_no_uniform_bound

/-- info: 'Max.CoarseSplitControls.slab_finite_n1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.slab_finite_n1

/-- info: 'Max.CoarseSplitControls.slab_replays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.slab_replays

/-- info: 'Max.CoarseSplitControls.slab_two_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.slab_two_form

/-- info: 'Max.CoarseSplitControls.slab_stable_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.slab_stable_split

/-- info: 'Max.CoarseSplitControls.slab_understated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.slab_understated

/-- info: 'Max.CoarseSplitControls.slab_summation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.slab_summation

/-- info: 'Max.CoarseSplitControls.slab_condition_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.slab_condition_bound

/-- info: 'Max.CoarseSplitControls.toy_premises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.toy_premises

/-- info: 'Max.CoarseSplitControls.toy_complement_escapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.toy_complement_escapes

/-- info: 'Max.CoarseSplitControls.toy_conclusion_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CoarseSplitControls.toy_conclusion_fails
