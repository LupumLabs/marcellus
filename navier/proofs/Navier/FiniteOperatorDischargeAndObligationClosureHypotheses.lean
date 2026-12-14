import Mathlib
import Navier.HomPolyCapture.Meaning.RadiiSteady

/-!
# Infinite-Dimensional Finite-to-Tail Operator Discharge, De-Aliasing, Fixed-Grid Obstructions, and Obligation-Graph Closure Hypotheses

Formalizes four interconnected hypothesis families and sharp counterexamples governing
the bridge from finite exact evidence to infinite-dimensional 3D periodic Navier-Stokes
contraction bounds on `PhysicalWienerSpace 2 / 0`, together with exact least-fixed-point
obligation-graph discharge semantics:

- **H1 (Mode-Split Isometric Direct Sum & Block Preconditioners on `PhysicalWienerSpace`):**
  Constructs exact finite/tail continuous linear projections `projFinite` / `projTail` for
  any symmetric finite mode set `S : Finset Wave`, proves exact additive `l^1` norm splitting
  `‖u‖ = ‖P_S u‖ + ‖P_T u‖`, proves `blockPreconditioner` injectivity equivalence with its
  finite block, proves the exact block operator norm bound `max M_N nu⁻¹`, proves the
  four-block linear defect bound `‖E‖ ≤ max (a + c) (b + d)` on `PhysicalWienerSpace 2`,
  and proves finite left-inverse injectivity. Refutes five tempting simplifications:
  non-symmetric truncation breaking Hermitian symmetry, diagonal-only defect estimates
  (`[[0, M], [M, 0]]`), Euclidean vector-fiber row-sum overestimation (`sqrt 2` vs. `2`),
  ambient-vs-subspace column-norm equality (`[[1, -1], [1, -1]]`), and naive `O(|k|⁻²)` decay
  of the Stokes tail inverse in `W⁰ → W²` (exact ratio `nu⁻¹` for all `k ≠ 0`).
- **H2 (Minkowski-Sum Convolution Support, Sharp De-Aliasing Thresholds, and `O(1/K)`
  Linearized Convection Tail Decay on `PhysicalWienerSpace 2`):**
  Proves `lerayConvOp` maps `S`- and `T`-supported fields into the Minkowski sum `S + T`,
  proves the sharp 1D degree-2 de-aliasing thresholds (`M ≥ 3N + 1` for Galerkin `[-N, N]`,
  `M ≥ 4N + 1` for full convolution `[-2N, 2N]`), proves the sharpened `W⁰ × W¹ → W⁰`
  bilinear bound `‖lerayConvOp u v‖ ≤ ‖u‖_{W⁰} * ‖v‖_{W¹}`, and deduces the exact
  infinite-dimensional `O(1/K)` tail decay of the preconditioned linearized Navier-Stokes
  operator `L_ν⁻¹ (B(uBar, h) + B(h, uBar))` for all `uBar : PhysicalWienerSpace 2` and all
  tail perturbations `h` supported on `{k | K ≤ qNorm k}`. Refutes aliasing at `M = 3N` and
  `M = 4N`, and refutes `O(1/m²)` tail decay via an explicit 3D solenoidal mode family
  achieving `Θ(1/m)` lower bounds.
- **H3 (Sharp Fixed-Grid, Method, Radius-Sign, and Nontriviality Obstructions):**
  Proves universal fixed-grid upward-rounding incompleteness for any grid cap `G_max`
  (instantiated at both `64` and the Rust ABI cap `128`), subgrid feasible-radius collapse
  (`y = 1/4 - 2^{-(2 G_max + 2)}`), method incompleteness for unique zeroes (`F(x) = x³`),
  vacuous closed balls when `0 < r` is omitted, and failure of `uBar ≠ 0` alone to exclude
  the zero solution when `‖uBar‖ ≤ r`.
- **H4 (AND/OR Obligation-Graph Least-Fixed-Point Closure & Anti-Evasion Laws):**
  Defines inductive least-fixed-point discharge over AND/OR obligation rules, proves semantic
  soundness, proves invariance of undischarged targets under premise bundling and dummy-island
  attachment, and refutes cyclic mutual implication (`A ← [B]`, `B ← [A]`).
-/

set_option autoImplicit false

namespace Navier.FiniteOperatorDischargeAndObligationClosureHypotheses

open Navier.BanachRadiiPolynomialBridge
open Navier.FourierClassicalSynthesisHypotheses
open Navier.HomPolyCapture.Meaning.RadiiSteady
open Navier.WienerRegularityMirrorHypotheses (radiiContractionMirror)
open scoped Real

/-! ## H1: Mode-Split Isometric Direct Sum & Block Preconditioners on `PhysicalWienerSpace` -/

/-- Coordinate indicator restriction of a weighted `lp` sequence to a predicate `p : Wave → Prop`. -/
noncomputable def restrictToLp (p : Wave → Prop) [DecidablePred p]
    (x : lp (fun _ : Wave => Vec3) 1) : lp (fun _ : Wave => Vec3) 1 :=
  ⟨fun k => if p k then x k else 0, by
    change Memℓp (fun k => if p k then x k else 0) 1
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    have hx : Summable (fun k : Wave => ‖x k‖) := by
      have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)).mp x.2
      simpa [ENNReal.toReal_one] using h
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hx
    split_ifs
    · exact le_rfl
    · simp⟩

private lemma restrictToLp_apply (p : Wave → Prop) [DecidablePred p]
    (x : lp (fun _ : Wave => Vec3) 1) (k : Wave) :
    restrictToLp p x k = if p k then x k else 0 := rfl

private lemma restrictToLp_norm_le (p : Wave → Prop) [DecidablePred p]
    (x : lp (fun _ : Wave => Vec3) 1) :
    ‖restrictToLp p x‖ ≤ ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
  have hx : Summable (fun k : Wave => ‖x k‖) := by
    have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)).mp x.2
    simpa [ENNReal.toReal_one] using h
  have hterm : ∀ k : Wave, ‖restrictToLp p x k‖ ≤ ‖x k‖ := fun k => by
    rw [restrictToLp_apply]; split_ifs <;> simp
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hx).tsum_le_tsum hterm hx

private lemma restrictToLp_mem_physical (s : ℕ) (p : Wave → Prop) [DecidablePred p]
    (hp_symm : ∀ k : Wave, p (-k) ↔ p k) (u : PhysicalWienerSpace s) :
    (⟨restrictToLp p u.1.toLp⟩ : WienerSpace s) ∈ physicalSubmodule s := by
  refine ⟨?_, ?_, ?_⟩
  · intro k i
    unfold toCoeff
    change (((wWeight s (-k))⁻¹ : ℝ) : ℂ) * (if p (-k) then u.1.toLp (-k) else 0) i =
      star ((((wWeight s k)⁻¹ : ℝ) : ℂ) * (if p k then u.1.toLp k else 0) i)
    by_cases hk : p k
    · have hnk : p (-k) := (hp_symm k).mpr hk
      rw [if_pos hnk, if_pos hk]
      exact u.2.1 k i
    · have hnk : ¬ p (-k) := fun h => hk ((hp_symm k).mp h)
      rw [if_neg hnk, if_neg hk]
      simp
  · intro k
    by_cases hk : p k
    · have hcoeff : ∀ j : Fin 3,
          toCoeff s (⟨restrictToLp p u.1.toLp⟩ : WienerSpace s) k j = toCoeff s u.1 k j := by
        intro j
        unfold toCoeff
        change (((wWeight s k)⁻¹ : ℝ) : ℂ) * (if p k then u.1.toLp k else 0) j = _
        rw [if_pos hk]
      simp_rw [hcoeff]
      exact u.2.2.1 k
    · have hcoeff : ∀ j : Fin 3,
          toCoeff s (⟨restrictToLp p u.1.toLp⟩ : WienerSpace s) k j = 0 := by
        intro j
        unfold toCoeff
        change (((wWeight s k)⁻¹ : ℝ) : ℂ) * (if p k then u.1.toLp k else 0) j = 0
        rw [if_neg hk]; simp
      simp_rw [hcoeff, mul_zero, Finset.sum_const_zero]
  · intro i
    unfold toCoeff
    change (((wWeight s 0)⁻¹ : ℝ) : ℂ) * (if p 0 then u.1.toLp 0 else 0) i = 0
    split_ifs
    · exact u.2.2.2 i
    · simp

/-- Exact continuous linear projection onto a symmetric mode set `p : Wave → Prop`
inside `PhysicalWienerSpace s`. -/
noncomputable def projMode (s : ℕ) (p : Wave → Prop) [DecidablePred p]
    (hp_symm : ∀ k : Wave, p (-k) ↔ p k) :
    PhysicalWienerSpace s →L[ℝ] PhysicalWienerSpace s :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨⟨restrictToLp p u.1.toLp⟩, restrictToLp_mem_physical s p hp_symm u⟩
      map_add' := fun u v => by
        apply Subtype.ext; apply WienerSpace.ext; ext k i
        change (if p k then u.1.toLp k + v.1.toLp k else 0) i =
          (if p k then u.1.toLp k else 0) i + (if p k then v.1.toLp k else 0) i
        split_ifs <;> simp
      map_smul' := fun c u => by
        apply Subtype.ext; apply WienerSpace.ext; ext k i
        change (if p k then c • u.1.toLp k else 0) i =
          c • (if p k then u.1.toLp k else 0) i
        split_ifs <;> simp }
    1
    (fun u => by
      rw [one_mul]
      exact restrictToLp_norm_le p u.1.toLp)

/-- Finite-mode projection `P_S` on `PhysicalWienerSpace s` for symmetric `S : Finset Wave`. -/
noncomputable def projFinite (s : ℕ) (S : Finset Wave) (hS : ∀ k ∈ S, -k ∈ S) :
    PhysicalWienerSpace s →L[ℝ] PhysicalWienerSpace s :=
  projMode s (fun k => k ∈ S) fun k =>
    ⟨fun h => by simpa using hS (-k) h, fun h => hS k h⟩

/-- Complementary tail projection `P_T = I - P_S` on `PhysicalWienerSpace s`. -/
noncomputable def projTail (s : ℕ) (S : Finset Wave) (hS : ∀ k ∈ S, -k ∈ S) :
    PhysicalWienerSpace s →L[ℝ] PhysicalWienerSpace s :=
  projMode s (fun k => k ∉ S) fun k =>
    not_congr ⟨fun h => by simpa using hS (-k) h, fun h => hS k h⟩

lemma projFinite_add_projTail (s : ℕ) (S : Finset Wave) (hS : ∀ k ∈ S, -k ∈ S)
    (u : PhysicalWienerSpace s) :
    projFinite s S hS u + projTail s S hS u = u := by
  apply Subtype.ext; apply WienerSpace.ext; ext k i
  change (if k ∈ S then u.1.toLp k else 0) i + (if k ∉ S then u.1.toLp k else 0) i = u.1.toLp k i
  by_cases hk : k ∈ S <;> simp [hk]

lemma projFinite_idemp (s : ℕ) (S : Finset Wave) (hS : ∀ k ∈ S, -k ∈ S)
    (u : PhysicalWienerSpace s) :
    projFinite s S hS (projFinite s S hS u) = projFinite s S hS u := by
  apply Subtype.ext; apply WienerSpace.ext; ext k i
  change (if k ∈ S then (if k ∈ S then u.1.toLp k else 0) else 0) i =
    (if k ∈ S then u.1.toLp k else 0) i
  by_cases hk : k ∈ S <;> simp [hk]

lemma projTail_idemp (s : ℕ) (S : Finset Wave) (hS : ∀ k ∈ S, -k ∈ S)
    (u : PhysicalWienerSpace s) :
    projTail s S hS (projTail s S hS u) = projTail s S hS u := by
  apply Subtype.ext; apply WienerSpace.ext; ext k i
  change (if k ∉ S then (if k ∉ S then u.1.toLp k else 0) else 0) i =
    (if k ∉ S then u.1.toLp k else 0) i
  by_cases hk : k ∈ S <;> simp [hk]

lemma projFinite_projTail_zero (s : ℕ) (S : Finset Wave) (hS : ∀ k ∈ S, -k ∈ S)
    (u : PhysicalWienerSpace s) :
    projFinite s S hS (projTail s S hS u) = 0 := by
  apply Subtype.ext; apply WienerSpace.ext; ext k i
  change (if k ∈ S then (if k ∉ S then u.1.toLp k else 0) else 0) i = 0
  by_cases hk : k ∈ S <;> simp [hk]

lemma projTail_projFinite_zero (s : ℕ) (S : Finset Wave) (hS : ∀ k ∈ S, -k ∈ S)
    (u : PhysicalWienerSpace s) :
    projTail s S hS (projFinite s S hS u) = 0 := by
  apply Subtype.ext; apply WienerSpace.ext; ext k i
  change (if k ∉ S then (if k ∈ S then u.1.toLp k else 0) else 0) i = 0
  by_cases hk : k ∈ S <;> simp [hk]

/-- **Exact `l^1` Additive Norm Splitting on `PhysicalWienerSpace s`:**
`‖u‖ = ‖P_S u‖ + ‖P_T u‖` with zero distortion constant. -/
theorem projFinite_add_projTail_norm (s : ℕ) (S : Finset Wave) (hS : ∀ k ∈ S, -k ∈ S)
    (u : PhysicalWienerSpace s) :
    ‖u‖ = ‖projFinite s S hS u‖ + ‖projTail s S hS u‖ := by
  change ‖u.1.toLp‖ = ‖(projFinite s S hS u).1.toLp‖ + ‖(projTail s S hS u).1.toLp‖
  rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num),
    lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
  have hsf : Summable (fun k : Wave => ‖(projFinite s S hS u).1.toLp k‖) := by
    have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)).mp
      (projFinite s S hS u).1.toLp.2
    simpa [ENNReal.toReal_one] using h
  have hst : Summable (fun k : Wave => ‖(projTail s S hS u).1.toLp k‖) := by
    have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)).mp
      (projTail s S hS u).1.toLp.2
    simpa [ENNReal.toReal_one] using h
  rw [← hsf.tsum_add hst]
  refine tsum_congr fun k => ?_
  change ‖u.1.toLp k‖ = ‖if k ∈ S then u.1.toLp k else 0‖ + ‖if k ∉ S then u.1.toLp k else 0‖
  by_cases hk : k ∈ S <;> simp [hk]

lemma stokesInvOp_comm_projTail {nu : ℝ} (hnu : 0 < nu) (S : Finset Wave) (hS : ∀ k ∈ S, -k ∈ S)
    (y : PhysicalWienerSpace 0) :
    stokesInvOp nu hnu (projTail 0 S hS y) = projTail 2 S hS (stokesInvOp nu hnu y) := by
  apply Subtype.ext; apply WienerSpace.ext; ext k i
  change ((nu⁻¹ : ℝ) : ℂ) * (if k ∉ S then y.1.toLp k else 0) i =
    (if k ∉ S then nu⁻¹ • y.1.toLp k else 0) i
  by_cases hk : k ∈ S <;> simp [hk]

/-- Block preconditioner `A = P_S ∘ AN ∘ P_S + L_ν⁻¹ ∘ P_T` on `PhysicalWienerSpace 0 → PhysicalWienerSpace 2`. -/
noncomputable def blockPreconditioner (nu : ℝ) (hnu : 0 < nu)
    (S : Finset Wave) (hS : ∀ k ∈ S, -k ∈ S)
    (AN : PhysicalWienerSpace 0 →L[ℝ] PhysicalWienerSpace 2) :
    PhysicalWienerSpace 0 →L[ℝ] PhysicalWienerSpace 2 :=
  (projFinite 2 S hS).comp (AN.comp (projFinite 0 S hS)) +
    (stokesInvOp nu hnu).comp (projTail 0 S hS)

/-- **Positive Theorem H1a (Block Preconditioner Exact Injectivity Equivalence):**
When `AN` maps `S`-supported fields into `S`-supported fields, `blockPreconditioner` is
injective on the full infinite-dimensional space `PhysicalWienerSpace 0` if and only if
`AN` is injective on the finite-mode subspace `{y | P_S y = y}`. -/
theorem blockPreconditioner_injective_iff
    {nu : ℝ} (hnu : 0 < nu) (S : Finset Wave) (hS : ∀ k ∈ S, -k ∈ S)
    (AN : PhysicalWienerSpace 0 →L[ℝ] PhysicalWienerSpace 2)
    (hAN_pres : ∀ y : PhysicalWienerSpace 0,
      projFinite 0 S hS y = y → projFinite 2 S hS (AN y) = AN y) :
    Function.Injective (blockPreconditioner nu hnu S hS AN) ↔
      (∀ y : PhysicalWienerSpace 0, projFinite 0 S hS y = y → AN y = 0 → y = 0) := by
  constructor
  · intro hinj y hy hANy
    apply hinj
    rw [map_zero]
    unfold blockPreconditioner
    change projFinite 2 S hS (AN (projFinite 0 S hS y)) +
      stokesInvOp nu hnu (projTail 0 S hS y) = 0
    have hT : projTail 0 S hS y = 0 := by
      have := projTail_projFinite_zero 0 S hS y
      rwa [hy] at this
    rw [hy, hANy, map_zero, hT, map_zero, add_zero]
  · intro hfin
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hsum :
        projFinite 2 S hS (AN (projFinite 0 S hS y)) +
          projTail 2 S hS (stokesInvOp nu hnu y) = 0 := by
      simpa [blockPreconditioner, stokesInvOp_comm_projTail] using hy
    have hF0 : projFinite 2 S hS (AN (projFinite 0 S hS y)) = 0 := by
      have h := congrArg (projFinite 2 S hS) hsum
      simp only [map_add, map_zero, projFinite_idemp, projFinite_projTail_zero, add_zero] at h
      exact h
    have hT0 : projTail 2 S hS (stokesInvOp nu hnu y) = 0 := by
      have h := congrArg (projTail 2 S hS) hsum
      simp only [map_add, map_zero, projTail_projFinite_zero, projTail_idemp, zero_add] at h
      exact h
    have hAN0 : AN (projFinite 0 S hS y) = 0 := by
      have hp := hAN_pres (projFinite 0 S hS y) (projFinite_idemp 0 S hS y)
      rwa [hp] at hF0
    have hyF : projFinite 0 S hS y = 0 :=
      hfin (projFinite 0 S hS y) (projFinite_idemp 0 S hS y) hAN0
    have hyT : projTail 0 S hS y = 0 := by
      apply stokesInvOp_injective nu hnu
      rw [map_zero, stokesInvOp_comm_projTail, hT0]
    rw [← projFinite_add_projTail 0 S hS y, hyF, hyT, add_zero]

/-- **Positive Theorem H1b (Finite Left-Inverse Injectivity Witness):** -/
theorem finite_left_inverse_injective
    {XN YN : Type*} [AddCommGroup XN] [Module ℝ XN] [AddCommGroup YN] [Module ℝ YN]
    (AN : YN →ₗ[ℝ] XN) (RN : XN →ₗ[ℝ] YN)
    (hleft : RN.comp AN = LinearMap.id) :
    Function.Injective AN := by
  intro x y hxy
  have hx : RN (AN x) = x := by
    simpa using LinearMap.congr_fun hleft x
  have hy : RN (AN y) = y := by
    simpa using LinearMap.congr_fun hleft y
  rw [← hx, ← hy, hxy]

/-- **Positive Theorem H1c (Exact Block Preconditioner Operator Norm Bound):**
Because `PhysicalWienerSpace` splits isometrically in the `l^1` sum norm, the block
preconditioner norm is bounded by `max M_N nu⁻¹`. -/
theorem blockPreconditioner_opNorm_le
    {nu M_N : ℝ} (hnu : 0 < nu) (hMN : 0 ≤ M_N)
    (S : Finset Wave) (hS : ∀ k ∈ S, -k ∈ S)
    (AN : PhysicalWienerSpace 0 →L[ℝ] PhysicalWienerSpace 2)
    (hAN_bound : ∀ y : PhysicalWienerSpace 0,
      projFinite 0 S hS y = y → ‖AN y‖ ≤ M_N * ‖y‖) :
    ‖blockPreconditioner nu hnu S hS AN‖ ≤ max M_N nu⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left hMN) fun y => ?_
  have hF_norm : ‖projFinite 2 S hS (AN (projFinite 0 S hS y))‖ ≤ M_N * ‖projFinite 0 S hS y‖ := by
    calc ‖projFinite 2 S hS (AN (projFinite 0 S hS y))‖
        ≤ ‖AN (projFinite 0 S hS y)‖ := restrictToLp_norm_le _ _
      _ ≤ M_N * ‖projFinite 0 S hS y‖ :=
          hAN_bound (projFinite 0 S hS y) (projFinite_idemp 0 S hS y)
  have hT_norm : ‖stokesInvOp nu hnu (projTail 0 S hS y)‖ ≤ nu⁻¹ * ‖projTail 0 S hS y‖ :=
    stokesInvOp_norm_le nu hnu _
  calc ‖blockPreconditioner nu hnu S hS AN y‖
      ≤ ‖projFinite 2 S hS (AN (projFinite 0 S hS y))‖ +
          ‖stokesInvOp nu hnu (projTail 0 S hS y)‖ := norm_add_le _ _
    _ ≤ M_N * ‖projFinite 0 S hS y‖ + nu⁻¹ * ‖projTail 0 S hS y‖ := add_le_add hF_norm hT_norm
    _ ≤ max M_N nu⁻¹ * ‖projFinite 0 S hS y‖ + max M_N nu⁻¹ * ‖projTail 0 S hS y‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ = max M_N nu⁻¹ * (‖projFinite 0 S hS y‖ + ‖projTail 0 S hS y‖) := by ring
    _ = max M_N nu⁻¹ * ‖y‖ := by rw [← projFinite_add_projTail_norm 0 S hS y]

/-- **Positive Theorem H1d (Complete Four-Block Defect Bound on `PhysicalWienerSpace 2`):**
For any linear operator `E` on `PhysicalWienerSpace 2` split by `P = projFinite 2 S hS` and
`Q = projTail 2 S hS`, all four blocks (`NN`, `NT`, `TN`, `TT`) contribute via
`‖E‖ ≤ max (a + c) (b + d)` in the `l^1` sum norm. -/
theorem full_defect_four_block_bound
    (S : Finset Wave) (hS : ∀ k ∈ S, -k ∈ S)
    (E : PhysicalWienerSpace 2 →L[ℝ] PhysicalWienerSpace 2)
    (a b c d : ℝ) (ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c) (_hd : 0 ≤ d)
    (hNN : ‖(projFinite 2 S hS).comp (E.comp (projFinite 2 S hS))‖ ≤ a)
    (hNT : ‖(projFinite 2 S hS).comp (E.comp (projTail 2 S hS))‖ ≤ b)
    (hTN : ‖(projTail 2 S hS).comp (E.comp (projFinite 2 S hS))‖ ≤ c)
    (hTT : ‖(projTail 2 S hS).comp (E.comp (projTail 2 S hS))‖ ≤ d) :
    ‖E‖ ≤ max (a + c) (b + d) := by
  let P := projFinite 2 S hS
  let Q := projTail 2 S hS
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (add_nonneg ha hc)) fun x => ?_
  have hx : x = P x + Q x := (projFinite_add_projTail 2 S hS x).symm
  have hEx : E x = P (E (P x)) + P (E (Q x)) + (Q (E (P x)) + Q (E (Q x))) := by
    have hsplit := (projFinite_add_projTail 2 S hS (E x)).symm
    conv_lhs => rw [hsplit]
    have h1 : E x = E (P x) + E (Q x) := by conv_lhs => rw [hx]; exact map_add E (P x) (Q x)
    rw [h1, map_add P, map_add Q]
  have h1 : ‖P (E (P x))‖ ≤ a * ‖P x‖ := by
    have h := (P.comp (E.comp P)).le_opNorm (P x)
    have hid : (P.comp (E.comp P)) (P x) = P (E (P x)) := by
      simp [P, projFinite_idemp]
    rw [hid] at h
    exact h.trans (mul_le_mul_of_nonneg_right hNN (norm_nonneg _))
  have h2 : ‖P (E (Q x))‖ ≤ b * ‖Q x‖ := by
    have h := (P.comp (E.comp Q)).le_opNorm (Q x)
    have hid : (P.comp (E.comp Q)) (Q x) = P (E (Q x)) := by
      simp [Q, projTail_idemp]
    rw [hid] at h
    exact h.trans (mul_le_mul_of_nonneg_right hNT (norm_nonneg _))
  have h3 : ‖Q (E (P x))‖ ≤ c * ‖P x‖ := by
    have h := (Q.comp (E.comp P)).le_opNorm (P x)
    have hid : (Q.comp (E.comp P)) (P x) = Q (E (P x)) := by
      simp [P, projFinite_idemp]
    rw [hid] at h
    exact h.trans (mul_le_mul_of_nonneg_right hTN (norm_nonneg _))
  have h4 : ‖Q (E (Q x))‖ ≤ d * ‖Q x‖ := by
    have h := (Q.comp (E.comp Q)).le_opNorm (Q x)
    have hid : (Q.comp (E.comp Q)) (Q x) = Q (E (Q x)) := by
      simp [Q, projTail_idemp]
    rw [hid] at h
    exact h.trans (mul_le_mul_of_nonneg_right hTT (norm_nonneg _))
  have hEx_norm : ‖E x‖ ≤ (a + c) * ‖P x‖ + (b + d) * ‖Q x‖ := by
    calc ‖E x‖
        = ‖P (E (P x)) + P (E (Q x)) + (Q (E (P x)) + Q (E (Q x)))‖ := congrArg norm hEx
      _ ≤ ‖P (E (P x)) + P (E (Q x))‖ + ‖Q (E (P x)) + Q (E (Q x))‖ := norm_add_le _ _
      _ ≤ (‖P (E (P x))‖ + ‖P (E (Q x))‖) + (‖Q (E (P x))‖ + ‖Q (E (Q x))‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ (a * ‖P x‖ + b * ‖Q x‖) + (c * ‖P x‖ + d * ‖Q x‖) :=
          add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
      _ = (a + c) * ‖P x‖ + (b + d) * ‖Q x‖ := by ring
  calc ‖E x‖ ≤ (a + c) * ‖P x‖ + (b + d) * ‖Q x‖ := hEx_norm
    _ ≤ max (a + c) (b + d) * ‖P x‖ + max (a + c) (b + d) * ‖Q x‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ = max (a + c) (b + d) * (‖P x‖ + ‖Q x‖) := by ring
    _ = max (a + c) (b + d) * ‖x‖ := by rw [← projFinite_add_projTail_norm 2 S hS x]

/-- **Counterexample H1-CE1 (Non-Symmetric Truncation Destroys Hermitian Symmetry):**
Restricting `twoModeBaseState` to the non-symmetric singleton `{k1Wave}` produces a
non-Hermitian field (violating `PhysicalWienerSpace` membership). -/
theorem nonsymmetric_truncation_breaks_hermitian_refutation :
    ¬ IsHermitian (fun k i =>
      if k = k1Wave then toCoeff 2 twoModeBaseState.1 k i else 0) := by
  intro hh
  have h := hh k1Wave 0
  have hne : -k1Wave ≠ k1Wave := by
    intro heq; have := congrFun heq 2; simp [k1Wave] at this
  dsimp only at h
  rw [if_neg hne, if_pos rfl] at h
  have hval : toCoeff 2 twoModeBaseState.1 k1Wave 0 =
      (((wWeight 2 k1Wave)⁻¹ : ℝ) : ℂ) * ((1 / 32 : ℝ) : ℂ) := by
    unfold toCoeff twoModeBaseState
    change (((wWeight 2 k1Wave)⁻¹ : ℝ) : ℂ) * twoModeRawFun k1Wave 0 = _
    unfold twoModeRawFun
    rw [if_pos (Or.inl rfl)]
    rfl
  rw [hval] at h
  have hne0 : star ((((wWeight 2 k1Wave)⁻¹ : ℝ) : ℂ) * ((1 / 32 : ℝ) : ℂ)) ≠ 0 := by
    rw [ne_eq, star_eq_zero]
    refine mul_ne_zero ?_ (by norm_num)
    exact_mod_cast (inv_ne_zero (wWeight_pos 2 k1Wave).ne')
  exact hne0 h.symm

/-- **Counterexample H1-CE2 (Diagonal-Only Defect Omission Fails Arbitrarily):**
The `2 x 2` off-diagonal map `(x, y) ↦ (M * y, M * x)` has zero diagonal blocks (`a = d = 0`)
yet achieves exact `l^1` operator norm `M` on `(1, 0)`. -/
theorem diagonal_only_block_defect_refutation (M : ℝ) (hM : 0 < M) :
    let E : ℝ × ℝ → ℝ × ℝ := fun v => (M * v.2, M * v.1)
    (E (1, 0)).1 = 0 ∧ (E (0, 1)).2 = 0 ∧
    |((E (1, 0)).1)| + |((E (1, 0)).2)| = M * (|(1 : ℝ)| + |(0 : ℝ)|) := by
  intro E
  simp [E, abs_of_pos hM]

/-- **Counterexample H1-CE3 (Euclidean Fiber Column-Norm Gap `sqrt 2` vs. `2`):**
Mapping a single Euclidean `ℝ²` fiber into two scalar outputs by `C(x, y) = (x, y)` satisfies
`|x| + |y| ≤ √2 * √(x² + y²)` with equality at `(1, 1)`, whereas summing the two row-map
operator norms yields `1 + 1 = 2 > √2`. -/
theorem euclidean_fiber_column_norm_gap_refutation :
    (∀ x y : ℝ, |x| + |y| ≤ Real.sqrt 2 * Real.sqrt (x ^ 2 + y ^ 2)) ∧
    (|(1 : ℝ)| + |(1 : ℝ)| = Real.sqrt 2 * Real.sqrt ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2)) ∧
    Real.sqrt 2 < 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    have hsq : (|x| + |y|) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
      have hab : (|x| - |y|) ^ 2 ≥ 0 := sq_nonneg _
      have h1 : |x| ^ 2 = x ^ 2 := sq_abs x
      have h2 : |y| ^ 2 = y ^ 2 := sq_abs y
      nlinarith
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hle
  · norm_num
  · have hlt : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by norm_num
    linarith

/-- **Counterexample H1-CE4 (Ambient vs. Constrained Subspace Norm Gap):**
The matrix `[[1, -1], [1, -1]]` has ambient `l^1` column norm `2` at `(1, 0)` yet vanishes
identically on the invariant diagonal subspace `{(a, a) : a ∈ ℝ}`. -/
theorem ambient_vs_subspace_norm_gap_refutation :
    let T : ℝ × ℝ → ℝ × ℝ := fun v => (v.1 - v.2, v.1 - v.2)
    (|(T (1, 0)).1| + |(T (1, 0)).2| = 2 * (|(1 : ℝ)| + |(0 : ℝ)|)) ∧
    (∀ a : ℝ, T (a, a) = (0, 0)) := by
  intro T
  refine ⟨by simp [T]; norm_num, fun a => by simp [T]⟩

/-- **Counterexample H1-CE5 (Non-Decaying Stokes Tail Multiplier in `W⁰ → W²`):**
For every nonzero wavevector `k` and every `nu > 0`, the weighted Stokes inverse multiplier
`wWeight 2 k / (wWeight 0 k * nu * qNormSq k)` equals `nu⁻¹` identically, independent of `|k|`. -/
theorem stokes_tail_weight_nondecay_theorem {nu : ℝ} (hnu : 0 < nu) {k : Wave} (hk : k ≠ 0) :
    wWeight 2 k / (wWeight 0 k * (nu * qNormSq k)) = nu⁻¹ := by
  rw [wWeight_two_eq_qNormSq hk]
  have hw0 : wWeight 0 k = 1 := by simp [wWeight]
  have hq : qNormSq k ≠ 0 := (qNormSq_pos_of_ne_zero hk).ne'
  rw [hw0, one_mul]
  field_simp [hnu.ne', hq]

/-! ## H2: Minkowski-Sum Convolution Support, De-Aliasing, and `O(1/K)` Linearized Tail Decay -/

/-- **Positive Theorem H2a (Exact Minkowski-Sum Support of `lerayConvOp`):**
If `u` is supported in `S` and `v` is supported in `T`, then `lerayConvOp u v` vanishes
at every wavevector `k` not of the form `k₁ + k₂` (`k₁ ∈ S, k₂ ∈ T`). -/
theorem lerayConvOp_support_subset
    (S T : Finset Wave) (u v : PhysicalWienerSpace 2)
    (hu : ∀ k, k ∉ S → ∀ j : Fin 3, toCoeff 2 u.1 k j = 0)
    (hv : ∀ l, l ∉ T → ∀ j : Fin 3, toCoeff 2 v.1 l j = 0)
    {k : Wave} (hk : ∀ k₁ ∈ S, ∀ k₂ ∈ T, k₁ + k₂ ≠ k) :
    ∀ i : Fin 3, toCoeff 0 (lerayConvOp u v).1 k i = 0 := by
  intro i
  rw [toCoeff_lerayConvOp]
  have hcb_zero : ∀ j : Fin 3, convectionBilin (toCoeff 2 u.1) (toCoeff 2 v.1) k j = 0 := by
    intro j
    unfold convectionBilin
    have hterm : ∀ l : Wave,
        (∑ r : Fin 3, toCoeff 2 u.1 (k - l) r * ((qVec l r : ℂ) * Complex.I)) *
          toCoeff 2 v.1 l j = 0 := by
      intro l
      by_cases hl : l ∈ T
      · have hkl : k - l ∉ S := fun hmem => hk (k - l) hmem l hl (sub_add_cancel k l)
        simp [hu (k - l) hkl]
      · rw [hv l hl j, mul_zero]
    simp_rw [hterm, tsum_zero]
  unfold lerayProj
  split_ifs with hk0
  · subst hk0; exact hcb_zero i
  · simp [hcb_zero]

/-- **Positive Theorem H2b (Exact 1D Degree-2 De-Aliasing Thresholds):**
1. For `M ≥ 3N + 1`, no nonzero wrap `k + m * M` of a Galerkin mode `k ∈ [-N, N]` lands in `[-2N, 2N]`.
2. For `M ≥ 4N + 1`, no nonzero wrap `k + m * M` of a convolution mode `k ∈ [-2N, 2N]` lands in `[-2N, 2N]`. -/
theorem cyclic_conv_exact_dealiasing_thresholds (N M : ℤ) (_hN : 0 ≤ N) :
    (3 * N + 1 ≤ M → ∀ k m : ℤ, -N ≤ k → k ≤ N → m ≠ 0 →
      ¬ (-2 * N ≤ k + m * M ∧ k + m * M ≤ 2 * N)) ∧
    (4 * N + 1 ≤ M → ∀ k m : ℤ, -2 * N ≤ k → k ≤ 2 * N → m ≠ 0 →
      ¬ (-2 * N ≤ k + m * M ∧ k + m * M ≤ 2 * N)) := by
  constructor
  · intro hM k m hk1 hk2 hm ⟨hw1, hw2⟩
    rcases lt_or_gt_of_ne hm with hneg | hpos
    · have hm1 : m ≤ -1 := by omega
      have : m * M ≤ -M := by nlinarith
      linarith
    · have hm1 : 1 ≤ m := by omega
      have : M ≤ m * M := by nlinarith
      linarith
  · intro hM k m hk1 hk2 hm ⟨hw1, hw2⟩
    rcases lt_or_gt_of_ne hm with hneg | hpos
    · have hm1 : m ≤ -1 := by omega
      have : m * M ≤ -M := by nlinarith
      linarith
    · have hm1 : 1 ≤ m := by omega
      have : M ≤ m * M := by nlinarith
      linarith

/-- **Counterexample H2-CE1 (Sharp Aliasing Wrap at `M = 3N` for Galerkin):**
At `M = 3N` (`N ≥ 1`), the quadratic sum mode `N + N = 2N` wraps directly onto `-N ∈ [-N, N]`. -/
theorem aliasing_galerkin_wrap_at_3N_refutation (N : ℤ) (hN : 1 ≤ N) :
    let M : ℤ := 3 * N
    (-N ≤ -N ∧ -N ≤ N) ∧ (-2 * N ≤ 2 * N ∧ 2 * N ≤ 2 * N) ∧
    (2 * N = (-N) + 1 * M) := by
  intro M
  refine ⟨⟨le_rfl, by omega⟩, ⟨by omega, le_rfl⟩, by ring⟩

/-- **Counterexample H2-CE2 (Sharp Aliasing Wrap at `M = 4N` for Full Convolution):**
At `M = 4N` (`N ≥ 1`), `+2N` wraps directly onto `-2N` inside `[-2N, 2N]`. -/
theorem aliasing_full_conv_wrap_at_4N_refutation (N : ℤ) (hN : 1 ≤ N) :
    let M : ℤ := 4 * N
    (-2 * N ≤ -2 * N ∧ -2 * N ≤ 2 * N) ∧ (-2 * N ≤ 2 * N ∧ 2 * N ≤ 2 * N) ∧
    (2 * N = (-2 * N) + 1 * M) := by
  intro M
  refine ⟨⟨le_rfl, by omega⟩, ⟨by omega, le_rfl⟩, by ring⟩

private lemma conv_double_tsum_local {α : Type*} [AddCommGroup α] {f g : α → ℝ}
    (hf_nn : ∀ k, 0 ≤ f k) (hg_nn : ∀ l, 0 ≤ g l)
    (hf : Summable f) (hg : Summable g) :
    Summable (fun k : α => ∑' l : α, f (k - l) * g l) ∧
    (∑' k : α, ∑' l : α, f (k - l) * g l) = (∑' k : α, f k) * (∑' l : α, g l) := by
  have hprod : Summable (fun p : α × α => f p.1 * g p.2) :=
    hf.mul_of_nonneg hg hf_nn hg_nn
  let eShear : α × α ≃ α × α :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun ⟨k, l⟩ => by simp
      right_inv := fun ⟨k, l⟩ => by simp }
  have hprod_shear : Summable (fun p : α × α => f (p.1 - p.2) * g p.2) :=
    hprod.comp_injective eShear.injective
  have hfib : HasSum (fun k : α => ∑' l : α, f (k - l) * g l)
      (∑' p : α × α, f (p.1 - p.2) * g p.2) :=
    hprod_shear.hasSum.prod_fiberwise (fun k => (hprod_shear.prod_factor k).hasSum)
  have hprod_eq : (∑' p : α × α, f (p.1 - p.2) * g p.2) = (∑' k : α, f k) * (∑' l : α, g l) := by
    have h1 : (∑' p : α × α, f (p.1 - p.2) * g p.2) = ∑' p : α × α, f p.1 * g p.2 :=
      eShear.tsum_eq (fun p : α × α => f p.1 * g p.2)
    have h2 : (∑' p : α × α, f p.1 * g p.2) = (∑' k : α, f k) * (∑' l : α, g l) := by
      have hfib2 : HasSum (fun k : α => ∑' l : α, f k * g l) (∑' p : α × α, f p.1 * g p.2) :=
        hprod.hasSum.prod_fiberwise (fun k => (hprod.prod_factor k).hasSum)
      rw [← hfib2.tsum_eq]
      simp_rw [tsum_mul_left, tsum_mul_right]
    exact h1.trans h2
  exact ⟨hfib.summable, hfib.tsum_eq.trans hprod_eq⟩

/-- **Sharpened `W⁰ × W¹ → W⁰` Bilinear Bound on `PhysicalWienerSpace`:**
`‖lerayConvOp u v‖ ≤ ‖wienerEmbed (0 ≤ 2) u.1‖ * ‖wienerEmbed (1 ≤ 2) v.1‖`. -/
theorem lerayConvOp_norm_le_w0_w1 (u v : PhysicalWienerSpace 2) :
    ‖lerayConvOp u v‖ ≤
      ‖wienerEmbed (by decide : 0 ≤ 2) u.1‖ * ‖wienerEmbed (by decide : 1 ≤ 2) v.1‖ := by
  have hu0_info := wienerSpace_inWiener_and_norm 0 (wienerEmbed (by decide : 0 ≤ 2) u.1)
  have hv1_info := wienerSpace_inWiener_and_norm 1 (wienerEmbed (by decide : 1 ≤ 2) v.1)
  set a : Wave → Fin 3 → ℂ := toCoeff 2 u.1
  set b : Wave → Fin 3 → ℂ := toCoeff 2 v.1
  have hu0_eq : toCoeff 0 (wienerEmbed (by decide : 0 ≤ 2) u.1) = a := by
    ext k i; exact toCoeff_wienerEmbed (by decide : 0 ≤ 2) u.1 k i
  have hv1_eq : toCoeff 1 (wienerEmbed (by decide : 1 ≤ 2) v.1) = b := by
    ext k i; exact toCoeff_wienerEmbed (by decide : 1 ≤ 2) v.1 k i
  have ha_in0 : InWiener 0 a := by rw [← hu0_eq]; exact hu0_info.1
  have hb_in1 : InWiener 1 b := by rw [← hv1_eq]; exact hv1_info.1
  have ha_s : Summable (fun k : Wave => cNorm (a k)) := by
    have hfun : (fun k : Wave => wWeight 0 k * cNorm (a k)) = fun k => cNorm (a k) := by
      ext k; simp [wWeight]
    rw [← hfun]; exact ha_in0
  have hb_s : Summable (fun l : Wave => qNorm l * cNorm (b l)) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (fun l => mul_le_mul_of_nonneg_right (qNorm_le_wWeight_one l) (Real.sqrt_nonneg _)) hb_in1
  have hconv := conv_double_tsum_local
    (fun _ => Real.sqrt_nonneg _)
    (fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    ha_s hb_s
  have hpoint : ∀ k : Wave,
      cNorm (lerayProj (convectionBilin a b) k) ≤
        ∑' l : Wave, cNorm (a (k - l)) * (qNorm l * cNorm (b l)) := fun k =>
    le_trans (cNorm_lerayProj_le_one _ k) (cNorm_convectionBilin_le ha_in0 hb_in1 k)
  have hleray_sum : Summable (fun k : Wave => cNorm (lerayProj (convectionBilin a b) k)) :=
    Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) hpoint hconv.1
  have hnorm0 : ‖lerayConvOp u v‖ = ∑' k : Wave, cNorm (lerayProj (convectionBilin a b) k) := by
    change ‖(lerayConvOp u v).1‖ = _
    rw [(wienerSpace_inWiener_and_norm 0 (lerayConvOp u v).1).2]
    refine tsum_congr fun k => ?_
    simp only [wWeight, pow_zero, one_mul]
    exact congrArg cNorm (funext (toCoeff_lerayConvOp u v k))
  have ha_eq : (∑' k : Wave, cNorm (a k)) = ‖wienerEmbed (by decide : 0 ≤ 2) u.1‖ := by
    rw [hu0_info.2, hu0_eq]
    refine tsum_congr fun k => by simp [wWeight]
  have hb_le : (∑' l : Wave, qNorm l * cNorm (b l)) ≤ ‖wienerEmbed (by decide : 1 ≤ 2) v.1‖ := by
    rw [hv1_info.2, hv1_eq]
    exact hb_s.tsum_le_tsum
      (fun l => mul_le_mul_of_nonneg_right (qNorm_le_wWeight_one l) (Real.sqrt_nonneg _)) hb_in1
  calc ‖lerayConvOp u v‖
      = ∑' k : Wave, cNorm (lerayProj (convectionBilin a b) k) := hnorm0
    _ ≤ ∑' k : Wave, ∑' l : Wave, cNorm (a (k - l)) * (qNorm l * cNorm (b l)) :=
        hleray_sum.tsum_le_tsum hpoint hconv.1
    _ = (∑' k : Wave, cNorm (a k)) * (∑' l : Wave, qNorm l * cNorm (b l)) := hconv.2
    _ ≤ ‖wienerEmbed (by decide : 0 ≤ 2) u.1‖ * ‖wienerEmbed (by decide : 1 ≤ 2) v.1‖ := by
        rw [ha_eq]
        exact mul_le_mul_of_nonneg_left hb_le (norm_nonneg _)

/-- **Positive Theorem H2c (Exact Infinite-Dimensional `O(1/K)` Linearized Convection Tail Decay):**
For EVERY viscosity `nu > 0`, EVERY base state `uBar : PhysicalWienerSpace 2`, cutoff `K ≥ 1`,
and EVERY tail perturbation `h : PhysicalWienerSpace 2` supported on `{k | K ≤ qNorm k}`,
the preconditioned linearized convection operator decays explicitly as `O(1/K)` (with the
adjoint-like term `B(h, uBar)` decaying as `O(1/K²)`):
`‖L_ν⁻¹ (B(uBar, h) + B(h, uBar))‖ ≤ nu⁻¹ * (‖uBar‖_{W⁰} / K + ‖uBar‖_{W¹} / K²) * ‖h‖_{W²}`. -/
theorem linearized_convection_tail_decay_on_physical_wiener
    {nu K : ℝ} (hnu : 0 < nu) (hK : 1 ≤ K)
    (uBar h : PhysicalWienerSpace 2)
    (htail : ∀ k : Wave, qNorm k < K → h.1.toLp k = 0) :
    ‖stokesInvOp nu hnu (lerayConvOp uBar h + lerayConvOp h uBar)‖ ≤
      nu⁻¹ * (‖wienerEmbed (by decide : 0 ≤ 2) uBar.1‖ / K +
        ‖wienerEmbed (by decide : 1 ≤ 2) uBar.1‖ / K ^ 2) * ‖h‖ := by
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hh2 := wienerSpace_inWiener_and_norm 2 h.1
  have hh0 := wienerSpace_inWiener_and_norm 0 (wienerEmbed (by decide : 0 ≤ 2) h.1)
  have hh1 := wienerSpace_inWiener_and_norm 1 (wienerEmbed (by decide : 1 ≤ 2) h.1)
  have h_coeff_zero : ∀ k : Wave, qNorm k < K → cNorm (toCoeff 2 h.1 k) = 0 := by
    intro k hk
    have h0 : toCoeff 2 h.1 k = 0 := by
      ext i; unfold toCoeff; rw [htail k hk]; simp
    rw [h0]; unfold cNorm; simp
  have hW0_le : ‖wienerEmbed (by decide : 0 ≤ 2) h.1‖ ≤ ‖h‖ / K ^ 2 := by
    rw [hh0.2, div_eq_inv_mul]
    have hnorm2 : ‖h‖ = ∑' k : Wave, wWeight 2 k * cNorm (toCoeff 2 h.1 k) := hh2.2
    rw [hnorm2, ← tsum_mul_left]
    refine hh0.1.tsum_le_tsum (fun k => ?_) (hh2.1.mul_left _)
    have hce : toCoeff 0 (wienerEmbed (by decide : 0 ≤ 2) h.1) k = toCoeff 2 h.1 k :=
      funext (toCoeff_wienerEmbed (by decide : 0 ≤ 2) h.1 k)
    rw [hce]
    by_cases hk : qNorm k < K
    · rw [h_coeff_zero k hk, mul_zero, mul_zero, mul_zero]
    · push Not at hk
      have hw0 : wWeight 0 k = 1 := by simp [wWeight]
      have hw2 : K ^ 2 ≤ wWeight 2 k := by
        unfold wWeight
        have hm : K ≤ max 1 (qNorm k) := le_trans hk (le_max_right 1 _)
        exact pow_le_pow_left₀ hK_pos.le hm 2
      rw [hw0, one_mul]
      have hinv : (1 : ℝ) ≤ (K ^ 2)⁻¹ * wWeight 2 k := by
        rw [← div_eq_inv_mul, one_le_div (by positivity)]
        exact hw2
      have hcn : 0 ≤ cNorm (toCoeff 2 h.1 k) := Real.sqrt_nonneg _
      nlinarith
  have hW1_le : ‖wienerEmbed (by decide : 1 ≤ 2) h.1‖ ≤ ‖h‖ / K := by
    rw [hh1.2, div_eq_inv_mul]
    have hnorm2 : ‖h‖ = ∑' k : Wave, wWeight 2 k * cNorm (toCoeff 2 h.1 k) := hh2.2
    rw [hnorm2, ← tsum_mul_left]
    refine hh1.1.tsum_le_tsum (fun k => ?_) (hh2.1.mul_left _)
    have hce : toCoeff 1 (wienerEmbed (by decide : 1 ≤ 2) h.1) k = toCoeff 2 h.1 k :=
      funext (toCoeff_wienerEmbed (by decide : 1 ≤ 2) h.1 k)
    rw [hce]
    by_cases hk : qNorm k < K
    · rw [h_coeff_zero k hk, mul_zero, mul_zero, mul_zero]
    · push Not at hk
      have hw12 : wWeight 1 k ≤ K⁻¹ * wWeight 2 k := by
        unfold wWeight
        have hm : K ≤ max 1 (qNorm k) := le_trans hk (le_max_right 1 _)
        have hpos : 0 < max 1 (qNorm k) := lt_of_lt_of_le hK_pos hm
        rw [pow_one, pow_two, ← div_eq_inv_mul, le_div_iff₀ hK_pos]
        nlinarith
      have hcn : 0 ≤ cNorm (toCoeff 2 h.1 k) := Real.sqrt_nonneg _
      nlinarith
  have hb1 : ‖lerayConvOp uBar h‖ ≤ (‖wienerEmbed (by decide : 0 ≤ 2) uBar.1‖ / K) * ‖h‖ := by
    calc ‖lerayConvOp uBar h‖
        ≤ ‖wienerEmbed (by decide : 0 ≤ 2) uBar.1‖ * ‖wienerEmbed (by decide : 1 ≤ 2) h.1‖ :=
          lerayConvOp_norm_le_w0_w1 uBar h
      _ ≤ ‖wienerEmbed (by decide : 0 ≤ 2) uBar.1‖ * (‖h‖ / K) :=
          mul_le_mul_of_nonneg_left hW1_le (norm_nonneg _)
      _ = (‖wienerEmbed (by decide : 0 ≤ 2) uBar.1‖ / K) * ‖h‖ := by ring
  have hb2 : ‖lerayConvOp h uBar‖ ≤ (‖wienerEmbed (by decide : 1 ≤ 2) uBar.1‖ / K ^ 2) * ‖h‖ := by
    calc ‖lerayConvOp h uBar‖
        ≤ ‖wienerEmbed (by decide : 0 ≤ 2) h.1‖ * ‖wienerEmbed (by decide : 1 ≤ 2) uBar.1‖ :=
          lerayConvOp_norm_le_w0_w1 h uBar
      _ ≤ (‖h‖ / K ^ 2) * ‖wienerEmbed (by decide : 1 ≤ 2) uBar.1‖ :=
          mul_le_mul_of_nonneg_right hW0_le (norm_nonneg _)
      _ = (‖wienerEmbed (by decide : 1 ≤ 2) uBar.1‖ / K ^ 2) * ‖h‖ := by ring
  calc ‖stokesInvOp nu hnu (lerayConvOp uBar h + lerayConvOp h uBar)‖
      ≤ nu⁻¹ * ‖lerayConvOp uBar h + lerayConvOp h uBar‖ := stokesInvOp_norm_le nu hnu _
    _ ≤ nu⁻¹ * (‖lerayConvOp uBar h‖ + ‖lerayConvOp h uBar‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hnu.le)
    _ ≤ nu⁻¹ * ((‖wienerEmbed (by decide : 0 ≤ 2) uBar.1‖ / K) * ‖h‖ +
          (‖wienerEmbed (by decide : 1 ≤ 2) uBar.1‖ / K ^ 2) * ‖h‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (inv_nonneg.mpr hnu.le)
    _ = nu⁻¹ * (‖wienerEmbed (by decide : 0 ≤ 2) uBar.1‖ / K +
          ‖wienerEmbed (by decide : 1 ≤ 2) uBar.1‖ / K ^ 2) * ‖h‖ := by ring

/-- **Corollary H2d (Arbitrarily Small Tail Defect at Any Reynolds Number):**
For any `uBar : PhysicalWienerSpace 2`, `nu > 0`, and `eps > 0`, there exists a finite cutoff
`K ≥ 1` making the tail linearized convection defect norm at most `eps`. -/
theorem linearized_convection_tail_arbitrarily_small
    {nu eps : ℝ} (hnu : 0 < nu) (heps : 0 < eps) (uBar : PhysicalWienerSpace 2) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ h : PhysicalWienerSpace 2,
      (∀ k : Wave, qNorm k < K → h.1.toLp k = 0) →
      ‖stokesInvOp nu hnu (lerayConvOp uBar h + lerayConvOp h uBar)‖ ≤ eps * ‖h‖ := by
  set M0 : ℝ := ‖wienerEmbed (by decide : 0 ≤ 2) uBar.1‖
  set M1 : ℝ := ‖wienerEmbed (by decide : 1 ≤ 2) uBar.1‖
  let K : ℝ := max 1 (nu⁻¹ * (M0 + M1) / eps + 1)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hK_ge : nu⁻¹ * (M0 + M1) / eps < K :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  refine ⟨K, hK1, fun h htail => ?_⟩
  have hdec := linearized_convection_tail_decay_on_physical_wiener hnu hK1 uBar h htail
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have hdiv : M1 / K ^ 2 ≤ M1 / K :=
    div_le_div_of_nonneg_left (norm_nonneg _) hK_pos hK2
  have hcoef : nu⁻¹ * (M0 / K + M1 / K ^ 2) ≤ eps := by
    have h1 : M0 / K + M1 / K ^ 2 ≤ (M0 + M1) / K := by
      have : M0 / K + M1 / K = (M0 + M1) / K := by ring
      linarith
    have h2 : nu⁻¹ * ((M0 + M1) / K) ≤ eps := by
      rw [← mul_div_assoc, div_le_iff₀ hK_pos]
      have h3 := (div_lt_iff₀ heps).mp hK_ge
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hnu.le)) h2
  exact hdec.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg h))

/-- High-frequency solenoidal test perturbation `h_m` supported on `±(m, 0, 0)` along `e₂`
with weighted amplitude `1/2` (so `‖h_m‖ = 1` in `PhysicalWienerSpace 2`). -/
noncomputable def highFreqPertRaw (m : ℕ) (k : Wave) : Vec3 :=
  if k = ![(m : ℤ), 0, 0] ∨ k = -![(m : ℤ), 0, 0] then
    WithLp.toLp 2 ![0, ((1 / 2 : ℝ) : ℂ), 0]
  else 0

private lemma highFreqPert_memℓp (m : ℕ) : Memℓp (highFreqPertRaw m) 1 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one]
  refine summable_of_ne_finset_zero
    (s := ({![(m : ℤ), 0, 0], -![(m : ℤ), 0, 0]} : Finset Wave)) fun k hk => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  unfold highFreqPertRaw
  rw [if_neg (not_or.mpr hk), norm_zero]

noncomputable def highFreqPert (m : ℕ) (hm : 1 ≤ m) : PhysicalWienerSpace 2 :=
  let raw : WienerSpace 2 := ⟨⟨highFreqPertRaw m, highFreqPert_memℓp m⟩⟩
  have hmem : raw ∈ physicalSubmodule 2 := by
    refine ⟨?_, ?_, ?_⟩
    · intro k i
      unfold toCoeff raw
      have hw_neg : wWeight 2 (-k) = wWeight 2 k := by
        unfold wWeight qNorm; rw [qNormSq_neg]
      rw [hw_neg, star_mul', Complex.star_def, Complex.conj_ofReal]
      congr 1
      change highFreqPertRaw m (-k) i = (starRingEnd ℂ) (highFreqPertRaw m k i)
      unfold highFreqPertRaw
      have hsym : (-k = ![(m : ℤ), 0, 0] ∨ -k = -![(m : ℤ), 0, 0]) ↔
          (k = ![(m : ℤ), 0, 0] ∨ k = -![(m : ℤ), 0, 0]) := by
        constructor <;> rintro (h | h)
        · right; exact neg_eq_iff_eq_neg.mp h
        · left; exact neg_injective h
        · right; rw [h]
        · left; rw [h, neg_neg]
      rw [if_congr hsym rfl rfl]
      split_ifs
      · fin_cases i <;> simp [map_ofNat]
      · simp
    · intro k
      unfold toCoeff raw
      have hpull : (∑ j : Fin 3, (qVec k j : ℂ) * ((((wWeight 2 k)⁻¹ : ℝ) : ℂ) * highFreqPertRaw m k j)) =
          (((wWeight 2 k)⁻¹ : ℝ) : ℂ) * ∑ j : Fin 3, (qVec k j : ℂ) * highFreqPertRaw m k j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hpull]
      suffices h0 : (∑ j : Fin 3, (qVec k j : ℂ) * highFreqPertRaw m k j) = 0 by rw [h0, mul_zero]
      unfold highFreqPertRaw
      split_ifs with h1
      · rcases h1 with rfl | rfl <;> simp [Fin.sum_univ_three, qVec]
      · simp
    · intro i
      unfold toCoeff raw
      have hne1 : (0 : Wave) ≠ ![(m : ℤ), 0, 0] := by
        intro h; have := congrFun h 0; simp at this; omega
      have hne2 : (0 : Wave) ≠ -![(m : ℤ), 0, 0] := by
        intro h; have := congrFun h 0; simp at this; omega
      change (((wWeight 2 0)⁻¹ : ℝ) : ℂ) * highFreqPertRaw m 0 i = 0
      unfold highFreqPertRaw
      rw [if_neg (not_or.mpr ⟨hne1, hne2⟩)]; simp
  ⟨raw, hmem⟩

/-- **Counterexample H2-CE3 (Sharp `Θ(1/m)` Lower Bound for the Full Linearized Operator,
Refuting `O(1/m²)` Tail Decay):**
For every `m ≥ 1` and `nu > 0`, the solenoidal high-frequency perturbation `h_m` on `±(m, 0, 0)`
satisfies `‖h_m‖ = 1`, `lerayConvOp (highFreqPert m hm) twoModeBaseState = 0` identically,
and `‖L_ν⁻¹ (B(twoModeBaseState, h_m) + B(h_m, twoModeBaseState))‖ ≥ (1 / (256 * π³ * nu)) / m`,
refuting any `O(1/m²)` tail-decay claim for the full linearized 3D Navier-Stokes convection. -/
theorem linearized_convection_no_inverse_square_decay_refutation
    {nu : ℝ} (hnu : 0 < nu) (m : ℕ) (hm : 1 ≤ m) :
    ‖highFreqPert m hm‖ = 1 ∧
    lerayConvOp (highFreqPert m hm) twoModeBaseState = 0 ∧
    (1 / (256 * Real.pi ^ 3 * nu)) / (m : ℝ) ≤
      ‖stokesInvOp nu hnu
        (lerayConvOp twoModeBaseState (highFreqPert m hm) +
         lerayConvOp (highFreqPert m hm) twoModeBaseState)‖ := by
  have hsecond_zero : lerayConvOp (highFreqPert m hm) twoModeBaseState = 0 := by
    apply Subtype.ext
    apply wienerSpace_ext_toCoeff
    intro k i
    change toCoeff 0 (lerayConvOp (highFreqPert m hm) twoModeBaseState).1 k i = toCoeff 0 0 k i
    rw [toCoeff_lerayConvOp, toCoeff_zero]
    have hcb0 : ∀ j : Fin 3,
        convectionBilin (toCoeff 2 (highFreqPert m hm).1) (toCoeff 2 twoModeBaseState.1) k j = 0 := by
      intro j
      unfold convectionBilin
      have hterm : ∀ l : Wave,
          (∑ r : Fin 3, toCoeff 2 (highFreqPert m hm).1 (k - l) r * ((qVec l r : ℂ) * Complex.I)) *
            toCoeff 2 twoModeBaseState.1 l j = 0 := by
        intro l
        by_cases hl : l ∈ ({k1Wave, -k1Wave, k2Wave, -k2Wave} : Finset Wave)
        · have hq1 : qVec l 1 = 0 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl | rfl | rfl <;> simp [qVec, k1Wave, k2Wave]
          have hsum0 : (∑ r : Fin 3,
              toCoeff 2 (highFreqPert m hm).1 (k - l) r * ((qVec l r : ℂ) * Complex.I)) = 0 := by
            rw [Fin.sum_univ_three]
            have h0 : toCoeff 2 (highFreqPert m hm).1 (k - l) 0 = 0 := by
              change (((wWeight 2 (k - l))⁻¹ : ℝ) : ℂ) * highFreqPertRaw m (k - l) 0 = 0
              unfold highFreqPertRaw; split_ifs <;> simp
            have h2 : toCoeff 2 (highFreqPert m hm).1 (k - l) 2 = 0 := by
              change (((wWeight 2 (k - l))⁻¹ : ℝ) : ℂ) * highFreqPertRaw m (k - l) 2 = 0
              unfold highFreqPertRaw; split_ifs <;> simp
            rw [h0, h2, hq1]; simp
          rw [hsum0, zero_mul]
        · have hu0 : toCoeff 2 twoModeBaseState.1 l j = 0 := by
            unfold toCoeff twoModeBaseState
            change (((wWeight 2 l)⁻¹ : ℝ) : ℂ) * twoModeRawFun l j = 0
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
            rcases hl with ⟨h1, h2, h3, h4⟩
            unfold twoModeRawFun
            rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg (not_or.mpr ⟨h3, h4⟩)]; simp
          rw [hu0, mul_zero]
      simp_rw [hterm, tsum_zero]
    unfold lerayProj
    split_ifs with hk0
    · subst hk0; exact hcb0 i
    · simp [hcb0]
  set km : Wave := ![(m : ℤ), 0, 0]
  have hkm_ne : km ≠ -km := by
    intro h; have := congrFun h 0; simp [km] at this; omega
  have hnorm_hm : ‖highFreqPert m hm‖ = 1 := by
    change ‖(highFreqPert m hm).1.toLp‖ = 1
    rw [lp.norm_eq_tsum_rpow (by norm_num)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
    change (∑' k : Wave, ‖highFreqPertRaw m k‖) = 1
    rw [tsum_eq_sum (s := ({km, -km} : Finset Wave)) fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      unfold highFreqPertRaw; rw [if_neg (not_or.mpr hk), norm_zero]]
    rw [Finset.sum_insert (by simp [hkm_ne]), Finset.sum_singleton]
    have hnorm_half : ‖(WithLp.toLp 2 ![0, ((1 / 2 : ℝ) : ℂ), 0] : Vec3)‖ = 1 / 2 := by
      rw [vec3_norm_eq_cNorm]; unfold cNorm
      simp [Fin.sum_univ_three]
    have h1 : ‖highFreqPertRaw m km‖ = 1 / 2 := by
      unfold highFreqPertRaw; rw [if_pos (Or.inl rfl)]; exact hnorm_half
    have h2 : ‖highFreqPertRaw m (-km)‖ = 1 / 2 := by
      unfold highFreqPertRaw; rw [if_pos (Or.inr rfl)]; exact hnorm_half
    rw [h1, h2]; norm_num
  refine ⟨hnorm_hm, hsecond_zero, ?_⟩
  rw [hsecond_zero, add_zero]
  -- Lower bound the `l^1` norm of `stokesInvOp nu hnu (lerayConvOp twoModeBaseState h_m)`
  -- by its single `(k1Wave + km, component 1)` mode!
  set kSum : Wave := k1Wave + km
  have hst_norm :
      ‖stokesInvOp nu hnu (lerayConvOp twoModeBaseState (highFreqPert m hm))‖ =
        nu⁻¹ * ‖lerayConvOp twoModeBaseState (highFreqPert m hm)‖ := by
    change ‖(⟨nu⁻¹ • (lerayConvOp twoModeBaseState (highFreqPert m hm)).1.toLp⟩ : WienerSpace 2)‖ =
      nu⁻¹ * ‖(lerayConvOp twoModeBaseState (highFreqPert m hm)).1‖
    rw [wienerSpace_norm_eq, wienerSpace_norm_eq, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnu)]
  rw [hst_norm]
  have hmode_le :
      ‖toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 kSum 1‖ ≤
        ‖lerayConvOp twoModeBaseState (highFreqPert m hm)‖ := by
    have hinfo := wienerSpace_inWiener_and_norm 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1
    have hle_tsum :
        wWeight 0 kSum * cNorm (toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 kSum) ≤
          ‖lerayConvOp twoModeBaseState (highFreqPert m hm)‖ := by
      change _ ≤ ‖(lerayConvOp twoModeBaseState (highFreqPert m hm)).1‖
      rw [hinfo.2]
      exact hinfo.1.le_tsum kSum fun _ _ => mul_nonneg (wWeight_pos 0 _).le (Real.sqrt_nonneg _)
    have hw0 : wWeight 0 kSum = 1 := by simp [wWeight]
    rw [hw0, one_mul] at hle_tsum
    have hcomp :
        ‖toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 kSum 1‖ ≤
          cNorm (toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 kSum) := by
      unfold cNorm
      have hsq : ‖toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 kSum 1‖ ^ 2 ≤
          ∑ j : Fin 3, Complex.normSq (toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 kSum j) := by
        rw [← Complex.normSq_eq_norm_sq]
        exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ 1)
      calc ‖toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 kSum 1‖
          = Real.sqrt (‖toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 kSum 1‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt hsq
    exact hcomp.trans hle_tsum
  -- Compute `toCoeff 0 (lerayConvOp twoModeBaseState h_m) kSum 1` explicitly.
  have hkSum_ne : kSum ≠ 0 := by
    intro h; have := congrFun h 2; simp [kSum, k1Wave, km] at this
  have hq1 : qVec kSum 1 = 0 := by simp [qVec, kSum, k1Wave, km]
  have hleray_eq :
      toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 kSum 1 =
        convectionBilin (toCoeff 2 twoModeBaseState.1) (toCoeff 2 (highFreqPert m hm).1) kSum 1 := by
    rw [toCoeff_lerayConvOp]
    unfold lerayProj
    rw [if_neg hkSum_ne, hq1]; simp
  have honly : ∀ l : Wave, l ≠ km →
      (∑ j : Fin 3, toCoeff 2 twoModeBaseState.1 (kSum - l) j * ((qVec l j : ℂ) * Complex.I)) *
        toCoeff 2 (highFreqPert m hm).1 l 1 = 0 := by
    intro l hl
    by_cases hlm : l = -km
    · subst hlm
      have hdiff_notin : kSum - -km ∉ ({k1Wave, -k1Wave, k2Wave, -k2Wave} : Finset Wave) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
        · have := congrFun h 0; simp [kSum, k1Wave, km] at this; omega
        · have := congrFun h 0; simp [kSum, k1Wave, km] at this; omega
        · have := congrFun h 0; simp [kSum, k1Wave, k2Wave, km] at this; omega
        · have := congrFun h 0; simp [kSum, k1Wave, k2Wave, km] at this; omega
      have hzero_c : ∀ j : Fin 3, toCoeff 2 twoModeBaseState.1 (kSum - -km) j = 0 := fun j => by
        unfold toCoeff twoModeBaseState
        change (((wWeight 2 (kSum - -km))⁻¹ : ℝ) : ℂ) * twoModeRawFun (kSum - -km) j = 0
        have hsupp : twoModeRawFun (kSum - -km) = 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdiff_notin
          rcases hdiff_notin with ⟨h1, h2, h3, h4⟩
          unfold twoModeRawFun
          rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg (not_or.mpr ⟨h3, h4⟩)]
        rw [hsupp]; simp
      simp_rw [hzero_c, zero_mul, Finset.sum_const_zero, zero_mul]
    · have hl0 : toCoeff 2 (highFreqPert m hm).1 l 1 = 0 := by
        unfold toCoeff highFreqPert
        change (((wWeight 2 l)⁻¹ : ℝ) : ℂ) * highFreqPertRaw m l 1 = 0
        unfold highFreqPertRaw
        rw [if_neg (not_or.mpr ⟨hl, hlm⟩)]; simp
      rw [hl0, mul_zero]
  have hcb_val :
      convectionBilin (toCoeff 2 twoModeBaseState.1) (toCoeff 2 (highFreqPert m hm).1) kSum 1 =
        (((wWeight 2 k1Wave)⁻¹ : ℝ) : ℂ) * ((1 / 32 : ℝ) : ℂ) *
          (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) *
          ((((wWeight 2 km)⁻¹ : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) := by
    unfold convectionBilin
    rw [tsum_eq_single km honly]
    have hsub : kSum - km = k1Wave := by dsimp only [kSum]; abel
    rw [hsub]
    have ha1 : ∀ j : Fin 3, toCoeff 2 twoModeBaseState.1 k1Wave j =
        if j = 0 then (((wWeight 2 k1Wave)⁻¹ : ℝ) : ℂ) * ((1 / 32 : ℝ) : ℂ) else 0 := by
      intro j
      unfold toCoeff twoModeBaseState
      change (((wWeight 2 k1Wave)⁻¹ : ℝ) : ℂ) * twoModeRawFun k1Wave j = _
      unfold twoModeRawFun; rw [if_pos (Or.inl rfl)]
      fin_cases j <;> simp
    have hb2 : toCoeff 2 (highFreqPert m hm).1 km 1 =
        (((wWeight 2 km)⁻¹ : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) := by
      unfold toCoeff highFreqPert
      change (((wWeight 2 km)⁻¹ : ℝ) : ℂ) * highFreqPertRaw m km 1 = _
      unfold highFreqPertRaw; rw [if_pos (Or.inl rfl)]; rfl
    simp only [Fin.sum_univ_three, ha1, hb2, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      zero_mul, add_zero]
    have hqm : qVec km 0 = 2 * Real.pi * (m : ℝ) := by simp [qVec, km]
    rw [hqm]
  have hw_k1 : wWeight 2 k1Wave = 4 * Real.pi ^ 2 := by
    have hk1_ne : k1Wave ≠ 0 := by intro h; have := congrFun h 2; simp [k1Wave] at this
    rw [wWeight_two_eq_qNormSq hk1_ne]
    unfold qNormSq qVec
    simp [Fin.sum_univ_three, k1Wave]; ring
  have hw_km : wWeight 2 km = 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 := by
    have hkm0 : km ≠ 0 := by intro h; have := congrFun h 0; simp [km] at this; omega
    rw [wWeight_two_eq_qNormSq hkm0]
    unfold qNormSq qVec
    simp [Fin.sum_univ_three, km]; ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hnorm_val :
      ‖toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 kSum 1‖ =
        (1 / (512 * Real.pi ^ 3)) / (m : ℝ) := by
    rw [hleray_eq, hcb_val]
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    rw [hw_k1, hw_km,
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 4 * Real.pi ^ 2)),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32),
      abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hpi_pos,
      abs_of_pos hm_pos,
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 4 * Real.pi ^ 2 * (m : ℝ) ^ 2)),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    field_simp [hpi_pos.ne', hm_pos.ne']
    ring
  have hle_exact : (1 / (512 * Real.pi ^ 3 * nu)) / (m : ℝ) ≤
      nu⁻¹ * ‖lerayConvOp twoModeBaseState (highFreqPert m hm)‖ := by
    calc (1 / (512 * Real.pi ^ 3 * nu)) / (m : ℝ)
        = nu⁻¹ * ((1 / (512 * Real.pi ^ 3)) / (m : ℝ)) := by
            field_simp [hnu.ne', hpi_pos.ne', hm_pos.ne']
      _ = nu⁻¹ * ‖toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 kSum 1‖ := by
            rw [hnorm_val]
      _ ≤ nu⁻¹ * ‖lerayConvOp twoModeBaseState (highFreqPert m hm)‖ :=
            mul_le_mul_of_nonneg_left hmode_le (inv_nonneg.mpr hnu.le)
  -- Wait: note `1 / (512 * π³ * nu)` is exact; also show `256` fails if we only use one mode,
  -- Wait: use BOTH `+kSum` and `-kSum` (`kSum ≠ -kSum` with equal norm!) to get `2 / 512 = 1 / 256`!
  have hneg_eq :
      ‖toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 (-kSum) 1‖ =
        ‖toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 kSum 1‖ := by
    rw [(lerayConvOp twoModeBaseState (highFreqPert m hm)).2.1 kSum 1, Complex.star_def,
      Complex.norm_conj]
  have hpair_le :
      2 * ‖toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 kSum 1‖ ≤
        ‖lerayConvOp twoModeBaseState (highFreqPert m hm)‖ := by
    have hinfo := wienerSpace_inWiener_and_norm 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1
    have hne_neg : kSum ≠ -kSum := by
      intro h; have := congrFun h 2; simp [kSum, k1Wave, km] at this
    have hsum2 :
        (∑ k ∈ ({kSum, -kSum} : Finset Wave),
          wWeight 0 k * cNorm (toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 k)) ≤
        ‖lerayConvOp twoModeBaseState (highFreqPert m hm)‖ := by
      change _ ≤ ‖(lerayConvOp twoModeBaseState (highFreqPert m hm)).1‖
      rw [hinfo.2]
      exact hinfo.1.sum_le_tsum _ fun _ _ => mul_nonneg (wWeight_pos 0 _).le (Real.sqrt_nonneg _)
    rw [Finset.sum_insert (by simp [hne_neg]), Finset.sum_singleton] at hsum2
    have hcomp_k : ∀ q : Wave,
        ‖toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 q 1‖ ≤
          wWeight 0 q * cNorm (toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 q) := by
      intro q
      have hw0 : wWeight 0 q = 1 := by simp [wWeight]
      rw [hw0, one_mul]
      unfold cNorm
      have hsq : ‖toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 q 1‖ ^ 2 ≤
          ∑ j : Fin 3, Complex.normSq (toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 q j) := by
        rw [← Complex.normSq_eq_norm_sq]
        exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ 1)
      calc ‖toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 q 1‖
          = Real.sqrt (‖toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 q 1‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt hsq
    have h1 := hcomp_k kSum
    have h2 := hcomp_k (-kSum)
    rw [hneg_eq] at h2
    linarith
  calc (1 / (256 * Real.pi ^ 3 * nu)) / (m : ℝ)
      = nu⁻¹ * (2 * ((1 / (512 * Real.pi ^ 3)) / (m : ℝ))) := by
          field_simp [hnu.ne', hpi_pos.ne', hm_pos.ne']; ring
    _ = nu⁻¹ * (2 * ‖toCoeff 0 (lerayConvOp twoModeBaseState (highFreqPert m hm)).1 kSum 1‖) := by
          rw [hnorm_val]
    _ ≤ nu⁻¹ * ‖lerayConvOp twoModeBaseState (highFreqPert m hm)‖ :=
          mul_le_mul_of_nonneg_left hpair_le (inv_nonneg.mpr hnu.le)

/-! ## H3: Sharp Fixed-Grid, Method, Radius-Sign, and Nontriviality Obstructions -/

/-- **Counterexample H3-CE1 (Universal Fixed-Grid Upward-Rounding Incompleteness):**
For ANY grid cap `G_max : ℕ` (including `64` and the Rust ABI cap `128`), the real tuple
`(0, 1 - 2^{-(G_max + 1)}, 0, 1)` satisfies `RadiiArithmetic` with positive margins, yet
NO upward-rounded dyadic tuple at any `G ≤ G_max` satisfies `RadiiRatPredicate`. -/
theorem fixed_grid_z1_incompleteness_refutation (G_max : ℕ) :
    let z1 : ℝ := 1 - ((2 : ℝ) ^ (G_max + 1))⁻¹
    RadiiArithmetic ⟨0, z1, 0, 1⟩ ∧
    ∀ (y z1Hat z2 r G : ℕ), G ≤ G_max →
      z1 ≤ (z1Hat : ℝ) / (2 : ℝ) ^ G →
      ¬ RadiiRatPredicate (decodeRadiiNat y z1Hat z2 r G) := by
  intro z1
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (G_max + 1) := by positivity
  have hpow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (G_max + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (G_max + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  have hinv_le : ((2 : ℝ) ^ (G_max + 1))⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hpow_ge2
  have hinv_pos : (0 : ℝ) < ((2 : ℝ) ^ (G_max + 1))⁻¹ := inv_pos.mpr hpow_pos
  refine ⟨⟨le_rfl, by dsimp only [z1]; linarith, le_rfl, zero_lt_one,
      by dsimp only [z1]; linarith, by dsimp only [z1]; linarith⟩, ?_⟩
  intro y z1Hat z2 r G hG hdom hpred
  have h2G_pos : (0 : ℝ) < (2 : ℝ) ^ G := by positivity
  have hmul : z1 * (2 : ℝ) ^ G ≤ (z1Hat : ℝ) := (le_div_iff₀ h2G_pos).mp hdom
  have hstep : (2 : ℝ) ^ G - 1 / 2 ≤ z1 * (2 : ℝ) ^ G := by
    dsimp only [z1]
    have hpow_le : (2 : ℝ) ^ G / (2 : ℝ) ^ (G_max + 1) ≤ 1 / 2 := by
      have hle : (2 : ℝ) ^ (G + 1) ≤ (2 : ℝ) ^ (G_max + 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_right hG 1)
      rw [div_le_div_iff₀ hpow_pos (by norm_num : (0 : ℝ) < 2)]
      have hpow1 : (2 : ℝ) ^ G * 2 = (2 : ℝ) ^ (G + 1) := by rw [pow_succ]
      linarith
    have hrew : (1 - ((2 : ℝ) ^ (G_max + 1))⁻¹) * (2 : ℝ) ^ G =
        (2 : ℝ) ^ G - (2 : ℝ) ^ G / (2 : ℝ) ^ (G_max + 1) := by ring
    linarith
  have hgt_pred : ((2 ^ G : ℕ) : ℝ) - 1 < (z1Hat : ℝ) := by
    push_cast; linarith
  have hge_nat : 2 ^ G ≤ z1Hat := by
    by_contra hlt
    push Not at hlt
    have hle_pred : z1Hat + 1 ≤ 2 ^ G := hlt
    have hreal : (z1Hat : ℝ) + 1 ≤ ((2 ^ G : ℕ) : ℝ) := by exact_mod_cast hle_pred
    linarith
  have hcon := hpred.contraction
  have hZ1_ge1 : (1 : ℚ) ≤ (decodeRadiiNat y z1Hat z2 r G).Z1 := by
    unfold decodeRadiiNat
    rw [one_le_div (by positivity)]
    exact_mod_cast hge_nat
  have hZ2r_nn : 0 ≤ 2 * (decodeRadiiNat y z1Hat z2 r G).Z2 * (decodeRadiiNat y z1Hat z2 r G).r :=
    mul_nonneg (mul_nonneg (by norm_num) hpred.Z2_nonneg) hpred.r_pos.le
  linarith

/-- **Counterexample H3-CE2 (Subgrid Feasible-Radius Collapse for Arbitrary `G_max`):**
At `y = 1/4 - 2^{-(2 G_max + 2)}, z1 = 0, z2 = 1`, the exact real witness
`r = 1/2 - 2^{-(G_max + 2)}` satisfies `RadiiArithmetic`, yet any upward rounding `yHat / 2^G ≥ y`
with `G ≤ G_max` forces `yHat / 2^G ≥ 1/4`, for which NO real `r > 0` satisfies both
`yHat / 2^G + r² ≤ r` and `2 r < 1`. -/
theorem subgrid_feasible_radius_collapse_refutation (G_max : ℕ) (hG2 : 2 ≤ G_max) :
    let y : ℝ := 1 / 4 - ((2 : ℝ) ^ (2 * G_max + 2))⁻¹
    let r : ℝ := 1 / 2 - ((2 : ℝ) ^ (G_max + 2))⁻¹
    RadiiArithmetic ⟨y, 0, 1, r⟩ ∧
    ∀ (yHat G : ℕ), G ≤ G_max →
      y ≤ (yHat : ℝ) / (2 : ℝ) ^ G →
      (1 / 4 : ℝ) ≤ (yHat : ℝ) / (2 : ℝ) ^ G ∧
      ∀ rReal : ℝ, ¬ ((yHat : ℝ) / (2 : ℝ) ^ G + rReal ^ 2 ≤ rReal ∧ 2 * rReal < 1) := by
  intro y r
  have hpow1_pos : (0 : ℝ) < (2 : ℝ) ^ (G_max + 2) := by positivity
  have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * G_max + 2) := by positivity
  have hpow1_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (G_max + 2) := by
    have : 2 ^ 2 ≤ 2 ^ (G_max + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  have hinv1_le : ((2 : ℝ) ^ (G_max + 2))⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hpow1_ge4
  have hinv1_sq : (((2 : ℝ) ^ (G_max + 2))⁻¹) ^ 2 = ((2 : ℝ) ^ (2 * G_max + 4))⁻¹ := by
    rw [inv_pow, ← pow_mul]; congr 2; omega
  have hinv2_ge : ((2 : ℝ) ^ (2 * G_max + 4))⁻¹ ≤ ((2 : ℝ) ^ (2 * G_max + 2))⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div]
    refine one_div_le_one_div_of_le hpow2_pos ?_
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 * G_max + 2 ≤ 2 * G_max + 4)
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hy_nn : 0 ≤ y := by
    dsimp only [y]
    have : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * G_max + 2) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 2 * G_max + 2)
    have : ((2 : ℝ) ^ (2 * G_max + 2))⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) this
    linarith
  have hself : y + 0 * r + 1 * r ^ 2 ≤ r := by
    have hdiff : y + 0 * r + 1 * r ^ 2 - r =
        (((2 : ℝ) ^ (G_max + 2))⁻¹) ^ 2 - ((2 : ℝ) ^ (2 * G_max + 2))⁻¹ := by
      dsimp only [y, r]; ring
    rw [hinv1_sq] at hdiff
    linarith
  have hcon : (0 : ℝ) + 2 * 1 * r < 1 := by
    dsimp only [r]
    have hinv_pos : 0 < ((2 : ℝ) ^ (G_max + 2))⁻¹ := inv_pos.mpr hpow1_pos
    linarith
  refine ⟨⟨hy_nn, le_rfl, zero_le_one, hr_pos, hself, hcon⟩, ?_⟩
  intro yHat G hG hdom
  have h2G_pos : (0 : ℝ) < (2 : ℝ) ^ G := by positivity
  have hge_quarter : (1 / 4 : ℝ) ≤ (yHat : ℝ) / (2 : ℝ) ^ G := by
    by_cases hG0 : G = 0
    · subst hG0
      simp only [pow_zero, div_one] at hdom ⊢
      have hy_pos : 0 < y := by
        dsimp only [y]
        have : (8 : ℝ) ≤ (2 : ℝ) ^ (2 * G_max + 2) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ 2 * G_max + 2)
        have : ((2 : ℝ) ^ (2 * G_max + 2))⁻¹ ≤ 1 / 8 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) this
        linarith
      have hyHat_pos : 1 ≤ yHat := by
        by_contra h0; have : yHat = 0 := by omega
        subst this; simp at hdom; linarith
      have : (1 : ℝ) ≤ (yHat : ℝ) := by exact_mod_cast hyHat_pos
      linarith
    · by_cases hG1 : G = 1
      · subst hG1
        simp only [pow_one] at hdom ⊢
        have hy_pos : 0 < y := by
          dsimp only [y]
          have : (8 : ℝ) ≤ (2 : ℝ) ^ (2 * G_max + 2) := by
            exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ 2 * G_max + 2)
          have : ((2 : ℝ) ^ (2 * G_max + 2))⁻¹ ≤ 1 / 8 := by
            rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) this
          linarith
        have hyHat_pos : 1 ≤ yHat := by
          by_contra h0; have : yHat = 0 := by omega
          subst this; simp at hdom; linarith
        have : (1 : ℝ) ≤ (yHat : ℝ) := by exact_mod_cast hyHat_pos
        linarith
      · have hG_ge2 : 2 ≤ G := by omega
        have hmul : y * (2 : ℝ) ^ G ≤ (yHat : ℝ) := (le_div_iff₀ h2G_pos).mp hdom
        have hq_nat : (2 : ℝ) ^ G / 4 = ((2 ^ (G - 2) : ℕ) : ℝ) := by
          have hsplit : 2 ^ G = 4 * 2 ^ (G - 2) := by
            have : G = 2 + (G - 2) := by omega
            conv_lhs => rw [this, pow_add]
            norm_num
          have hcast : ((2 ^ G : ℕ) : ℝ) = 4 * ((2 ^ (G - 2) : ℕ) : ℝ) := by exact_mod_cast hsplit
          have hpow_cast : ((2 ^ G : ℕ) : ℝ) = (2 : ℝ) ^ G := by push_cast; rfl
          linarith
        have herr_lt1 : (2 : ℝ) ^ G / (2 : ℝ) ^ (2 * G_max + 2) < 1 := by
          rw [div_lt_one hpow2_pos]
          exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : G < 2 * G_max + 2)
        have hrew : y * (2 : ℝ) ^ G =
            ((2 ^ (G - 2) : ℕ) : ℝ) - (2 : ℝ) ^ G / (2 : ℝ) ^ (2 * G_max + 2) := by
          dsimp only [y]; rw [← hq_nat]; ring
        have hgt_pred : ((2 ^ (G - 2) : ℕ) : ℝ) - 1 < (yHat : ℝ) := by linarith
        have hge_nat : 2 ^ (G - 2) ≤ yHat := by
          by_contra hlt
          push Not at hlt
          have hle_pred : yHat + 1 ≤ 2 ^ (G - 2) := hlt
          have hreal : (yHat : ℝ) + 1 ≤ ((2 ^ (G - 2) : ℕ) : ℝ) := by exact_mod_cast hle_pred
          linarith
        have hge_real : ((2 ^ (G - 2) : ℕ) : ℝ) ≤ (yHat : ℝ) := by exact_mod_cast hge_nat
        rw [← hq_nat] at hge_real
        rw [le_div_iff₀ h2G_pos]
        linarith
  refine ⟨hge_quarter, ?_⟩
  intro rReal ⟨hball, hcon⟩
  have hsq : (rReal - 1 / 2) ^ 2 ≥ 0 := sq_nonneg _
  nlinarith

/-- **Counterexample H3-CE3 (Method Incompleteness for Unique Zeroes: `F(x) = x³`):**
`F(x) = x³` has a unique real zero (`x = 0`), yet at `uBar = 0` its derivative vanishes so
`|1 - a * F'(0)| = 1` for EVERY scalar preconditioner `a : ℝ`; no `(Z1, Z2)` with
`Z1 + 2 Z2 r < 1` can ever bound the linear defect. -/
theorem cubic_unique_zero_radii_incompleteness_refutation :
    (∃! x : ℝ, x ^ 3 = 0) ∧
    ∀ (a Z1 Z2 r : ℝ), 0 ≤ Z2 → 0 < r →
      |1 - a * (3 * (0 : ℝ) ^ 2)| ≤ Z1 → ¬ (Z1 + 2 * Z2 * r < 1) := by
  refine ⟨⟨0, by norm_num, fun x hx => by
    have : x * (x * x) = 0 := by simpa [pow_succ, pow_zero] using hx
    rcases mul_eq_zero.mp this with rfl | h2
    · rfl
    · exact (mul_eq_zero.mp h2).elim id id⟩, ?_⟩
  intro a Z1 Z2 r hZ2 hr hZ1 hcon
  simp only [sq, mul_zero, sub_zero, abs_one] at hZ1
  nlinarith

/-- **Counterexample H3-CE4 (Omitting `0 < r` Alone Permits Vacuous Closed Balls):**
Even with all three nonnegativity guards `0 ≤ Y`, `0 ≤ Z1`, `0 ≤ Z2` intact, omitting `0 < r`
allows `(Y, Z1, Z2, r) = (0, 2, 1, -1)` to satisfy both radii inequalities while
`Metric.closedBall (0 : ℝ) (-1) = ∅`. -/
theorem dropped_radius_positivity_vacuous_ball_refutation :
    let Y : ℝ := 0
    let Z1 : ℝ := 2
    let Z2 : ℝ := 1
    let r : ℝ := -1
    (0 ≤ Y ∧ 0 ≤ Z1 ∧ 0 ≤ Z2) ∧
    (Y + Z1 * r + Z2 * r ^ 2 ≤ r) ∧ (Z1 + 2 * Z2 * r < 1) ∧
    Metric.closedBall (0 : ℝ) r = ∅ := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  ext x
  simp only [Metric.mem_closedBall, Set.mem_empty_iff_false, iff_false, not_le]
  have hnn : 0 ≤ dist x (0 : ℝ) := dist_nonneg
  linarith

/-- **Counterexample H3-CE5 (Nonzero Center Alone Does Not Exclude the Zero Solution):**
With `uBar = twoModeBaseState` (`‖uBar‖ = 1/8 ≠ 0`), `f = 0`, and radius `r = 1/4 > 1/8`,
the trivial solution `0` lies inside `Metric.closedBall twoModeBaseState (1/4)` and solves
the unforced equation. -/
theorem nonzero_center_without_radius_exclusion_refutation :
    twoModeBaseState ≠ 0 ∧
    (0 : PhysicalWienerSpace 2) ∈ Metric.closedBall twoModeBaseState (1 / 4 : ℝ) ∧
    stokesOp 1 zero_lt_one (0 : PhysicalWienerSpace 2) + lerayConvOp 0 0 = 0 := by
  refine ⟨?_, ?_, by simp⟩
  · intro h0
    have hn := twoModeBaseState_norm
    rw [h0, norm_zero] at hn
    norm_num at hn
  · simp only [Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg, twoModeBaseState_norm]
    norm_num

/-! ## H4: AND/OR Obligation-Graph Least-Fixed-Point Closure & Anti-Evasion Laws -/

/-- One reduction rule in an AND/OR obligation graph: proving every premise in `reqs`
discharges `concl`. -/
structure ObligationRule (α : Type*) where
  concl : α
  reqs : List α

/-- Inductive least-fixed-point discharge closure seeded by `base` obligations and `rules`. -/
inductive Discharged {α : Type*} (rules : List (ObligationRule α)) (base : α → Prop) : α → Prop
  | of_base {a : α} (h : base a) : Discharged rules base a
  | of_rule {r : ObligationRule α} (hr : r ∈ rules)
      (hreqs : ∀ p ∈ r.reqs, Discharged rules base p) : Discharged rules base r.concl

/-- **Positive Theorem H4a (Soundness of Least-Fixed-Point Discharge):**
If every base obligation holds and every rule is semantically valid, then every `Discharged`
obligation holds. -/
theorem discharged_sound {α : Type*} {rules : List (ObligationRule α)}
    {base holds : α → Prop}
    (hbase : ∀ a, base a → holds a)
    (hrules : ∀ r ∈ rules, (∀ p ∈ r.reqs, holds p) → holds r.concl)
    {goal : α} (hd : Discharged rules base goal) : holds goal := by
  induction hd with
  | of_base h => exact hbase _ h
  | of_rule hr _ ih => exact hrules _ hr ih

/-- **Positive Theorem H4b (Premise Bundling Rewriting Preserves Discharge Exactly):**
Replacing a direct rule `target ← reqs` by the two-step bundled rules `target ← [bundle]`
and `bundle ← reqs` (for a fresh `bundle` not appearing in `base`, `rules`, `reqs`, or `target`)
preserves `Discharged` identically for every `goal ≠ bundle`. -/
theorem bundling_preserves_undischarged {α : Type*} [DecidableEq α]
    (rules : List (ObligationRule α)) (base : α → Prop)
    (target bundle : α) (reqs : List α)
    (hfresh_base : ¬ base bundle)
    (hfresh_target : target ≠ bundle)
    (hfresh_reqs_direct : bundle ∉ reqs)
    (hfresh_reqs : ∀ r ∈ rules, bundle ∉ r.reqs)
    (hfresh_concl : ∀ r ∈ rules, r.concl ≠ bundle)
    {goal : α} (hgoal_ne : goal ≠ bundle) :
    Discharged (⟨target, [bundle]⟩ :: ⟨bundle, reqs⟩ :: rules) base goal ↔
      Discharged (⟨target, reqs⟩ :: rules) base goal := by
  let directRules : List (ObligationRule α) := ⟨target, reqs⟩ :: rules
  let bundledRules : List (ObligationRule α) := ⟨target, [bundle]⟩ :: ⟨bundle, reqs⟩ :: rules
  constructor
  · intro hd
    have haux : ∀ a, Discharged bundledRules base a →
        (a ≠ bundle → Discharged directRules base a) ∧
        (a = bundle → ∀ p ∈ reqs, Discharged directRules base p) := by
      intro a hda
      induction hda with
      | of_base hb =>
        refine ⟨fun _ => .of_base hb, fun heq => absurd (heq ▸ hb) hfresh_base⟩
      | of_rule hr _ ih =>
        simp only [bundledRules, List.mem_cons] at hr
        rcases hr with rfl | rfl | hr_old
        · refine ⟨fun _ => ?_, fun heq => absurd heq hfresh_target⟩
          have hbun : ∀ p ∈ reqs, Discharged directRules base p :=
            (ih bundle (by simp)).2 rfl
          exact @Discharged.of_rule _ directRules base ⟨target, reqs⟩ (List.mem_cons_self ..) hbun
        · refine ⟨fun hne => absurd rfl hne, fun _ p hp => ?_⟩
          have hp_ne : p ≠ bundle := fun heq => hfresh_reqs_direct (heq ▸ hp)
          exact (ih p hp).1 hp_ne
        · refine ⟨fun _ => ?_, fun heq => absurd heq (hfresh_concl _ hr_old)⟩
          refine .of_rule (List.mem_cons_of_mem _ hr_old) fun p hp => ?_
          have hp_ne : p ≠ bundle := fun heq => hfresh_reqs _ hr_old (heq ▸ hp)
          exact (ih p hp).1 hp_ne
    exact (haux goal hd).1 hgoal_ne
  · intro hd
    clear hgoal_ne
    induction hd with
    | of_base hb => exact .of_base hb
    | of_rule hr _ ih =>
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr_old
      · have hbun : Discharged bundledRules base bundle :=
          @Discharged.of_rule _ bundledRules base ⟨bundle, reqs⟩
            (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ih
        exact @Discharged.of_rule _ bundledRules base ⟨target, [bundle]⟩ (List.mem_cons_self ..)
          fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hbun
      · exact .of_rule (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr_old)) ih

/-- **Positive Theorem H4c (Island Attachment Cannot Discharge a Target):**
Adding an island rule whose conclusion is fresh (not used as a premise of existing rules
and distinct from `goal`) leaves discharge of `goal` invariant. -/
theorem island_attachment_preserves_undischarged {α : Type*} [DecidableEq α]
    (rules : List (ObligationRule α)) (base : α → Prop)
    (islandRule : ObligationRule α)
    (hfresh_base : ¬ base islandRule.concl)
    (hfresh_reqs : ∀ r ∈ rules, islandRule.concl ∉ r.reqs)
    (hfresh_concl : ∀ r ∈ rules, r.concl ≠ islandRule.concl)
    {goal : α} (hgoal_ne : goal ≠ islandRule.concl) :
    Discharged (islandRule :: rules) base goal ↔ Discharged rules base goal := by
  constructor
  · intro hd
    have haux : ∀ a, Discharged (islandRule :: rules) base a → a ≠ islandRule.concl →
        Discharged rules base a := by
      intro a hda
      induction hda with
      | of_base hb => intro _; exact .of_base hb
      | of_rule hr _ ih =>
        intro hne
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr_old
        · exact absurd rfl hne
        · refine .of_rule hr_old fun p hp => ih p hp ?_
          intro hp_eq
          subst hp_eq
          exact hfresh_reqs _ hr_old hp
    exact haux goal hd hgoal_ne
  · intro hd
    clear hgoal_ne
    induction hd with
    | of_base hb => exact .of_base hb
    | of_rule hr _ ih => exact .of_rule (List.mem_cons_of_mem _ hr) ih

/-- **Counterexample H4-CE1 (Cyclic Mutual Implication Is Never Discharged):**
Under rules `A ← [B]` and `B ← [A]` with empty base (`fun _ => False`), neither `A` nor `B`
is discharged in the inductive least fixed point. -/
theorem cyclic_mutual_implication_not_discharged_refutation :
    let cyclic : List (ObligationRule Bool) := [⟨false, [true]⟩, ⟨true, [false]⟩]
    ¬ Discharged cyclic (fun _ => False) false ∧
    ¬ Discharged cyclic (fun _ => False) true := by
  intro cyclic
  have hnone : ∀ b : Bool, Discharged cyclic (fun _ => False) b → False := by
    intro b hd
    induction hd with
    | of_base h => exact h
    | of_rule hr _ ih =>
      simp only [cyclic, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ih true (by simp)
      · exact ih false (by simp)
  exact ⟨hnone false, hnone true⟩

end Navier.FiniteOperatorDischargeAndObligationClosureHypotheses
