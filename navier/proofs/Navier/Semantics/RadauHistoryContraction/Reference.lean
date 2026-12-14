import Navier.Semantics.RadauHistoryContraction.Startup
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The exact undelayed reference flow on the same state and port spaces as the Radau schedule. -/

namespace Navier.Semantics.RadauHistoryContraction

set_option autoImplicit false

noncomputable section

open ContinuousLinearMap (fst snd)
open scoped Nat ContDiff

section Block

variable {L R P : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup P] [NormedSpace ℝ P]

private def couplingMap (A : Port L P) (B : Port R P) : L × R →L[ℝ] L × R :=
  ((A.input.comp B.output).comp (snd ℝ L R)).prod
    ((B.input.comp A.output).comp (fst ℝ L R))

private theorem couplingMap_norm (A : Port L P) (B : Port R P) : ‖couplingMap A B‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [one_mul]
  exact max_le ((A.input_le _).trans ((B.output_le _).trans (le_max_right _ _)))
    ((B.input_le _).trans ((A.output_le _).trans (le_max_left _ _)))

/-- The bounded linear operator associated with the undelayed vector field. -/
def generatorMap (A : Port L P) (B : Port R P) : L × R →L[ℝ] L × R :=
  (-2 : ℝ) • (1 : L × R →L[ℝ] L × R) + couplingMap A B

@[simp]
theorem generatorMap_apply (A : Port L P) (B : Port R P) (x : L × R) :
    generatorMap A B x = generator A B x := by
  apply Prod.ext <;> simp [generatorMap, couplingMap, generator]

theorem generatorMap_norm (A : Port L P) (B : Port R P) : ‖generatorMap A B‖ ≤ 3 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => by
    simpa only [generatorMap_apply] using generator_bound A B x

private theorem norm_pow_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E →L[ℝ] E) (x : E) (n : ℕ) : ‖(G ^ n) x‖ ≤ ‖G‖ ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
    exact (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg G))

/-- Iterating the undelayed generator costs at most three per application in the block norm. -/
theorem generatorMap_pow_bound (A : Port L P) (B : Port R P) (x : L × R) (n : ℕ) :
    ‖(generatorMap A B ^ n) x‖ ≤ (3 : ℝ)^n * ‖x‖ :=
  (norm_pow_apply_le _ _ _).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (generatorMap_norm A B) _) (norm_nonneg _))

private theorem norm_exp_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (G : E →L[ℝ] E) (x : E) :
    ‖NormedSpace.exp G x‖ ≤ Real.exp ‖G‖ * ‖x‖ := by
  let f : ℕ → E := fun n => ((n ! : ℝ)⁻¹) • (G ^ n) x
  let g : ℕ → ℝ := fun n => ((n ! : ℝ)⁻¹ * ‖G‖ ^ n) * ‖x‖
  have hf : HasSum f (NormedSpace.exp G x) := by
    simpa only [f, ContinuousLinearMap.apply_apply, smul_apply] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) G).mapL (ContinuousLinearMap.apply ℝ E x)
  have hg : HasSum g (Real.exp ‖G‖ * ‖x‖) := by
    simpa only [g, smul_eq_mul, Real.exp_eq_exp_ℝ] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖G‖).mul_right ‖x‖
  have hfg (n : ℕ) : ‖f n‖ ≤ g n := by
    dsimp only [f, g]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_pow_apply_le G x n) (by positivity)
  have hs := Summable.of_nonneg_of_le (fun n => norm_nonneg (f n)) hfg hg.summable
  rw [← hf.tsum_eq, ← hg.tsum_eq]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hfg hg.summable)

/-- The exact undelayed solution from `x0`, defined at all real times. -/
def reference (A : Port L P) (B : Port R P) (x0 : L × R) (t : ℝ) : L × R :=
  NormedSpace.exp (t • generatorMap A B) x0

@[simp]
theorem reference_zero (A : Port L P) (B : Port R P) (x0 : L × R) :
    reference A B x0 0 = x0 := by
  simp [reference, NormedSpace.exp_zero]

variable [CompleteSpace L] [CompleteSpace R]

private theorem exp_add_of_commute_real {AlgebraType : Type*} [NormedRing AlgebraType]
    [NormedAlgebra ℝ AlgebraType] [CompleteSpace AlgebraType] {x y : AlgebraType}
    (h : Commute x y) : NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h
    ((NormedSpace.expSeries_radius_eq_top ℝ AlgebraType).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ AlgebraType).symm ▸ edist_lt_top _ _)

theorem reference_add (A : Port L P) (B : Port R P) (x0 : L × R) (t δ : ℝ) :
    reference A B x0 (t + δ) = reference A B (reference A B x0 t) δ := by
  have hc : Commute (δ • generatorMap A B) (t • generatorMap A B) :=
    ((Commute.refl (generatorMap A B)).smul_left δ).smul_right t
  unfold reference
  rw [add_comm t δ, add_smul, exp_add_of_commute_real hc, mul_apply_eq_comp]

theorem reference_hasDerivAt (A : Port L P) (B : Port R P) (x0 : L × R) (t : ℝ) :
    HasDerivAt (reference A B x0) (generator A B (reference A B x0 t)) t := by
  have h := (hasDerivAt_exp_smul_const' (generatorMap A B) t).clm_apply
    (hasDerivAt_const t x0)
  change HasDerivAt (fun u : ℝ => NormedSpace.exp (u • generatorMap A B) x0) _ t
  simpa only [reference, mul_apply_eq_comp, map_zero, add_zero, generatorMap_apply] using h

theorem reference'_eq (A : Port L P) (B : Port R P) (x0 : L × R) (t : ℝ) :
    deriv (reference A B x0) t = generator A B (reference A B x0 t) :=
  (reference_hasDerivAt A B x0 t).deriv

theorem reference_power_hasDerivAt (A : Port L P) (B : Port R P) (x0 : L × R)
    (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => (generatorMap A B ^ n) (reference A B x0 s))
      ((generatorMap A B ^ (n + 1)) (reference A B x0 t)) t := by
  simpa only [Function.comp_def, pow_succ, mul_apply_eq_comp, generatorMap_apply] using
    (generatorMap A B ^ n).hasFDerivAt.comp_hasDerivAt t (reference_hasDerivAt A B x0 t)

theorem reference_iteratedDeriv (A : Port L P) (B : Port R P) (x0 : L × R) (n : ℕ) :
    iteratedDeriv n (reference A B x0) =
      fun t => (generatorMap A B ^ n) (reference A B x0 t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    exact (reference_power_hasDerivAt A B x0 n t).deriv

/-- A two-sided growth bound for virtual times, with no restriction on the sign of the offset. -/
theorem reference_norm_le_exp_abs (A : Port L P) (B : Port R P) (x0 : L × R) (t : ℝ) :
    ‖reference A B x0 t‖ ≤ Real.exp (3 * |t|) * ‖x0‖ := by
  apply (norm_exp_apply_le _ _).trans
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg x0)
  rw [norm_smul, Real.norm_eq_abs, mul_comm 3]
  exact mul_le_mul_of_nonneg_left (generatorMap_norm A B) (abs_nonneg t)

/-- In forward time the block maximum contracts at rate one. -/
theorem reference_norm_le (A : Port L P) (B : Port R P) (x0 : L × R)
    {t : ℝ} (ht : 0 ≤ t) : ‖reference A B x0 t‖ ≤ Real.exp (-t) * ‖x0‖ := by
  let C := couplingMap A B
  let d : ℝ := -2 * t
  have hsplit : t • generatorMap A B = algebraMap ℝ (L × R →L[ℝ] L × R) d + t • C := by
    rw [generatorMap, smul_add, smul_smul, Algebra.algebraMap_eq_smul_one]
    dsimp only [C, d]
    rw [mul_comm t (-2)]
  have hc : Commute (algebraMap ℝ (L × R →L[ℝ] L × R) d) (t • C) :=
    Algebra.commutes d (t • C)
  have hC : ‖t • C‖ ≤ t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (couplingMap_norm A B) ht
  unfold reference
  rw [hsplit, exp_add_of_commute_real hc, ← NormedSpace.algebraMap_exp_comm,
    ← Real.exp_eq_exp_ℝ, ← Algebra.smul_def, smul_apply, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ Real.exp d * (Real.exp t * ‖x0‖) := mul_le_mul_of_nonneg_left
      ((norm_exp_apply_le _ _).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr hC) (norm_nonneg x0))) (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; dsimp [d]; ring

/-- Taylor's integral remainder on the unit interval, given a derivative sequence. -/
private theorem taylor_on_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℕ → ℝ → E) (dF : ∀ n u, HasDerivAt (F n) (F (n + 1) u) u)
    (n : ℕ) {C : ℝ} (hC : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖F (n + 1) u‖ ≤ C) :
    ‖F 0 1 - ∑ j ∈ Finset.range (n + 1), ((j ! : ℝ)⁻¹) • F j 0‖ ≤
      C / ((n + 1)! : ℝ) := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hd (j : ℕ) : deriv (F j) = F (j + 1) := funext fun u => (dF j u).deriv
  have hs (k j : ℕ) : ContDiff ℝ (k : ℕ∞ω) (F j) := by
    induction k generalizing j with
    | zero =>
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun u => (dF j u).continuousAt)
    | succ k ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv, hd]
      exact ⟨fun u => (dF j u).differentiableAt, by simp, ih (j + 1)⟩
  have hi (k : ℕ) : iteratedDeriv k (F 0) = F k := by
    induction k with
    | zero => simp
    | succ k ih => rw [iteratedDeriv_succ, ih, hd]
  have hw (k : ℕ) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      iteratedDerivWithin k (F 0) (Set.Icc 0 1) u = F k u := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (hs k 0).contDiffAt hu, hi]
  have hT := taylor_integral_remainder (n := n) (x₀ := (0 : ℝ)) (x := 1)
    (hs (n + 1) 0).contDiffOn
  rw [Set.uIcc_of_le h01, taylor_within_apply] at hT
  simp only [sub_zero, one_pow, mul_one, hw _ 0 (Set.left_mem_Icc.mpr h01)] at hT
  rw [hT]
  have hReplace : (∫ u in (0 : ℝ)..1, ((1 - u)^n / (n ! : ℝ)) •
      iteratedDerivWithin (n + 1) (F 0) (Set.Icc 0 1) u) =
      ∫ u in (0 : ℝ)..1, ((1 - u)^n / (n ! : ℝ)) • F (n + 1) u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le h01] at hu
    simp only [hw _ _ hu]
  rw [hReplace]
  have hc' : Continuous (fun u : ℝ => (1 - u)^n / (n ! : ℝ)) := by fun_prop
  have hf' := (hs 0 (n + 1)).continuous
  calc
    _ ≤ ∫ u in (0 : ℝ)..1, ‖((1 - u)^n / (n ! : ℝ)) • F (n + 1) u‖ :=
      intervalIntegral.norm_integral_le_integral_norm h01
    _ ≤ ∫ u in (0 : ℝ)..1, ((1 - u)^n / (n ! : ℝ)) * C := by
      refine intervalIntegral.integral_mono_on h01 ((hc'.smul hf').norm.intervalIntegrable 0 1)
        ((hc'.mul continuous_const).intervalIntegrable 0 1) ?_
      intro u hu
      have hn : 0 ≤ (1 - u)^n / (n ! : ℝ) :=
        div_nonneg (pow_nonneg (sub_nonneg.mpr hu.2) _) (by positivity)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left (hC u hu) hn
    _ = (C / (n ! : ℝ)) * (∫ u in (0 : ℝ)..1, (1 - u)^n) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ => by ring
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => u^n) 1]
      simp [integral_pow, Nat.factorial_succ, div_eq_mul_inv, mul_comm, mul_assoc]

/-- Apply Taylor's bound to the rescaled parameter path from `t` to `t + δ`. -/
private theorem reference_taylor_bound (A : Port L P) (B : Port R P) (x0 : L × R)
    (t δ : ℝ) (m n : ℕ) {M : ℝ}
    (hM : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖reference A B x0 (t + δ*u)‖ ≤ M) :
    ‖(generatorMap A B ^ m) (reference A B x0 (t + δ)) -
      ∑ k ∈ Finset.range (n + 1), (δ^k / (k ! : ℝ)) •
        (generatorMap A B ^ (m + k)) (reference A B x0 t)‖ ≤
      (|δ|^(n + 1) * ((3 : ℝ)^(m + (n + 1)) * M)) / ((n + 1)! : ℝ) := by
  let F : ℕ → ℝ → L × R := fun k u =>
    δ^k • (generatorMap A B ^ (m + k)) (reference A B x0 (t + δ*u))
  have hF (k : ℕ) (u : ℝ) : HasDerivAt (F k) (F (k + 1) u) u := by
    have hu : HasDerivAt (fun v : ℝ => t + δ*v) δ u := by
      rw [hasDerivAt_const_add_iff]
      simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul δ
    simpa only [F, Function.comp_def, Pi.smul_def, pow_succ δ, smul_smul, Nat.add_assoc] using
      (((reference_power_hasDerivAt A B x0 (m + k) (t + δ*u)).scomp u hu).const_smul (δ^k))
  have hb (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      ‖F (n + 1) u‖ ≤ |δ|^(n + 1) * ((3 : ℝ)^(m + (n + 1)) * M) := by
    dsimp only [F]
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    exact mul_le_mul_of_nonneg_left
      ((generatorMap_pow_bound A B _ _).trans (mul_le_mul_of_nonneg_left (hM u hu) (by positivity)))
      (by positivity)
  simpa only [F, pow_zero, Nat.add_zero, mul_zero, add_zero, mul_one, one_smul, smul_smul,
    div_eq_inv_mul] using taylor_on_unit F hF n hb

private theorem reference_forward_segment (A : Port L P) (B : Port R P) (x0 : L × R)
    {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖reference A B x0 (t + δ*u)‖ ≤ Real.exp (-t) * ‖x0‖ := by
  have huδ := mul_nonneg hδ hu.1
  exact (reference_norm_le A B x0 (add_nonneg ht huδ)).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg x0))

private theorem reference_two_sided_segment (A : Port L P) (B : Port R P) (x0 : L × R)
    (t δ : ℝ) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖reference A B x0 (t + δ*u)‖ ≤ Real.exp (3 * |δ|) * ‖reference A B x0 t‖ := by
  rw [reference_add]
  refine (reference_norm_le_exp_abs A B _ _).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  rw [abs_mul, abs_of_nonneg hu.1]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu.2 (abs_nonneg δ)) (by norm_num)

theorem reference_taylor2 (A : Port L P) (B : Port R P) (x0 : L × R) (t δ : ℝ) :
    let x := reference A B x0 t
    let f := generator A B x
    let g := generator A B f
    ‖reference A B x0 (t + δ) - (x + δ • f + (δ^2/2) • g)‖ ≤
      (3*|δ|)^3 / 6 * (Real.exp (3*|δ|) * ‖x‖) := by
  have h := reference_taylor_bound A B x0 t δ 0 2 (reference_two_sided_segment A B x0 t δ)
  convert h using 1
  · norm_num [Finset.sum_range_succ, Nat.factorial, pow_two, mul_apply_eq_comp]
  · ring

theorem reference_taylor3 (A : Port L P) (B : Port R P) (x0 : L × R) (t δ : ℝ) :
    let x := reference A B x0 t
    let f := generator A B x
    let g := generator A B f
    let k := generator A B g
    ‖reference A B x0 (t + δ) - (x + δ • f + (δ^2/2) • g + (δ^3/6) • k)‖ ≤
      (3*|δ|)^4 / 24 * (Real.exp (3*|δ|) * ‖x‖) := by
  have h := reference_taylor_bound A B x0 t δ 0 3 (reference_two_sided_segment A B x0 t δ)
  convert h using 1
  · norm_num [Finset.sum_range_succ, Nat.factorial, pow_succ (generatorMap A B) 2, pow_two,
      mul_apply_eq_comp]
  · ring

theorem reference_taylor2_of_nonneg (A : Port L P) (B : Port R P) (x0 : L × R)
    {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) :
    let x := reference A B x0 t
    let f := generator A B x
    let g := generator A B f
    ‖reference A B x0 (t + δ) - (x + δ • f + (δ^2/2) • g)‖ ≤
      (27 * δ^3 / 6) * (Real.exp (-t) * ‖x0‖) := by
  have h := reference_taylor_bound A B x0 t δ 0 2 (reference_forward_segment A B x0 ht hδ)
  convert h using 1
  · norm_num [Finset.sum_range_succ, Nat.factorial, pow_two, mul_apply_eq_comp]
  · rw [abs_of_nonneg hδ]
    ring

theorem reference_taylor3_of_nonneg (A : Port L P) (B : Port R P) (x0 : L × R)
    {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) :
    let x := reference A B x0 t
    let f := generator A B x
    let g := generator A B f
    let k := generator A B g
    ‖reference A B x0 (t + δ) - (x + δ • f + (δ^2/2) • g + (δ^3/6) • k)‖ ≤
      (81 * δ^4 / 24) * (Real.exp (-t) * ‖x0‖) := by
  have h := reference_taylor_bound A B x0 t δ 0 3 (reference_forward_segment A B x0 ht hδ)
  convert h using 1
  · norm_num [Finset.sum_range_succ, Nat.factorial, pow_succ (generatorMap A B) 2, pow_two,
      mul_apply_eq_comp]
  · rw [abs_of_nonneg hδ]
    ring

theorem reference_field_taylor2_of_nonneg (A : Port L P) (B : Port R P) (x0 : L × R)
    {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) :
    let x := reference A B x0 t
    let f := generator A B x
    let g := generator A B f
    let k := generator A B g
    ‖generator A B (reference A B x0 (t + δ)) - (f + δ • g + (δ^2/2) • k)‖ ≤
      (81 * δ^3 / 6) * (Real.exp (-t) * ‖x0‖) := by
  have h := reference_taylor_bound A B x0 t δ 1 2 (reference_forward_segment A B x0 ht hδ)
  convert h using 1
  · norm_num [Finset.sum_range_succ, Nat.factorial, pow_succ (generatorMap A B) 2, pow_two,
      mul_apply_eq_comp]
  · rw [abs_of_nonneg hδ]
    ring

end Block

section Energy

variable {L R P : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup R] [InnerProductSpace ℝ R] [CompleteSpace R]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem inner_damped_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) {M : ℝ} (hv : ‖v‖ ≤ M) :
    inner ℝ x ((-2 : ℝ) • x + v) ≤ -2 * ‖x‖^2 + ‖x‖*M := by
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact add_le_add (le_refl _) ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg x)))

/-- The combined Hilbert energy of the exact pair decays at rate two. -/
theorem reference_energy_le (A : Port L P) (B : Port R P) (x0 : L × R)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖(reference A B x0 t).1‖^2 + ‖(reference A B x0 t).2‖^2 ≤
      (‖x0.1‖^2 + ‖x0.2‖^2) * Real.exp (-2*t) := by
  let energy : ℝ → ℝ := fun s =>
    ‖(reference A B x0 s).1‖^2 + ‖(reference A B x0 s).2‖^2
  let slope : ℝ → ℝ := fun s =>
    let x := reference A B x0 s
    let v := generator A B x
    2 * inner ℝ x.1 v.1 + 2 * inner ℝ x.2 v.2
  have hd (s : ℝ) : HasDerivAt energy (slope s) s := by
    have hy := reference_hasDerivAt A B x0 s
    have hL := ((fst ℝ L R).hasFDerivAt.comp_hasDerivAt s hy).norm_sq
    have hR := ((snd ℝ L R).hasFDerivAt.comp_hasDerivAt s hy).norm_sq
    exact hL.add hR
  have hs (s : ℝ) : slope s ≤ -2 * energy s := by
    let x := reference A B x0 s
    have hL := inner_damped_le x.1 (A.input (B.output x.2))
      ((A.input_le _).trans (B.output_le _))
    have hR := inner_damped_le x.2 (B.input (A.output x.1))
      ((B.input_le _).trans (A.output_le _))
    change 2 * inner ℝ x.1 ((-2 : ℝ) • x.1 + A.input (B.output x.2)) +
      2 * inner ℝ x.2 ((-2 : ℝ) • x.2 + B.input (A.output x.1)) ≤
      -2 * (‖x.1‖^2 + ‖x.2‖^2)
    nlinarith only [hL, hR, sq_nonneg (‖x.1‖ - ‖x.2‖)]
  have hd' (s : ℝ) :
      HasDerivAt (fun u => Real.exp (2*u) * energy u)
        (Real.exp (2*s) * (2 * energy s + slope s)) s := by
    have he : HasDerivAt (fun u : ℝ => 2*u) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    rw [mul_add, ← mul_assoc]
    exact he.exp.mul (hd s)
  have hm := antitone_of_hasDerivAt_nonpos hd' (fun s =>
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith only [hs s])) ht
  change Real.exp (2*t) * energy t ≤ Real.exp (2*0) * energy 0 at hm
  rw [mul_zero, Real.exp_zero, one_mul] at hm
  have hf := mul_le_mul_of_nonneg_right hm (Real.exp_pos (-2*t)).le
  rw [mul_comm (Real.exp (2*t)) (energy t), mul_assoc, ← Real.exp_add,
    show 2*t + -2*t = 0 by ring, Real.exp_zero, mul_one] at hf
  simpa [energy] using hf

end Energy

end
end Navier.Semantics.RadauHistoryContraction
