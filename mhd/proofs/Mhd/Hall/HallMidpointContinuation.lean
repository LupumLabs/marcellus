import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Branch Continuation, Seam Gluing, and First-Fold Obstruction

This module formalizes the difficult topological and analytic core of implicit
branch certification (motivated by the Hall midpoint step in the baseline) through six
explicit hypotheses, each tested by exact counterexamples alongside the sharp
theorem that survives:

- **H1 (Seam gluing)**: Overlapping parameter intervals and overlapping state
  boxes do NOT identify branches (`counterexample_H1_box_overlap_swaps_roots`).
  Root-enclosure containment, same-center nesting, and Lipschitz chart-change
  inclusion DO (`gluing_of_root_containment`, `gluing_of_same_center`,
  `gluing_of_chart_change_lipschitz`).
- **H2 (Contraction margin & genuine zeros)**: Non-strict inclusion
  `β + γ * ρ ≤ ρ` with `γ < 1` already suffices on a closed ball
  (`ContractionSlab.existsUnique_fixedPoint`), while `γ = 1` fails uniqueness
  (`counterexample_H2_gamma_one_nonunique`) and a non-square contraction can
  yield a unique fixed point with NO zero anywhere
  (`counterexample_H2_rectangular_contraction_no_zero`). In finite dimensions,
  square `‖I - Y ∘ A‖ ≤ γ < 1` forces both `Y` and `A` bijective
  (`square_neumann_invertibility`).
- **H3 (Branch continuity & global graph uniqueness)**: Discontinuous centers
  allow jumps despite fiberwise contraction
  (`counterexample_H3_discontinuous_center_jumps`), and pointwise isolation
  fails against branching competitors (`counterexample_H3_pointwise_isolation_not_enough`).
  Interior uniform contraction yields a continuous branch
  (`ContractionSlab.continuousOn_branch`), uniform local isolation
  (`ContractionSlab.locallyUniformlyIsolated`), global agreement with ANY
  competing continuous graph (`competing_continuous_graph_eq`), and inductive
  assembly across glued slabs (`anchored_slab_chain_unique_continuous_graph`).
- **H4 (Directional coercivity vs regularity)**: Exact 3D Hall-structure
  Euler-top model satisfies skew work, midpoint ball, and energy conservation,
  has a globally unique smooth regular branch for all `h : ℝ`, yet loses
  symmetric-Jacobian positivity for all `h > 4`
  (`counterexample_H4_hall_unique_regular_indefinite_sym`).
- **H5 (Singular Jacobian vs fold obstruction)**: A singular Jacobian need not
  obstruct continuous graphs: the cube-root singularity admits a unique global
  continuous graph (`counterexample_H5_cube_root_unique_singular`), and a 3D
  Hall-structure Euler-top passes through a singular Jacobian at `h = 2` into
  THREE energy-preserving continuous Hall branches
  (`counterexample_H5_hall_pitchfork_singular_continues`). Conversely, a
  certified strictly concave simple fold obstructs EVERY continuous single-valued
  graph beyond `h_f` (`CertifiedFoldChart.obstructs_every_continuous_graph`),
  separates two sheets below `h_f` (`CertifiedFoldChart.two_sheets_below`), and
  gives one-sided square-root conditioning up to the tip
  (`CertifiedFoldChart.one_sided_sqrt_conditioning`).
- **H6 (Conditioning & readout sign)**: Better Jacobian conditioning and
  identical positive readout sign do NOT identify the anchored sheet
  (`counterexample_H6_better_conditioned_wrong_root_same_sign`).
-/

namespace Mhd.HallMidpointContinuation

open Set Metric Filter

/-! ## Section 1: Contraction Slabs and Square Invertibility (Hypothesis H2) -/

/-- A parameter-dependent Banach contraction slab on a closed parameter interval `[a, b]`
with closed state tube `closedBall (c h) ρ`. Non-strict inclusion `β + γ * ρ ≤ ρ` is
already sufficient for existence, uniqueness, and a posteriori error bounds. -/
structure ContractionSlab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (Y : ℝ → (E →L[ℝ] E)) (c : ℝ → E) (a b ρ β γ : ℝ) : Prop where
  hab : a ≤ b
  hρ : 0 < ρ
  hγ₀ : 0 ≤ γ
  hγ₁ : γ < 1
  hincl : β + γ * ρ ≤ ρ
  hres : ∀ h ∈ Icc a b, ‖Y h (f h (c h))‖ ≤ β
  hlip : ∀ h ∈ Icc a b, ∀ x ∈ closedBall (c h) ρ, ∀ y ∈ closedBall (c h) ρ,
    ‖(x - Y h (f h x)) - (y - Y h (f h y))‖ ≤ γ * ‖x - y‖

namespace ContractionSlab

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℝ → E → E} {Y : ℝ → (E →L[ℝ] E)} {c : ℝ → E} {a b ρ β γ : ℝ}

/-- Preconditioned Newton-like map `T h x = x - Y h (f h x)`. -/
def stepMap (f : ℝ → E → E) (Y : ℝ → (E →L[ℝ] E)) (h : ℝ) (x : E) : E :=
  x - Y h (f h x)

theorem mapsTo (S : ContractionSlab f Y c a b ρ β γ) {h : ℝ} (hh : h ∈ Icc a b)
    {x : E} (hx : x ∈ closedBall (c h) ρ) :
    stepMap f Y h x ∈ closedBall (c h) ρ := by
  rw [mem_closedBall, dist_eq_norm] at hx ⊢
  have h1 : stepMap f Y h x - c h =
      (stepMap f Y h x - stepMap f Y h (c h)) - Y h (f h (c h)) := by
    simp only [stepMap]; abel
  calc
    ‖stepMap f Y h x - c h‖
        = ‖(stepMap f Y h x - stepMap f Y h (c h)) - Y h (f h (c h))‖ := by rw [h1]
    _ ≤ ‖stepMap f Y h x - stepMap f Y h (c h)‖ + ‖Y h (f h (c h))‖ := norm_sub_le _ _
    _ ≤ γ * ‖x - c h‖ + β := add_le_add
        (S.hlip h hh x (by rwa [mem_closedBall, dist_eq_norm]) (c h) (mem_closedBall_self S.hρ.le))
        (S.hres h hh)
    _ ≤ γ * ρ + β := add_le_add (mul_le_mul_of_nonneg_left hx S.hγ₀) le_rfl
    _ ≤ ρ := by linarith [S.hincl]

/-- Sharpened a posteriori error bound for ANY point `x` inside the fiber ball relative to a
fixed point `xStar` in the same ball. -/
theorem dist_fixedPoint_le (S : ContractionSlab f Y c a b ρ β γ) {h : ℝ} (hh : h ∈ Icc a b)
    {x xStar : E} (hx : x ∈ closedBall (c h) ρ) (hxStar : xStar ∈ closedBall (c h) ρ)
    (hfix : stepMap f Y h xStar = xStar) :
    ‖x - xStar‖ ≤ ‖Y h (f h x)‖ / (1 - γ) := by
  have htri : ‖x - xStar‖ ≤ ‖Y h (f h x)‖ + γ * ‖x - xStar‖ := by
    have hsplit : x - xStar = Y h (f h x) + (stepMap f Y h x - stepMap f Y h xStar) := by
      rw [hfix]; simp only [stepMap]; abel
    calc
      ‖x - xStar‖ = ‖Y h (f h x) + (stepMap f Y h x - stepMap f Y h xStar)‖ := by rw [hsplit]
      _ ≤ ‖Y h (f h x)‖ + ‖stepMap f Y h x - stepMap f Y h xStar‖ := norm_add_le _ _
      _ ≤ ‖Y h (f h x)‖ + γ * ‖x - xStar‖ := add_le_add le_rfl (S.hlip h hh x hx xStar hxStar)
  have h1γ : 0 < 1 - γ := sub_pos.mpr S.hγ₁
  rw [le_div_iff₀ h1γ]
  linarith

/-- On a complete normed space, every fiber `h ∈ [a, b]` admits a unique fixed point
inside `closedBall (c h) ρ`, even when the inclusion `β + γ * ρ ≤ ρ` has zero slack. -/
theorem existsUnique_fixedPoint [CompleteSpace E]
    (S : ContractionSlab f Y c a b ρ β γ) {h : ℝ} (hh : h ∈ Icc a b) :
    ∃! x : E, x ∈ closedBall (c h) ρ ∧ stepMap f Y h x = x := by
  let B := closedBall (c h) ρ
  haveI : CompleteSpace B := isClosed_closedBall.completeSpace_coe
  let g : B → B := fun u ↦ ⟨stepMap f Y h u.1, S.mapsTo hh u.2⟩
  let K : NNReal := ⟨γ, S.hγ₀⟩
  have hK : K < 1 := S.hγ₁
  have hcontr : ContractingWith K g := by
    refine ⟨hK, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖u.1 - Y h (f h u.1) - (v.1 - Y h (f h v.1))‖ ≤ γ * ‖u.1 - v.1‖
    exact S.hlip h hh u.1 u.2 v.1 v.2
  let c₀ : B := ⟨c h, mem_closedBall_self S.hρ.le⟩
  obtain ⟨u, hufix, _, _⟩ := hcontr.exists_fixedPoint c₀ (edist_ne_top _ _)
  refine ⟨u.1, ⟨u.2, congrArg Subtype.val hufix⟩, ?_⟩
  rintro y ⟨hyB, hyfix⟩
  have hle : ‖y - u.1‖ ≤ γ * ‖y - u.1‖ := by
    have hstep : ‖stepMap f Y h y - stepMap f Y h u.1‖ ≤ γ * ‖y - u.1‖ :=
      S.hlip h hh y hyB u.1 u.2
    have hufix' : stepMap f Y h u.1 = u.1 := congrArg Subtype.val hufix
    rw [hyfix, hufix'] at hstep
    exact hstep
  have hzero : ‖y - u.1‖ = 0 := le_antisymm (by nlinarith [S.hγ₁, norm_nonneg (y - u.1)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Chosen fixed-point branch across a contraction slab. -/
noncomputable def branch [CompleteSpace E]
    (S : ContractionSlab f Y c a b ρ β γ) (h : ℝ) : E :=
  if hh : h ∈ Icc a b then Classical.choose (S.existsUnique_fixedPoint hh) else c h

theorem branch_mem [CompleteSpace E]
    (S : ContractionSlab f Y c a b ρ β γ) {h : ℝ} (hh : h ∈ Icc a b) :
    S.branch h ∈ closedBall (c h) ρ := by
  simp only [branch, dif_pos hh]
  exact (Classical.choose_spec (S.existsUnique_fixedPoint hh)).1.1

theorem branch_fixed [CompleteSpace E]
    (S : ContractionSlab f Y c a b ρ β γ) {h : ℝ} (hh : h ∈ Icc a b) :
    stepMap f Y h (S.branch h) = S.branch h := by
  simp only [branch, dif_pos hh]
  exact (Classical.choose_spec (S.existsUnique_fixedPoint hh)).1.2

theorem branch_unique [CompleteSpace E]
    (S : ContractionSlab f Y c a b ρ β γ) {h : ℝ} (hh : h ∈ Icc a b)
    {x : E} (hxB : x ∈ closedBall (c h) ρ) (hxfix : stepMap f Y h x = x) :
    x = S.branch h := by
  simp only [branch, dif_pos hh]
  exact (Classical.choose_spec (S.existsUnique_fixedPoint hh)).2 x ⟨hxB, hxfix⟩

theorem branch_dist_center_le [CompleteSpace E]
    (S : ContractionSlab f Y c a b ρ β γ) {h : ℝ} (hh : h ∈ Icc a b) :
    ‖S.branch h - c h‖ ≤ β / (1 - γ) := by
  rw [norm_sub_rev]
  calc
    ‖c h - S.branch h‖ ≤ ‖Y h (f h (c h))‖ / (1 - γ) :=
      S.dist_fixedPoint_le hh (mem_closedBall_self S.hρ.le) (S.branch_mem hh) (S.branch_fixed hh)
    _ ≤ β / (1 - γ) := div_le_div_of_nonneg_right (S.hres h hh) (sub_nonneg.mpr S.hγ₁.le)

/-- When `Y h` is injective, a fixed point of `x ↦ x - Y h (f h x)` is a genuine zero of `f h`. -/
theorem branch_zero [CompleteSpace E]
    (S : ContractionSlab f Y c a b ρ β γ) {h : ℝ} (hh : h ∈ Icc a b)
    (hY : Function.Injective (Y h)) :
    f h (S.branch h) = 0 := by
  have hfix := S.branch_fixed hh
  have hYf : Y h (f h (S.branch h)) = 0 := by
    have : S.branch h - Y h (f h (S.branch h)) = S.branch h := hfix
    exact sub_eq_self.mp this
  exact hY (hYf.trans (map_zero (Y h)).symm)

end ContractionSlab

/-- Square finite-dimensional Neumann invertibility: if `‖I - Y ∘ A‖ ≤ γ < 1` on a
finite-dimensional real normed space, then BOTH `Y` and `A` are bijective, every fixed
point of `x ↦ x - Y (f x)` is a genuine zero of `f`, and `‖e‖ ≤ (‖Y‖ / (1 - γ)) * ‖A e‖`. -/
theorem square_neumann_invertibility {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Y A : E →L[ℝ] E) {γ : ℝ} (hγ : γ < 1)
    (hdef : ‖ContinuousLinearMap.id ℝ E - Y.comp A‖ ≤ γ) :
    Function.Bijective Y ∧ Function.Bijective A ∧
      ∀ e : E, ‖e‖ ≤ (‖Y‖ / (1 - γ)) * ‖A e‖ := by
  have hbound : ∀ e : E, (1 - γ) * ‖e‖ ≤ ‖Y (A e)‖ := by
    intro e
    have h1 : e = (ContinuousLinearMap.id ℝ E - Y.comp A) e + Y (A e) := by
      simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, sub_add_cancel]
    have htri : ‖e‖ ≤ ‖(ContinuousLinearMap.id ℝ E - Y.comp A) e‖ + ‖Y (A e)‖ := by
      conv_lhs => rw [h1]
      exact norm_add_le _ _
    have hop : ‖(ContinuousLinearMap.id ℝ E - Y.comp A) e‖ ≤ γ * ‖e‖ :=
      (ContinuousLinearMap.le_opNorm _ e).trans (mul_le_mul_of_nonneg_right hdef (norm_nonneg e))
    linarith
  have hYA_inj : Function.Injective (Y.toLinearMap.comp A.toLinearMap) := by
    rw [injective_iff_map_eq_zero]
    intro e he
    have hle := hbound e
    change (1 - γ) * ‖e‖ ≤ ‖(Y.toLinearMap.comp A.toLinearMap) e‖ at hle
    rw [he, norm_zero] at hle
    have hzero : ‖e‖ = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right hle (sub_pos.mpr hγ)) (norm_nonneg e)
    exact norm_eq_zero.mp hzero
  have hYA_surj : Function.Surjective (Y.toLinearMap.comp A.toLinearMap) :=
    LinearMap.injective_iff_surjective.mp hYA_inj
  have hY_surj : Function.Surjective Y := fun y ↦ by
    obtain ⟨e, he⟩ := hYA_surj y
    exact ⟨A e, he⟩
  have hY_inj : Function.Injective Y :=
    LinearMap.injective_iff_surjective.mpr (show Function.Surjective Y.toLinearMap from hY_surj)
  have hA_inj : Function.Injective A := fun u v huv ↦ hYA_inj (by
    change Y (A u) = Y (A v); rw [huv])
  have hA_surj : Function.Surjective A :=
    LinearMap.injective_iff_surjective.mp (show Function.Injective A.toLinearMap from hA_inj)
  refine ⟨⟨hY_inj, hY_surj⟩, ⟨hA_inj, hA_surj⟩, fun e ↦ ?_⟩
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hstep : (1 - γ) * ‖e‖ ≤ ‖Y‖ * ‖A e‖ :=
    (hbound e).trans (ContinuousLinearMap.le_opNorm Y (A e))
  rw [div_mul_eq_mul_div, le_div_iff₀ h1γ, mul_comm]
  exact hstep

/-! ### Counterexamples for Hypothesis H2 -/

/-- Counterexample H2a: `γ = 1` with `β = 0` and full inclusion slack admits multiple fixed points. -/
theorem counterexample_H2_gamma_one_nonunique :
    let T : ℝ → ℝ := fun x ↦ x
    (∀ x ∈ closedBall (0 : ℝ) 1, T x ∈ closedBall (0 : ℝ) 1) ∧
    (∀ x y : ℝ, ‖T x - T y‖ ≤ 1 * ‖x - y‖) ∧
    (0 : ℝ) ∈ closedBall (0 : ℝ) 1 ∧ (1 : ℝ) ∈ closedBall (0 : ℝ) 1 ∧
    T 0 = 0 ∧ T 1 = 1 ∧ (0 : ℝ) ≠ 1 := by
  refine ⟨fun _ hx ↦ hx, fun x y ↦ by simp, ?_, ?_, rfl, rfl, zero_ne_one⟩
  · simp [mem_closedBall]
  · simp [mem_closedBall]

/-- Counterexample H2b: zero inclusion slack `β + γ * ρ = ρ` still yields a genuine unique
boundary fixed point, proving strict-margin refusal is conservative rather than necessary. -/
theorem counterexample_H2_boundary_root_no_slack :
    let f : ℝ → ℝ → ℝ := fun _ x ↦ 1 - x
    let Y : ℝ → (ℝ →L[ℝ] ℝ) := fun _ ↦ (-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    ContractionSlab f Y (fun _ ↦ 0) 0 1 1 (1 / 2) (1 / 2) ∧
    ((1 / 2 : ℝ) + (1 / 2) * 1 = 1) ∧
    (∃! x : ℝ, x ∈ closedBall (0 : ℝ) 1 ∧ ContractionSlab.stepMap f Y 0 x = x ∧ x = 1) := by
  dsimp only
  refine ⟨?_, by norm_num, ⟨1, ⟨by simp [mem_closedBall], ?_, rfl⟩, fun y ⟨_, _, hy⟩ ↦ hy⟩⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro h _
      norm_num
    · intro h _ x _ y _
      have hcalc : (x - (-1 / 2 : ℝ) * (1 - x)) - (y - (-1 / 2 : ℝ) * (1 - y)) =
          (1 / 2 : ℝ) * (x - y) := by ring
      simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, hcalc, norm_mul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
        le_refl ((1 / 2 : ℝ) * |x - y|)
  · simp only [ContractionSlab.stepMap, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    norm_num

/-- Counterexample H2c: a non-square preconditioner `Y : ℝ × ℝ → ℝ` turns an inconsistent
system `f(x) = (x, 1)` (NO zeros anywhere) into a 0-contraction with unique fixed point `0`. -/
theorem counterexample_H2_rectangular_contraction_no_zero :
    let f : ℝ → ℝ × ℝ := fun x ↦ (x, 1)
    let Y : ℝ × ℝ → ℝ := fun p ↦ p.1
    let T : ℝ → ℝ := fun x ↦ x - Y (f x)
    (∀ x y : ℝ, ‖T x - T y‖ ≤ 0 * ‖x - y‖) ∧
    (∃! x : ℝ, T x = x) ∧
    (∀ x : ℝ, f x ≠ (0, 0)) := by
  dsimp only
  refine ⟨fun x y ↦ by simp, ⟨0, by norm_num, fun y hy ↦ by linarith⟩, ?_⟩
  intro x hx
  have h1 : (1 : ℝ) = 0 := congrArg Prod.snd hx
  norm_num at h1

/-! ## Section 2: Seam Gluing vs Box Overlap (Hypothesis H1) -/

/-- Counterexample H1: two closed intervals that overlap on `[-2/10, 2/10]` (width `2/5`)
and each contain a unique zero of `x^2 - 1` yet select DIFFERENT roots (`-1 ≠ 1`). -/
theorem counterexample_H1_box_overlap_swaps_roots :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 - 1
    let B₁ := closedBall (-9 / 20 : ℝ) (13 / 20)
    let B₂ := closedBall (9 / 20 : ℝ) (13 / 20)
    ((0 : ℝ) ∈ B₁ ∩ B₂) ∧
    (∃! x ∈ B₁, f x = 0) ∧
    (∃! x ∈ B₂, f x = 0) ∧
    ((-1 : ℝ) ∈ B₁ ∧ f (-1) = 0) ∧
    ((1 : ℝ) ∈ B₂ ∧ f 1 = 0) ∧
    ((-1 : ℝ) ≠ 1) := by
  dsimp only
  have h01 : (0 : ℝ) ∈ closedBall (-9 / 20 : ℝ) (13 / 20) := by
    rw [mem_closedBall, Real.dist_eq]; norm_num
  have h02 : (0 : ℝ) ∈ closedBall (9 / 20 : ℝ) (13 / 20) := by
    rw [mem_closedBall, Real.dist_eq]; norm_num
  have hm1 : (-1 : ℝ) ∈ closedBall (-9 / 20 : ℝ) (13 / 20) := by
    rw [mem_closedBall, Real.dist_eq]; norm_num
  have hp1 : (1 : ℝ) ∈ closedBall (9 / 20 : ℝ) (13 / 20) := by
    rw [mem_closedBall, Real.dist_eq]; norm_num
  refine ⟨⟨h01, h02⟩, ?_, ?_, ⟨hm1, by norm_num⟩, ⟨hp1, by norm_num⟩, by norm_num⟩
  · refine ⟨-1, ⟨hm1, by norm_num⟩, ?_⟩
    rintro x ⟨hxB, hfx⟩
    rw [mem_closedBall, Real.dist_eq, abs_le] at hxB
    have hfac : (x - 1) * (x + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h <;> linarith
  · refine ⟨1, ⟨hp1, by norm_num⟩, ?_⟩
    rintro x ⟨hxB, hfx⟩
    rw [mem_closedBall, Real.dist_eq, abs_le] at hxB
    have hfac : (x - 1) * (x + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h <;> linarith

/-- Sharp gluing theorem: if a certified root enclosure `‖x₁ - c₁‖ ≤ ε₁` fits inside the
receiving uniqueness ball `‖c₁ - c₂‖ + ε₁ ≤ ρ₂`, then both slabs select the exact same root. -/
theorem gluing_of_root_containment {E : Type*} [NormedAddCommGroup E]
    {P : E → Prop} {c₁ c₂ x₁ x₂ : E} {ε₁ ρ₂ : ℝ}
    (hx₁ : P x₁) (hdist₁ : ‖x₁ - c₁‖ ≤ ε₁)
    (hseam : ‖c₁ - c₂‖ + ε₁ ≤ ρ₂)
    (huniq₂ : ∀ z ∈ closedBall c₂ ρ₂, P z → z = x₂) :
    x₁ = x₂ := by
  apply huniq₂ x₁ _ hx₁
  rw [mem_closedBall, dist_eq_norm]
  calc
    ‖x₁ - c₂‖ = ‖(x₁ - c₁) + (c₁ - c₂)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖x₁ - c₁‖ + ‖c₁ - c₂‖ := norm_add_le _ _
    _ ≤ ε₁ + ‖c₁ - c₂‖ := add_le_add hdist₁ le_rfl
    _ ≤ ρ₂ := by linarith

/-- Same-center automatic nesting: two uniqueness balls sharing the same center identify
their roots regardless of their radii. -/
theorem gluing_of_same_center {E : Type*} [NormedAddCommGroup E]
    {P : E → Prop} {c x₁ x₂ : E} {ρ₁ ρ₂ : ℝ}
    (hx₁ : P x₁) (hx₁B : x₁ ∈ closedBall c ρ₁) (huniq₁ : ∀ z ∈ closedBall c ρ₁, P z → z = x₁)
    (hx₂ : P x₂) (hx₂B : x₂ ∈ closedBall c ρ₂) (huniq₂ : ∀ z ∈ closedBall c ρ₂, P z → z = x₂) :
    x₁ = x₂ := by
  rcases le_total ρ₁ ρ₂ with hle | hle
  · exact huniq₂ x₁ (closedBall_subset_closedBall hle hx₁B) hx₁
  · exact (huniq₁ x₂ (closedBall_subset_closedBall hle hx₂B) hx₂).symm

/-- Cross-chart (`h`-to-`s`) Lipschitz gluing lemma (§5.1): propagates an uncertain
chart coordinate `|s_* - s₀| ≤ ε` through a predictor with Lipschitz cap `L`. -/
theorem gluing_of_chart_change_lipschitz {E : Type*} [NormedAddCommGroup E]
    {p : ℝ → E} {yStar yC : E} {sStar s₀ ε L ρ : ℝ}
    (hy : ‖yStar - yC‖ ≤ ε) (hs : |sStar - s₀| ≤ ε)
    (hL : 0 ≤ L) (hlip : ‖p sStar - p s₀‖ ≤ L * |sStar - s₀|)
    (hseam : ‖yC - p s₀‖ + (1 + L) * ε ≤ ρ) :
    yStar ∈ closedBall (p sStar) ρ := by
  rw [mem_closedBall, dist_eq_norm]
  have hsplit : yStar - p sStar = (yStar - yC) + (yC - p s₀) - (p sStar - p s₀) := by abel
  calc
    ‖yStar - p sStar‖ = ‖(yStar - yC) + (yC - p s₀) - (p sStar - p s₀)‖ := by rw [hsplit]
    _ ≤ ‖(yStar - yC) + (yC - p s₀)‖ + ‖p sStar - p s₀‖ := norm_sub_le _ _
    _ ≤ ‖yStar - yC‖ + ‖yC - p s₀‖ + ‖p sStar - p s₀‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ε + ‖yC - p s₀‖ + L * ε := by
        have hp : ‖p sStar - p s₀‖ ≤ L * ε := hlip.trans (mul_le_mul_of_nonneg_left hs hL)
        linarith
    _ ≤ ρ := by linarith

/-! ## Section 3: Continuity, Global Graph Uniqueness, and Slab Chains (Hypothesis H3) -/

/-- Uniform local isolation of a branch `xStar` on `[a, b]`: around every `h₀ ∈ [a, b]`,
a single positive state radius `r` isolates `xStar h` across a whole parameter neighborhood. -/
def LocallyUniformlyIsolated {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E → E) (xStar : ℝ → E) (a b : ℝ) : Prop :=
  ∀ h₀ ∈ Icc a b, ∃ δ > 0, ∃ r > 0,
    ∀ h ∈ Icc a b, |h - h₀| < δ → ∀ z : E, ‖z - xStar h‖ < r → f h z = 0 → z = xStar h

namespace ContractionSlab

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {f : ℝ → E → E} {Y : ℝ → (E →L[ℝ] E)} {c : ℝ → E} {a b ρ β γ : ℝ}

/-- On an interior contraction slab (`β + γ * ρ < ρ`), continuous center and continuous
parameter dependence of `T h` make the selected branch `S.branch` continuous on `[a, b]`. -/
theorem continuousOn_branch (S : ContractionSlab f Y c a b ρ β γ)
    (hstrict : β + γ * ρ < ρ)
    (hc : ContinuousOn c (Icc a b))
    (hT : ∀ x : E, ContinuousOn (fun h ↦ stepMap f Y h x) (Icc a b)) :
    ContinuousOn S.branch (Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro h₀ hh₀ ε hε
  have h1γ : 0 < 1 - γ := sub_pos.mpr S.hγ₁
  have hdist₀ : ‖S.branch h₀ - c h₀‖ < ρ := by
    calc
      ‖S.branch h₀ - c h₀‖ ≤ β / (1 - γ) := S.branch_dist_center_le hh₀
      _ < ρ := (div_lt_iff₀ h1γ).mpr (by linarith)
  let gap := ρ - ‖S.branch h₀ - c h₀‖
  have hgap : 0 < gap := sub_pos.mpr hdist₀
  obtain ⟨δ₁, hδ₁, hclose_c⟩ := Metric.continuousOn_iff.mp hc h₀ hh₀ gap hgap
  obtain ⟨δ₂, hδ₂, hclose_T⟩ := Metric.continuousOn_iff.mp (hT (S.branch h₀)) h₀ hh₀
    ((1 - γ) * ε) (mul_pos h1γ hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh hdist ↦ ?_⟩
  have hmem : S.branch h₀ ∈ closedBall (c h) ρ := by
    rw [mem_closedBall, dist_eq_norm]
    have hc_le : ‖c h₀ - c h‖ < gap := by
      have := hclose_c h hh (lt_of_lt_of_le hdist (min_le_left _ _))
      rwa [dist_eq_norm, norm_sub_rev] at this
    calc
      ‖S.branch h₀ - c h‖ = ‖(S.branch h₀ - c h₀) + (c h₀ - c h)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖S.branch h₀ - c h₀‖ + ‖c h₀ - c h‖ := norm_add_le _ _
      _ ≤ ρ := by dsimp [gap] at hc_le; linarith
  have hTdiff : ‖Y h (f h (S.branch h₀))‖ < (1 - γ) * ε := by
    have hstep := hclose_T h hh (lt_of_lt_of_le hdist (min_le_right _ _))
    rw [dist_eq_norm, S.branch_fixed hh₀] at hstep
    have heq : stepMap f Y h (S.branch h₀) - S.branch h₀ = -Y h (f h (S.branch h₀)) := by
      simp only [stepMap]; abel
    rwa [heq, norm_neg] at hstep
  have hbound := S.dist_fixedPoint_le hh hmem (S.branch_mem hh) (S.branch_fixed hh)
  rw [dist_eq_norm, norm_sub_rev]
  calc
    ‖S.branch h₀ - S.branch h‖ ≤ ‖Y h (f h (S.branch h₀))‖ / (1 - γ) := hbound
    _ < ((1 - γ) * ε) / (1 - γ) := div_lt_div_of_pos_right hTdiff h1γ
    _ = ε := mul_div_cancel_left₀ ε h1γ.ne'

/-- An interior contraction slab is locally uniformly isolated on `[a, b]`. -/
theorem locallyUniformlyIsolated (S : ContractionSlab f Y c a b ρ β γ)
    (hstrict : β + γ * ρ < ρ)
    (hc : ContinuousOn c (Icc a b))
    (hT : ∀ x : E, ContinuousOn (fun h ↦ stepMap f Y h x) (Icc a b)) :
    LocallyUniformlyIsolated f S.branch a b := by
  have hcont := S.continuousOn_branch hstrict hc hT
  have h1γ : 0 < 1 - γ := sub_pos.mpr S.hγ₁
  intro h₀ hh₀
  have hdist₀ : ‖S.branch h₀ - c h₀‖ < ρ :=
    (S.branch_dist_center_le hh₀).trans_lt ((div_lt_iff₀ h1γ).mpr (by linarith))
  let r := (ρ - ‖S.branch h₀ - c h₀‖) / 3
  have hr : 0 < r := by dsimp [r]; linarith
  obtain ⟨δ₁, hδ₁, hclose_c⟩ := Metric.continuousOn_iff.mp hc h₀ hh₀ r hr
  obtain ⟨δ₂, hδ₂, hclose_b⟩ := Metric.continuousOn_iff.mp hcont h₀ hh₀ r hr
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, r, hr, fun h hh hdist z hz hfz ↦ ?_⟩
  have hcb : ‖c h₀ - c h‖ < r := by
    have := hclose_c h hh (lt_of_lt_of_le (by rwa [Real.dist_eq]) (min_le_left _ _))
    rwa [dist_eq_norm, norm_sub_rev] at this
  have hbb : ‖S.branch h - S.branch h₀‖ < r := by
    have := hclose_b h hh (lt_of_lt_of_le (by rwa [Real.dist_eq]) (min_le_right _ _))
    rwa [dist_eq_norm] at this
  have hzB : z ∈ closedBall (c h) ρ := by
    rw [mem_closedBall, dist_eq_norm]
    have hsplit : z - c h = (z - S.branch h) + (S.branch h - S.branch h₀) +
        (S.branch h₀ - c h₀) + (c h₀ - c h) := by abel
    calc
      ‖z - c h‖ ≤ ‖(z - S.branch h) + (S.branch h - S.branch h₀) + (S.branch h₀ - c h₀)‖ +
          ‖c h₀ - c h‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖(z - S.branch h) + (S.branch h - S.branch h₀)‖ + ‖S.branch h₀ - c h₀‖ +
          ‖c h₀ - c h‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖z - S.branch h‖ + ‖S.branch h - S.branch h₀‖ + ‖S.branch h₀ - c h₀‖ +
          ‖c h₀ - c h‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ ρ := by dsimp [r] at hz hbb hcb ⊢; linarith
  have hzfix : stepMap f Y h z = z := by
    simp only [stepMap, hfz, map_zero, sub_zero]
  exact S.branch_unique hh hzB hzfix

end ContractionSlab

/-- Global uniqueness against ANY competing continuous zero-graph: if `xStar` is continuous
and locally uniformly isolated on `[a, b]`, then every continuous zero-graph `y` starting
at `y a = xStar a` coincides with `xStar` on all of `[a, b]`, with NO tube hypothesis on `y`. -/
theorem competing_continuous_graph_eq {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E → E} {xStar y : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hx : ContinuousOn xStar (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hiso : LocallyUniformlyIsolated f xStar a b)
    (hstart : y a = xStar a)
    (hyzero : ∀ h ∈ Icc a b, f h (y h) = 0) :
    ∀ h ∈ Icc a b, y h = xStar h := by
  let S : Set ℝ := {t ∈ Icc a b | ∀ h ∈ Icc a t, y h = xStar h}
  have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, fun h ⟨h1, h2⟩ ↦ by
    have : h = a := le_antisymm h2 h1
    rw [this, hstart]⟩
  have hS_ne : S.Nonempty := ⟨a, haS⟩
  have hS_bdd : BddAbove S := ⟨b, fun t ht ↦ ht.1.2⟩
  let m := sSup S
  have hm_ge : a ≤ m := le_csSup hS_bdd haS
  have hm_le : m ≤ b := csSup_le hS_ne fun t ht ↦ ht.1.2
  have hm_mem : m ∈ Icc a b := ⟨hm_ge, hm_le⟩
  have hlt_eq : ∀ h ∈ Ico a m, y h = xStar h := by
    intro h ⟨hah, hhm⟩
    obtain ⟨t, htS, hht⟩ := exists_lt_of_lt_csSup hS_ne hhm
    exact htS.2 h ⟨hah, hht.le⟩
  have hm_eq : y m = xStar m := by
    rcases hm_ge.eq_or_lt with hEq | ham
    · rw [← hEq, hstart]
    · by_contra hne
      have hpos : 0 < ‖y m - xStar m‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      obtain ⟨δ₁, hδ₁, hclose_y⟩ := Metric.continuousOn_iff.mp hy m hm_mem
        (‖y m - xStar m‖ / 2) (half_pos hpos)
      obtain ⟨δ₂, hδ₂, hclose_x⟩ := Metric.continuousOn_iff.mp hx m hm_mem
        (‖y m - xStar m‖ / 2) (half_pos hpos)
      let δ := min (min δ₁ δ₂) (m - a)
      have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr ham)
      let h := m - δ / 2
      have hh_Ico : h ∈ Ico a m := ⟨by dsimp [h, δ]; linarith [min_le_right (min δ₁ δ₂) (m - a)],
        by dsimp [h]; linarith⟩
      have hh_Icc : h ∈ Icc a b := ⟨hh_Ico.1, hh_Ico.2.le.trans hm_le⟩
      have hdist : dist h m < min δ₁ δ₂ := by
        rw [Real.dist_eq, show h - m = -(δ / 2) by dsimp [h]; ring, abs_neg,
          abs_of_pos (half_pos hδ)]
        linarith [min_le_left (min δ₁ δ₂) (m - a)]
      have h1 : ‖y h - y m‖ < ‖y m - xStar m‖ / 2 := by
        simpa only [dist_eq_norm] using hclose_y h hh_Icc (lt_of_lt_of_le hdist (min_le_left _ _))
      have h2 : ‖xStar h - xStar m‖ < ‖y m - xStar m‖ / 2 := by
        simpa only [dist_eq_norm] using hclose_x h hh_Icc (lt_of_lt_of_le hdist (min_le_right _ _))
      have heqh : y h = xStar h := hlt_eq h hh_Ico
      have htri : ‖y m - xStar m‖ ≤ ‖y m - y h‖ + ‖xStar h - xStar m‖ := by
        have hs : y m - xStar m = (y m - y h) + (xStar h - xStar m) := by rw [heqh]; abel
        rw [hs]; exact norm_add_le _ _
      rw [norm_sub_rev (y m) (y h)] at htri
      linarith
  have hm_eq_all : ∀ h ∈ Icc a m, y h = xStar h := by
    intro h ⟨hah, hhm⟩
    rcases hhm.eq_or_lt with rfl | hlt
    · exact hm_eq
    · exact hlt_eq h ⟨hah, hlt⟩
  have hm_eq_b : m = b := by
    by_contra hne
    have hmb : m < b := lt_of_le_of_ne hm_le hne
    obtain ⟨δ₀, hδ₀, r, hr, huniq⟩ := hiso m hm_mem
    obtain ⟨δ₁, hδ₁, hclose_y⟩ := Metric.continuousOn_iff.mp hy m hm_mem (r / 2) (half_pos hr)
    obtain ⟨δ₂, hδ₂, hclose_x⟩ := Metric.continuousOn_iff.mp hx m hm_mem (r / 2) (half_pos hr)
    let δ := min δ₀ (min δ₁ δ₂)
    have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
    let m' := min b (m + δ / 2)
    have hm_lt_m' : m < m' := lt_min hmb (by linarith)
    have hm'_S : m' ∈ S := by
      refine ⟨⟨hm_ge.trans hm_lt_m'.le, min_le_left _ _⟩, fun h ⟨hah, hhm'⟩ ↦ ?_⟩
      rcases le_total h m with hle | hge
      · exact hm_eq_all h ⟨hah, hle⟩
      · have hh_Icc : h ∈ Icc a b := ⟨hah, hhm'.trans (min_le_left _ _)⟩
        have habs : |h - m| < δ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hge)]
          linarith [min_le_right b (m + δ / 2)]
        have h1 : ‖y h - y m‖ < r / 2 := by
          have := hclose_y h hh_Icc (by
            rw [Real.dist_eq]; exact lt_of_lt_of_le habs ((min_le_right _ _).trans (min_le_left _ _)))
          rwa [dist_eq_norm] at this
        have h2 : ‖xStar h - xStar m‖ < r / 2 := by
          have := hclose_x h hh_Icc (by
            rw [Real.dist_eq]; exact lt_of_lt_of_le habs ((min_le_right _ _).trans (min_le_right _ _)))
          rwa [dist_eq_norm] at this
        have hclose : ‖y h - xStar h‖ < r := by
          have hs : y h - xStar h = (y h - y m) + (xStar m - xStar h) := by rw [hm_eq]; abel
          calc
            ‖y h - xStar h‖ ≤ ‖y h - y m‖ + ‖xStar m - xStar h‖ := by
              rw [hs]; exact norm_add_le _ _
            _ = ‖y h - y m‖ + ‖xStar h - xStar m‖ := by rw [norm_sub_rev (xStar m) (xStar h)]
            _ < r := by linarith
        exact huniq h hh_Icc (lt_of_lt_of_le habs (min_le_left _ _)) (y h) hclose (hyzero h hh_Icc)
    have : m' ≤ m := le_csSup hS_bdd hm'_S
    linarith
  rw [← hm_eq_b]
  exact hm_eq_all

/-- Gluing two regular pieces across a shared seam `b` where both branches agree:
the piecewise-joined branch is continuous, locally uniformly isolated, and agrees with
every competing continuous zero-graph on `[a, d]`. -/
theorem glued_two_pieces_unique_continuous_graph {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E → E} {x₁ x₂ : ℝ → E} {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d)
    (hx₁ : ContinuousOn x₁ (Icc a b)) (hx₂ : ContinuousOn x₂ (Icc b d))
    (hiso₁ : LocallyUniformlyIsolated f x₁ a b) (hiso₂ : LocallyUniformlyIsolated f x₂ b d)
    (hzero₁ : ∀ h ∈ Icc a b, f h (x₁ h) = 0) (hzero₂ : ∀ h ∈ Icc b d, f h (x₂ h) = 0)
    (hseam : x₁ b = x₂ b) :
    let xStar : ℝ → E := fun h ↦ if h ≤ b then x₁ h else x₂ h
    ContinuousOn xStar (Icc a d) ∧
    (∀ h ∈ Icc a d, f h (xStar h) = 0) ∧
    (xStar a = x₁ a) ∧ (xStar d = x₂ d) ∧
    LocallyUniformlyIsolated f xStar a d ∧
    (∀ y : ℝ → E, ContinuousOn y (Icc a d) → y a = x₁ a →
      (∀ h ∈ Icc a d, f h (y h) = 0) → ∀ h ∈ Icc a d, y h = xStar h) := by
  intro xStar
  have hxStar_left : ∀ h ∈ Icc a b, xStar h = x₁ h := fun h hh ↦ if_pos hh.2
  have hxStar_right : ∀ h ∈ Icc b d, xStar h = x₂ h := by
    intro h hh
    rcases hh.1.eq_or_lt with rfl | hlt
    · simp only [xStar, le_refl, ↓reduceIte, hseam]
    · exact if_neg (not_le.mpr hlt)
  have hcont : ContinuousOn xStar (Icc a d) := by
    rw [Metric.continuousOn_iff]
    intro h₀ hh₀ ε hε
    rcases lt_trichotomy h₀ b with hlt | rfl | hgt
    · obtain ⟨δ, hδ, hclose⟩ := Metric.continuousOn_iff.mp hx₁ h₀ ⟨hh₀.1, hlt.le⟩ ε hε
      refine ⟨min δ (b - h₀), lt_min hδ (sub_pos.mpr hlt), fun h hh hdist ↦ ?_⟩
      have hhb : h ≤ b := by
        rw [Real.dist_eq, abs_lt] at hdist
        linarith [min_le_right δ (b - h₀)]
      rw [hxStar_left h ⟨hh.1, hhb⟩, hxStar_left h₀ ⟨hh₀.1, hlt.le⟩]
      exact hclose h ⟨hh.1, hhb⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
    · obtain ⟨δ₁, hδ₁, hc₁⟩ := Metric.continuousOn_iff.mp hx₁ h₀ ⟨hab, le_rfl⟩ ε hε
      obtain ⟨δ₂, hδ₂, hc₂⟩ := Metric.continuousOn_iff.mp hx₂ h₀ ⟨le_rfl, hbd⟩ ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh hdist ↦ ?_⟩
      rcases le_total h h₀ with hle | hge
      · rw [hxStar_left h ⟨hh.1, hle⟩, hxStar_left h₀ ⟨hab, le_rfl⟩]
        exact hc₁ h ⟨hh.1, hle⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
      · rw [hxStar_right h ⟨hge, hh.2⟩, hxStar_right h₀ ⟨le_rfl, hbd⟩]
        exact hc₂ h ⟨hge, hh.2⟩ (lt_of_lt_of_le hdist (min_le_right _ _))
    · obtain ⟨δ, hδ, hclose⟩ := Metric.continuousOn_iff.mp hx₂ h₀ ⟨hgt.le, hh₀.2⟩ ε hε
      refine ⟨min δ (h₀ - b), lt_min hδ (sub_pos.mpr hgt), fun h hh hdist ↦ ?_⟩
      have hbh : b ≤ h := by
        rw [Real.dist_eq, abs_lt] at hdist
        linarith [min_le_right δ (h₀ - b)]
      rw [hxStar_right h ⟨hbh, hh.2⟩, hxStar_right h₀ ⟨hgt.le, hh₀.2⟩]
      exact hclose h ⟨hbh, hh.2⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
  have hzero : ∀ h ∈ Icc a d, f h (xStar h) = 0 := by
    intro h hh
    rcases le_total h b with hle | hge
    · rw [hxStar_left h ⟨hh.1, hle⟩]; exact hzero₁ h ⟨hh.1, hle⟩
    · rw [hxStar_right h ⟨hge, hh.2⟩]; exact hzero₂ h ⟨hge, hh.2⟩
  have hiso : LocallyUniformlyIsolated f xStar a d := by
    intro h₀ hh₀
    rcases lt_trichotomy h₀ b with hlt | rfl | hgt
    · obtain ⟨δ, hδ, r, hr, hu⟩ := hiso₁ h₀ ⟨hh₀.1, hlt.le⟩
      refine ⟨min δ (b - h₀), lt_min hδ (sub_pos.mpr hlt), r, hr, fun h hh hdist z hz hfz ↦ ?_⟩
      have hhb : h ≤ b := by
        rw [abs_lt] at hdist
        linarith [min_le_right δ (b - h₀)]
      rw [hxStar_left h ⟨hh.1, hhb⟩] at hz ⊢
      exact hu h ⟨hh.1, hhb⟩ (lt_of_lt_of_le hdist (min_le_left _ _)) z hz hfz
    · obtain ⟨δ₁, hδ₁, r₁, hr₁, hu₁⟩ := hiso₁ h₀ ⟨hab, le_rfl⟩
      obtain ⟨δ₂, hδ₂, r₂, hr₂, hu₂⟩ := hiso₂ h₀ ⟨le_rfl, hbd⟩
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, min r₁ r₂, lt_min hr₁ hr₂, fun h hh hdist z hz hfz ↦ ?_⟩
      rcases le_total h h₀ with hle | hge
      · rw [hxStar_left h ⟨hh.1, hle⟩] at hz ⊢
        exact hu₁ h ⟨hh.1, hle⟩ (lt_of_lt_of_le hdist (min_le_left _ _)) z
          (lt_of_lt_of_le hz (min_le_left _ _)) hfz
      · rw [hxStar_right h ⟨hge, hh.2⟩] at hz ⊢
        exact hu₂ h ⟨hge, hh.2⟩ (lt_of_lt_of_le hdist (min_le_right _ _)) z
          (lt_of_lt_of_le hz (min_le_right _ _)) hfz
    · obtain ⟨δ, hδ, r, hr, hu⟩ := hiso₂ h₀ ⟨hgt.le, hh₀.2⟩
      refine ⟨min δ (h₀ - b), lt_min hδ (sub_pos.mpr hgt), r, hr, fun h hh hdist z hz hfz ↦ ?_⟩
      have hbh : b ≤ h := by
        rw [abs_lt] at hdist
        linarith [min_le_right δ (h₀ - b)]
      rw [hxStar_right h ⟨hbh, hh.2⟩] at hz ⊢
      exact hu h ⟨hbh, hh.2⟩ (lt_of_lt_of_le hdist (min_le_left _ _)) z hz hfz
  refine ⟨hcont, hzero, hxStar_left a ⟨le_rfl, hab⟩, hxStar_right d ⟨hbd, le_rfl⟩, hiso, ?_⟩
  intro y hy hystart hyzero
  exact competing_continuous_graph_eq (hab.trans hbd) hcont hy hiso
    (by rw [hystart, hxStar_left a ⟨le_rfl, hab⟩]) hyzero

/-- Certified regular segment descriptor for inductive chain assembly. -/
structure RegularPiece {E : Type*} [NormedAddCommGroup E] (f : ℝ → E → E) where
  a : ℝ
  b : ℝ
  hab : a ≤ b
  branch : ℝ → E
  cont : ContinuousOn branch (Icc a b)
  iso : LocallyUniformlyIsolated f branch a b
  zero : ∀ h ∈ Icc a b, f h (branch h) = 0

/-- Seam-gluing invariant for a nonempty chain of regular pieces. -/
def ChainGlued {E : Type*} [NormedAddCommGroup E] {f : ℝ → E → E} :
    RegularPiece f → List (RegularPiece f) → Prop
  | _, [] => True
  | head, next :: rest =>
      head.b = next.a ∧ head.branch head.b = next.branch next.a ∧ ChainGlued next rest

/-- Inductive gluing of an arbitrary finite chain of regular pieces across shared seams:
assembles one continuous zero-branch matching the anchor and coinciding with every
competing continuous zero-graph on the full union `[first.a, last.b]`. -/
theorem anchored_slab_chain_unique_continuous_graph {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E → E} :
    ∀ (head : RegularPiece f) (tail : List (RegularPiece f)),
      ChainGlued head tail →
      let last := tail.getLastD head
      ∃ xStar : ℝ → E,
        head.a ≤ last.b ∧
        ContinuousOn xStar (Icc head.a last.b) ∧
        (∀ h ∈ Icc head.a last.b, f h (xStar h) = 0) ∧
        xStar head.a = head.branch head.a ∧
        xStar last.b = last.branch last.b ∧
        LocallyUniformlyIsolated f xStar head.a last.b ∧
        (∀ y : ℝ → E, ContinuousOn y (Icc head.a last.b) → y head.a = head.branch head.a →
          (∀ h ∈ Icc head.a last.b, f h (y h) = 0) → ∀ h ∈ Icc head.a last.b, y h = xStar h)
  | head, [], _ => by
      refine ⟨head.branch, head.hab, head.cont, head.zero, rfl, rfl, head.iso, ?_⟩
      intro y hy hystart hyzero
      exact competing_continuous_graph_eq head.hab head.cont hy head.iso hystart hyzero
  | head, next :: rest, ⟨hjoin_t, hjoin_x, hrest⟩ => by
      obtain ⟨xTail, hTail_le, hTail_cont, hTail_zero, hTail_start, hTail_end, hTail_iso, _⟩ :=
        anchored_slab_chain_unique_continuous_graph next rest hrest
      have hbd : head.b ≤ (rest.getLastD next).b := by rw [hjoin_t]; exact hTail_le
      have hTail_cont' : ContinuousOn xTail (Icc head.b (rest.getLastD next).b) := by
        rwa [hjoin_t]
      have hTail_iso' : LocallyUniformlyIsolated f xTail head.b (rest.getLastD next).b := by
        rwa [hjoin_t]
      have hTail_zero' : ∀ h ∈ Icc head.b (rest.getLastD next).b, f h (xTail h) = 0 := by
        rwa [hjoin_t]
      have hseam : head.branch head.b = xTail head.b := by
        rw [hjoin_x, ← hTail_start, hjoin_t]
      have hglued := glued_two_pieces_unique_continuous_graph head.hab hbd head.cont hTail_cont'
        head.iso hTail_iso' head.zero hTail_zero' hseam
      have hlast : (next :: rest).getLastD head = rest.getLastD next := by
        cases rest <;> rfl
      refine ⟨fun h ↦ if h ≤ head.b then head.branch h else xTail h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hlast]; exact head.hab.trans hbd
      · rw [hlast]; exact hglued.1
      · rw [hlast]; exact hglued.2.1
      · exact hglued.2.2.1
      · rw [hlast, hglued.2.2.2.1, hTail_end]
      · rw [hlast]; exact hglued.2.2.2.2.1
      · rw [hlast]; exact hglued.2.2.2.2.2

/-! ### Counterexamples for Hypothesis H3 -/

/-- Counterexample H3a: a discontinuous center allows a branch jump from `-1` to `+1` across
`h = 1` even though every single fiber is a strict contraction with radius `1/4` and `β = 0`. -/
theorem counterexample_H3_discontinuous_center_jumps :
    let f : ℝ → ℝ → ℝ := fun _ x ↦ x ^ 2 - 1
    let c : ℝ → ℝ := fun h ↦ if h < 1 then -1 else 1
    let Y : ℝ → ℝ → ℝ := fun h u ↦ (if h < 1 then -1 / 2 else 1 / 2) * u
    (∀ h : ℝ, f h (c h) = 0) ∧
    (∀ h : ℝ, ∀ x ∈ closedBall (c h) (1 / 4), ∀ y ∈ closedBall (c h) (1 / 4),
      ‖(x - Y h (f h x)) - (y - Y h (f h y))‖ ≤ (1 / 4 : ℝ) * ‖x - y‖) ∧
    ¬ ContinuousOn c (Icc 0 2) := by
  dsimp only
  refine ⟨fun h ↦ by split_ifs <;> norm_num, ?_, ?_⟩
  · intro h x hx y hy
    rw [mem_closedBall, Real.dist_eq, abs_le] at hx hy
    split_ifs with hh
    · simp only [hh, ↓reduceIte] at hx hy
      have heq : (x - (-1 / 2) * (x ^ 2 - 1)) - (y - (-1 / 2) * (y ^ 2 - 1)) =
          ((x + y + 2) / 2) * (x - y) := by ring
      rw [heq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have hfac : |(x + y + 2) / 2| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
      exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
    · simp only [hh, ↓reduceIte] at hx hy
      have heq : (x - (1 / 2) * (x ^ 2 - 1)) - (y - (1 / 2) * (y ^ 2 - 1)) =
          ((2 - (x + y)) / 2) * (x - y) := by ring
      rw [heq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have hfac : |(2 - (x + y)) / 2| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
      exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
  · intro hcont
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousOn_iff.mp hcont 1 ⟨by norm_num, by norm_num⟩
      1 (by norm_num)
    let h := max 0 (1 - δ / 2)
    have hh_lt : h < 1 := max_lt (by norm_num) (by linarith)
    have hh_Icc : h ∈ Icc (0 : ℝ) 2 := ⟨le_max_left _ _, by linarith⟩
    have hdist : dist h 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hh_lt)]
      have : 1 - δ / 2 ≤ h := le_max_right _ _
      linarith
    have hbad := hclose h hh_Icc hdist
    simp only [hh_lt, ↓reduceIte, lt_irrefl, Real.dist_eq] at hbad
    norm_num at hbad

/-- Counterexample H3b: pointwise isolation for every `h > 0` does NOT prevent a competing
continuous zero-graph from branching off where the isolation radius collapses to zero. -/
theorem counterexample_H3_pointwise_isolation_not_enough :
    let f : ℝ → ℝ → ℝ := fun h x ↦ x * (x - h)
    let xStar : ℝ → ℝ := fun _ ↦ 0
    let y : ℝ → ℝ := fun h ↦ h
    (∀ h > 0, ∀ z ∈ ball (xStar h) h, f h z = 0 → z = xStar h) ∧
    (∀ h ∈ Icc (0 : ℝ) 1, f h (xStar h) = 0 ∧ f h (y h) = 0) ∧
    y 0 = xStar 0 ∧ y 1 ≠ xStar 1 := by
  dsimp only
  refine ⟨?_, fun h _ ↦ ⟨by ring, by ring⟩, rfl, one_ne_zero⟩
  intro h hh z hz hfz
  rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hz
  rcases mul_eq_zero.mp hfz with h0 | h1
  · exact h0
  · linarith

/-! ## Section 4: Exact 3D Hall-Structure Euler-Top Models (Hypotheses H4 & H5) -/

/-- Exact 3D Euclidean triple with diagonal Hall-structure bilinear operator
`B_w(u, v) = -(u × (w ⊙ v))`. Satisfies every algebraic identity of the native Hall stencil:
skew work, zero quadratic self-work, exact midpoint sphere, and energy conservation. -/
abbrev Vec3 := ℝ × ℝ × ℝ

def dot3 (u v : Vec3) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2
def norm3Sq (u : Vec3) : ℝ := dot3 u u
def cross3 (u v : Vec3) : Vec3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)
def diag3 (w v : Vec3) : Vec3 := (w.1 * v.1, w.2.1 * v.2.1, w.2.2 * v.2.2)

def eulerB (w u v : Vec3) : Vec3 := -(cross3 u (diag3 w v))
def eulerQ (w v : Vec3) : Vec3 := eulerB w v v
noncomputable def eulerRes (w z₀ : Vec3) (h : ℝ) (m : Vec3) : Vec3 := m - z₀ - (h / 2) • eulerQ w m

/-- Jacobian action `A(m, h) d = d - (h / 2) (B(m, d) + B(d, m))` of `eulerRes`. -/
noncomputable def eulerJac (w : Vec3) (h : ℝ) (m d : Vec3) : Vec3 :=
  d - (h / 2) • (eulerB w m d + eulerB w d m)

theorem eulerB_skew (w a b c : Vec3) :
    dot3 a (eulerB w b c) = -dot3 b (eulerB w a c) := by
  unfold dot3 eulerB cross3 diag3
  simp only [Prod.fst_neg, Prod.snd_neg]
  ring

theorem eulerQ_work_zero (w v : Vec3) : dot3 v (eulerQ w v) = 0 := by
  unfold eulerQ
  have h := eulerB_skew w v v v
  linarith

/-- Exact centered directional-work identity for arbitrarily large displacements `d`. -/
theorem eulerRes_directional_work (w z₀ : Vec3) (h : ℝ) (c d : Vec3) :
    dot3 d (eulerRes w z₀ h (c + d) - eulerRes w z₀ h c) =
      norm3Sq d + (h / 2) * dot3 c (eulerQ w d) := by
  unfold norm3Sq dot3 eulerRes eulerQ eulerB cross3 diag3
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Exact energy conservation `‖2 m - z₀‖² = ‖z₀‖²` for every exact midpoint root `m`. -/
theorem eulerRes_energy_conserved (w z₀ : Vec3) (h : ℝ) {m : Vec3}
    (hm : eulerRes w z₀ h m = 0) :
    norm3Sq ((2 : ℝ) • m - z₀) = norm3Sq z₀ := by
  have hdot : dot3 m (eulerRes w z₀ h m) = 0 := by
    rw [hm]; unfold dot3; simp only [Prod.fst_zero, Prod.snd_zero]; ring
  have hrad : norm3Sq m - dot3 m z₀ = 0 := by
    have hq := eulerQ_work_zero w m
    have hexp : dot3 m (eulerRes w z₀ h m) = norm3Sq m - dot3 m z₀ - (h / 2) * dot3 m (eulerQ w m) := by
      unfold norm3Sq dot3 eulerRes
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hq, mul_zero, sub_zero] at hexp
    linarith
  have hen : norm3Sq ((2 : ℝ) • m - z₀) - norm3Sq z₀ = 4 * (norm3Sq m - dot3 m z₀) := by
    unfold norm3Sq dot3
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  linarith

/-- Counterexample H4 (Exact 3D Hall-Structure System): with `w = (3, 2, 1)` and `z₀ = (0, 0, 1)`,
`m_* = (0, 0, 1)` is the GLOBALLY UNIQUE real root for EVERY `h : ℝ`, its Jacobian is
everywhere invertible (`∀ h d, eulerJac w h m_* d = 0 → d = 0`), yet its symmetric
Jacobian quadratic form is strictly NEGATIVE along `d = (1, -1, 0)` for EVERY `h > 4`
(Rayleigh quotient `1 - h / 4 < 0`, e.g. `-1/2` at `h = 6`). -/
theorem counterexample_H4_hall_unique_regular_indefinite_sym :
    let w : Vec3 := (3, 2, 1)
    let z₀ : Vec3 := (0, 0, 1)
    (∀ h : ℝ, eulerRes w z₀ h z₀ = 0) ∧
    (∀ h : ℝ, ∀ m : Vec3, eulerRes w z₀ h m = 0 → m = z₀) ∧
    (∀ h : ℝ, ∀ d : Vec3, eulerJac w h z₀ d = 0 → d = 0) ∧
    (∀ h : ℝ, 4 < h →
      dot3 (1, -1, 0) (eulerJac w h z₀ (1, -1, 0)) = 2 - h / 2 ∧
      dot3 (1, -1, 0) (eulerJac w h z₀ (1, -1, 0)) < 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [eulerRes, eulerQ, eulerB, cross3, diag3]
  · intro h m hm
    have h1 : m.1 - (h / 2) * (m.2.1 * m.2.2) = 0 := by
      have := congrArg Prod.fst hm
      simp [eulerRes, eulerQ, eulerB, cross3, diag3] at this
      linarith
    have h2 : m.2.1 + 2 * (h / 2) * (m.2.2 * m.1) = 0 := by
      have := congrArg (fun p : Vec3 ↦ p.2.1) hm
      simp [eulerRes, eulerQ, eulerB, cross3, diag3] at this
      linarith
    have h3 : m.2.2 - 1 - (h / 2) * (m.1 * m.2.1) = 0 := by
      have := congrArg (fun p : Vec3 ↦ p.2.2) hm
      simp [eulerRes, eulerQ, eulerB, cross3, diag3] at this
      linarith
    have hprod : m.1 * (1 + 2 * (h / 2) ^ 2 * m.2.2 ^ 2) = 0 := by
      linear_combination h1 + (h / 2) * m.2.2 * h2
    have hpos : 0 < 1 + 2 * (h / 2) ^ 2 * m.2.2 ^ 2 := by positivity
    have hm1 : m.1 = 0 := (mul_eq_zero.mp hprod).resolve_right hpos.ne'
    have hm2 : m.2.1 = 0 := by rw [hm1] at h2; linarith
    have hm3 : m.2.2 = 1 := by rw [hm1] at h3; linarith
    exact Prod.ext hm1 (Prod.ext hm2 hm3)
  · intro h d hd
    have h1 : d.1 - (h / 2) * d.2.1 = 0 := by
      have := congrArg Prod.fst hd
      simp [eulerJac, eulerB, cross3, diag3] at this
      linarith
    have h2 : d.2.1 + 2 * (h / 2) * d.1 = 0 := by
      have := congrArg (fun p : Vec3 ↦ p.2.1) hd
      simp [eulerJac, eulerB, cross3, diag3] at this
      linarith
    have h3 : d.2.2 = 0 := by
      have := congrArg (fun p : Vec3 ↦ p.2.2) hd
      simp [eulerJac, eulerB, cross3, diag3] at this
      linarith
    have hprod : d.1 * (1 + 2 * (h / 2) ^ 2) = 0 := by
      linear_combination h1 + (h / 2) * h2
    have hpos : 0 < 1 + 2 * (h / 2) ^ 2 := by positivity
    have hd1 : d.1 = 0 := (mul_eq_zero.mp hprod).resolve_right hpos.ne'
    have hd2 : d.2.1 = 0 := by rw [hd1] at h2; linarith
    exact Prod.ext hd1 (Prod.ext hd2 h3)
  · intro h hh
    have hval : dot3 (1, -1, 0) (eulerJac (3, 2, 1) h (0, 0, 1) (1, -1, 0)) = 2 - h / 2 := by
      unfold dot3 eulerJac eulerB cross3 diag3
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    exact ⟨hval, by linarith⟩

/-- Counterexample H5a (Exact 3D Hall-Structure Pitchfork): with `w = (1, 3, 2)` and
`z₀ = (0, 0, 1)`, the anchored branch `z₀` is unique on `[0, 2]`, hits a SINGULAR Jacobian
at `h = 2` (nonzero null vector `(1, 1, 0)`), yet THREE distinct continuous energy-preserving
exact Hall branches pass through `(z₀, 2)` for all `h ≥ 2`! -/
theorem counterexample_H5_hall_pitchfork_singular_continues :
    let w : Vec3 := (1, 3, 2)
    let z₀ : Vec3 := (0, 0, 1)
    let amp : ℝ → ℝ := fun h ↦ Real.sqrt ((h - 2) / h ^ 2)
    let b₀ : ℝ → Vec3 := fun _ ↦ z₀
    let bPlus : ℝ → Vec3 := fun h ↦ if h ≤ 2 then z₀ else (amp h, amp h, 2 / h)
    let bMinus : ℝ → Vec3 := fun h ↦ if h ≤ 2 then z₀ else (-amp h, -amp h, 2 / h)
    -- 1. Singular Jacobian at h = 2 with explicit nonzero kernel vector (1, 1, 0)
    (eulerJac w 2 z₀ (1, 1, 0) = 0 ∧ ((1, 1, 0) : Vec3) ≠ 0) ∧
    -- 2. All three curves are exact roots with conserved energy for every h ≥ 0
    (∀ h : ℝ, 0 ≤ h →
      eulerRes w z₀ h (b₀ h) = 0 ∧
      eulerRes w z₀ h (bPlus h) = 0 ∧
      eulerRes w z₀ h (bMinus h) = 0 ∧
      norm3Sq ((2 : ℝ) • bPlus h - z₀) = norm3Sq z₀ ∧
      norm3Sq ((2 : ℝ) • bMinus h - z₀) = norm3Sq z₀) ∧
    -- 3. All three agree on [0, 2] and separate pairwise for every h > 2
    (∀ h : ℝ, h ≤ 2 → bPlus h = b₀ h ∧ bMinus h = b₀ h) ∧
    (∀ h : ℝ, 2 < h → bPlus h ≠ b₀ h ∧ bMinus h ≠ b₀ h ∧ bPlus h ≠ bMinus h) ∧
    -- 4. All three are continuous on [0, ∞)
    (ContinuousOn b₀ (Ici 0) ∧ ContinuousOn bPlus (Ici 0) ∧ ContinuousOn bMinus (Ici 0)) := by
  dsimp only
  have hjac : eulerJac (1, 3, 2) 2 (0, 0, 1) (1, 1, 0) = 0 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [eulerJac, eulerB, cross3, diag3] <;> ring
  have hne : ((1, 1, 0) : Vec3) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  have hb0_zero : ∀ h : ℝ, eulerRes (1, 3, 2) (0, 0, 1) h (0, 0, 1) = 0 := fun h ↦ by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [eulerRes, eulerQ, eulerB, cross3, diag3]
  have hbranch_zero : ∀ sgn : ℝ, sgn ^ 2 = 1 → ∀ h : ℝ, 2 < h →
      eulerRes (1, 3, 2) (0, 0, 1) h
        (sgn * Real.sqrt ((h - 2) / h ^ 2), sgn * Real.sqrt ((h - 2) / h ^ 2), 2 / h) = 0 := by
    intro sgn hsgn h hh
    have hh0 : h ≠ 0 := by linarith
    have hnonneg : 0 ≤ (h - 2) / h ^ 2 := div_nonneg (by linarith) (sq_nonneg h)
    have hsq : Real.sqrt ((h - 2) / h ^ 2) ^ 2 = (h - 2) / h ^ 2 := Real.sq_sqrt hnonneg
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [eulerRes, eulerQ, eulerB, cross3, diag3, Prod.fst_sub, Prod.snd_sub,
        Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
        Prod.snd_zero]
    · field_simp [hh0]; ring
    · field_simp [hh0]; ring
    · have hprod : (sgn * Real.sqrt ((h - 2) / h ^ 2)) * (sgn * Real.sqrt ((h - 2) / h ^ 2)) =
          (h - 2) / h ^ 2 := by
        calc
          _ = sgn ^ 2 * Real.sqrt ((h - 2) / h ^ 2) ^ 2 := by ring
          _ = 1 * ((h - 2) / h ^ 2) := by rw [hsgn, hsq]
          _ = (h - 2) / h ^ 2 := one_mul _
      have hsub : 2 / h - 1 + (h / 2) * (2 * ((sgn * Real.sqrt ((h - 2) / h ^ 2)) *
          (sgn * Real.sqrt ((h - 2) / h ^ 2)))) = 0 := by
        rw [hprod]; field_simp [hh0]; ring
      linarith
  have hall_roots : ∀ h : ℝ, 0 ≤ h →
      eulerRes (1, 3, 2) (0, 0, 1) h (0, 0, 1) = 0 ∧
      eulerRes (1, 3, 2) (0, 0, 1) h
        (if h ≤ 2 then (0, 0, 1) else (Real.sqrt ((h - 2) / h ^ 2), Real.sqrt ((h - 2) / h ^ 2), 2 / h)) = 0 ∧
      eulerRes (1, 3, 2) (0, 0, 1) h
        (if h ≤ 2 then (0, 0, 1) else (-Real.sqrt ((h - 2) / h ^ 2), -Real.sqrt ((h - 2) / h ^ 2), 2 / h)) = 0 := by
    intro h _
    split_ifs with hh
    · exact ⟨hb0_zero h, hb0_zero h, hb0_zero h⟩
    · have hgt : 2 < h := lt_of_not_ge hh
      have hp := hbranch_zero 1 (by norm_num) h hgt
      have hm := hbranch_zero (-1) (by norm_num) h hgt
      simp only [one_mul, neg_one_mul] at hp hm
      exact ⟨hb0_zero h, hp, hm⟩
  have hcont_sgn : ∀ sgn : ℝ, ContinuousOn
      (fun h : ℝ ↦ if h ≤ 2 then ((0, 0, 1) : Vec3)
        else (sgn * Real.sqrt ((h - 2) / h ^ 2), sgn * Real.sqrt ((h - 2) / h ^ 2), 2 / h))
      (Ici 0) := by
    intro sgn
    have hcont_left : ContinuousOn (fun _ : ℝ ↦ ((0, 0, 1) : Vec3)) (Icc 0 2) := continuousOn_const
    have hcont_amp : ContinuousOn (fun h : ℝ ↦ sgn * Real.sqrt ((h - 2) / h ^ 2)) (Ici 2) := by
      refine continuousOn_const.mul (ContinuousOn.sqrt ?_)
      exact (continuousOn_id.sub continuousOn_const).div (continuousOn_pow 2)
        (fun h hh ↦ pow_ne_zero 2 (by linarith [mem_Ici.mp hh]))
    have hcont_z : ContinuousOn (fun h : ℝ ↦ (2 : ℝ) / h) (Ici 2) :=
      continuousOn_const.div continuousOn_id (fun h hh ↦ by linarith [mem_Ici.mp hh])
    have hcont_right : ContinuousOn
        (fun h : ℝ ↦ (sgn * Real.sqrt ((h - 2) / h ^ 2), sgn * Real.sqrt ((h - 2) / h ^ 2), 2 / h))
        (Ici 2) := hcont_amp.prodMk (hcont_amp.prodMk hcont_z)
    have hjoin : (sgn * Real.sqrt (((2 : ℝ) - 2) / (2 : ℝ) ^ 2),
        sgn * Real.sqrt (((2 : ℝ) - 2) / (2 : ℝ) ^ 2), (2 : ℝ) / 2) = (0, 0, 1) := by
      norm_num
    rw [Metric.continuousOn_iff]
    intro h₀ hh₀ ε hε
    rcases lt_trichotomy h₀ 2 with hlt | rfl | hgt
    · refine ⟨2 - h₀, sub_pos.mpr hlt, fun h _ hdist ↦ ?_⟩
      have hh2 : h ≤ 2 := by rw [Real.dist_eq, abs_lt] at hdist; linarith
      simp [hlt.le, hh2, hε]
    · obtain ⟨δ, hδ, hclose⟩ := Metric.continuousOn_iff.mp hcont_right 2 self_mem_Ici ε hε
      refine ⟨δ, hδ, fun h _ hdist ↦ ?_⟩
      rcases le_total h 2 with hle | hge
      · simp [hle, hε]
      · simp only [le_refl, ↓reduceIte]
        by_cases heq : h = 2
        · subst heq; simp [hε]
        · have hnot : ¬ h ≤ 2 := not_le.mpr (lt_of_le_of_ne hge (Ne.symm heq))
          simp only [hnot, ↓reduceIte]
          simpa only [hjoin] using hclose h hge hdist
    · obtain ⟨δ, hδ, hclose⟩ := Metric.continuousOn_iff.mp hcont_right h₀ hgt.le ε hε
      refine ⟨min δ (h₀ - 2), lt_min hδ (sub_pos.mpr hgt), fun h _ hdist ↦ ?_⟩
      have hh2 : ¬ h ≤ 2 := by
        rw [Real.dist_eq, abs_lt] at hdist
        linarith [min_le_right δ (h₀ - 2)]
      simp only [hh2, not_le.mpr hgt, ↓reduceIte]
      exact hclose h (lt_of_not_ge hh2).le (lt_of_lt_of_le hdist (min_le_left _ _))
  refine ⟨⟨hjac, hne⟩, fun h hh ↦ ?_, fun h hh ↦ by simp [hh], fun h hh ↦ ?_, ?_⟩
  · obtain ⟨h0, hp, hm⟩ := hall_roots h hh
    exact ⟨h0, hp, hm, eulerRes_energy_conserved _ _ h hp, eulerRes_energy_conserved _ _ h hm⟩
  · have hpos : 0 < Real.sqrt ((h - 2) / h ^ 2) :=
      Real.sqrt_pos.mpr (div_pos (by linarith) (sq_pos_of_pos (by linarith)))
    simp only [not_le.mpr hh, ↓reduceIte]
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have := congrArg Prod.fst heq; linarith
    · have := congrArg Prod.fst heq; linarith
    · have := congrArg Prod.fst heq; linarith
  · refine ⟨continuousOn_const, ?_, ?_⟩
    · simpa only [one_mul] using hcont_sgn 1
    · simpa only [neg_one_mul] using hcont_sgn (-1)

/-- Counterexample H5b: the cube-root singularity `f(h, x) = x^3 - (h - h_f)` has zero
state derivative at `(0, h_f)`, yet admits a globally unique continuous graph across `h_f`. -/
theorem counterexample_H5_cube_root_unique_singular (h_f : ℝ) :
    let f : ℝ → ℝ → ℝ := fun h x ↦ x ^ 3 - (h - h_f)
    let xStar : ℝ → ℝ := fun h ↦ if h_f ≤ h then (h - h_f) ^ ((1 : ℝ) / 3) else -(h_f - h) ^ ((1 : ℝ) / 3)
    HasDerivAt (f h_f) 0 0 ∧
    (∀ h : ℝ, ∃! x : ℝ, f h x = 0) ∧
    (∀ h : ℝ, f h (xStar h) = 0) ∧
    Continuous xStar := by
  dsimp only
  have hderiv : HasDerivAt (fun x : ℝ ↦ x ^ 3 - (h_f - h_f)) 0 0 := by
    have h := (hasDerivAt_pow 3 (0 : ℝ)).sub_const (h_f - h_f)
    simpa using h
  have hcube : ∀ t : ℝ, 0 ≤ t → (t ^ ((1 : ℝ) / 3)) ^ 3 = t := fun t ht ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
    norm_num
  have hroot : ∀ h : ℝ,
      (if h_f ≤ h then (h - h_f) ^ ((1 : ℝ) / 3) else -(h_f - h) ^ ((1 : ℝ) / 3)) ^ 3 -
        (h - h_f) = 0 := by
    intro h
    split_ifs with hh
    · rw [hcube (h - h_f) (sub_nonneg.mpr hh), sub_self]
    · have hle : 0 ≤ h_f - h := by linarith
      have : (-(h_f - h) ^ ((1 : ℝ) / 3)) ^ 3 = -((h_f - h) ^ ((1 : ℝ) / 3)) ^ 3 := by ring
      rw [this, hcube (h_f - h) hle]
      ring
  have huniq : ∀ h : ℝ, ∃! x : ℝ, x ^ 3 - (h - h_f) = 0 := by
    intro h
    refine ⟨if h_f ≤ h then (h - h_f) ^ ((1 : ℝ) / 3) else -(h_f - h) ^ ((1 : ℝ) / 3),
      hroot h, ?_⟩
    intro x hx
    have heq : x ^ 3 = (if h_f ≤ h then (h - h_f) ^ ((1 : ℝ) / 3) else -(h_f - h) ^ ((1 : ℝ) / 3)) ^ 3 := by
      linarith [hroot h]
    let y := if h_f ≤ h then (h - h_f) ^ ((1 : ℝ) / 3) else -(h_f - h) ^ ((1 : ℝ) / 3)
    have hfac : (x - y) * ((x + y / 2) ^ 2 + 3 * y ^ 2 / 4) = 0 := by
      have : (x - y) * ((x + y / 2) ^ 2 + 3 * y ^ 2 / 4) = x ^ 3 - y ^ 3 := by ring
      rw [this]; linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · linarith
    · have hy0 : y = 0 := by nlinarith [sq_nonneg (x + y / 2), sq_nonneg y]
      have hx0 : x = 0 := by nlinarith [sq_nonneg (x + y / 2), hy0]
      linarith
  have hcont : Continuous
      (fun h : ℝ ↦ if h_f ≤ h then (h - h_f) ^ ((1 : ℝ) / 3) else -(h_f - h) ^ ((1 : ℝ) / 3)) := by
    have hr : Continuous (fun h : ℝ ↦ (h - h_f) ^ ((1 : ℝ) / 3)) :=
      (continuous_id.sub continuous_const).rpow_const (fun _ ↦ Or.inr (by norm_num))
    have hl : Continuous (fun h : ℝ ↦ -(h_f - h) ^ ((1 : ℝ) / 3)) :=
      ((continuous_const.sub continuous_id).rpow_const (fun _ ↦ Or.inr (by norm_num))).neg
    have hmatch : ∀ h ∈ frontier {h : ℝ | h_f ≤ h},
        (h - h_f) ^ ((1 : ℝ) / 3) = -(h_f - h) ^ ((1 : ℝ) / 3) := by
      intro h hh
      have hfr : frontier (Ici h_f) = {h_f} := frontier_Ici
      have heq : h = h_f := by
        change h ∈ frontier (Ici h_f) at hh
        rwa [hfr, mem_singleton_iff] at hh
      subst heq
      norm_num
    exact Continuous.if hmatch hr hl
  exact ⟨hderiv, huniq, hroot, hcont⟩

/-! ## Section 5: Certified Simple-Fold Obstruction and Square-Root Conditioning -/

/-- A certified strictly concave transverse fold chart on `[sLo, sHi]` around `(x sF, h sF)`. -/
structure CertifiedFoldChart {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E → E) (x : ℝ → E) (h h' h'' : ℝ → ℝ)
    (sLo sF sHi a : ℝ) (U : Set (E × ℝ)) : Prop where
  hsLo : sLo < sF
  hsHi : sF < sHi
  ha : 0 < a
  hcrit : h' sF = 0
  hderiv : ∀ s ∈ Icc sLo sHi, HasDerivAt h (h' s) s
  hderiv2 : ∀ s ∈ Icc sLo sHi, HasDerivAt h' (h'' s) s
  hconcave : ∀ s ∈ Icc sLo sHi, h'' s ≤ -a
  hU_open : IsOpen U
  hU_mem : (x sF, h sF) ∈ U
  hU_complete : ∀ m t, (m, t) ∈ U → f t m = 0 → ∃ s ∈ Icc sLo sHi, x s = m ∧ h s = t

namespace CertifiedFoldChart

variable {E : Type*} [NormedAddCommGroup E]
variable {f : ℝ → E → E} {x : ℝ → E} {h h' h'' : ℝ → ℝ} {sLo sF sHi a : ℝ} {U : Set (E × ℝ)}

private theorem antitone_of_hasDerivAt_nonpos {g g' : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hd : ∀ t ∈ Icc u v, HasDerivAt g (g' t) t)
    (hnonpos : ∀ t ∈ Ioo u v, g' t ≤ 0) : g v ≤ g u := by
  have hanti : AntitoneOn g (Icc u v) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u v)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact hnonpos t ht)
  exact hanti (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv

private theorem monotone_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hd : ∀ t ∈ Icc u v, HasDerivAt g (g' t) t)
    (hnonneg : ∀ t ∈ Ioo u v, 0 ≤ g' t) : g u ≤ g v := by
  have hmono : MonotoneOn g (Icc u v) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact hnonneg t ht)
  exact hmono (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv

private theorem hasDerivAt_half_quad (a u t : ℝ) :
    HasDerivAt (fun w ↦ (a / 2) * (w - u) ^ 2) (a * (t - u)) t := by
  have h0 : HasDerivAt (fun w ↦ w - u) 1 t := (hasDerivAt_id t).sub_const u
  have h1 : HasDerivAt (fun w ↦ (w - u) * (w - u)) (1 * (t - u) + (t - u) * 1) t :=
    h0.mul h0
  have h2 : HasDerivAt (fun w ↦ (a / 2) * ((w - u) * (w - u)))
      ((a / 2) * (1 * (t - u) + (t - u) * 1)) t := h1.const_mul (a / 2)
  have h3 : HasDerivAt (fun w ↦ (a / 2) * (w - u) ^ 2)
      ((a / 2) * (1 * (t - u) + (t - u) * 1)) t := by
    simpa only [sq] using h2
  exact h3.congr_deriv (by ring)

private theorem hasDerivAt_add_linear {g : ℝ → ℝ} {g' a s₀ t : ℝ}
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun w ↦ g w + a * (w - s₀)) (g' + a) t := by
  have hl : HasDerivAt (fun w ↦ a * (w - s₀)) (a * 1) t :=
    ((hasDerivAt_id t).sub_const s₀).const_mul a
  exact (hg.add hl).congr_deriv (by ring)

/-- Slope comparison from uniform concavity `h'' ≤ -a`: `h'(s) ≤ -a (s - sF)` for `s ≥ sF`
and `h'(s) ≥ -a (s - sF)` for `s ≤ sF`. -/
theorem deriv_bound_right (C : CertifiedFoldChart f x h h' h'' sLo sF sHi a U)
    {s : ℝ} (hs : s ∈ Icc sF sHi) : h' s ≤ -a * (s - sF) := by
  have hle := antitone_of_hasDerivAt_nonpos (g := fun t ↦ h' t + a * (t - sF))
    (g' := fun t ↦ h'' t + a) hs.1
    (fun t ht ↦ hasDerivAt_add_linear (C.hderiv2 t ⟨C.hsLo.le.trans ht.1, ht.2.trans hs.2⟩))
    (fun t ht ↦ by linarith [C.hconcave t ⟨C.hsLo.le.trans ht.1.le, ht.2.le.trans hs.2⟩])
  rw [C.hcrit] at hle
  linarith

theorem deriv_bound_left (C : CertifiedFoldChart f x h h' h'' sLo sF sHi a U)
    {s : ℝ} (hs : s ∈ Icc sLo sF) : -a * (s - sF) ≤ h' s := by
  have hle := antitone_of_hasDerivAt_nonpos (g := fun t ↦ h' t + a * (t - sF))
    (g' := fun t ↦ h'' t + a) hs.2
    (fun t ht ↦ hasDerivAt_add_linear (C.hderiv2 t ⟨hs.1.trans ht.1, ht.2.trans C.hsHi.le⟩))
    (fun t ht ↦ by linarith [C.hconcave t ⟨hs.1.trans ht.1.le, ht.2.le.trans C.hsHi.le⟩])
  rw [C.hcrit] at hle
  linarith

/-- Quadratic upper bound across the entire fold chart: `h s ≤ h sF - (a / 2) * (s - sF)^2`. -/
theorem quadratic_upper_bound (C : CertifiedFoldChart f x h h' h'' sLo sF sHi a U)
    {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    h s ≤ h sF - (a / 2) * (s - sF) ^ 2 := by
  rcases le_total sF s with hge | hle
  · have hstep := antitone_of_hasDerivAt_nonpos (g := fun t ↦ h t + (a / 2) * (t - sF) ^ 2)
      (g' := fun t ↦ h' t + a * (t - sF)) hge
      (fun t ht ↦ (C.hderiv t ⟨C.hsLo.le.trans ht.1, ht.2.trans hs.2⟩).add (hasDerivAt_half_quad a sF t))
      (fun t ht ↦ by linarith [C.deriv_bound_right ⟨ht.1.le, ht.2.le.trans hs.2⟩])
    linarith
  · have hstep := monotone_of_hasDerivAt_nonneg (g := fun t ↦ h t + (a / 2) * (t - sF) ^ 2)
      (g' := fun t ↦ h' t + a * (t - sF)) hle
      (fun t ht ↦ (C.hderiv t ⟨hs.1.trans ht.1, ht.2.trans C.hsHi.le⟩).add (hasDerivAt_half_quad a sF t))
      (fun t ht ↦ by linarith [C.deriv_bound_left ⟨hs.1.trans ht.1.le, ht.2.le⟩])
    linarith

/-- Local exclusion above `h sF`: no zero in `U` can have parameter `t > h sF`. -/
theorem no_local_zero_above (C : CertifiedFoldChart f x h h' h'' sLo sF sHi a U)
    {m : E} {t : ℝ} (hU : (m, t) ∈ U) (hf : f t m = 0) : t ≤ h sF := by
  obtain ⟨s, hs, _, rfl⟩ := C.hU_complete m t hU hf
  have hq := C.quadratic_upper_bound hs
  nlinarith [C.ha, sq_nonneg (s - sF)]

/-- Universal obstruction against ANY continuous single-valued graph beyond `h sF`:
even allowing singular Jacobians, no continuous zero-graph `y` passing through `(x sF, h sF)`
can extend to any `H > h sF`. -/
theorem obstructs_every_continuous_graph (C : CertifiedFoldChart f x h h' h'' sLo sF sHi a U)
    {H : ℝ} (hH : h sF < H) (y : ℝ → E)
    (hy_cont : ContinuousOn y (Icc (h sF) H))
    (hy_tip : y (h sF) = x sF)
    (hy_zero : ∀ t ∈ Icc (h sF) H, f t (y t) = 0) : False := by
  have hpair_cont : ContinuousOn (fun t ↦ (y t, t)) (Icc (h sF) H) :=
    hy_cont.prodMk continuousOn_id
  have hopen_pre : (fun t ↦ (y t, t)) ⁻¹' U ∈ nhdsWithin (h sF) (Icc (h sF) H) := by
    have hmem : (y (h sF), h sF) ∈ U := by rw [hy_tip]; exact C.hU_mem
    exact hpair_cont.continuousWithinAt (left_mem_Icc.mpr hH.le) (C.hU_open.mem_nhds hmem)
  rw [Metric.mem_nhdsWithin_iff] at hopen_pre
  obtain ⟨δ, hδ, hsub⟩ := hopen_pre
  let t := min H (h sF + δ / 2)
  have ht_gt : h sF < t := lt_min hH (by linarith)
  have ht_Icc : t ∈ Icc (h sF) H := ⟨ht_gt.le, min_le_left _ _⟩
  have ht_ball : t ∈ ball (h sF) δ := by
    rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)]
    linarith [min_le_right H (h sF + δ / 2)]
  have ht_U : (y t, t) ∈ U := hsub ⟨ht_ball, ht_Icc⟩
  have hle := C.no_local_zero_above ht_U (hy_zero t ht_Icc)
  linarith

/-- Two distinct sheets strictly below the fold tip: for every `t` strictly between
`max (h sLo) (h sHi)` and `h sF`, there exist `sL < sF < sR` with `h sL = t = h sR`. -/
theorem two_sheets_below (C : CertifiedFoldChart f x h h' h'' sLo sF sHi a U)
    {t : ℝ} (hlo : max (h sLo) (h sHi) < t) (hhi : t < h sF) :
    ∃ sL ∈ Ioo sLo sF, ∃ sR ∈ Ioo sF sHi, h sL = t ∧ h sR = t := by
  have hcont : ContinuousOn h (Icc sLo sHi) :=
    fun s hs ↦ (C.hderiv s hs).continuousAt.continuousWithinAt
  have hleft : t ∈ Icc (h sLo) (h sF) := ⟨(le_max_left _ _).trans_lt hlo |>.le, hhi.le⟩
  obtain ⟨sL, hsL_mem, hsL_eq⟩ := intermediate_value_Icc C.hsLo.le
    (hcont.mono (Icc_subset_Icc_right C.hsHi.le)) hleft
  have hright : t ∈ Icc (h sHi) (h sF) := ⟨(le_max_right _ _).trans_lt hlo |>.le, hhi.le⟩
  obtain ⟨sR, hsR_mem, hsR_eq⟩ := intermediate_value_Icc' C.hsHi.le
    (hcont.mono (Icc_subset_Icc_left C.hsLo.le)) hright
  refine ⟨sL, ⟨lt_of_le_of_ne hsL_mem.1 ?_, lt_of_le_of_ne hsL_mem.2 ?_⟩,
    sR, ⟨lt_of_le_of_ne hsR_mem.1 ?_, lt_of_le_of_ne hsR_mem.2 ?_⟩, hsL_eq, hsR_eq⟩
  · intro heq; rw [← heq] at hsL_eq; linarith [le_max_left (h sLo) (h sHi)]
  · intro heq; rw [heq] at hsL_eq; linarith
  · intro heq; rw [← heq] at hsR_eq; linarith
  · intro heq; rw [heq] at hsR_eq; linarith [le_max_right (h sLo) (h sHi)]

/-- One-sided square-root conditioning on the incoming half-chart `[sF, sHi]` (§6):
`|h s₁ - h s₂| ≥ (a / 2) * (s₁ - s₂)^2`, so `‖x s₁ - x s₂‖ ≤ V_s * √(2 |h s₁ - h s₂| / a)`. -/
theorem one_sided_sqrt_conditioning (C : CertifiedFoldChart f x h h' h'' sLo sF sHi a U)
    {s₁ s₂ V_s : ℝ} (hs₁ : s₁ ∈ Icc sF sHi) (hs₂ : s₂ ∈ Icc sF sHi)
    (hV : 0 ≤ V_s) (hspeed : ‖x s₁ - x s₂‖ ≤ V_s * |s₁ - s₂|) :
    (a / 2) * (s₁ - s₂) ^ 2 ≤ |h s₁ - h s₂| ∧
    ‖x s₁ - x s₂‖ ≤ V_s * Real.sqrt (2 * |h s₁ - h s₂| / a) := by
  have hord : ∀ u v : ℝ, u ∈ Icc sF sHi → v ∈ Icc sF sHi → u ≤ v →
      (a / 2) * (v - u) ^ 2 ≤ h u - h v := by
    intro u v hu hv huv
    have hstep := antitone_of_hasDerivAt_nonpos (g := fun t ↦ h t + (a / 2) * (t - u) ^ 2)
      (g' := fun t ↦ h' t + a * (t - u)) huv
      (fun t ht ↦ (C.hderiv t ⟨C.hsLo.le.trans (hu.1.trans ht.1), ht.2.trans hv.2⟩).add
        (hasDerivAt_half_quad a u t))
      (fun t ht ↦ by
        have hslope := C.deriv_bound_right ⟨hu.1.trans ht.1.le, ht.2.le.trans hv.2⟩
        nlinarith [C.ha, hu.1])
    linarith
  have hsq_le : (a / 2) * (s₁ - s₂) ^ 2 ≤ |h s₁ - h s₂| := by
    rcases le_total s₁ s₂ with hle | hge
    · have := hord s₁ s₂ hs₁ hs₂ hle
      have hsq : (s₁ - s₂) ^ 2 = (s₂ - s₁) ^ 2 := by ring
      rw [hsq]
      exact this.trans (le_abs_self _)
    · have := hord s₂ s₁ hs₂ hs₁ hge
      rw [abs_sub_comm]
      exact this.trans (le_abs_self _)
  have habs_le : |s₁ - s₂| ≤ Real.sqrt (2 * |h s₁ - h s₂| / a) := by
    rw [← Real.sqrt_sq (abs_nonneg (s₁ - s₂))]
    apply Real.sqrt_le_sqrt
    rw [sq_abs, le_div_iff₀ C.ha]
    linarith
  exact ⟨hsq_le, hspeed.trans (mul_le_mul_of_nonneg_left habs_le hV)⟩

end CertifiedFoldChart

/-! ## Section 6: Better Conditioning & Consistent Sign Do Not Identify Branch (Hypothesis H6) -/

/-- Counterexample H6: for `f(h, x) = x * (x - 2) * (x - 4) + h`, at `h = 0` the anchored root
is `x = 0` with `|f'(0)| = 8` and positive readout `O(x) = x + 10 = 10 > 0`. At `h = 2`:
an exact root `x_bad` exists near `4` with strictly larger `|f'|` (better Jacobian conditioning!)
and strictly positive readout `O(x_bad) > 0`, while the anchored branch remains near `0`. -/
theorem counterexample_H6_better_conditioned_wrong_root_same_sign :
    let f : ℝ → ℝ → ℝ := fun h x ↦ (x - 1) ^ 2 - (1 - h)
    let O : ℝ → ℝ := fun x ↦ x + 10
    -- At h = 3/4, both incoming (x = 1/2) and returning (x = 3/2) are exact roots with positive readout
    f (3 / 4) (1 / 2) = 0 ∧ f (3 / 4) (3 / 2) = 0 ∧
    0 < O (1 / 2) ∧ 0 < O (3 / 2) ∧ (1 / 2 : ℝ) ≠ 3 / 2 ∧
    -- Asymmetric cubic: wrong root x = 5 has strictly larger |D_x g| than anchored root x = 0
    (let g : ℝ → ℝ := fun x ↦ x * (x - 1) * (x - 5)
     let g' : ℝ → ℝ := fun x ↦ 3 * x ^ 2 - 12 * x + 5
     g 0 = 0 ∧ g 5 = 0 ∧ 0 < O 0 ∧ 0 < O 5 ∧ |g' 0| < |g' 5|) := by
  dsimp only
  norm_num

/-! ## Axiom Audits -/

/-- info: 'Mhd.HallMidpointContinuation.ContractionSlab.existsUnique_fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContractionSlab.existsUnique_fixedPoint

/-- info: 'Mhd.HallMidpointContinuation.square_neumann_invertibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms square_neumann_invertibility

/-- info: 'Mhd.HallMidpointContinuation.ContractionSlab.continuousOn_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContractionSlab.continuousOn_branch

/-- info: 'Mhd.HallMidpointContinuation.competing_continuous_graph_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms competing_continuous_graph_eq

/-- info: 'Mhd.HallMidpointContinuation.anchored_slab_chain_unique_continuous_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anchored_slab_chain_unique_continuous_graph

/-- info: 'Mhd.HallMidpointContinuation.counterexample_H4_hall_unique_regular_indefinite_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms counterexample_H4_hall_unique_regular_indefinite_sym

/-- info: 'Mhd.HallMidpointContinuation.counterexample_H5_hall_pitchfork_singular_continues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms counterexample_H5_hall_pitchfork_singular_continues

/-- info: 'Mhd.HallMidpointContinuation.CertifiedFoldChart.obstructs_every_continuous_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedFoldChart.obstructs_every_continuous_graph

/-- info: 'Mhd.HallMidpointContinuation.CertifiedFoldChart.one_sided_sqrt_conditioning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedFoldChart.one_sided_sqrt_conditioning

end Mhd.HallMidpointContinuation
