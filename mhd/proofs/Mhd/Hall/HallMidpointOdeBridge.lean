import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete-to-Continuous Hall ODE Certification: Hypotheses and Counterexamples

This module formalizes the difficult analytical bridge from an accepted chain
of implicit Hall midpoint updates to the exact continuous-time semidiscrete
Hall ODE `z' = L z + Q(z)` and its signed fluctuation-helicity exchange
`∫ q(z(t)) dt`. It is organized around five explicit hypotheses, each
tested by an exact counterexample alongside the sharp theorem that survives:

- **H1 (Unsquared error-energy Grönwall & seam jumps)**:
  From a one-sided squared error derivative `d/dt ‖e‖² ≤ 2 a ‖e‖² + 2 δ ‖e‖`,
  passing `φ_ε = √(‖e‖² + ε²) → ‖e‖` yields the unsquared exponential tube
  (`norm_tube_le_of_sq_deriv` and `norm_tube_le_zero_growth`), and multi-slab
  composition propagates explicit seam jumps (`piecewise_slab_tube_induction`).
  Omitting a seam jump allows a zero-defect piecewise comparator to hide
  arbitrary terminal error (`counterexample_H1_omitted_seam_jump`).
- **H2 (Order preservation: cubic Hermite vs linear vs refuted quartics)**:
  For any quadratic ODE `f(z) = L z + B z z`, the exact secant identity
  `f(b) - f(a) = f'(m)(b - a)` holds (`quadratic_secant_eq_midpoint_deriv`).
  Linear interpolation incurs an `O(h)` defect (`linear_defect_exact`) and an
  exact `(h/12) q(Δ)` quadrature offset (`linear_rate_integral_gap`). Endpoint
  cubic Hermite matches endpoints and slopes, absorbs inexact Faraday defects
  with exact `L¹` weight `1` (`cubic_hermite_inexact_weight`), and cancels both
  `O(1)` and `O(h)` residuals (`cubic_hermite_exact_step_order_two`).
  Forcing a quartic through the arithmetic midpoint injects an `O(h)` defect
  (`counterexample_H2a_arithmetic_midpoint_quartic_loses_order`), and enforcing
  the midpoint derivative `v₄'(t + h/2) = f(m)` is algebraically impossible
  whenever `Q(Δ) ≠ 0` (`counterexample_H2b_midpoint_slope_quartic_inconsistent`).
- **H3 (Discrete energy conservation vs continuous helicity sign)**:
  Exact Control B (`y' = 10 J₂ y`, `q = (y₁² - y₂²)/10`, `T = 1`) proves
  that a single exact energy-conserving implicit midpoint step gives strictly
  negative exchange `-3/845 < 0` while the exact continuous ODE exchange is
  strictly positive `sin(20)/200 > 0`
  (`counterexample_H3_control_b_opposite_sign_exact_midpoint`).
  The sharp Cayley-vs-exponential phase chord bound is `|x|³ / 12`
  (`cayley_exp_phase_lag_le`, `cayley_exp_chord_le`).
- **H4 (Energy-aware readouts, inexact Faraday telescope, and crossover)**:
  Conservation `‖z‖ ≤ E` sharpens quadratic readout propagation to
  `min(L(2 V + η) η, L(E + V) η)` (`energy_aware_quadratic_diff_le`), inexact
  midpoint steps obey `H(b) - H(a) = h q(m) + 2 M_H(m, d)`
  (`inexact_midpoint_helicity_telescope`), and the zero-growth endpoint-vs-rate
  crossover uses `T / 2` rather than `T` (`endpoint_vs_rate_crossover_zero_alpha`).
  Omitting the Faraday correction `2 M_H(m, d)` can flip the sign
  (`counterexample_H4_omitted_faraday_helicity_flips_sign`).
- **H5 (Exact finite-horizon DWR identity & dual counterexamples)**:
  Exact quadraticity gives a zero-asymptotic-remainder DWR identity
  (`exact_quadratic_dwr_identity`). Both omitting `q(e)` at `v = 0`
  (`counterexample_H5a_linearized_dwr_misses_quadratic`) and dropping the
  incoming boundary term after a slab-local dual reset
  (`counterexample_H5b_slab_reset_dual_misses_boundary_term`) are unsound.
-/

namespace Mhd.HallMidpointOdeBridge

open MeasureTheory Set Filter

/-! ## Section 1: Unsquared Error-Energy Grönwall & Seam Jumps (Hypothesis H1) -/

private theorem hasDerivAt_regNorm {g : ℝ → ℝ} {t g' ε : ℝ} (hε : 0 < ε) (hg0 : 0 ≤ g t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ Real.sqrt (g s + ε ^ 2))
      (g' / (2 * Real.sqrt (g t + ε ^ 2))) t := by
  have hpos : 0 < g t + ε ^ 2 := by positivity
  exact (hg.add_const (ε ^ 2)).sqrt hpos.ne'

/-- **H1 (Sharp theorem, `a ≠ 0`)**: If a nonnegative squared-error function `g(t) = ‖e(t)‖²`
satisfies `g'(t) ≤ 2 a g(t) + 2 δ √(g(t))` on `[t₀, t₁]` with `δ ≥ 0` and `a ≠ 0`, then
`√(g(t₁)) ≤ exp(a (t₁ - t₀)) √(g(t₀)) + δ (exp(a (t₁ - t₀)) - 1) / a`.
Works for both `a > 0` and `a < 0` by regularizing `φ_ε = √(g + ε²)` and sending `ε → 0⁺`. -/
theorem norm_tube_le_of_sq_deriv {t₀ t₁ a δ : ℝ} (ht : t₀ ≤ t₁) (ha : a ≠ 0) (hδ : 0 ≤ δ)
    {g g' : ℝ → ℝ}
    (hg_nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ g t)
    (hg_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt g (g' t) t)
    (hineq : ∀ t ∈ Icc t₀ t₁, g' t ≤ 2 * a * g t + 2 * δ * Real.sqrt (g t)) :
    Real.sqrt (g t₁) ≤
      Real.exp (a * (t₁ - t₀)) * Real.sqrt (g t₀) +
        δ * ((Real.exp (a * (t₁ - t₀)) - 1) / a) := by
  -- Prove for every ε > 0 an ε-perturbed upper bound, then take ε → 0⁺.
  have h_eps : ∀ ε : ℝ, 0 < ε →
      Real.sqrt (g t₁ + ε ^ 2) ≤
        Real.exp (a * (t₁ - t₀)) * Real.sqrt (g t₀ + ε ^ 2) +
          (δ + |a| * ε) * ((Real.exp (a * (t₁ - t₀)) - 1) / a) := by
    intro ε hε
    let φ : ℝ → ℝ := fun t ↦ Real.sqrt (g t + ε ^ 2)
    let c : ℝ := δ + |a| * ε
    let ψ : ℝ → ℝ := fun t ↦ Real.exp (-a * (t - t₀)) * (φ t + c / a)
    have hψ_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt ψ
        (Real.exp (-a * (t - t₀)) *
          ((g' t / (2 * φ t)) - a * φ t - c)) t := by
      intro t hmem
      have hφ := hasDerivAt_regNorm hε (hg_nonneg t hmem) (hg_deriv t hmem)
      have hexp : HasDerivAt (fun s ↦ Real.exp (-a * (s - t₀)))
          (Real.exp (-a * (t - t₀)) * (-a)) t := by
        have hlin : HasDerivAt (fun s ↦ -a * (s - t₀)) (-a) t := by
          simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-a)
        simpa [mul_comm] using hlin.exp
      have hsum : HasDerivAt (fun s ↦ φ s + c / a) (g' t / (2 * φ t)) t :=
        hφ.add_const (c / a)
      refine (hexp.mul hsum).congr_deriv ?_
      have hca : a * (c / a) = c := mul_div_cancel₀ c ha
      linear_combination -Real.exp (-a * (t - t₀)) * hca
    have hψ_nonpos : ∀ t ∈ Icc t₀ t₁,
        Real.exp (-a * (t - t₀)) * ((g' t / (2 * φ t)) - a * φ t - c) ≤ 0 := by
      intro t hmem
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
      have hφ_pos : 0 < φ t := Real.sqrt_pos.mpr (by have := hg_nonneg t hmem; positivity)
      have hφ_sq : φ t ^ 2 = g t + ε ^ 2 := Real.sq_sqrt (by have := hg_nonneg t hmem; positivity)
      have hsqrt_le : Real.sqrt (g t) ≤ φ t :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      have hε_le : ε ≤ φ t := by
        have : ε ^ 2 ≤ g t + ε ^ 2 := by linarith [hg_nonneg t hmem]
        simpa [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt this
      have hnum : g' t ≤ 2 * a * (φ t) ^ 2 + 2 * c * φ t := by
        have h1 := hineq t hmem
        have h2 : 2 * δ * Real.sqrt (g t) ≤ 2 * δ * φ t :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        have h3 : -2 * a * ε ^ 2 ≤ 2 * |a| * ε * φ t := by
          have habs : -a ≤ |a| := neg_le_abs a
          have hε2 : ε ^ 2 ≤ ε * φ t := by nlinarith
          nlinarith [sq_nonneg ε, abs_nonneg a]
        have ha_eq : 2 * a * g t = 2 * a * φ t ^ 2 - 2 * a * ε ^ 2 := by
          have : g t = φ t ^ 2 - ε ^ 2 := by linarith [hφ_sq]
          rw [this]; ring
        dsimp only [c]
        linarith [h1, h2, h3, ha_eq]
      rw [sub_le_iff_le_add, zero_add, sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < 2 * φ t)]
      have hmul_eq : (c + a * φ t) * (2 * φ t) = 2 * a * φ t ^ 2 + 2 * c * φ t := by ring
      linarith [hnum, hmul_eq]
    have hanti : AntitoneOn ψ (Icc t₀ t₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) ?_ ?_ ?_
      · exact fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht ↦ (hψ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hψ_deriv t (interior_subset ht)).deriv]
        exact hψ_nonpos t (interior_subset ht)
    have hle : ψ t₁ ≤ ψ t₀ := hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    dsimp only [ψ] at hle
    simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hle
    have hmul : φ t₁ + c / a ≤ Real.exp (a * (t₁ - t₀)) * (φ t₀ + c / a) := by
      have hpos : 0 < Real.exp (a * (t₁ - t₀)) := Real.exp_pos _
      have h1 := mul_le_mul_of_nonneg_left hle hpos.le
      rw [← mul_assoc, ← Real.exp_add] at h1
      have hzero : a * (t₁ - t₀) + -a * (t₁ - t₀) = 0 := by ring
      rw [hzero, Real.exp_zero, one_mul] at h1
      exact h1
    have hrearr : φ t₁ ≤ Real.exp (a * (t₁ - t₀)) * φ t₀ + c * ((Real.exp (a * (t₁ - t₀)) - 1) / a) := by
      have : Real.exp (a * (t₁ - t₀)) * (φ t₀ + c / a) - c / a =
          Real.exp (a * (t₁ - t₀)) * φ t₀ + c * ((Real.exp (a * (t₁ - t₀)) - 1) / a) := by
        field_simp [ha]
        ring
      linarith
    exact hrearr
  -- Pass ε → 0⁺ using continuity of √(g + ε²) and linear dependence on ε.
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ Real.sqrt (g t₁ + ε ^ 2)) (nhdsWithin 0 (Ioi 0))
      (nhds (Real.sqrt (g t₁))) := by
    have hcont : Continuous (fun ε : ℝ ↦ Real.sqrt (g t₁ + ε ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))
    have ht0 : Tendsto (fun ε : ℝ ↦ Real.sqrt (g t₁ + ε ^ 2)) (nhds (0 : ℝ))
        (nhds (Real.sqrt (g t₁ + (0 : ℝ) ^ 2))) := hcont.continuousAt.tendsto
    simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun ε : ℝ ↦
      Real.exp (a * (t₁ - t₀)) * Real.sqrt (g t₀ + ε ^ 2) +
        (δ + |a| * ε) * ((Real.exp (a * (t₁ - t₀)) - 1) / a))
      (nhdsWithin 0 (Ioi 0))
      (nhds (Real.exp (a * (t₁ - t₀)) * Real.sqrt (g t₀) +
        δ * ((Real.exp (a * (t₁ - t₀)) - 1) / a))) := by
    have hcont : Continuous (fun ε : ℝ ↦
        Real.exp (a * (t₁ - t₀)) * Real.sqrt (g t₀ + ε ^ 2) +
          (δ + |a| * ε) * ((Real.exp (a * (t₁ - t₀)) - 1) / a)) :=
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2)))).add
        ((continuous_const.add (continuous_const.mul continuous_id)).mul continuous_const)
    have ht0 := hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
    simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_zero] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ h_eps ε hε)

/-- **H1 (Sharp theorem, `a = 0` nonsingular branch)**: When `g'(t) ≤ 2 δ √(g(t))` on `[t₀, t₁]`,
`√(g(t₁)) ≤ √(g(t₀)) + δ (t₁ - t₀)`. -/
theorem norm_tube_le_zero_growth {t₀ t₁ δ : ℝ} (ht : t₀ ≤ t₁) (hδ : 0 ≤ δ)
    {g g' : ℝ → ℝ}
    (hg_nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ g t)
    (hg_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt g (g' t) t)
    (hineq : ∀ t ∈ Icc t₀ t₁, g' t ≤ 2 * δ * Real.sqrt (g t)) :
    Real.sqrt (g t₁) ≤ Real.sqrt (g t₀) + δ * (t₁ - t₀) := by
  have h_eps : ∀ ε : ℝ, 0 < ε →
      Real.sqrt (g t₁ + ε ^ 2) ≤ Real.sqrt (g t₀ + ε ^ 2) + δ * (t₁ - t₀) := by
    intro ε hε
    let ψ : ℝ → ℝ := fun t ↦ Real.sqrt (g t + ε ^ 2) - δ * t
    have hψ_deriv : ∀ t ∈ Icc t₀ t₁,
        HasDerivAt ψ (g' t / (2 * Real.sqrt (g t + ε ^ 2)) - δ) t := by
      intro t hmem
      have hφ := hasDerivAt_regNorm hε (hg_nonneg t hmem) (hg_deriv t hmem)
      have hlin : HasDerivAt (fun s ↦ δ * s) δ t := by
        simpa using (hasDerivAt_id t).const_mul δ
      exact hφ.sub hlin
    have hanti : AntitoneOn ψ (Icc t₀ t₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) ?_ ?_ ?_
      · exact fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht ↦ (hψ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hmem := interior_subset ht
        rw [(hψ_deriv t hmem).deriv]
        have hφ_pos : 0 < Real.sqrt (g t + ε ^ 2) :=
          Real.sqrt_pos.mpr (by have := hg_nonneg t hmem; positivity)
        have hsqrt_le : Real.sqrt (g t) ≤ Real.sqrt (g t + ε ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
        rw [sub_nonpos, div_le_iff₀ (by positivity)]
        have h1 := hineq t hmem
        have h2 : 2 * δ * Real.sqrt (g t) ≤ 2 * δ * Real.sqrt (g t + ε ^ 2) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        linarith
    have hle := hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    dsimp only [ψ] at hle
    linarith
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ Real.sqrt (g t₁ + ε ^ 2)) (nhdsWithin 0 (Ioi 0))
      (nhds (Real.sqrt (g t₁))) := by
    have hcont : Continuous (fun ε : ℝ ↦ Real.sqrt (g t₁ + ε ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))
    have ht0 := hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
    simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ Real.sqrt (g t₀ + ε ^ 2) + δ * (t₁ - t₀))
      (nhdsWithin 0 (Ioi 0)) (nhds (Real.sqrt (g t₀) + δ * (t₁ - t₀))) := by
    have hcont : Continuous (fun ε : ℝ ↦ Real.sqrt (g t₀ + ε ^ 2) + δ * (t₁ - t₀)) :=
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).add continuous_const
    have ht0 := hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
    simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero] at ht0
    exact ht0.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ h_eps ε hε)

/-- **H1 (Sharp multi-slab composition with explicit seam jumps)**:
If each slab satisfies `e_out k ≤ expFactor k * (e_in k) + defectTerm k` with `expFactor k ≥ 0`
and seam jump `e_in (k + 1) ≤ e_out k + jump k`, then the scalar recursion
`η (k + 1) = expFactor k * (η k + jump k) + defectTerm k` encloses every slab endpoint. -/
theorem piecewise_slab_tube_induction {n : ℕ}
    {e_out expFactor defectTerm jump : ℕ → ℝ}
    (hexp : ∀ k, 0 ≤ expFactor k)
    (h0 : e_out 0 ≤ r₀)
    (hstep : ∀ k < n, e_out (k + 1) ≤ expFactor k * (e_out k + jump k) + defectTerm k) :
    let η : ℕ → ℝ := Nat.rec r₀ (fun k prev ↦ expFactor k * (prev + jump k) + defectTerm k)
    e_out n ≤ η n := by
  intro η
  induction n with
  | zero => exact h0
  | succ k ih =>
    have hprev := ih (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
    have hcur := hstep k (Nat.lt_succ_self k)
    have hmul : expFactor k * (e_out k + jump k) ≤ expFactor k * (η k + jump k) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hprev (jump k)) (hexp k)
    change e_out (k + 1) ≤ expFactor k * (η k + jump k) + defectTerm k
    linarith

/-- **Counterexample H1 (Omitted seam jump)**:
For any target error `J > 0`, on `z' = 0` (`z(t) = 0`), the piecewise-constant comparator
`v(t) = 0` on `[0, 1/2)` and `v(t) = J` on `[1/2, 1]` has zero ODE defect `v' - 0 = 0`
at every point of `(0, 1/2) ∪ (1/2, 1)` and zero initial error `|z(0) - v(0)| = 0`, yet
terminal error `|z(1) - v(1)| = J`, refuting any jump-blind slab tube. -/
theorem counterexample_H1_omitted_seam_jump (J : ℝ) (hJ : 0 < J) :
    let z : ℝ → ℝ := fun _ ↦ 0
    let v : ℝ → ℝ := fun t ↦ if t < 1 / 2 then 0 else J
    |z 0 - v 0| = 0 ∧
    (∀ t ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt v 0 t) ∧
    (∀ t ∈ Ioo (1 / 2 : ℝ) 1, HasDerivAt v 0 t) ∧
    |z 1 - v 1| = J := by
  intro z v
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [z, v]
    have h0 : (0 : ℝ) < 1 / 2 := by norm_num
    rw [if_pos h0, sub_self, abs_zero]
  · intro t ht
    have hev : v =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht.2] with s (hs : s < 1 / 2)
      dsimp only [v]
      exact if_pos hs
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · intro t ht
    have hev : v =ᶠ[nhds t] fun _ ↦ J := by
      filter_upwards [Ioi_mem_nhds ht.1] with s (hs : 1 / 2 < s)
      dsimp only [v]
      exact if_neg (not_lt.mpr hs.le)
    exact (hasDerivAt_const t J).congr_of_eventuallyEq hev
  · dsimp only [z, v]
    have hnot : ¬ (1 : ℝ) < 1 / 2 := by norm_num
    rw [if_neg hnot, zero_sub, abs_neg, abs_of_pos hJ]

/-! ## Section 2: Cubic Hermite vs Linear vs Refuted Quartics (Hypothesis H2) -/

section QuadraticOde

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A general quadratic ODE `f(z) = L z + B z z` on a real vector space `E`,
matching `f(z) = L_g z + B(z, z)` of the semidiscrete native Hall ODE. -/
structure QuadraticVectorField (E : Type*) [AddCommGroup E] [Module ℝ E] where
  L : E →ₗ[ℝ] E
  B : E →ₗ[ℝ] E →ₗ[ℝ] E

namespace QuadraticVectorField

def eval (F : QuadraticVectorField E) (z : E) : E := F.L z + F.B z z

def quad (F : QuadraticVectorField E) (z : E) : E := F.B z z

/-- Fréchet derivative `f'(m) v = L v + B m v + B v m`. -/
def derivAt (F : QuadraticVectorField E) (m : E) : E →ₗ[ℝ] E :=
  F.L + F.B m + F.B.flip m

/-- **H2 (Exact quadratic secant identity, Eq. 4.1)**:
For every `a, b : E`, `f(b) - f(a) = f'((a + b) / 2) (b - a)` identically. -/
theorem secant_eq_midpoint_deriv (F : QuadraticVectorField E) (a b : E) :
    F.eval b - F.eval a =
      F.derivAt ((1 / 2 : ℝ) • (a + b)) (b - a) := by
  simp only [eval, derivAt, LinearMap.add_apply, LinearMap.flip_apply,
    map_add, map_sub, map_smul, LinearMap.smul_apply, smul_add]
  module

/-- Exact expansion of `f(m + w)` around any midpoint `m`:
`f(m + w) = f(m) + f'(m) w + Q(w)`. -/
theorem eval_add (F : QuadraticVectorField E) (m w : E) :
    F.eval (m + w) = F.eval m + F.derivAt m w + F.quad w := by
  simp only [eval, derivAt, quad, LinearMap.add_apply, LinearMap.flip_apply,
    map_add]
  module

/-- **H2 (Linear comparator exact residual, Eq. 4.2)**:
On centered coordinate `u ∈ [-1/2, 1/2]`, `v₁(u) = m + u Δ` with `Δ = b - a`,
`m = (a + b)/2`, and Faraday defect `d = Δ - h f(m)` has scaled defect
`h (dv₁/dt - f(v₁)) = d - h u f'(m) Δ - h u² Q(Δ)`. -/
theorem linear_defect_exact (F : QuadraticVectorField E) (a b : E) (h u : ℝ) :
    let m := (1 / 2 : ℝ) • (a + b)
    let Δ := b - a
    let d := Δ - h • F.eval m
    Δ - h • F.eval (m + u • Δ) =
      d - (h * u) • F.derivAt m Δ - (h * u ^ 2) • F.quad Δ := by
  intro m Δ d
  rw [F.eval_add]
  have hQ : F.quad (u • Δ) = (u ^ 2) • F.quad Δ := by
    simp only [quad, map_smul, LinearMap.smul_apply, smul_smul, sq]
  rw [hQ, map_smul]
  dsimp only [d]
  simp only [smul_add, smul_smul]
  module

/-- **H2 (Endpoint cubic Hermite polynomial, Eq. 4.6)**:
In centered coordinate `u = (t - t_n) / h - 1/2 ∈ [-1/2, 1/2]`,
`v₃(u) = m + u Δ + (u² - 1/4) c + (u³ - u/4) k₃` with `c = (h/2)(f(b) - f(a))`
and `k₃ = (h/2) Q(Δ) - 2 d`. -/
noncomputable def cubicHermite (F : QuadraticVectorField E) (a b : E) (h u : ℝ) : E :=
  let m := (1 / 2 : ℝ) • (a + b)
  let Δ := b - a
  let d := Δ - h • F.eval m
  let c := (h / 2) • (F.eval b - F.eval a)
  let k₃ := (h / 2) • F.quad Δ - (2 : ℝ) • d
  m + u • Δ + (u ^ 2 - 1 / 4) • c + (u ^ 3 - u / 4) • k₃

/-- Scaled `u`-derivative `h · (dv₃/dt)` of `cubicHermite`. -/
noncomputable def cubicHermiteDeriv (F : QuadraticVectorField E) (a b : E) (h u : ℝ) : E :=
  let Δ := b - a
  let m := (1 / 2 : ℝ) • (a + b)
  let d := Δ - h • F.eval m
  let c := (h / 2) • (F.eval b - F.eval a)
  let k₃ := (h / 2) • F.quad Δ - (2 : ℝ) • d
  Δ + (2 * u) • c + (3 * u ^ 2 - 1 / 4) • k₃

/-- **H2 (Sharp theorem)**: Endpoint cubic Hermite matches `a, b` and endpoint slopes `h f(a), h f(b)`
for ALL exact or inexact steps `(a, b, h)`. -/
theorem cubicHermite_endpoint_values_and_slopes (F : QuadraticVectorField E) (a b : E) (h : ℝ) :
    F.cubicHermite a b h (-1 / 2) = a ∧
    F.cubicHermite a b h (1 / 2) = b ∧
    F.cubicHermiteDeriv a b h (-1 / 2) = h • F.eval a ∧
    F.cubicHermiteDeriv a b h (1 / 2) = h • F.eval b := by
  have hm_sub : (1 / 2 : ℝ) • (a + b) + (-1 / 2 : ℝ) • (b - a) = a := by module
  have hm_add : (1 / 2 : ℝ) • (a + b) + (1 / 2 : ℝ) • (b - a) = b := by module
  have hsum_eval : F.eval a + F.eval b =
      (2 : ℝ) • F.eval ((1 / 2 : ℝ) • (a + b)) + (1 / 2 : ℝ) • F.quad (b - a) := by
    have ha' : a = (1 / 2 : ℝ) • (a + b) + (-1 / 2 : ℝ) • (b - a) := hm_sub.symm
    have hb' : b = (1 / 2 : ℝ) • (a + b) + (1 / 2 : ℝ) • (b - a) := hm_add.symm
    have hfa : F.eval a = F.eval ((1 / 2 : ℝ) • (a + b)) +
        F.derivAt ((1 / 2 : ℝ) • (a + b)) ((-1 / 2 : ℝ) • (b - a)) +
        F.quad ((-1 / 2 : ℝ) • (b - a)) := by
      conv_lhs => rw [ha']
      exact F.eval_add _ _
    have hfb : F.eval b = F.eval ((1 / 2 : ℝ) • (a + b)) +
        F.derivAt ((1 / 2 : ℝ) • (a + b)) ((1 / 2 : ℝ) • (b - a)) +
        F.quad ((1 / 2 : ℝ) • (b - a)) := by
      conv_lhs => rw [hb']
      exact F.eval_add _ _
    rw [hfa, hfb]
    simp only [quad, map_smul, LinearMap.smul_apply, smul_smul]
    module
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cubicHermite
    dsimp only
    have h1 : ((-1 / 2 : ℝ) ^ 2 - 1 / 4) = 0 := by norm_num
    have h2 : ((-1 / 2 : ℝ) ^ 3 - (-1 / 2 : ℝ) / 4) = 0 := by norm_num
    rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero]
    exact hm_sub
  · unfold cubicHermite
    dsimp only
    have h1 : ((1 / 2 : ℝ) ^ 2 - 1 / 4) = 0 := by norm_num
    have h2 : ((1 / 2 : ℝ) ^ 3 - (1 / 2 : ℝ) / 4) = 0 := by norm_num
    rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero]
    exact hm_add
  · unfold cubicHermiteDeriv
    dsimp only
    have h1 : 2 * (-1 / 2 : ℝ) = -1 := by norm_num
    have h2 : 3 * (-1 / 2 : ℝ) ^ 2 - 1 / 4 = 1 / 2 := by norm_num
    rw [h1, h2]
    have hlin : h • F.eval a + h • F.eval b =
        (2 * h) • F.eval ((1 / 2 : ℝ) • (a + b)) + (h / 2) • F.quad (b - a) := by
      rw [← smul_add, hsum_eval, smul_add, smul_smul, smul_smul]
      have c1 : h * 2 = 2 * h := by ring
      have c2 : h * (1 / 2) = h / 2 := by ring
      rw [c1, c2]
    have hlhs : b - a + (-1 : ℝ) • (h / 2) • (F.eval b - F.eval a) +
        (1 / 2 : ℝ) • ((h / 2) • F.quad (b - a) - (2 : ℝ) • (b - a - h • F.eval ((1 / 2 : ℝ) • (a + b)))) =
        (1 / 2 : ℝ) • ((2 * h) • F.eval ((1 / 2 : ℝ) • (a + b)) + (h / 2) • F.quad (b - a)) -
        (1 / 2 : ℝ) • (h • F.eval b - h • F.eval a) := by module
    rw [hlhs, ← hlin]
    module
  · unfold cubicHermiteDeriv
    dsimp only
    have h1 : 2 * (1 / 2 : ℝ) = 1 := by norm_num
    have h2 : 3 * (1 / 2 : ℝ) ^ 2 - 1 / 4 = 1 / 2 := by norm_num
    rw [h1, h2]
    have hlin : h • F.eval a + h • F.eval b =
        (2 * h) • F.eval ((1 / 2 : ℝ) • (a + b)) + (h / 2) • F.quad (b - a) := by
      rw [← smul_add, hsum_eval, smul_add, smul_smul, smul_smul]
      have c1 : h * 2 = 2 * h := by ring
      have c2 : h * (1 / 2) = h / 2 := by ring
      rw [c1, c2]
    have hlhs : b - a + (1 : ℝ) • (h / 2) • (F.eval b - F.eval a) +
        (1 / 2 : ℝ) • ((h / 2) • F.quad (b - a) - (2 : ℝ) • (b - a - h • F.eval ((1 / 2 : ℝ) • (a + b)))) =
        (1 / 2 : ℝ) • ((2 * h) • F.eval ((1 / 2 : ℝ) • (a + b)) + (h / 2) • F.quad (b - a)) +
        (1 / 2 : ℝ) • (h • F.eval b - h • F.eval a) := by module
    rw [hlhs, ← hlin]
    module

/-- **H2 (Exact `O(h²)` cancellation for exact-step cubic Hermite, linear ODE case)**:
On any linear ODE `f(z) = L z` with exact midpoint step `b - a = h L m`,
the scaled cubic Hermite residual `h (v₃' - L v₃)` has **zero `O(h)` and zero `O(h²)` terms**,
equaling exactly `h³ (1/8 - u²/2) L³ m` (`v₃' - L v₃ = h² (1/8 - u²/2) L³ m = O(h²)`). -/
theorem cubicHermite_linear_exact_step_residual (L : E →ₗ[ℝ] E) (a b : E) (h u : ℝ)
    (hstep : b - a = h • L ((1 / 2 : ℝ) • (a + b))) :
    let F : QuadraticVectorField E := ⟨L, 0⟩
    F.cubicHermiteDeriv a b h u - h • F.eval (F.cubicHermite a b h u) =
      (h ^ 3 * (1 / 8 - u ^ 2 / 2)) • (L (L (L ((1 / 2 : ℝ) • (a + b))))) := by
  intro F
  let m := (1 / 2 : ℝ) • (a + b)
  have hQ0 : ∀ x : E, F.quad x = 0 := fun x ↦ by simp [F, quad]
  have hd0 : b - a - h • F.eval m = 0 := by
    simp [F, eval, m, hstep]
  have hc : (h / 2) • (L b - L a) = (h ^ 2 / 2) • L (L m) := by
    rw [← map_sub, hstep, map_smul, smul_smul]
    congr 1; ring
  unfold cubicHermiteDeriv cubicHermite
  dsimp only
  simp only [m] at hd0 hc ⊢
  rw [hd0, hQ0]
  simp only [F, eval, LinearMap.zero_apply, add_zero, smul_zero, sub_self]
  rw [hc, hstep]
  simp only [map_add, map_smul, smul_add, smul_smul]
  module

/-- **H2 (Exact `L¹` absorption weight for inexact Faraday defects)**:
The Faraday defect `d = b - a - h f(m)` enters `dv₃/dt` multiplied by `(3/2 - 6 u²)/h`,
which is nonnegative on `[-1/2, 1/2]` and has exact integral `1`, so `d` contributes
at most `‖d‖` to the whole-slab `L¹` defect integral with no extra nonlinear solve. -/
theorem cubicHermite_inexact_weight :
    (∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ (3 / 2 : ℝ) - 6 * u ^ 2) ∧
    (∫ u in (-1 / 2 : ℝ)..(1 / 2), ((3 / 2 : ℝ) - 6 * u ^ 2)) = 1 := by
  constructor
  · intro u hu
    have hsq : u ^ 2 ≤ 1 / 4 := by nlinarith [hu.1, hu.2]
    linarith
  · have hd : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ (3 / 2) * x - 2 * x ^ 3)
        ((3 / 2 : ℝ) - 6 * u ^ 2) u := by
      intro u
      have h1 : HasDerivAt (fun x : ℝ ↦ (3 / 2 : ℝ) * x) (3 / 2) u := by
        simpa using (hasDerivAt_id u).const_mul (3 / 2 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) * x ^ 3) (6 * u ^ 2) u :=
        ((hasDerivAt_pow 3 u).const_mul (2 : ℝ)).congr_deriv (by norm_num; ring)
      exact h1.sub h2
    have hint : IntervalIntegrable (fun x : ℝ ↦ (3 / 2 : ℝ) - 6 * x ^ 2) volume (-1 / 2) (1 / 2) :=
      (continuous_const.sub (continuous_const.mul (continuous_pow 2))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hint]
    norm_num

/-- **H2 (Linear comparator quadrature offset, Eq. 4.3)**:
For any symmetric bilinear observable `q(z) = M(z, z)`, integrating `q` along the linear
segment `v₁(s) = (1 - s) a + s b` on `[0, 1]` adds the exact `O(h²)` offset `(1/12) q(b - a)`
to the midpoint value `q((a + b)/2)`. -/
theorem linear_rate_integral_gap (M : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hM : ∀ u v : E, M u v = M v u) (a b : E) :
    (∫ s in (0 : ℝ)..1, M ((1 - s) • a + s • b) ((1 - s) • a + s • b)) =
      M ((1 / 2 : ℝ) • (a + b)) ((1 / 2 : ℝ) • (a + b)) +
        (1 / 12 : ℝ) * M (b - a) (b - a) := by
  let m := (1 / 2 : ℝ) • (a + b)
  let Δ := b - a
  have hseg : ∀ s : ℝ, (1 - s) • a + s • b = m + (s - 1 / 2) • Δ := fun s ↦ by
    dsimp only [m, Δ]; module
  have hexp : ∀ s : ℝ, M ((1 - s) • a + s • b) ((1 - s) • a + s • b) =
      M m m + 2 * (s - 1 / 2) * M m Δ + (s - 1 / 2) ^ 2 * M Δ Δ := by
    intro s
    rw [hseg s]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hM Δ m]
    ring
  simp_rw [hexp]
  have hd : ∀ s : ℝ, HasDerivAt
      (fun x : ℝ ↦ M m m * x + M m Δ * (x - 1 / 2) ^ 2 + (M Δ Δ / 3) * (x - 1 / 2) ^ 3)
      (M m m + 2 * (s - 1 / 2) * M m Δ + (s - 1 / 2) ^ 2 * M Δ Δ) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ ↦ M m m * x) (M m m) s := by
      simpa using (hasDerivAt_id s).const_mul (M m m)
    have h2 : HasDerivAt (fun x : ℝ ↦ M m Δ * (x - 1 / 2) ^ 2) (2 * (s - 1 / 2) * M m Δ) s :=
      ((((hasDerivAt_id s).sub_const (1 / 2 : ℝ)).pow 2).const_mul (M m Δ)).congr_deriv
        (by norm_num; ring)
    have h3 : HasDerivAt (fun x : ℝ ↦ (M Δ Δ / 3) * (x - 1 / 2) ^ 3)
        ((s - 1 / 2) ^ 2 * M Δ Δ) s :=
      ((((hasDerivAt_id s).sub_const (1 / 2 : ℝ)).pow 3).const_mul (M Δ Δ / 3)).congr_deriv
        (by norm_num; ring)
    exact (h1.add h2).add h3
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ M m m + 2 * (s - 1 / 2) * M m Δ + (s - 1 / 2) ^ 2 * M Δ Δ) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hint]
  ring

/-- **Counterexample H2a (Refutation of the arithmetic-midpoint quartic, Eq. 4.9-4.10)**:
The unique quartic `v₄(u) = v₃(u) + 4 c (u² - 1/4)²` matching endpoints, endpoint slopes, AND
the arithmetic midpoint `v₄(0) = m` has `u`-derivative `v₃'(u) + 16 u (u² - 1/4) c`.
On any linear ODE `f(z) = L z` with exact midpoint step `b - a = h L m`, its scaled defect
`h (dv₄/dt - L v₄)` injects an exact `O(h²)` term `8 h² u (u² - 1/4) L² m`, so the physical
ODE defect `dv₄/dt - L v₄` is `O(h)` (`8 h u (u² - 1/4) L² m + O(h²)`) rather than `O(h²)`.
At `u = 1 / 4`, the physical defect equals `-(3 / 8) h L² m + O(h²)`. -/
theorem counterexample_H2a_arithmetic_midpoint_quartic_loses_order
    (L : E →ₗ[ℝ] E) (a b : E) (h u : ℝ)
    (hstep : b - a = h • L ((1 / 2 : ℝ) • (a + b))) :
    let F : QuadraticVectorField E := ⟨L, 0⟩
    let m := (1 / 2 : ℝ) • (a + b)
    let c := (h / 2) • (F.eval b - F.eval a)
    let v₄ := fun s : ℝ ↦ F.cubicHermite a b h s + (4 * (s ^ 2 - 1 / 4) ^ 2) • c
    let v₄' := fun s : ℝ ↦ F.cubicHermiteDeriv a b h s + (16 * s * (s ^ 2 - 1 / 4)) • c
    v₄ 0 = m ∧
    v₄' u - h • F.eval (v₄ u) =
      (8 * h ^ 2 * u * (u ^ 2 - 1 / 4)) • (L (L m)) +
      (h ^ 3 * ((1 / 8 - u ^ 2 / 2) - 2 * (u ^ 2 - 1 / 4) ^ 2)) • (L (L (L m))) := by
  intro F m c v₄ v₄'
  have hQ0 : ∀ x : E, F.quad x = 0 := fun x ↦ by simp [F, quad]
  have hd0 : b - a - h • F.eval m = 0 := by simp [F, eval, m, hstep]
  have hc : c = (h ^ 2 / 2) • L (L m) := by
    dsimp only [c]
    have hdiff : F.eval b - F.eval a = L (b - a) := by simp [F, eval, map_sub]
    rw [hdiff, hstep, map_smul, smul_smul]
    congr 1; ring
  constructor
  · dsimp only [v₄, cubicHermite]
    simp only [m] at hd0 ⊢
    rw [hd0, hQ0]
    simp only [smul_zero, sub_self, zero_smul, add_zero]
    dsimp only [c]
    module
  · have hlin := cubicHermite_linear_exact_step_residual L a b h u hstep
    dsimp only [v₄, v₄']
    have hFeval : F.eval (F.cubicHermite a b h u + (4 * (u ^ 2 - 1 / 4) ^ 2) • c) =
        F.eval (F.cubicHermite a b h u) + (4 * (u ^ 2 - 1 / 4) ^ 2) • L c := by
      simp [F, eval, map_add, map_smul]
    rw [hFeval, smul_add]
    have hrearr :
        F.cubicHermiteDeriv a b h u + (16 * u * (u ^ 2 - 1 / 4)) • c -
          (h • F.eval (F.cubicHermite a b h u) + h • (4 * (u ^ 2 - 1 / 4) ^ 2) • L c) =
        (F.cubicHermiteDeriv a b h u - h • F.eval (F.cubicHermite a b h u)) +
          (16 * u * (u ^ 2 - 1 / 4)) • c - (4 * h * (u ^ 2 - 1 / 4) ^ 2) • L c := by
      simp only [smul_smul]; module
    have hLc : L c = (h ^ 2 / 2) • L (L (L m)) := by rw [hc, map_smul]
    rw [hrearr, hlin, hLc, hc]
    simp only [smul_smul]
    have c1 : 16 * u * (u ^ 2 - 1 / 4) * (h ^ 2 / 2) = 8 * h ^ 2 * u * (u ^ 2 - 1 / 4) := by ring
    have c2 : h ^ 3 * (1 / 8 - u ^ 2 / 2) - 4 * h * (u ^ 2 - 1 / 4) ^ 2 * (h ^ 2 / 2) =
        h ^ 3 * ((1 / 8 - u ^ 2 / 2) - 2 * (u ^ 2 - 1 / 4) ^ 2) := by ring
    rw [c1]
    have hsub : (h ^ 3 * (1 / 8 - u ^ 2 / 2)) • L (L (L m)) +
        (8 * h ^ 2 * u * (u ^ 2 - 1 / 4)) • L (L m) -
        (4 * h * (u ^ 2 - 1 / 4) ^ 2 * (h ^ 2 / 2)) • L (L (L m)) =
        (8 * h ^ 2 * u * (u ^ 2 - 1 / 4)) • L (L m) +
        (h ^ 3 * (1 / 8 - u ^ 2 / 2) - 4 * h * (u ^ 2 - 1 / 4) ^ 2 * (h ^ 2 / 2)) • L (L (L m)) := by
      module
    rw [hsub, c2]

/-- **Counterexample H2b (Algebraic impossibility of the midpoint-slope quartic, §4.5)**:
Every quartic matching endpoints and endpoint slopes has the form `w(u) = v₃(u) + (u² - 1/4)² • λ`
for some vector `λ : E`. Because `d/du (u² - 1/4)² = 4 u (u² - 1/4)` vanishes at `u = 0`,
`w'(0) = v₃'(0) = h f(m) - (h/8) Q(Δ) + (3/2) d` is completely independent of `λ`!
In particular, on an exact step (`d = 0`) with `Q(Δ) ≠ 0` and `h ≠ 0`, **no** choice of `λ`
can satisfy midpoint slope collocation `w'(0) = h f(m)`. -/
theorem counterexample_H2b_midpoint_slope_quartic_inconsistent
    (F : QuadraticVectorField E) (a b : E) (h : ℝ) :
    let m := (1 / 2 : ℝ) • (a + b)
    let Δ := b - a
    let d := Δ - h • F.eval m
    ∀ (lam : E),
      F.cubicHermiteDeriv a b h 0 + (4 * (0 : ℝ) * ((0 : ℝ) ^ 2 - 1 / 4)) • lam =
        h • F.eval m - (h / 8) • F.quad Δ + (3 / 2 : ℝ) • d := by
  intro m Δ d lam
  simp only [mul_zero, zero_mul, zero_smul, add_zero]
  unfold cubicHermiteDeriv
  dsimp only [m, Δ, d]
  have h1 : (2 * (0 : ℝ)) = 0 := by norm_num
  have h2 : (3 * (0 : ℝ) ^ 2 - 1 / 4) = -1 / 4 := by norm_num
  rw [h1, h2, zero_smul, add_zero]
  module

/-- Concrete scalar witness for H2b: on `f(x) = x²` (`L = 0, B u v = u * v`), `h = 2`,
`a = 0, b = 2` (`m = 1, f(m) = 1`, `Δ = 2 = h f(m)` is an exact midpoint step with `Q(Δ) = 4 ≠ 0`),
no quartic matching endpoints and endpoint slopes can satisfy `w'(0) = h f(m)`. -/
theorem counterexample_H2b_scalar_witness :
    let F : QuadraticVectorField ℝ := ⟨0, LinearMap.mul ℝ ℝ⟩
    (2 : ℝ) - 0 = (2 : ℝ) • F.eval ((1 / 2 : ℝ) • (0 + 2)) ∧
    ∀ lam : ℝ,
      F.cubicHermiteDeriv 0 2 2 0 + (4 * (0 : ℝ) * ((0 : ℝ) ^ 2 - 1 / 4)) • lam ≠
        (2 : ℝ) • F.eval ((1 / 2 : ℝ) • (0 + 2)) := by
  intro F
  constructor
  · simp [F, QuadraticVectorField.eval]
  · intro lam
    have h := counterexample_H2b_midpoint_slope_quartic_inconsistent F 0 2 2 lam
    rw [h]
    simp [F, QuadraticVectorField.eval, QuadraticVectorField.quad]

end QuadraticVectorField

end QuadraticOde

/-! ## Section 3: Stiff Phase Aliasing & Exact Cayley Law (Hypothesis H3) -/

/-- **Counterexample H3 (Exact Control B: opposite-sign exact energy-conserving midpoint step)**:
On `y' = 10 J₂ y` with `y(0) = (1, 0)`, `T = 1`, and quadratic observable `q(y) = (y₁² - y₂²)/10`:
1. The exact ODE solution `y(t) = (cos(10 t), sin(10 t))` conserves unit energy identically and
   has strictly positive continuous exchange `∫₀¹ q(y(t)) dt = sin(20) / 200 > 0`.
2. The exact single-step implicit midpoint root `y₁ = (-12/13, 5/13)` satisfies the exact midpoint
   equation `y₁ - y₀ = 10 J₂ ((y₀ + y₁)/2)` and conserves unit energy `(-12/13)² + (5/13)² = 1`,
   yet its exact discrete helicity increment is `q((y₀ + y₁)/2) = -3 / 845 < 0` (opposite sign!). -/
theorem counterexample_H3_control_b_opposite_sign_exact_midpoint :
    let y : ℝ → ℝ × ℝ := fun t ↦ (Real.cos (10 * t), Real.sin (10 * t))
    let q : ℝ × ℝ → ℝ := fun p ↦ (p.1 ^ 2 - p.2 ^ 2) / 10
    let y₀ : ℝ × ℝ := (1, 0)
    let y₁ : ℝ × ℝ := (-12 / 13, 5 / 13)
    let m : ℝ × ℝ := ((y₀.1 + y₁.1) / 2, (y₀.2 + y₁.2) / 2)
    -- 1. Exact ODE solution and unit energy conservation
    (∀ t : ℝ, HasDerivAt (fun s ↦ (y s).1) (-10 * (y t).2) t ∧
              HasDerivAt (fun s ↦ (y s).2) (10 * (y t).1) t ∧
              (y t).1 ^ 2 + (y t).2 ^ 2 = 1) ∧
    -- 2. Exact continuous integral is sin(20)/200 > 0
    (∫ t in (0 : ℝ)..1, q (y t)) = Real.sin 20 / 200 ∧
    0 < (∫ t in (0 : ℝ)..1, q (y t)) ∧
    -- 3. Exact single-step implicit midpoint root has exact unit energy and zero residual
    y₁.1 - y₀.1 = -10 * m.2 ∧
    y₁.2 - y₀.2 = 10 * m.1 ∧
    y₁.1 ^ 2 + y₁.2 ^ 2 = 1 ∧
    -- 4. Yet its exact discrete helicity increment is strictly negative (-3 / 845 < 0)!
    q m = -3 / 845 ∧
    q m < 0 := by
  intro y q y₀ y₁ m
  have hint_eq : (∫ t in (0 : ℝ)..1, q (y t)) = Real.sin 20 / 200 := by
    have hq_cos : ∀ t : ℝ, q (y t) = Real.cos (20 * t) / 10 := by
      intro t
      dsimp only [q, y]
      have h2 : 20 * t = 2 * (10 * t) := by ring
      rw [h2, Real.cos_two_mul']
    simp_rw [hq_cos]
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sin (20 * s) / 200)
        (Real.cos (20 * t) / 10) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ ↦ 20 * s) 20 t := by
        simpa using (hasDerivAt_id t).const_mul (20 : ℝ)
      have hsin := (Real.hasDerivAt_sin (20 * t)).comp t hlin
      exact (hsin.div_const (200 : ℝ)).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cos (20 * t) / 10) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hint]
    simp
  have hsin_pos : 0 < Real.sin 20 := by
    -- 6 * π < 20 < 7 * π because 3.14 < π < 3.15 (Mathlib: pi_gt_d2, pi_lt_d2).
    have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
    have hshift : Real.sin 20 = Real.sin (20 - 3 * (2 * Real.pi)) := by
      have hper := Real.sin_sub_int_mul_two_pi 20 3
      push_cast at hper
      exact hper.symm
    rw [hshift]
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
  refine ⟨?_, hint_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ 10 * s) 10 t := by
      simpa using (hasDerivAt_id t).const_mul (10 : ℝ)
    refine ⟨?_, ?_, ?_⟩
    · exact ((Real.hasDerivAt_cos (10 * t)).comp t hlin).congr_deriv (by dsimp only [y]; ring)
    · exact ((Real.hasDerivAt_sin (10 * t)).comp t hlin).congr_deriv (by dsimp only [y]; ring)
    · dsimp only [y]
      exact Real.cos_sq_add_sin_sq (10 * t)
  · rw [hint_eq]
    positivity
  · dsimp only [y₀, y₁, m]; norm_num
  · dsimp only [y₀, y₁, m]; norm_num
  · dsimp only [y₁]; norm_num
  · dsimp only [q, y₀, y₁, m]; norm_num
  · dsimp only [q, y₀, y₁, m]; norm_num

/-- **H3 (Sharp phase-lag bound, Eq. 8.2)**:
For every real `x`, the implicit midpoint phase lag `|x - 2 arctan(x / 2)|` satisfies
`|x - 2 arctan(x / 2)| ≤ |x|³ / 12`. -/
theorem cayley_exp_phase_lag_le (x : ℝ) :
    |x - 2 * Real.arctan (x / 2)| ≤ |x| ^ 3 / 12 := by
  -- First prove for nonnegative t ≥ 0: 0 ≤ t - 2 arctan(t/2) ≤ t³/12.
  have hnonneg : ∀ t : ℝ, 0 ≤ t →
      0 ≤ t - 2 * Real.arctan (t / 2) ∧ t - 2 * Real.arctan (t / 2) ≤ t ^ 3 / 12 := by
    intro t ht
    have hderiv_lag : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u - 2 * Real.arctan (u / 2))
        (s ^ 2 / (4 + s ^ 2)) s := by
      intro s
      have hdiv : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) s := by
        simpa using (hasDerivAt_id s).div_const (2 : ℝ)
      have hatan := (Real.hasDerivAt_arctan (s / 2)).comp s hdiv
      have h2 := (hasDerivAt_id s).sub (hatan.const_mul (2 : ℝ))
      refine h2.congr_deriv ?_
      have hden : 4 + s ^ 2 ≠ 0 := by positivity
      have hden2 : 1 + (s / 2) ^ 2 ≠ 0 := by positivity
      field_simp [hden, hden2]
      ring
    constructor
    · have hmono : MonotoneOn (fun u : ℝ ↦ u - 2 * Real.arctan (u / 2)) (Icc 0 t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
        · exact fun s _ ↦ (hderiv_lag s).continuousAt.continuousWithinAt
        · exact fun s _ ↦ (hderiv_lag s).differentiableAt.differentiableWithinAt
        · intro s _
          rw [(hderiv_lag s).deriv]
          positivity
      have h0 := hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
      simpa using h0
    · let ψ : ℝ → ℝ := fun u ↦ u ^ 3 / 12 - (u - 2 * Real.arctan (u / 2))
      have hψ : ∀ s : ℝ, HasDerivAt ψ (s ^ 2 / 4 - s ^ 2 / (4 + s ^ 2)) s := by
        intro s
        have hc : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 12) (s ^ 2 / 4) s :=
          ((hasDerivAt_pow 3 s).div_const (12 : ℝ)).congr_deriv (by norm_num; ring)
        exact hc.sub (hderiv_lag s)
      have hmono : MonotoneOn ψ (Icc 0 t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
        · exact fun s _ ↦ (hψ s).continuousAt.continuousWithinAt
        · exact fun s _ ↦ (hψ s).differentiableAt.differentiableWithinAt
        · intro s _
          rw [(hψ s).deriv, sub_nonneg]
          have hpos : 0 < 4 + s ^ 2 := by positivity
          rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
          nlinarith [sq_nonneg s]
      have h0 := hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
      dsimp only [ψ] at h0
      simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, Real.arctan_zero, mul_zero,
        sub_zero] at h0
      linarith
  rcases le_or_gt 0 x with hx | hx
  · obtain ⟨h1, h2⟩ := hnonneg x hx
    rw [abs_of_nonneg h1, abs_of_nonneg hx]
    exact h2
  · have hnx : 0 ≤ -x := by linarith
    obtain ⟨h1, h2⟩ := hnonneg (-x) hnx
    have hodd : -x - 2 * Real.arctan (-x / 2) = -(x - 2 * Real.arctan (x / 2)) := by
      rw [neg_div, Real.arctan_neg]; ring
    rw [hodd] at h1 h2
    rw [abs_of_nonpos (by linarith), abs_of_neg hx]
    exact h2

/-- **H3 (Sharp Cayley-vs-exponential chord bound)**:
The chord distance `2 |sin((x - 2 arctan(x/2))/2)|` between `e^{ix}` and the unitary Cayley
transform `(1 + i x/2)/(1 - i x/2)` is bounded uniformly by `min(2, |x|³ / 12)`. -/
theorem cayley_exp_chord_le (x : ℝ) :
    2 * |Real.sin ((x - 2 * Real.arctan (x / 2)) / 2)| ≤ min 2 (|x| ^ 3 / 12) := by
  apply le_min
  · have h1 : |Real.sin ((x - 2 * Real.arctan (x / 2)) / 2)| ≤ 1 := Real.abs_sin_le_one _
    linarith
  · have hsin : |Real.sin ((x - 2 * Real.arctan (x / 2)) / 2)| ≤
        |(x - 2 * Real.arctan (x / 2)) / 2| := Real.abs_sin_le_abs
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
    have hlag := cayley_exp_phase_lag_le x
    linarith

/-! ## Section 4: Energy-Aware Readouts, Inexact Telescopes, and Crossover (Hypothesis H4) -/

section Readouts

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **H4 (Energy-aware quadratic readout bound, Eqs. 3.5-3.6)**:
For any symmetric bilinear form `M` bounded by `|M u v| ≤ L ‖u‖ ‖v‖`, knowing conserved exact
energy `‖z‖ ≤ E_cap` alongside `‖v‖ ≤ V` and `‖z - v‖ ≤ η` yields the strictly sharper
`min(L (2 V + η) η, L (E_cap + V) η)`. -/
theorem energy_aware_quadratic_diff_le (M : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hMsym : ∀ u v : E, M u v = M v u)
    {L E_cap V η : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hM : ∀ u v : E, |M u v| ≤ L * ‖u‖ * ‖v‖)
    {z v : E} (hz : ‖z‖ ≤ E_cap) (hv : ‖v‖ ≤ V) (he : ‖z - v‖ ≤ η) :
    |M z z - M v v| ≤ min (L * (2 * V + η) * η) (L * (E_cap + V) * η) := by
  have hpol : M z z - M v v = M (z + v) (z - v) := by
    simp only [map_add, map_sub, LinearMap.add_apply, hMsym v z]
    ring
  have hpol2 : M z z - M v v = 2 * M v (z - v) + M (z - v) (z - v) := by
    simp only [map_sub, LinearMap.sub_apply, hMsym v z]
    ring
  apply le_min
  · rw [hpol2]
    calc
      |2 * M v (z - v) + M (z - v) (z - v)|
          ≤ |2 * M v (z - v)| + |M (z - v) (z - v)| := abs_add_le _ _
      _ = 2 * |M v (z - v)| + |M (z - v) (z - v)| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * (L * ‖v‖ * ‖z - v‖) + L * ‖z - v‖ * ‖z - v‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hM v (z - v)) (by norm_num)) (hM (z - v) (z - v))
      _ ≤ 2 * (L * V * η) + L * η * η := by
        have h1 : L * ‖v‖ * ‖z - v‖ ≤ L * V * η :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv hL) he (norm_nonneg _)
            (mul_nonneg hL ((norm_nonneg v).trans hv))
        have h2 : L * ‖z - v‖ * ‖z - v‖ ≤ L * η * η :=
          mul_le_mul (mul_le_mul_of_nonneg_left he hL) he (norm_nonneg _) (mul_nonneg hL hη)
        linarith
      _ = L * (2 * V + η) * η := by ring
  · rw [hpol]
    have hsum : ‖z + v‖ ≤ E_cap + V := (norm_add_le z v).trans (add_le_add hz hv)
    calc
      |M (z + v) (z - v)| ≤ L * ‖z + v‖ * ‖z - v‖ := hM (z + v) (z - v)
      _ ≤ L * (E_cap + V) * η :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum hL) he (norm_nonneg _)
          (mul_nonneg hL ((norm_nonneg (z + v)).trans hsum))

/-- **H4 (Inexact midpoint helicity telescope, Eq. 9.3)**:
For any symmetric bilinear helicity form `H(z) = M_H(z, z)` satisfying the exact rate balance
`2 M_H(m, f(m)) = q(m)`, an inexact midpoint step `b - a = h • f(m) + d` satisfies
`H(b) - H(a) = h * q(m) + 2 * M_H(m, d)`. -/
theorem inexact_midpoint_helicity_telescope
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M_H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hSym : ∀ u v : V, M_H u v = M_H v u)
    (a b fm d : V) (h qm : ℝ)
    (hstep : b - a = h • fm + d)
    (hbalance : 2 * M_H ((1 / 2 : ℝ) • (a + b)) fm = qm) :
    M_H b b - M_H a a = h * qm + 2 * M_H ((1 / 2 : ℝ) • (a + b)) d := by
  have hpol : M_H b b - M_H a a = 2 * M_H ((1 / 2 : ℝ) • (a + b)) (b - a) := by
    simp only [map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
      smul_eq_mul, hSym b a]
    ring
  rw [hpol, hstep, map_add, map_smul, smul_eq_mul]
  calc
    2 * (h * M_H ((1 / 2 : ℝ) • (a + b)) fm + M_H ((1 / 2 : ℝ) • (a + b)) d)
        = h * (2 * M_H ((1 / 2 : ℝ) • (a + b)) fm) + 2 * M_H ((1 / 2 : ℝ) • (a + b)) d := by ring
    _ = h * qm + 2 * M_H ((1 / 2 : ℝ) • (a + b)) d := by rw [hbalance]

/-- **H4 (Exact endpoint-vs-rate crossover at zero growth, Eq. 9.8)**:
With `r₀ = 0`, `α = 0`, and constant defect `δ > 0`, `η(t) = δ t` on `[0, T]` (`T > 0`), so
`T_eff = (∫₀ᵀ η(t) dt) / η(T) = T / 2`. Endpoint propagation is strictly tighter than
rate-integral propagation iff `C_H (E + Z_M) < L_q (E + V) * (T / 2)`. -/
theorem endpoint_vs_rate_crossover_zero_alpha {T δ C_H L_q E V Z_M : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) :
    (∫ t in (0 : ℝ)..T, δ * t) / (δ * T) = T / 2 ∧
    (C_H * (E + Z_M) * (δ * T) < L_q * (E + V) * (∫ t in (0 : ℝ)..T, δ * t) ↔
      C_H * (E + Z_M) < L_q * (E + V) * (T / 2)) := by
  have hint : (∫ t in (0 : ℝ)..T, δ * t) = δ * T ^ 2 / 2 := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ δ * s ^ 2 / 2) (δ * t) t := fun t ↦
      (((hasDerivAt_pow 2 t).const_mul δ).div_const (2 : ℝ)).congr_deriv (by norm_num; ring)
    have hi : IntervalIntegrable (fun t : ℝ ↦ δ * t) volume 0 T :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hi]
    ring
  have hdiv : (∫ t in (0 : ℝ)..T, δ * t) / (δ * T) = T / 2 := by
    rw [hint]
    field_simp [hT.ne', hδ.ne']
  refine ⟨hdiv, ?_⟩
  rw [hint]
  have hpos : 0 < δ * T := mul_pos hδ hT
  constructor <;> intro h <;> nlinarith

/-- **Counterexample H4 (Omitting the Faraday helicity correction flips the sign)**:
On `M_H(x, y) = x * y`, `h = 1`, `a = 1`, `fm = 1/10`, `d = -1`, `b = 1/10`,
the midpoint stage sum `h q(m) = +11/100 > 0`, yet the true endpoint helicity change is
`H(b) - H(a) = -99/100 < 0` because of the omitted Faraday correction `2 M_H(m, d) = -110/100`. -/
theorem counterexample_H4_omitted_faraday_helicity_flips_sign :
    let M_H : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ
    let a : ℝ := 1
    let fm : ℝ := 1 / 10
    let d : ℝ := -1
    let b : ℝ := a + fm + d
    let m : ℝ := (1 / 2 : ℝ) * (a + b)
    let qm : ℝ := 2 * M_H m fm
    b - a = (1 : ℝ) • fm + d ∧
    (0 : ℝ) < 1 * qm ∧
    M_H b b - M_H a a < 0 ∧
    M_H b b - M_H a a = 1 * qm + 2 * M_H m d := by
  intro M_H a fm d b m qm
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [M_H, a, fm, d, b, m, qm] <;> norm_num

end Readouts

/-! ## Section 5: Exact Finite-Horizon DWR Identity & Dual Counterexamples (Hypothesis H5) -/

section Dwr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **H5 (Exact finite-horizon quadratic DWR identity, Eq. 9.9)**:
For differentiable paths `z, v, w : ℝ → E` on `[a, b]` with error `e = z - v`,
exact ODE `z' = L z + Q(z)`, comparator defect `R = v' - (L v + Q(v))`,
symmetric quadratic observable `q(x) = ⟨x, C x⟩` (so `q'(v) = 2 C v`),
and dual defect `d_w = -w' - A^*(v) w - 2 C v` where `⟨w, A(v) e⟩ = ⟨A^*(v) w, e⟩`,
the continuous exchange discrepancy satisfies an **exact identity with zero asymptotic remainder**:
`∫_a^b (q(z) - q(v)) = ⟨w(a), e(a)⟩ - ⟨w(b), e(b)⟩ - ∫_a^b ⟨w, R⟩ + ∫_a^b (q(e) + ⟨w, Q(e)⟩ - ⟨d_w, e⟩)`. -/
theorem exact_quadratic_dwr_identity {a b : ℝ}
    {e e' w w' R Qe dw Cv : ℝ → E} {q_diff q_e : ℝ → ℝ}
    (he_deriv : ∀ t ∈ uIcc a b, HasDerivAt e (e' t) t)
    (hw_deriv : ∀ t ∈ uIcc a b, HasDerivAt w (w' t) t)
    -- Exact quadratic polarization: q(v + e) - q(v) = 2 ⟨C v, e⟩ + q(e)
    (hq_pol : ∀ t ∈ uIcc a b, q_diff t = 2 * inner ℝ (Cv t) (e t) + q_e t)
    -- Exact error-dual pairing: ⟨w, e'⟩ + ⟨w', e⟩ = -⟨w, R⟩ + ⟨w, Q(e)⟩ - ⟨d_w, e⟩ - 2 ⟨C v, e⟩
    (hdual_pair : ∀ t ∈ uIcc a b,
      inner ℝ (w t) (e' t) + inner ℝ (w' t) (e t) =
        -inner ℝ (w t) (R t) + inner ℝ (w t) (Qe t) - inner ℝ (dw t) (e t) -
          2 * inner ℝ (Cv t) (e t))
    (hint_q : IntervalIntegrable q_diff volume a b)
    (hint_R : IntervalIntegrable (fun t ↦ inner ℝ (w t) (R t)) volume a b)
    (hint_rem : IntervalIntegrable
      (fun t ↦ q_e t + inner ℝ (w t) (Qe t) - inner ℝ (dw t) (e t)) volume a b) :
    (∫ t in a..b, q_diff t) =
      inner ℝ (w a) (e a) - inner ℝ (w b) (e b) -
        (∫ t in a..b, inner ℝ (w t) (R t)) +
        (∫ t in a..b, (q_e t + inner ℝ (w t) (Qe t) - inner ℝ (dw t) (e t))) := by
  have hpt : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s ↦ inner ℝ (w s) (e s))
        (-q_diff t - inner ℝ (w t) (R t) +
          (q_e t + inner ℝ (w t) (Qe t) - inner ℝ (dw t) (e t))) t := by
    intro t ht
    have hprod := (hw_deriv t ht).inner ℝ (he_deriv t ht)
    refine hprod.congr_deriv ?_
    have h1 := hq_pol t ht
    have h2 := hdual_pair t ht
    linarith
  have hint_neg_q : IntervalIntegrable (fun t ↦ -q_diff t) volume a b := hint_q.neg
  have hint_sub : IntervalIntegrable (fun t ↦ -q_diff t - inner ℝ (w t) (R t)) volume a b :=
    hint_neg_q.sub hint_R
  have hint_tot : IntervalIntegrable
      (fun t ↦ -q_diff t - inner ℝ (w t) (R t) +
        (q_e t + inner ℝ (w t) (Qe t) - inner ℝ (dw t) (e t))) volume a b :=
    hint_sub.add hint_rem
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hpt hint_tot
  rw [intervalIntegral.integral_add hint_sub hint_rem,
    intervalIntegral.integral_sub hint_neg_q hint_R,
    intervalIntegral.integral_neg] at hftc
  linarith

/-- **Counterexample H5a (Linearized DWR omits mandatory `q(e)` at `v = 0`, §9.6)**:
At the stationary comparator `v ≡ 0` with `q(x) = x²`, `R ≡ 0`, `q'(0) = 0`, `w ≡ 0`, `d_w ≡ 0`,
every linearized DWR term vanishes identically, yet any exact trajectory `e(t) = ε` (`ε ≠ 0`)
has strictly positive integrated observable `∫₀ᵀ q(e) = ε² T > 0`. -/
theorem counterexample_H5a_linearized_dwr_misses_quadratic {ε T : ℝ} (hε : ε ≠ 0) (hT : 0 < T) :
    let v : ℝ → ℝ := fun _ ↦ 0
    let w : ℝ → ℝ := fun _ ↦ 0
    let z : ℝ → ℝ := fun _ ↦ ε
    (∫ t in (0 : ℝ)..T, (z t) ^ 2 - (v t) ^ 2) = ε ^ 2 * T ∧
    0 < (∫ t in (0 : ℝ)..T, (z t) ^ 2 - (v t) ^ 2) ∧
    (w 0 * (z 0 - v 0) - w T * (z T - v T)) = 0 := by
  intro v w z
  have hint : (∫ t in (0 : ℝ)..T, (z t) ^ 2 - (v t) ^ 2) = ε ^ 2 * T := by
    simp only [z, v, zero_pow (by norm_num : 2 ≠ 0), sub_zero, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_comm]
  refine ⟨hint, ?_, ?_⟩
  · rw [hint]; positivity
  · simp [w]

/-- **Counterexample H5b (Slab-local dual reset omits incoming boundary term `⟨w(a), e(a)⟩`)**:
On `[0, 1]` with exact constant trajectory `z(t) = 1 + ε`, exact comparator `v(t) = 1`
(so `R ≡ 0`, `Q ≡ 0`), observable `q(x) = x²`, and exact slab-local dual `w(t) = 2(1 - t)`
satisfying `w(1) = 0` and `-w' = 2 v = q'(v)` (`d_w ≡ 0`), the residual integral `-∫ ⟨w, R⟩`
is `0`, yet the true linear discrepancy is `2 ε = w(0) e(0) ≠ 0`. -/
theorem counterexample_H5b_slab_reset_dual_misses_boundary_term {ε : ℝ} (hε : 0 < ε) :
    let v : ℝ → ℝ := fun _ ↦ 1
    let z : ℝ → ℝ := fun _ ↦ 1 + ε
    let w : ℝ → ℝ := fun t ↦ 2 * (1 - t)
    w 1 = 0 ∧
    (∀ t : ℝ, HasDerivAt w (-2 * v t) t) ∧
    (∫ t in (0 : ℝ)..1, (z t) ^ 2 - (v t) ^ 2) = w 0 * (z 0 - v 0) + ε ^ 2 ∧
    2 * ε < (∫ t in (0 : ℝ)..1, (z t) ^ 2 - (v t) ^ 2) := by
  intro v z w
  have hint : (∫ t in (0 : ℝ)..1, (z t) ^ 2 - (v t) ^ 2) = 2 * ε + ε ^ 2 := by
    have hconst : ∀ t : ℝ, (z t) ^ 2 - (v t) ^ 2 = 2 * ε + ε ^ 2 := fun _ ↦ by
      dsimp only [z, v]; ring
    simp_rw [hconst]
    simp [intervalIntegral.integral_const]
  refine ⟨by simp [w], ?_, ?_, ?_⟩
  · intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    exact (h1.const_mul (2 : ℝ)).congr_deriv (by dsimp only [v]; ring)
  · rw [hint]
    dsimp only [w, z, v]
    ring
  · rw [hint]
    nlinarith

end Dwr

end Mhd.HallMidpointOdeBridge
