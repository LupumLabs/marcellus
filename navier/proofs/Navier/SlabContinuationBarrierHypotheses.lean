import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Competing-Hypotheses Formalization for Multi-Slab Nonlinear Barrier Chaining,
# Coupled Low-High Metzler Contraction, Rational Slabs, Primitive Content Scaling,
# and Multi-Piece Jump-Support Duality (Lean 4)

Formalizes and refutes five sharp competing hypotheses governing the in-house
multi-slab verification and continuation seam, paired with exact positive
continuum-to-algebraic soundness theorems using only Lean's standard three
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **H1 (Endpoint/Linearized Riccati & Zero-Damping Traps vs. Nonlinear Riccati Barrier
   and Exact Rational Integrating-Factor Chaining):**
   - Refutation 1 (`riccati_euler_and_linear_nagumo_refuted`): explicit blowup solution
     `y(t) = 1 / (1 - t)` of `y' = y^2` (`y(0) = 1`) escapes before `t = 1` while forward
     Euler predicts `2`, and for `y' = -y + y^2 + 1/2` the linear Nagumo condition
     `G <= D P_cap` holds at `P_cap = 1` yet `y'(0) = 1/2 > 0` breaches the cap immediately.
   - Refutation 2 (`zero_damping_step_linear_inflation_refuted`): on `y' + 2 y = 1`
     (`y(0) = 1`, `h = 1`), the zero-damping additive step `P_{k+1} = P_k + h G` grows
     unboundedly (`P_K = 1 + K` over `K` slabs), whereas the exact damped integrating-factor
     envelope stays strictly below `1`.
   - Positive bridge 1 (`nonlinear_riccati_barrier_sound`): exact `HasDerivAt` ODE
     comparison proving `y' + D y <= B y^2 + G` on `[0, h]` with `0 <= y(0) <= P_cap` and
     `B P_cap^2 + G <= D P_cap` implies `y(t) <= P_cap` for all `t in [0, h]`, without any
     `a priori` upper bound beyond continuity on `[0, h]`.
   - Positive bridge 2 (`rational_integrating_factor_and_geometric_chain_sound`): proves
     the exact rational bounds `e^{-x} <= 1 / (1 + x)` and `(1 - e^{-x}) / x <= 2 / (2 + x)`
     for all `x > 0`, the single-slab exact integrating-factor bound, and the closed-form
     `K`-slab geometric cap `P_K <= r^K P_0 + ((1 - r^K) / (1 - r)) q G`.

2. **H2 (Negative-Diagonal Fallacy in Coupled Low-High Systems vs. Weighted `l_1`
   Metzler-Hurwitz Contraction):**
   - Refutation (`metzler_negative_diagonal_fallacy_refuted`): explicit `2 x 2` coupled
     low-high system with strictly negative diagonals (`-d_L = -1`, `-d_H = -10`) and
     cross-couplings `c_{LH} = 4, c_{HL} = 3` (`c_{LH} c_{HL} = 12 > 10 = d_L d_H`) has an
     explicit exponentially growing positive eigenmode (`lambda = (-11 + sqrt 129)/2 > 0`).
   - Positive bridge (`coupled_low_high_weighted_lyapunov_sound`): for any weight `alpha > 0`
     in the nonempty Hurwitz interval `(c_{LH}/d_H, d_L/c_{HL})` (`alpha * c_{HL} < d_L` and
     `c_{LH} < alpha * d_H`), the weighted Lyapunov functional `V(t) = e_L(t) + alpha e_H(t)`
     satisfies the forced exponential contraction bound `V(t) <= e^(-mu t) V(0) + (F / mu) (1 - e^(-mu t))`
     toward its equilibrium floor `F / mu` at rate `mu = min(d_L - alpha c_{HL}, d_H - c_{LH}/alpha) > 0`
     (decaying exponentially to zero when the weighted forcing `F = f_L + alpha f_H` vanishes).

3. **H3 (Polynomial Slab Collapse Near Complex/Real Poles vs. Shared-Denominator
   Rational Residual Clearing):**
   - Refutation (`affine_polynomial_pole_error_lower_bound`): for `f(u) = 1 / (1 + delta - u)`
     on `[0, 1]` (`delta > 0`), EVERY affine polynomial `a + b u` incurs 3-point alternation
     error `>= 1 / (4 delta (1 + delta) (1 + 2 delta))` (`> 3.34` at `delta = 1/16`), whereas
     the degree-`(0, 1)` rational slab has zero error.
   - Positive bridge (`shared_denominator_rational_slab_residual_exact`): exact quotient-rule
     clearing identity for `v(u) = P(u) / Q(u)` (`Q(u) > 0`), reducing pointwise `L^2`
     residual bounds `|R(u)|^2 <= M` identically to the division-free polynomial certificate
     `M * Q(u)^4 - R_num(u)^2 >= 0`.

4. **H4 (Naive Denominator Product Overflow & Signed Scaling Inversion vs. Positive LCM
   Primitive Content Equivalence):**
   - Refutation (`naive_denom_product_and_sign_flip_refuted`): multiplying a strictly negative
     polynomial `-1 - u` by negative denominator `-1` produces strictly positive Bernstein
     controls `(1, 2)`, and multiplying 10 shared denominators `2^30` overflows `I256`
     (`2^300 > 2^256 - 1`) while `lcm = 2^30` retains 225 bits of headroom.
   - Positive bridge (`positive_lcm_primitive_sign_equivalence`): for any positive common
     multiple `L > 0` and positive content `g > 0`, the reduced integer polynomial satisfies
     `P_prim(u) = (L / g) * p(u)` identically on `R`, preserving `>= 0` and `> 0` exactly.

5. **H5 (Dropped or Sign-Flipped Seam Jump Support vs. Arbitrary-`N`-Piece Telescoping
   Weak Duality):**
   - Refutation (`dropped_or_flipped_jump_penalty_breaks_duality`): explicit 2-piece
     constant-trajectory witness (`A(r) = 0`) where all rate and vertex tests hold
     identically, exact dual price is `-1/8 <= 0 = A(r)`, but dropping or sign-flipping the
     seam jump support yields `7/8 > 0` or `15/8 > 0`, breaking weak duality.
   - Positive bridge (`multi_piece_telescoping_jump_duality_exact`): exact `N`-piece
     integration-by-parts telescoping boundary identity equating
     `end - start - jump_sum` with `sum_j int_0^1 (P_j' . r_j + P_j . r_j')` for arbitrary `N >= 1`.
-/

namespace Navier.SlabContinuationBarrierHypotheses

set_option autoImplicit false

/-! ## H1: Nonlinear Riccati Barrier & Exact Rational Integrating-Factor Chaining -/

/-- Refutation 1 of H1:
1. The exact Riccati solution `y(t) = 1 / (1 - t)` satisfies `y'(t) = y(t)^2` on `[0, 1)`
   with `y(0) = 1`, exceeds any finite bound `M` before `t = 1`, yet one-step forward Euler
   at `h = 1` predicts `y(0) + 1 * y(0)^2 = 2`.
2. For `y' = -y + y^2 + 1/2` (`D = 1, B = 1, G = 1/2`), the linear Nagumo condition
   `G <= D * P_cap` holds at `P_cap = 1`, yet at `y = 1` the drift is `+1/2 > 0`, immediately
   breaching `P_cap = 1`. -/
theorem riccati_euler_and_linear_nagumo_refuted :
    (∀ t : ℝ, t < 1 →
      HasDerivAt (fun s : ℝ => (1 - s)⁻¹) (((1 - t)⁻¹) ^ 2) t) ∧
    (∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ M < (1 - t)⁻¹) ∧
    ((1 : ℝ) + 1 * 1 ^ 2 = 2) ∧
    ((1 / 2 : ℝ) ≤ 1 * 1 ∧ (0 : ℝ) < -1 * 1 + 1 * 1 ^ 2 + 1 / 2) := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · intro t ht
    have hne : 1 - t ≠ 0 := by linarith
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hinv := hsub.inv hne
    refine hinv.congr_deriv ?_
    field_simp [hne]
  · intro M
    set K : ℝ := max M 1 + 1
    have hK_pos : 0 < K := by
      have : (1 : ℝ) ≤ max M 1 := le_max_right M 1
      linarith
    have hK_gt1 : 1 < K := by
      have : (1 : ℝ) ≤ max M 1 := le_max_right M 1
      linarith
    have hK_gtM : M < K := by
      have : M ≤ max M 1 := le_max_left M 1
      linarith
    refine ⟨1 - K⁻¹, ?_, ?_, ?_⟩
    · have hinv_le : K⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]
        exact Or.inr (le_of_lt hK_gt1)
      linarith
    · have hinv_pos : 0 < K⁻¹ := inv_pos.mpr hK_pos
      linarith
    · have hsimp : 1 - (1 - K⁻¹) = K⁻¹ := by ring
      rw [hsimp, inv_inv]
      exact hK_gtM

/-- Refutation 2 of H1: for `y' + 2 y = 1` (`D = 2, G = 1, h = 1, P_0 = 1`), the
zero-damping additive cap step `P_{k+1} = P_k + h G` grows unboundedly (`P_K = P_0 + K * h * G = 1 + K`),
whereas the exact integrating-factor propagation stays strictly below `1` on every slab. -/
theorem zero_damping_step_linear_inflation_refuted :
    let D : ℝ := 2
    let G : ℝ := 1
    let h : ℝ := 1
    let P0 : ℝ := 1
    (P0 + h * G = 2) ∧
    (Real.exp (-(D * h)) * P0 + ((1 - Real.exp (-(D * h))) / D) * G < 1) ∧
    (∀ K : ℕ, 1 ≤ K →
      (1 : ℝ) < P0 + (K : ℝ) * h * G) ∧
    (∀ M : ℝ, ∃ K : ℕ, M < P0 + (K : ℝ) * h * G) := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · have hexp_lt : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  · intro K hK
    have hK_real : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
    linarith
  · intro M
    obtain ⟨K, hK⟩ := exists_nat_gt M
    exact ⟨K, by linarith⟩

/-- Exact rational upper bound `exp(-x) <= 1 / (1 + x)` for all `x >= 0`. -/
theorem exp_neg_le_inv_one_add {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + x) := by
  have h1pos : 0 < 1 + x := by linarith
  have hle : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ h1pos hle

/-- Exact rational upper bound `(1 - exp(-x)) / x <= 2 / (2 + x)` for all `x > 0`,
proved via `HasDerivAt` convexity of `f(x) = (2 + x) - (2 - x) exp(x)` on `[0, infty)`. -/
theorem one_sub_exp_neg_div_le_rational {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x)) / x ≤ 2 / (2 + x) := by
  have h2x_pos : 0 < 2 + x := by linarith
  -- First show `(2 - x) * exp x <= 2 + x` for all `x >= 0`.
  let g : ℝ → ℝ := fun t => (2 + t) - (2 - t) * Real.exp t
  let g' : ℝ → ℝ := fun t => 1 - (1 - t) * Real.exp t
  have hg'_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g' t := by
    intro t ht
    have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have hmul : (1 - t) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos t))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    dsimp only [g']
    linarith
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 2 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => 2 - s) (-1 : ℝ) t := by
      simpa using (hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id t)
    have hprod := h2.fun_mul (Real.hasDerivAt_exp t)
    have hsub := h1.fun_sub hprod
    refine hsub.congr_deriv ?_
    dsimp only [g']
    ring
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hg_deriv t).deriv]; exact hg'_nonneg t (interior_subset ht))
  have hg0_le : g 0 ≤ g x := hg_mono Set.self_mem_Ici (le_of_lt hx) (le_of_lt hx)
  have hg0 : g 0 = 0 := by simp [g]
  have hgx : 0 ≤ (2 + x) - (2 - x) * Real.exp x := by linarith
  -- Multiply by `exp(-x) > 0` to get `(2 - x) <= (2 + x) * exp(-x)`.
  have hmul_neg : (2 - x) ≤ (2 + x) * Real.exp (-x) := by
    have hstep := mul_le_mul_of_nonneg_right (show (2 - x) * Real.exp x ≤ 2 + x by linarith)
      (le_of_lt (Real.exp_pos (-x)))
    have hcancel : (2 - x) * Real.exp x * Real.exp (-x) = 2 - x := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  rw [div_le_div_iff₀ hx h2x_pos]
  linarith

/-- Positive bridge 1 for H1 (exact nonlinear Riccati invariant-barrier comparison theorem):
if `y` is differentiable on `[0, h]` (`h >= 0`) with `y(0) <= P_cap` and satisfies the
nonlinear Riccati differential inequality `y'(s) + D * y(s) <= B * y(s)^2 + G` everywhere on
`[0, h]` with `B >= 0` and the nonlinear Nagumo cap condition `B * P_cap^2 + G <= D * P_cap`,
then `y(t) <= P_cap` for ALL `t in [0, h]`. -/
theorem nonlinear_riccati_barrier_sound
    (y y' : ℝ → ℝ) (h D B G P_cap : ℝ)
    (hB : 0 ≤ B)
    (h0 : y 0 ≤ P_cap)
    (hderiv : ∀ s ∈ Set.Icc 0 h, HasDerivAt y (y' s) s)
    (hineq : ∀ s ∈ Set.Icc 0 h, y' s + D * y s ≤ B * (y s) ^ 2 + G)
    (hcap : B * P_cap ^ 2 + G ≤ D * P_cap) :
    ∀ t ∈ Set.Icc 0 h, y t ≤ P_cap := by
  have hy_cont : ContinuousOn y (Set.Icc 0 h) := fun s hs =>
    (hderiv s hs).continuousAt.continuousWithinAt
  -- Continuous `y` on compact `[0, h]` attains a finite upper bound `M`.
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  -- Choose `C >= max 0 (B * (M + |P_cap|) - D)` so `y'(s) <= C * (y(s) - P_cap)` whenever `y(s) >= P_cap`.
  set C : ℝ := max 0 (B * (M + |P_cap|) - D)
  have hC_ge : B * (M + |P_cap|) - D ≤ C := le_max_right _ _
  by_contra hbad
  push Not at hbad
  rcases hbad with ⟨t1, ht1_mem, ht1_gt⟩
  -- Let `S = {s in [0, t1] | y s <= P_cap}`; `0 in S`, `S` is closed and bounded above by `t1`.
  let S : Set ℝ := {s ∈ Set.Icc 0 t1 | y s ≤ P_cap}
  have h0_mem : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht1_mem.1⟩, h0⟩
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have hS_bdd : BddAbove S := ⟨t1, fun s hs => hs.1.2⟩
  set t0 : ℝ := sSup S
  have ht0_ge0 : 0 ≤ t0 := le_csSup hS_bdd h0_mem
  have ht0_le_t1 : t0 ≤ t1 := csSup_le hS_ne (fun s hs => hs.1.2)
  -- Since `S` is closed in `ℝ`, `t0 ∈ S`, so `y t0 <= P_cap`.
  have hS_closed : IsClosed S := by
    have hcont_t1 : ContinuousOn y (Set.Icc 0 t1) :=
      hy_cont.mono (Set.Icc_subset_Icc_right ht1_mem.2)
    exact hcont_t1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have ht0_in_S : t0 ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hyt0_le : y t0 ≤ P_cap := ht0_in_S.2
  have ht0_lt_t1 : t0 < t1 := by
    by_contra hge
    have heq : t0 = t1 := le_antisymm ht0_le_t1 (not_lt.mp hge)
    linarith [heq ▸ hyt0_le]
  -- On `(t0, t1]`, `y s > P_cap`.
  have hy_gt_on_open : ∀ s ∈ Set.Ioc t0 t1, P_cap < y s := by
    intro s hs
    by_contra hle
    push Not at hle
    have hs_in_S : s ∈ S := ⟨⟨le_trans ht0_ge0 (le_of_lt hs.1), hs.2⟩, hle⟩
    have : s ≤ t0 := le_csSup hS_bdd hs_in_S
    linarith [hs.1]
  -- Define `E(s) = exp(-C * s) * (y s - P_cap)` on `[t0, t1]`.
  let E : ℝ → ℝ := fun s => Real.exp (-C * s) * (y s - P_cap)
  have hE_deriv : ∀ s ∈ Set.Icc t0 t1,
      HasDerivAt E (Real.exp (-C * s) * (y' s - C * (y s - P_cap))) s := by
    intro s hs
    have hs_h : s ∈ Set.Icc 0 h := ⟨le_trans ht0_ge0 hs.1, le_trans hs.2 ht1_mem.2⟩
    have hlin : HasDerivAt (fun r : ℝ => -C * r) (-C) s := by
      simpa using (hasDerivAt_id s).const_mul (-C)
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (-C * r)) (Real.exp (-C * s) * (-C)) s :=
      (Real.hasDerivAt_exp (-C * s)).comp s hlin
    have hsub : HasDerivAt (fun r : ℝ => y r - P_cap) (y' s) s := by
      simpa only [sub_zero] using (hderiv s hs_h).fun_sub (hasDerivAt_const s P_cap)
    refine (hexp.fun_mul hsub).congr_deriv ?_
    ring
  have hE_nonpos : ∀ s ∈ interior (Set.Icc t0 t1), deriv E s ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    have hs_cc : s ∈ Set.Icc t0 t1 := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hs_h : s ∈ Set.Icc 0 h := ⟨le_trans ht0_ge0 hs_cc.1, le_trans hs_cc.2 ht1_mem.2⟩
    rw [(hE_deriv s hs_cc).deriv]
    have hys_gt : P_cap < y s := hy_gt_on_open s ⟨hs.1, le_of_lt hs.2⟩
    have hys_sub_pos : 0 ≤ y s - P_cap := by linarith
    have hys_abs : y s ≤ M := by
      have hb := hM s hs_h
      rw [Real.norm_eq_abs] at hb
      exact le_trans (le_abs_self _) hb
    have hP_abs : P_cap ≤ |P_cap| := le_abs_self P_cap
    have hsum_le : y s + P_cap ≤ M + |P_cap| := by linarith
    have hcoeff : B * (y s + P_cap) - D ≤ C := by
      have : B * (y s + P_cap) ≤ B * (M + |P_cap|) := mul_le_mul_of_nonneg_left hsum_le hB
      linarith
    have hricc : y' s ≤ (B * (y s + P_cap) - D) * (y s - P_cap) := by
      have hi := hineq s hs_h
      have halg : B * (y s) ^ 2 - D * y s + (D * P_cap - B * P_cap ^ 2) =
          (B * (y s + P_cap) - D) * (y s - P_cap) := by ring
      linarith
    have hmul_le : (B * (y s + P_cap) - D) * (y s - P_cap) ≤ C * (y s - P_cap) :=
      mul_le_mul_of_nonneg_right hcoeff hys_sub_pos
    have hfac : y' s - C * (y s - P_cap) ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) hfac
  have hE_anti : AntitoneOn E (Set.Icc t0 t1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t0 t1)
      (fun s hs => (hE_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hE_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      hE_nonpos
  have hE_le : E t1 ≤ E t0 := hE_anti (Set.left_mem_Icc.mpr (le_of_lt ht0_lt_t1))
    (Set.right_mem_Icc.mpr (le_of_lt ht0_lt_t1)) (le_of_lt ht0_lt_t1)
  have hEt0_le : E t0 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
  have hEt1_pos : 0 < E t1 :=
    mul_pos (Real.exp_pos _) (by linarith)
  linarith

/-- Positive bridge 2 for H1 (exact damped integrating-factor slab bound & `K`-slab
geometric rational chain):
1. On one slab `[0, h]` (`h > 0, D > 0, G >= 0, P_prev >= 0`) with `P'(s) + D * P(s) <= G` and `P 0 <= P_prev`,
   `P h <= (1 / (1 + D * h)) * P_prev + (2 * h / (2 + D * h)) * G` (purely rational!).
2. Iterating any contraction recurrence `P (k + 1) <= r * P k + q * G` (`0 <= r < 1`)
   over `K` slabs yields the closed-form geometric bound
   `P K <= r^K * P 0 + ((1 - r^K) / (1 - r)) * (q * G)`. -/
theorem rational_integrating_factor_and_geometric_chain_sound :
    (∀ (P P' : ℝ → ℝ) (h D G P_prev : ℝ),
      0 < h → 0 < D → 0 ≤ G → 0 ≤ P_prev → P 0 ≤ P_prev →
      (∀ s ∈ Set.Icc 0 h, HasDerivAt P (P' s) s) →
      (∀ s ∈ Set.Icc 0 h, P' s + D * P s ≤ G) →
      P h ≤ (1 / (1 + D * h)) * P_prev + (2 * h / (2 + D * h)) * G) ∧
    (∀ (P : ℕ → ℝ) (r c : ℝ), 0 ≤ r → r < 1 →
      (∀ k : ℕ, P (k + 1) ≤ r * P k + c) →
      ∀ K : ℕ, P K ≤ r ^ K * P 0 + ((1 - r ^ K) / (1 - r)) * c) := by
  constructor
  · intro P P' h D G P_prev hh hD hG hP0_nn h0 hderiv hineq
    let F : ℝ → ℝ := fun s => Real.exp (D * s) * P s - (G / D) * Real.exp (D * s)
    have hF_deriv : ∀ s ∈ Set.Icc 0 h,
        HasDerivAt F (Real.exp (D * s) * (P' s + D * P s - G)) s := by
      intro s hs
      have hlin : HasDerivAt (fun t : ℝ => D * t) D s := by
        simpa using (hasDerivAt_id s).const_mul D
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (D * t)) (Real.exp (D * s) * D) s :=
        (Real.hasDerivAt_exp (D * s)).comp s hlin
      have h1 := hexp.fun_mul (hderiv s hs)
      have h2 := hexp.const_mul (G / D)
      refine (h1.fun_sub h2).congr_deriv ?_
      have hD_ne : D ≠ 0 := hD.ne'
      field_simp [hD_ne]
      ring
    have hF_anti : AntitoneOn F (Set.Icc 0 h) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 h)
        (fun s hs => (hF_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hF_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' : s ∈ Set.Icc 0 h := interior_subset hs
          rw [(hF_deriv s hs').deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith [hineq s hs']))
    have hFh_le : F h ≤ F 0 :=
      hF_anti (Set.left_mem_Icc.mpr (le_of_lt hh)) (Set.right_mem_Icc.mpr (le_of_lt hh)) (le_of_lt hh)
    dsimp only [F] at hFh_le
    rw [mul_zero, Real.exp_zero, one_mul, mul_one] at hFh_le
    -- Multiply by `exp(-D * h) > 0` to isolate `P h`.
    have hexact : P h ≤ Real.exp (-(D * h)) * P 0 + ((1 - Real.exp (-(D * h))) / D) * G := by
      have hpos : 0 < Real.exp (-(D * h)) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_left hFh_le (le_of_lt hpos)
      have hc : Real.exp (-(D * h)) * Real.exp (D * h) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hL : Real.exp (-(D * h)) * (Real.exp (D * h) * P h - G / D * Real.exp (D * h)) =
          P h - G / D := by
        calc
          Real.exp (-(D * h)) * (Real.exp (D * h) * P h - G / D * Real.exp (D * h))
            = (Real.exp (-(D * h)) * Real.exp (D * h)) * P h -
                (G / D) * (Real.exp (-(D * h)) * Real.exp (D * h)) := by ring
          _ = P h - G / D := by rw [hc]; ring
      rw [hL] at hmul
      have hD_ne : D ≠ 0 := hD.ne'
      have hR : Real.exp (-(D * h)) * (P 0 - G / D) + G / D =
          Real.exp (-(D * h)) * P 0 + ((1 - Real.exp (-(D * h))) / D) * G := by
        field_simp [hD_ne]
        ring
      linarith
    have hDh_pos : 0 < D * h := mul_pos hD hh
    have hr1 : Real.exp (-(D * h)) ≤ 1 / (1 + D * h) := exp_neg_le_inv_one_add (le_of_lt hDh_pos)
    have hr2 : (1 - Real.exp (-(D * h))) / (D * h) ≤ 2 / (2 + D * h) :=
      one_sub_exp_neg_div_le_rational hDh_pos
    have hr2' : (1 - Real.exp (-(D * h))) / D ≤ 2 * h / (2 + D * h) := by
      have hmul := mul_le_mul_of_nonneg_right hr2 (le_of_lt hh)
      have hD_ne : D ≠ 0 := hD.ne'
      have hh_ne : h ≠ 0 := hh.ne'
      have h1 : (1 - Real.exp (-(D * h))) / (D * h) * h = (1 - Real.exp (-(D * h))) / D := by
        field_simp [hD_ne, hh_ne]
      have h2 : 2 / (2 + D * h) * h = 2 * h / (2 + D * h) := by ring
      linarith
    have hterm1 : Real.exp (-(D * h)) * P 0 ≤ (1 / (1 + D * h)) * P_prev := by
      calc
        Real.exp (-(D * h)) * P 0 ≤ Real.exp (-(D * h)) * P_prev :=
          mul_le_mul_of_nonneg_left h0 (le_of_lt (Real.exp_pos _))
        _ ≤ (1 / (1 + D * h)) * P_prev := mul_le_mul_of_nonneg_right hr1 hP0_nn
    have hterm2 : ((1 - Real.exp (-(D * h))) / D) * G ≤ (2 * h / (2 + D * h)) * G :=
      mul_le_mul_of_nonneg_right hr2' hG
    linarith
  · intro P r c hr0 hr1 hstep K
    induction K with
    | zero =>
      simp
    | succ k ih =>
      have h1mr : 1 - r ≠ 0 := by linarith
      have hk := hstep k
      have hmul := mul_le_mul_of_nonneg_left ih hr0
      have halg : r * (r ^ k * P 0 + (1 - r ^ k) / (1 - r) * c) + c =
          r ^ (k + 1) * P 0 + (1 - r ^ (k + 1)) / (1 - r) * c := by
        rw [pow_succ']
        field_simp [h1mr]
        ring
      linarith

/-! ## H2: Coupled Low-High Metzler Diagonal Fallacy vs. Weighted `l_1` Contraction -/

/-- Refutation of H2: in a coupled `2 x 2` low-high error system `e_L' = -d_L e_L + c_{LH} e_H`,
`e_H' = c_{HL} e_L - d_H e_H` with strictly negative diagonals `d_L = 1 > 0`, `d_H = 10 > 0`
and cross-couplings `c_{LH} = 4`, `c_{HL} = 3` (`c_{LH} c_{HL} = 12 > 10 = d_L d_H`), the
exact eigenmode `e_L(t) = 4 e^{lambda t}`, `e_H(t) = (lambda + 1) e^{lambda t}` with
`lambda = (-11 + sqrt 129) / 2 > 0` solves the coupled ODE identically and grows without
bound as `t -> +infty`. -/
theorem metzler_negative_diagonal_fallacy_refuted :
    let lam : ℝ := (-11 + Real.sqrt 129) / 2
    let eL : ℝ → ℝ := fun t => 4 * Real.exp (lam * t)
    let eH : ℝ → ℝ := fun t => (lam + 1) * Real.exp (lam * t)
    (0 < lam) ∧
    (∀ t : ℝ, 0 < eL t ∧ 0 < eH t) ∧
    (∀ t : ℝ, HasDerivAt eL (-1 * eL t + 4 * eH t) t) ∧
    (∀ t : ℝ, HasDerivAt eH (3 * eL t - 10 * eH t) t) := by
  intro lam eL eH
  have h129 : (11 : ℝ) < Real.sqrt 129 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsq : (Real.sqrt 129) ^ 2 = 129 := Real.sq_sqrt (by norm_num)
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have hquad : lam ^ 2 + 11 * lam - 2 = 0 := by
    dsimp only [lam]
    nlinarith [hsq]
  refine ⟨hlam_pos, ?_, ?_, ?_⟩
  · intro t
    exact ⟨mul_pos (by norm_num) (Real.exp_pos _), mul_pos (by linarith) (Real.exp_pos _)⟩
  · intro t
    have hlin : HasDerivAt (fun s : ℝ => lam * s) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (lam * s)) (Real.exp (lam * t) * lam) t :=
      (Real.hasDerivAt_exp (lam * t)).comp t hlin
    refine (hexp.const_mul 4).congr_deriv ?_
    dsimp only [eL, eH]
    ring
  · intro t
    have hlin : HasDerivAt (fun s : ℝ => lam * s) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (lam * s)) (Real.exp (lam * t) * lam) t :=
      (Real.hasDerivAt_exp (lam * t)).comp t hlin
    refine (hexp.const_mul (lam + 1)).congr_deriv ?_
    dsimp only [eL, eH]
    linear_combination Real.exp (lam * t) * hquad

/-- Positive bridge for H2 (exact weighted `l_1` Metzler-Hurwitz contraction theorem):
for nonnegative `e_L, e_H` satisfying `e_L' <= -d_L e_L + c_{LH} e_H + g_L` and
`e_H' <= c_{HL} e_L - d_H e_H + g_H` on `[0, h]`, weighting `V = e_L + alpha * e_H` gives
`V' = e_L' + alpha e_H' <= (-d_L + alpha c_{HL}) e_L + (c_{LH} - alpha d_H) e_H + (g_L + alpha g_H)`.
Whenever `alpha > 0` satisfies the product inequalities `alpha * c_{HL} < d_L` and
`c_{LH} < alpha * d_H` (equivalently, the quotient interval `c_{LH} / d_H < alpha < d_L / c_{HL}`
when `d_H > 0` and `c_{HL} > 0`), BOTH coefficients are strictly negative,
giving `V'(s) + mu * V(s) <= g_L + alpha * g_H` with `mu = min (d_L - alpha c_{HL}) (d_H - c_{LH} / alpha) > 0`
and hence `V(t) <= exp(-mu * t) * V(0) + ((1 - exp(-mu * t)) / mu) * (g_L + alpha * g_H)`. -/
theorem coupled_low_high_weighted_lyapunov_sound
    (eL eL' eH eH' : ℝ → ℝ) (h dL dH cLH cHL gL gH alpha : ℝ)
    (hh : 0 ≤ h)
    (halpha : 0 < alpha)
    (hmu1 : alpha * cHL < dL)
    (hmu2 : cLH < alpha * dH)
    (heL_nn : ∀ s ∈ Set.Icc 0 h, 0 ≤ eL s)
    (heH_nn : ∀ s ∈ Set.Icc 0 h, 0 ≤ eH s)
    (hdeL : ∀ s ∈ Set.Icc 0 h, HasDerivAt eL (eL' s) s)
    (hdeH : ∀ s ∈ Set.Icc 0 h, HasDerivAt eH (eH' s) s)
    (hineqL : ∀ s ∈ Set.Icc 0 h, eL' s ≤ -dL * eL s + cLH * eH s + gL)
    (hineqH : ∀ s ∈ Set.Icc 0 h, eH' s ≤ cHL * eL s - dH * eH s + gH) :
    let mu : ℝ := min (dL - alpha * cHL) (dH - cLH / alpha)
    let V : ℝ → ℝ := fun s => eL s + alpha * eH s
    0 < mu ∧
    ∀ t ∈ Set.Icc 0 h,
      V t ≤ Real.exp (-(mu * t)) * V 0 + ((1 - Real.exp (-(mu * t))) / mu) * (gL + alpha * gH) := by
  intro mu V
  have h1 : 0 < dL - alpha * cHL := by linarith
  have h2 : 0 < dH - cLH / alpha := by
    have : cLH / alpha < dH := (div_lt_iff₀ halpha).mpr (by linarith)
    linarith
  have hmu_pos : 0 < mu := lt_min h1 h2
  have hmu_le1 : mu ≤ dL - alpha * cHL := min_le_left _ _
  have hmu_le2 : mu ≤ dH - cLH / alpha := min_le_right _ _
  have hmu_le2' : alpha * mu ≤ alpha * dH - cLH := by
    have hmul := mul_le_mul_of_nonneg_left hmu_le2 (le_of_lt halpha)
    have halg : alpha * (dH - cLH / alpha) = alpha * dH - cLH := by
      have ha_ne : alpha ≠ 0 := halpha.ne'
      field_simp [ha_ne]
    linarith
  refine ⟨hmu_pos, ?_⟩
  intro t ht
  set G : ℝ := gL + alpha * gH
  let F : ℝ → ℝ := fun s => Real.exp (mu * s) * V s - (G / mu) * Real.exp (mu * s)
  have hV_deriv : ∀ s ∈ Set.Icc 0 h, HasDerivAt V (eL' s + alpha * eH' s) s := fun s hs =>
    (hdeL s hs).fun_add ((hdeH s hs).const_mul alpha)
  have hF_deriv : ∀ s ∈ Set.Icc 0 h,
      HasDerivAt F (Real.exp (mu * s) * ((eL' s + alpha * eH' s) + mu * V s - G)) s := by
    intro s hs
    have hlin : HasDerivAt (fun r : ℝ => mu * r) mu s := by
      simpa using (hasDerivAt_id s).const_mul mu
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (mu * r)) (Real.exp (mu * s) * mu) s :=
      (Real.hasDerivAt_exp (mu * s)).comp s hlin
    have h1d := hexp.fun_mul (hV_deriv s hs)
    have h2d := hexp.const_mul (G / mu)
    refine (h1d.fun_sub h2d).congr_deriv ?_
    have hmu_ne : mu ≠ 0 := hmu_pos.ne'
    field_simp [hmu_ne]
    ring
  have hF_anti : AntitoneOn F (Set.Icc 0 h) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 h)
      (fun s hs => (hF_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hF_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs' : s ∈ Set.Icc 0 h := interior_subset hs
        rw [(hF_deriv s hs').deriv]
        have hL := hineqL s hs'
        have hH := mul_le_mul_of_nonneg_left (hineqH s hs') (le_of_lt halpha)
        have hV_ineq : (eL' s + alpha * eH' s) + mu * V s - G ≤ 0 := by
          have heL := heL_nn s hs'
          have heH := heH_nn s hs'
          have hcoefL : (mu + alpha * cHL - dL) * eL s ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) heL
          have hcoefH : (alpha * mu + cLH - alpha * dH) * eH s ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) heH
          dsimp only [V, G]
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) hV_ineq)
  have hFt_le : F t ≤ F 0 := hF_anti (Set.left_mem_Icc.mpr hh) ht ht.1
  dsimp only [F] at hFt_le
  rw [mul_zero, Real.exp_zero, one_mul, mul_one] at hFt_le
  have hpos : 0 < Real.exp (-(mu * t)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hFt_le (le_of_lt hpos)
  have hc : Real.exp (-(mu * t)) * Real.exp (mu * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hL : Real.exp (-(mu * t)) * (Real.exp (mu * t) * V t - G / mu * Real.exp (mu * t)) =
      V t - G / mu := by
    calc
      Real.exp (-(mu * t)) * (Real.exp (mu * t) * V t - G / mu * Real.exp (mu * t))
        = (Real.exp (-(mu * t)) * Real.exp (mu * t)) * V t -
            (G / mu) * (Real.exp (-(mu * t)) * Real.exp (mu * t)) := by ring
      _ = V t - G / mu := by rw [hc]; ring
  rw [hL] at hmul
  have hmu_ne : mu ≠ 0 := hmu_pos.ne'
  have hR : Real.exp (-(mu * t)) * (V 0 - G / mu) + G / mu =
      Real.exp (-(mu * t)) * V 0 + ((1 - Real.exp (-(mu * t))) / mu) * G := by
    field_simp [hmu_ne]
    ring
  linarith

/-! ## H3: Polynomial Slab Pole Collapse vs. Shared-Denominator Rational Residual Clearing -/

/-- Refutation of H3: for the pole function `f(u) = 1 / (1 + delta - u)` on `[0, 1]`
(`delta > 0`), EVERY affine polynomial `p(u) = a + b * u` incurs 3-point uniform error
at least `1 / (4 * delta * (1 + delta) * (1 + 2 * delta))` (exceeding `3.34` at `delta = 1/16`),
whereas the degree-`(0, 1)` rational slab matches `f` with zero error. -/
theorem affine_polynomial_pole_error_lower_bound {delta : ℝ} (hdelta : 0 < delta) (a b : ℝ) :
    let f : ℝ → ℝ := fun u => 1 / (1 + delta - u)
    let p : ℝ → ℝ := fun u => a + b * u
    1 / (4 * delta * (1 + delta) * (1 + 2 * delta)) ≤
      max (|f 0 - p 0|) (max (|f (1 / 2) - p (1 / 2)|) (|f 1 - p 1|)) := by
  intro f p
  set E : ℝ := max (|f 0 - p 0|) (max (|f (1 / 2) - p (1 / 2)|) (|f 1 - p 1|))
  have h0 : |f 0 - p 0| ≤ E := le_max_left _ _
  have hhalf : |f (1 / 2) - p (1 / 2)| ≤ E := le_trans (le_max_left _ _) (le_max_right _ _)
  have h1 : |f 1 - p 1| ≤ E := le_trans (le_max_right _ _) (le_max_right _ _)
  have hd1 : 1 + delta ≠ 0 := by linarith
  have hd2 : 1 + 2 * delta ≠ 0 := by linarith
  have hd0 : delta ≠ 0 := hdelta.ne'
  have hdiff : (f 0 - p 0) - 2 * (f (1 / 2) - p (1 / 2)) + (f 1 - p 1) =
      1 / (delta * (1 + delta) * (1 + 2 * delta)) := by
    dsimp only [f, p]
    have hmid : 1 + delta - (1 / 2 : ℝ) = (1 + 2 * delta) / 2 := by ring
    have hend : 1 + delta - 1 = delta := by ring
    rw [sub_zero, hmid, hend]
    field_simp [hd0, hd1, hd2]
    ring
  have h0_le : f 0 - p 0 ≤ E := le_trans (le_abs_self _) h0
  have h1_le : f 1 - p 1 ≤ E := le_trans (le_abs_self _) h1
  have hhalf_ge : -E ≤ f (1 / 2) - p (1 / 2) := by
    have := neg_abs_le (f (1 / 2) - p (1 / 2))
    linarith
  have h4E : 1 / (delta * (1 + delta) * (1 + 2 * delta)) ≤ 4 * E := by linarith
  have hrew : 1 / (4 * delta * (1 + delta) * (1 + 2 * delta)) =
      (1 / (delta * (1 + delta) * (1 + 2 * delta))) / 4 := by
    field_simp [hd0, hd1, hd2]
  linarith

/-- Positive bridge for H3 (exact shared-denominator rational slab residual clearing):
if `v(u) = P(u) / Q(u)` on `[0, 1]` with strictly positive scalar denominator `Q(u) > 0`,
then the quadratic Navier-Stokes-type defect `R(u) = v'(u) + L * v(u) + B * v(u)^2 - F(u)`
equals `R_num(u) / Q(u)^2` for the cleared numerator
`R_num(u) = Q(u) * P'(u) - P(u) * Q'(u) + L * P(u) * Q(u) + B * P(u)^2 - F(u) * Q(u)^2`,
and `R(u)^2 <= M` is pointwise equivalent to the division-free inequality
`R_num(u)^2 <= M * Q(u)^4`.
When `P`, `Q`, and `F` (or the cleared forcing term `Q^2 * F`) are polynomial, this cleared
inequality is a polynomial sign condition suitable for a `HomPoly` certificate. -/
theorem shared_denominator_rational_slab_residual_exact
    (P P' Q Q' F : ℝ → ℝ) (L B M u : ℝ)
    (hQ : 0 < Q u)
    (hP : HasDerivAt P (P' u) u)
    (hQd : HasDerivAt Q (Q' u) u) :
    let v : ℝ → ℝ := fun s => P s / Q s
    let R_num : ℝ := Q u * P' u - P u * Q' u + L * P u * Q u + B * (P u) ^ 2 - F u * (Q u) ^ 2
    HasDerivAt v ((Q u * P' u - P u * Q' u) / (Q u) ^ 2) u ∧
    ((Q u * P' u - P u * Q' u) / (Q u) ^ 2 + L * v u + B * (v u) ^ 2 - F u =
      R_num / (Q u) ^ 2) ∧
    (((R_num / (Q u) ^ 2) ^ 2 ≤ M) ↔ R_num ^ 2 ≤ M * (Q u) ^ 4) := by
  intro v R_num
  have hQne : Q u ≠ 0 := hQ.ne'
  have hQ4pos : 0 < (Q u) ^ 4 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hdiv := hP.fun_div hQd hQne
    refine hdiv.congr_deriv ?_
    ring
  · dsimp only [v, R_num]
    field_simp [hQne]
  · rw [div_pow, show ((Q u) ^ 2) ^ 2 = (Q u) ^ 4 by ring, div_le_iff₀ hQ4pos]

/-! ## H4: Naive Denominator Product Overflow & Sign Inversion vs. Positive LCM Primitive Scaling -/

private theorem pow_sub_one_lt_pow {b e1 e2 : ℕ} (hb : 1 < b) (he : e1 < e2) :
    b ^ e1 - 1 < b ^ e2 := by
  have hpos : 0 < b ^ e1 := Nat.pow_pos (by omega)
  have hsub : b ^ e1 - 1 < b ^ e1 := Nat.sub_lt hpos (by omega)
  exact lt_trans hsub (Nat.pow_lt_pow_right hb he)

/-- Refutation of H4:
1. Multiplying the strictly negative polynomial `p(u) = -1 - u` (`p(u) <= -1 < 0` on `[0, 1]`)
   by negative common denominator `-1` produces `1 + u` with strictly positive Bernstein
   controls `(1, 2)`.
2. Multiplying 10 identical denominators `d_k = 2^30` produces `2^300 > 2^256 - 1` (overflowing
   `I256`), whereas their `lcm` is `2^30 < 2^31`, leaving 225 bits of headroom. -/
theorem naive_denom_product_and_sign_flip_refuted :
    (∀ u ∈ Set.Icc (0 : ℝ) 1, (-1 : ℝ) - u < 0 ∧ 0 < (-1 : ℝ) * ((-1 : ℝ) - u)) ∧
    ((2 ^ 30 : ℕ) ^ 10 > 2 ^ 256 - 1 ∧ (2 ^ 30 : ℕ) < 2 ^ 31) := by
  constructor
  · intro u hu
    constructor <;> linarith [hu.1]
  · constructor
    · rw [← pow_mul]
      exact pow_sub_one_lt_pow (b := 2) (e1 := 256) (e2 := 30 * 10) (by omega) (by omega)
    · exact Nat.pow_lt_pow_right (by omega) (by omega)

/-- Positive bridge for H4 (exact positive-LCM primitive-content sign equivalence):
given any rational polynomial `p(u) = sum_{k=0}^d (n_k / d_k) u^k` with `d_k > 0`, positive
common multiple `L > 0` (`d_k | L`), and positive content `g > 0` dividing every scaled integer
numerator `(L / d_k) * n_k`, the primitive integer polynomial `P_prim` satisfies
`P_prim(u) = (L / g) * p(u)` identically on `ℝ`, preserving both `>= 0` and `> 0`. -/
theorem positive_lcm_primitive_sign_equivalence
    {d : ℕ} (n : Fin (d + 1) → ℤ) (den : Fin (d + 1) → ℕ)
    (hden : ∀ k, 0 < den k)
    (L g : ℕ) (hL : 0 < L) (hg : 0 < g)
    (hdvdL : ∀ k, den k ∣ L)
    (hdvdg : ∀ k, (g : ℤ) ∣ (((L / den k : ℕ) : ℤ) * n k)) :
    let p : ℝ → ℝ := fun u => ∑ k : Fin (d + 1), ((n k : ℝ) / (den k : ℝ)) * u ^ k.1
    let P_prim : ℝ → ℝ := fun u =>
      ∑ k : Fin (d + 1), ((((L / den k : ℕ) : ℤ) * n k / (g : ℤ) : ℤ) : ℝ) * u ^ k.1
    ∀ u : ℝ,
      P_prim u = ((L : ℝ) / (g : ℝ)) * p u ∧
      (0 ≤ P_prim u ↔ 0 ≤ p u) ∧
      (0 < P_prim u ↔ 0 < p u) := by
  intro p P_prim u
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hscale_pos : (0 : ℝ) < (L : ℝ) / (g : ℝ) := div_pos hL_pos hg_pos
  have heq : P_prim u = ((L : ℝ) / (g : ℝ)) * p u := by
    dsimp only [p, P_prim]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdk_pos : (0 : ℝ) < (den k : ℝ) := by exact_mod_cast hden k
    have hdk_ne : (den k : ℝ) ≠ 0 := hdk_pos.ne'
    have hg_ne : (g : ℝ) ≠ 0 := hg_pos.ne'
    have hmulL : ((L / den k : ℕ) : ℝ) * (den k : ℝ) = (L : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvdL k)
    have hmulg : ((((L / den k : ℕ) : ℤ) * n k / (g : ℤ) : ℤ) : ℝ) * (g : ℝ) =
        ((L / den k : ℕ) : ℝ) * (n k : ℝ) := by
      have hint : (((L / den k : ℕ) : ℤ) * n k / (g : ℤ)) * (g : ℤ) =
          ((L / den k : ℕ) : ℤ) * n k := Int.ediv_mul_cancel (hdvdg k)
      have hcast := congrArg (fun z : ℤ => (z : ℝ)) hint
      push_cast at hcast
      exact hcast
    have hcoeff : ((((L / den k : ℕ) : ℤ) * n k / (g : ℤ) : ℤ) : ℝ) =
        ((L : ℝ) / (g : ℝ)) * ((n k : ℝ) / (den k : ℝ)) := by
      have hdivL : ((L / den k : ℕ) : ℝ) = (L : ℝ) / (den k : ℝ) := by
        rw [eq_div_iff hdk_ne]
        exact hmulL
      have hmul_both : ((((L / den k : ℕ) : ℤ) * n k / (g : ℤ) : ℤ) : ℝ) * (g : ℝ) =
          ((L : ℝ) / (g : ℝ)) * ((n k : ℝ) / (den k : ℝ)) * (g : ℝ) := by
        rw [hmulg, hdivL]
        field_simp [hdk_ne, hg_ne]
      exact mul_right_cancel₀ hg_ne hmul_both
    rw [hcoeff]
    ring
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    exact ⟨fun h => nonneg_of_mul_nonneg_right h hscale_pos,
      fun h => mul_nonneg (le_of_lt hscale_pos) h⟩
  · rw [heq]
    exact ⟨fun h => pos_of_mul_pos_right h (le_of_lt hscale_pos),
      fun h => mul_pos hscale_pos h⟩

/-! ## H5: Dropped/Flipped Seam Jump Support vs. Arbitrary-`N`-Piece Telescoping Weak Duality -/

/-- Refutation of H5: on an explicit 2-piece constant trajectory `r(u) = (1, 0)` over
`[0, 1/2]` and `[1/2, 1]` with `S = I`, `m = 1`, `start = finish = (1, 0)`,
`touch = {(1, 0)}`, and zero primal action `A(r) = 0`, the piecewise-constant dual
certificate `(P_0 = (0, 0), z_0 = (0, 0), Q_0 = 0)` and
`(P_1 = (1, 0), z_1 = (1/2, 0), Q_1 = 1/4)` satisfies BOTH the rate tests
`2 S z_j - P_j >= 0` AND the vertex tests `d_j Q_j - P_j' . w - d_j m(w) z_j^T S z_j >= 0`
identically; the exact dual price is `1 - 0 - 1/8 - 1 = -1/8 <= 0 = A(r)`, whereas
omitting the seam jump support gives `7/8 > A(r)` and flipping its sign gives `15/8 > A(r)`. -/
theorem dropped_or_flipped_jump_penalty_breaks_duality :
    let startPt : ℝ × ℝ := (1, 0)
    let finishPt : ℝ × ℝ := (1, 0)
    let touchPt : ℝ × ℝ := (1, 0)
    let P0 : ℝ × ℝ := (0, 0)
    let z0 : ℝ × ℝ := (0, 0)
    let Q0 : ℝ := 0
    let P1 : ℝ × ℝ := (1, 0)
    let z1 : ℝ × ℝ := (1 / 2, 0)
    let Q1 : ℝ := 1 / 4
    let d0 : ℝ := 1 / 2
    let d1 : ℝ := 1 / 2
    let rate0 : ℝ × ℝ := (2 * z0.1 - P0.1, 2 * z0.2 - P0.2)
    let rate1 : ℝ × ℝ := (2 * z1.1 - P1.1, 2 * z1.2 - P1.2)
    let vert0 : ℝ := d0 * Q0 - d0 * (z0.1 ^ 2 + z0.2 ^ 2)
    let vert1 : ℝ := d1 * Q1 - d1 * (z1.1 ^ 2 + z1.2 ^ 2)
    let jump : ℝ × ℝ := (P1.1 - P0.1, P1.2 - P0.2)
    let endTerm : ℝ := P1.1 * finishPt.1 + P1.2 * finishPt.2
    let startTerm : ℝ := P0.1 * startPt.1 + P0.2 * startPt.2
    let integralTerm : ℝ := d0 * Q0 + d1 * Q1
    let jumpSupport : ℝ := jump.1 * touchPt.1 + jump.2 * touchPt.2
    let action : ℝ := 0
    (0 ≤ rate0.1 ∧ 0 ≤ rate0.2 ∧ 0 ≤ rate1.1 ∧ 0 ≤ rate1.2 ∧ 0 ≤ vert0 ∧ 0 ≤ vert1) ∧
    (endTerm - startTerm - integralTerm - jumpSupport = -(1 / 8 : ℝ) ∧
      endTerm - startTerm - integralTerm - jumpSupport ≤ action) ∧
    (action < endTerm - startTerm - integralTerm) ∧
    (action < endTerm - startTerm - integralTerm + jumpSupport) := by
  norm_num

/-- Positive bridge for H5 (exact arbitrary-`N`-piece telescoping integration-by-parts
boundary identity): for ANY `N >= 1` continuous piecewise-`C^1` trajectory pieces
`r_j : [0, 1] -> ℝ^2` (`j in Fin N`) with interior continuity `r_{j-1}(1) = r_j(0)` for
`1 <= j < N`, and ANY `C^1` costate pieces `P_j : [0, 1] -> ℝ^2`, the exact telescoping
boundary identity holds:
`P_{N-1}(1) . r_{N-1}(1) - P_0(0) . r_0(0) - sum_{j=1}^{N-1} (P_j(0) - P_{j-1}(1)) . r_j(0)`
`= sum_{j=0}^{N-1} int_0^1 (P_j'(u) . r_j(u) + P_j(u) . r_j'(u)) du`. -/
theorem multi_piece_telescoping_jump_duality_exact
    {N : ℕ} (hN : 1 ≤ N)
    (r1 r1' r2 r2' P1 P1' P2 P2' : Fin N → ℝ → ℝ)
    (hcont_r1 : ∀ (j : ℕ) (hj : j + 1 < N), r1 ⟨j, by omega⟩ 1 = r1 ⟨j + 1, hj⟩ 0)
    (hcont_r2 : ∀ (j : ℕ) (hj : j + 1 < N), r2 ⟨j, by omega⟩ 1 = r2 ⟨j + 1, hj⟩ 0)
    (hr1 : ∀ j : Fin N, ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (r1 j) (r1' j u) u)
    (hr2 : ∀ j : Fin N, ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (r2 j) (r2' j u) u)
    (hP1 : ∀ j : Fin N, ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (P1 j) (P1' j u) u)
    (hP2 : ∀ j : Fin N, ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (P2 j) (P2' j u) u)
    (hint : ∀ j : Fin N, IntervalIntegrable
      (fun u => P1' j u * r1 j u + P1 j u * r1' j u + (P2' j u * r2 j u + P2 j u * r2' j u))
      MeasureTheory.volume 0 1) :
    let dot : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a b => a.1 * b.1 + a.2 * b.2
    let pEnd : Fin N → ℝ × ℝ := fun j => (P1 j 1, P2 j 1)
    let pStart : Fin N → ℝ × ℝ := fun j => (P1 j 0, P2 j 0)
    let rEnd : Fin N → ℝ × ℝ := fun j => (r1 j 1, r2 j 1)
    let rStart : Fin N → ℝ × ℝ := fun j => (r1 j 0, r2 j 0)
    dot (pEnd ⟨N - 1, by omega⟩) (rEnd ⟨N - 1, by omega⟩)
      - dot (pStart ⟨0, by omega⟩) (rStart ⟨0, by omega⟩)
      - ∑ j : Fin (N - 1),
          dot (pStart ⟨j.1 + 1, by omega⟩ - pEnd ⟨j.1, by omega⟩) (rStart ⟨j.1 + 1, by omega⟩) =
      ∑ j : Fin N,
        ∫ u in (0 : ℝ)..1,
          (P1' j u * r1 j u + P1 j u * r1' j u + (P2' j u * r2 j u + P2 j u * r2' j u)) := by
  intro dot pEnd pStart rEnd rStart
  -- Step 1: On each piece `j`, apply FTC to `u |-> P1 j u * r1 j u + P2 j u * r2 j u`.
  have hpiece : ∀ j : Fin N,
      (∫ u in (0 : ℝ)..1,
        (P1' j u * r1 j u + P1 j u * r1' j u + (P2' j u * r2 j u + P2 j u * r2' j u))) =
        dot (pEnd j) (rEnd j) - dot (pStart j) (rStart j) := by
    intro j
    let G : ℝ → ℝ := fun u => P1 j u * r1 j u + P2 j u * r2 j u
    have hG : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt G
          (P1' j u * r1 j u + P1 j u * r1' j u + (P2' j u * r2 j u + P2 j u * r2' j u)) u := by
      intro u hu
      exact ((hP1 j u hu).fun_mul (hr1 j u hu)).fun_add ((hP2 j u hu).fun_mul (hr2 j u hu))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hint j)
  simp_rw [hpiece]
  -- Step 2: Algebraic telescoping over `N = (N - 1) + 1` pieces using trajectory continuity.
  have htele : ∀ (m : ℕ) (hm : m + 1 ≤ N),
      (∑ k : Fin (m + 1),
        (dot (pEnd ⟨k.1, by omega⟩) (rEnd ⟨k.1, by omega⟩)
          - dot (pStart ⟨k.1, by omega⟩) (rStart ⟨k.1, by omega⟩))) =
      dot (pEnd ⟨m, by omega⟩) (rEnd ⟨m, by omega⟩)
        - dot (pStart ⟨0, by omega⟩) (rStart ⟨0, by omega⟩)
        - ∑ k : Fin m,
            dot (pStart ⟨k.1 + 1, by omega⟩ - pEnd ⟨k.1, by omega⟩)
              (rStart ⟨k.1 + 1, by omega⟩) := by
    intro m hm
    induction m with
    | zero =>
      simp
    | succ k ih =>
      have hk : k + 1 ≤ N := by omega
      conv_lhs => rw [Fin.sum_univ_castSucc]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      have hih := ih hk
      have hcast1 :
          (∑ x : Fin (k + 1),
            (dot (pEnd ⟨(Fin.castSucc x).1, by omega⟩) (rEnd ⟨(Fin.castSucc x).1, by omega⟩)
              - dot (pStart ⟨(Fin.castSucc x).1, by omega⟩) (rStart ⟨(Fin.castSucc x).1, by omega⟩))) =
          ∑ x : Fin (k + 1),
            (dot (pEnd ⟨x.1, by omega⟩) (rEnd ⟨x.1, by omega⟩)
              - dot (pStart ⟨x.1, by omega⟩) (rStart ⟨x.1, by omega⟩)) := rfl
      have hcast2 :
          (∑ x : Fin k,
            dot (pStart ⟨(Fin.castSucc x).1 + 1, by omega⟩ - pEnd ⟨(Fin.castSucc x).1, by omega⟩)
              (rStart ⟨(Fin.castSucc x).1 + 1, by omega⟩)) =
          ∑ x : Fin k,
            dot (pStart ⟨x.1 + 1, by omega⟩ - pEnd ⟨x.1, by omega⟩)
              (rStart ⟨x.1 + 1, by omega⟩) := rfl
      rw [hcast1, hih, hcast2]
      have hc1 : r1 ⟨k, by omega⟩ 1 = r1 ⟨k + 1, by omega⟩ 0 := hcont_r1 k (by omega)
      have hc2 : r2 ⟨k, by omega⟩ 1 = r2 ⟨k + 1, by omega⟩ 0 := hcont_r2 k (by omega)
      simp only [Fin.val_last, dot, pEnd, pStart, rEnd, rStart, Prod.fst_sub, Prod.snd_sub]
      rw [hc1, hc2]
      ring
  have hfinal := htele (N - 1) (by omega)
  have hsum_eq :
      (∑ j : Fin N, (dot (pEnd j) (rEnd j) - dot (pStart j) (rStart j))) =
      ∑ k : Fin (N - 1 + 1),
        (dot (pEnd ⟨k.1, by omega⟩) (rEnd ⟨k.1, by omega⟩)
          - dot (pStart ⟨k.1, by omega⟩) (rStart ⟨k.1, by omega⟩)) := by
    refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro b _; exact ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _; rfl
  rw [hsum_eq, hfinal]

end Navier.SlabContinuationBarrierHypotheses
