import Mathlib

/-!
# Autonomous Neutral-Phase Elimination, Infinite-Dimensional Inverse-Branch Symbolic Dynamics, and Elementary Variable-Roof Suspension Entropy Hypotheses

Formalizes four interconnected hypothesis families and ten sharp counterexamples
establishing the Lean-4-minimal symbolic-dynamics and topological-entropy engine
after a certified transverse parabolic homoclinic orbit, strictly within Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and directly
targeting Mathlib's `Dynamics.coverEntropy`:

- **H1 (Autonomous Free-Duration Neutral-Phase Schur Elimination vs. Unrepaired Neutral
  Difference Non-Surjectivity & Global Hyperplane Double-Crossings):**
  Proves that introducing per-block free duration corrections `d_k` paired with local
  transverse sections `ell_k` (`|ell_k(g_k)| >= aStar > 0`) eliminates the singular neutral
  difference operator `(D theta)_k = theta_{k+1} - theta_k` by a bounded local Schur
  complement on `l^infty(Z)` with explicit constants (`K_N * C_Pi * Q` and
  `2 * ||p||_infty / aStar + (L_ell / aStar) * (M_U * K_N * C_Pi + 1) * Q`).
  Refutes pinned neutral-difference surjectivity (`D theta = 1` has no bounded solution even
  with `theta 0 = 0`) and refutes global affine hyperplanes as first-return sections
  (`(cos t, sin t)` crosses `x = 0` twice per period).
- **H2 (Infinite-Dimensional Banach-Space Inverse-Branch Mixed-Gain Coding Engine &
  Backward-Uniqueness Return-Map Injectivity):**
  For ANY real Banach space `E` (no compactness of closed balls assumed), proves:
  (1) 1D IVT + strong oriented monotonicity yields a unique Lipschitz inverse branch
      `h_i : [-1, 1] x B -> I_i` with Lipschitz constants `(1/m, L/m)`;
  (2) mixed-gain contraction (`1/m + L/(m*c) <= kappa < 1`, `c*p + q <= kappa < 1`) yields
      a unique complete bi-infinite return itinerary `z_omega : Z -> R x E` for every
      `omega : Z -> Fin 2`;
  (3) finite-propagation cylinder modulus `D * kappa^m`, exact shift covariance
      `z_{shift omega} k = z_omega (k + 1)` with zero radius creep, and periodic-word
      realization;
  (4) return-map injectivity `R(x) = R(y) -> x = y` from backward uniqueness + genuine
      first-return property.
  Refutes six failure modes: 3-fixed-point polynomial map without mixed gain
  `(3 x + y, (8/11)(4 x^3 - 3 x))`, past-collapsing central state without backward
  uniqueness, nonlocal zero-contraction discontinuity, irrational circle factor with zero
  periodic points, increasing-weight unboundedness on unit tails, and `E_1 -> E_2`
  regularity failure (`v_n = e_n / n^2`).
- **H3 (Elementary Square-Phase / Binary-Bump Variable-Roof Suspension Entropy Directly
  Into Mathlib's `Dynamics.coverEntropy`):**
  Constructs piecewise-affine 1-periodic `squarePhase : R -> R x R` and `symbolBump : R -> R`,
  proves the quarter-turn lower bound `>= 1/2`, proves the IVT unwrapped-clock no-drift
  theorem `|q_omega(t) - q_{omega'}(t)| < 1/4` (eliminating cumulative roof drift without
  measure theory, Variational Principle, or Abramov's formula), proves dynamical-net
  cardinality `>= 2^(floor((m - 1) / tauMax))`, proves directly
  `((Real.log 2 / tauMax : R) : EReal) <= Dynamics.coverEntropy (S 1) K`, and proves the
  purely rational lower bound `53056 / 76545 < Real.log 2`. Refutes prefix-synchronized
  clocks on future-dependent roofs and non-descending roofs on factor fibers.
- **H4 (Quantitative Collar Crossing Re-Locking & Two-Dwell Duration Separation):**
  Proves existence and uniqueness of paired section crossings inside `(t - delta, t + delta)`
  under nested-ball speed/transversality guards, and proves two-dwell symbol equality from
  `2 * delta < P_lower - 2 * r_tau`.
-/

set_option autoImplicit false

namespace Navier.InverseBranchSymbolicDynamicsAndSuspensionEntropyHypotheses

open scoped Real Topology Uniformity ENNReal
open Filter Set Dynamics UniformSpace

abbrev Word := ℤ → Fin 2

def shiftWord (ω : Word) : Word := fun k => ω (k + 1)

def AgreeOn (ω ω' : Word) (m : ℕ) : Prop :=
  ∀ k : ℤ, k.natAbs ≤ m → ω k = ω' k

/-! ## H1: Autonomous Free-Duration Neutral-Phase Schur Elimination & Counterexamples -/

/-- **Positive Theorem H1a (Autonomous Free-Duration Schur Elimination on `l^infty(Z)`):**
Given compatible endpoint tangents `g_k` with certified transverse phase conorms
`|α_k| ≥ aStar > 0`, bounded functionals `‖ell_k‖ ≤ L_ell`, bounded forward variational maps
`‖U_k‖ ≤ M_U`, and a uniformly bounded normal inverse `y` solving the projected recurrence
on `ker(ell_k)` with `‖y_k‖ ≤ K_N * C_Pi * Q`, the explicit local duration formula
`d_k = p_{k+1}/α_{k+1} - p_k/α_k - ell_{k+1}(U_k y_k + q_k)/α_{k+1}` solves every matching
and phase equation with uniform `l^infty(Z)` bounds (no infinite neutral difference inverse). -/
theorem autonomous_duration_schur_elimination
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℤ → X) (ell : ℤ → X →L[ℝ] ℝ) (U : ℤ → X →L[ℝ] X)
    (p : ℤ → ℝ) (q y : ℤ → X)
    {aStar GStar L_ell M_U K_N Q P_sup : ℝ}
    (haStar : 0 < aStar) (hGStar : 0 ≤ GStar) (hL_ell : 0 ≤ L_ell)
    (hM_U : 0 ≤ M_U) (hKN : 0 ≤ K_N) (hQ : 0 ≤ Q) (hPsup : 0 ≤ P_sup)
    (halpha : ∀ k : ℤ, aStar ≤ |ell k (g k)|)
    (hg : ∀ k : ℤ, ‖g k‖ ≤ GStar)
    (hell : ∀ k : ℤ, ‖ell k‖ ≤ L_ell)
    (hU : ∀ k : ℤ, ‖U k‖ ≤ M_U)
    (hU_aut : ∀ k : ℤ, U k (g k) = g (k + 1))
    (hp : ∀ k : ℤ, |p k| ≤ P_sup)
    (hq : ∀ k : ℤ, ‖q k‖ ≤ Q)
    (hy_ker : ∀ k : ℤ, ell k (y k) = 0)
    (hy_rec : ∀ k : ℤ,
      y (k + 1) = (U k (y k) + q k) - (ell (k + 1) (U k (y k) + q k) / ell (k + 1) (g (k + 1))) • g (k + 1))
    (hy_bound : ∀ k : ℤ, ‖y k‖ ≤ K_N * (1 + GStar * L_ell / aStar) * Q) :
    let C_Pi : ℝ := 1 + GStar * L_ell / aStar
    let x : ℤ → X := fun k => y k + (p k / ell k (g k)) • g k
    let d : ℤ → ℝ := fun k =>
      p (k + 1) / ell (k + 1) (g (k + 1)) - p k / ell k (g k) -
        ell (k + 1) (U k (y k) + q k) / ell (k + 1) (g (k + 1))
    (∀ k : ℤ, ell k (x k) = p k) ∧
    (∀ k : ℤ, x (k + 1) = U k (x k) + d k • g (k + 1) + q k) ∧
    (∀ k : ℤ, ‖x k‖ ≤ K_N * C_Pi * Q + (GStar / aStar) * P_sup) ∧
    (∀ k : ℤ, |d k| ≤ 2 * P_sup / aStar + (L_ell / aStar) * (M_U * K_N * C_Pi + 1) * Q) := by
  intro C_Pi x d
  have halpha_ne : ∀ k : ℤ, ell k (g k) ≠ 0 := fun k h0 => by
    have h := halpha k; rw [h0, abs_zero] at h; linarith
  have halpha_inv : ∀ k : ℤ, |ell k (g k)|⁻¹ ≤ aStar⁻¹ := fun k =>
    inv_anti₀ haStar (halpha k)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    dsimp only [x]
    rw [map_add, hy_ker k, zero_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ (halpha_ne k)]
  · intro k
    dsimp only [x, d]
    rw [map_add, map_smul, hU_aut k, hy_rec k]
    module
  · intro k
    dsimp only [x]
    have hterm : ‖(p k / ell k (g k)) • g k‖ ≤ (GStar / aStar) * P_sup := by
      rw [norm_smul, Real.norm_eq_abs, abs_div]
      have hdiv : |p k| / |ell k (g k)| ≤ P_sup / aStar := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul (hp k) (halpha_inv k) (by positivity) hPsup
      calc |p k| / |ell k (g k)| * ‖g k‖
          ≤ (P_sup / aStar) * GStar :=
            mul_le_mul hdiv (hg k) (norm_nonneg _) (by positivity)
        _ = (GStar / aStar) * P_sup := by ring
    exact (norm_add_le _ _).trans (add_le_add (hy_bound k) hterm)
  · intro k
    dsimp only [d]
    have hp1 : |p (k + 1) / ell (k + 1) (g (k + 1))| ≤ P_sup / aStar := by
      rw [abs_div, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul (hp (k + 1)) (halpha_inv (k + 1)) (by positivity) hPsup
    have hp0 : |p k / ell k (g k)| ≤ P_sup / aStar := by
      rw [abs_div, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul (hp k) (halpha_inv k) (by positivity) hPsup
    have hUyq : ‖U k (y k) + q k‖ ≤ (M_U * K_N * C_Pi + 1) * Q := by
      have hUy : ‖U k (y k)‖ ≤ M_U * (K_N * C_Pi * Q) :=
        ((U k).le_opNorm (y k)).trans (mul_le_mul (hU k) (hy_bound k) (norm_nonneg _) hM_U)
      calc ‖U k (y k) + q k‖ ≤ ‖U k (y k)‖ + ‖q k‖ := norm_add_le _ _
        _ ≤ M_U * (K_N * C_Pi * Q) + Q := add_le_add hUy (hq k)
        _ = (M_U * K_N * C_Pi + 1) * Q := by ring
    have hC_Pi_nn : 0 ≤ C_Pi := by dsimp only [C_Pi]; positivity
    have hnum : |ell (k + 1) (U k (y k) + q k)| ≤ L_ell * ((M_U * K_N * C_Pi + 1) * Q) := by
      calc |ell (k + 1) (U k (y k) + q k)|
          = ‖ell (k + 1) (U k (y k) + q k)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ell (k + 1)‖ * ‖U k (y k) + q k‖ := (ell (k + 1)).le_opNorm _
        _ ≤ L_ell * ((M_U * K_N * C_Pi + 1) * Q) :=
            mul_le_mul (hell (k + 1)) hUyq (norm_nonneg _) hL_ell
    have hlast :
        |ell (k + 1) (U k (y k) + q k) / ell (k + 1) (g (k + 1))| ≤
          (L_ell / aStar) * (M_U * K_N * C_Pi + 1) * Q := by
      rw [abs_div, div_eq_mul_inv]
      calc |ell (k + 1) (U k (y k) + q k)| * |ell (k + 1) (g (k + 1))|⁻¹
          ≤ (L_ell * ((M_U * K_N * C_Pi + 1) * Q)) * aStar⁻¹ :=
            mul_le_mul hnum (halpha_inv (k + 1)) (by positivity) (by positivity)
        _ = (L_ell / aStar) * (M_U * K_N * C_Pi + 1) * Q := by ring
    have htri : |p (k + 1) / ell (k + 1) (g (k + 1)) - p k / ell k (g k) -
          ell (k + 1) (U k (y k) + q k) / ell (k + 1) (g (k + 1))| ≤
        |p (k + 1) / ell (k + 1) (g (k + 1))| + |p k / ell k (g k)| +
          |ell (k + 1) (U k (y k) + q k) / ell (k + 1) (g (k + 1))| := by
      calc |p (k + 1) / ell (k + 1) (g (k + 1)) - p k / ell k (g k) -
              ell (k + 1) (U k (y k) + q k) / ell (k + 1) (g (k + 1))|
          ≤ |p (k + 1) / ell (k + 1) (g (k + 1)) - p k / ell k (g k)| +
              |ell (k + 1) (U k (y k) + q k) / ell (k + 1) (g (k + 1))| := abs_sub _ _
        _ ≤ |p (k + 1) / ell (k + 1) (g (k + 1))| + |p k / ell k (g k)| +
              |ell (k + 1) (U k (y k) + q k) / ell (k + 1) (g (k + 1))| :=
            add_le_add_left (abs_sub _ _) _
    have h2p : P_sup / aStar + P_sup / aStar = 2 * P_sup / aStar := by ring
    linarith

/-- **Counterexample H1-CE1 (Neutral Difference Non-Surjectivity Even With Pinning):**
No bounded sequence `θ : ℤ → ℝ` solves `θ (k + 1) - θ k = 1`, even with `θ 0 = 0`. -/
theorem neutral_phase_difference_non_surjective_even_with_pinning :
    ¬ ∃ θ : ℤ → ℝ, θ 0 = 0 ∧ (∀ k : ℤ, θ (k + 1) - θ k = 1) ∧ (∃ M : ℝ, ∀ k : ℤ, |θ k| ≤ M) := by
  rintro ⟨θ, h0, hdiff, M, hM⟩
  have hnat : ∀ n : ℕ, θ (n : ℤ) = (n : ℝ) := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have hstep := hdiff (n : ℤ)
      push_cast at hstep ⊢
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have h1 := hM (N : ℤ)
  rw [hnat N, abs_of_nonneg (Nat.cast_nonneg N)] at h1
  linarith

/-- **Counterexample H1-CE2 (Global Affine Hyperplane Double-Crossing on a Periodic Orbit):**
The periodic orbit `t ↦ (cos t, sin t)` of period `2 π` crosses the global hyperplane `x = 0`
at two distinct times `π / 2` and `3 π / 2` in `[0, 2 π)` with opposite nonzero transverse velocities. -/
theorem global_hyperplane_double_crossing_refutation :
    Real.cos (Real.pi / 2) = 0 ∧ Real.cos (3 * Real.pi / 2) = 0 ∧
    (0 : ℝ) < Real.pi / 2 ∧ Real.pi / 2 < 3 * Real.pi / 2 ∧ 3 * Real.pi / 2 < 2 * Real.pi ∧
    -Real.sin (Real.pi / 2) = -1 ∧ -Real.sin (3 * Real.pi / 2) = 1 := by
  have hpi := Real.pi_pos
  have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
    have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
    have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
  refine ⟨Real.cos_pi_div_two, hcos3, by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [Real.sin_pi_div_two]
  · rw [hsin3]; norm_num

/-! ## H2: Infinite-Dimensional Banach Inverse-Branch Mixed-Gain Horseshoe Engine -/

/-- **Positive Theorem H2a (V01: Scalar IVT + Oriented Monotonicity Inverse Branch Over Any Banach Space):**
On a closed interval `[a, b]` and closed ball `B ⊆ E` (any real Banach space `E`, no compactness
assumed), a continuous function `f : ℝ × E → ℝ` with oriented endpoint coverage (`e ∈ {-1, 1}`,
`e * f(a, y) ≤ -1`, `e * f(b, y) ≥ 1`), strong monotonicity `e * (f(x', y) - f(x, y)) ≥ m * (x' - x)`
(`m > 1`), and `L`-Lipschitz dependence in `y`, admits a UNIQUE inverse branch `h : [-1, 1] × B → [a, b]`
satisfying `f(h(ξ, y), y) = ξ` and Lipschitz constants `(1/m, L/m)`. -/
theorem scalar_inverse_branch_exists_unique_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b m L r_s : ℝ} (hab : a ≤ b) (hm : 1 < m) (_hL : 0 ≤ L)
    (e : ℝ) (he : e = 1 ∨ e = -1)
    (f : ℝ → E → ℝ)
    (hcont : ∀ y, ‖y‖ ≤ r_s → ContinuousOn (fun x => f x y) (Icc a b))
    (hleft : ∀ y, ‖y‖ ≤ r_s → e * f a y ≤ -1)
    (hright : ∀ y, ‖y‖ ≤ r_s → 1 ≤ e * f b y)
    (hmono : ∀ y, ‖y‖ ≤ r_s → ∀ x x', a ≤ x → x ≤ x' → x' ≤ b →
      m * (x' - x) ≤ e * (f x' y - f x y))
    (hlip : ∀ x, x ∈ Icc a b → ∀ y y', ‖y‖ ≤ r_s → ‖y'‖ ≤ r_s →
      |f x y - f x y'| ≤ L * ‖y - y'‖) :
    ∃ h : ℝ → E → ℝ,
      (∀ ξ y, ξ ∈ Icc (-1 : ℝ) 1 → ‖y‖ ≤ r_s →
        h ξ y ∈ Icc a b ∧ f (h ξ y) y = ξ ∧
        ∀ x ∈ Icc a b, f x y = ξ → x = h ξ y) ∧
      (∀ ξ ξ' y y', ξ ∈ Icc (-1 : ℝ) 1 → ξ' ∈ Icc (-1 : ℝ) 1 →
        ‖y‖ ≤ r_s → ‖y'‖ ≤ r_s →
        |h ξ y - h ξ' y'| ≤ (1 / m) * |ξ - ξ'| + (L / m) * ‖y - y'‖) := by
  have hm_pos : 0 < m := lt_trans zero_lt_one hm
  have habs_e : |e| = 1 := by rcases he with rfl | rfl <;> simp
  have he_sq : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hex_uniq : ∀ ξ y, ξ ∈ Icc (-1 : ℝ) 1 → ‖y‖ ≤ r_s →
      ∃! x : ℝ, x ∈ Icc a b ∧ f x y = ξ := by
    intro ξ y hξ hy
    have hcont_e : ContinuousOn (fun x => e * f x y) (Icc a b) :=
      continuousOn_const.mul (hcont y hy)
    have hmem_e : e * ξ ∈ Icc (e * f a y) (e * f b y) := by
      have habs_ξ : |ξ| ≤ 1 := abs_le.mpr hξ
      have habs_eξ : |e * ξ| ≤ 1 := by rw [abs_mul, habs_e, one_mul]; exact habs_ξ
      have h1 := abs_le.mp habs_eξ
      exact ⟨le_trans (hleft y hy) h1.1, le_trans h1.2 (hright y hy)⟩
    obtain ⟨x0, hx0_mem, hx0_eq⟩ := intermediate_value_Icc hab hcont_e hmem_e
    have hf0 : f x0 y = ξ := by
      have := congrArg (fun t => e * t) hx0_eq
      dsimp only at this
      rw [← mul_assoc, ← mul_assoc, he_sq, one_mul, one_mul] at this
      exact this
    refine ⟨x0, ⟨hx0_mem, hf0⟩, ?_⟩
    rintro x ⟨hx_mem, hfx⟩
    rcases le_total x x0 with hle | hle
    · have hmd := hmono y hy x x0 hx_mem.1 hle hx0_mem.2
      rw [hf0, hfx, sub_self, mul_zero] at hmd
      nlinarith
    · have hmd := hmono y hy x0 x hx0_mem.1 hle hx_mem.2
      rw [hf0, hfx, sub_self, mul_zero] at hmd
      nlinarith
  let h : ℝ → E → ℝ := fun ξ y =>
    if hcond : ξ ∈ Icc (-1 : ℝ) 1 ∧ ‖y‖ ≤ r_s then
      Classical.choose (hex_uniq ξ y hcond.1 hcond.2)
    else a
  have hspec : ∀ ξ y, ξ ∈ Icc (-1 : ℝ) 1 → ‖y‖ ≤ r_s →
      h ξ y ∈ Icc a b ∧ f (h ξ y) y = ξ ∧ ∀ x ∈ Icc a b, f x y = ξ → x = h ξ y := by
    intro ξ y hξ hy
    have hcond : ξ ∈ Icc (-1 : ℝ) 1 ∧ ‖y‖ ≤ r_s := ⟨hξ, hy⟩
    have hc := Classical.choose_spec (hex_uniq ξ y hξ hy)
    have heq : h ξ y = Classical.choose (hex_uniq ξ y hξ hy) := dif_pos hcond
    rw [heq]
    exact ⟨hc.1.1, hc.1.2, fun x hx hfx => hc.2 x ⟨hx, hfx⟩⟩
  refine ⟨h, hspec, ?_⟩
  intro ξ ξ' y y' hξ hξ' hy hy'
  obtain ⟨hx_mem, hfx, _⟩ := hspec ξ y hξ hy
  obtain ⟨hx'_mem, hfx', _⟩ := hspec ξ' y' hξ' hy'
  set x := h ξ y
  set x' := h ξ' y'
  have hmono_abs : m * |x - x'| ≤ |f x y - f x' y| := by
    rcases le_total x x' with hle | hle
    · have hmd := hmono y hy x x' hx_mem.1 hle hx'_mem.2
      have h1 : |x - x'| = x' - x := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      have h2 : e * (f x' y - f x y) ≤ |f x y - f x' y| := by
        calc e * (f x' y - f x y) ≤ |e * (f x' y - f x y)| := le_abs_self _
          _ = |e| * |f x' y - f x y| := abs_mul _ _
          _ = |f x y - f x' y| := by rw [habs_e, one_mul, abs_sub_comm]
      rw [h1]; exact hmd.trans h2
    · have hmd := hmono y hy x' x hx'_mem.1 hle hx_mem.2
      have h1 : |x - x'| = x - x' := abs_of_nonneg (sub_nonneg.mpr hle)
      have h2 : e * (f x y - f x' y) ≤ |f x y - f x' y| := by
        calc e * (f x y - f x' y) ≤ |e * (f x y - f x' y)| := le_abs_self _
          _ = |e| * |f x y - f x' y| := abs_mul _ _
          _ = |f x y - f x' y| := by rw [habs_e, one_mul]
      rw [h1]; exact hmd.trans h2
  have htri : |f x y - f x' y| ≤ |ξ - ξ'| + L * ‖y - y'‖ := by
    calc |f x y - f x' y|
        = |(f x y - f x' y') + (f x' y' - f x' y)| := by ring_nf
      _ ≤ |f x y - f x' y'| + |f x' y' - f x' y| := abs_add_le _ _
      _ = |ξ - ξ'| + |f x' y - f x' y'| := by rw [abs_sub_comm (f x' y') (f x' y), hfx, hfx']
      _ ≤ |ξ - ξ'| + L * ‖y - y'‖ := add_le_add le_rfl (hlip x' hx'_mem y y' hy hy')
  have hdiv := div_le_div_of_nonneg_right (hmono_abs.trans htri) hm_pos.le
  have hlhs : m * |x - x'| / m = |x - x'| := by field_simp [hm_pos.ne']
  have hrhs : (|ξ - ξ'| + L * ‖y - y'‖) / m = (1 / m) * |ξ - ξ'| + (L / m) * ‖y - y'‖ := by
    field_simp [hm_pos.ne']
  linarith

/-- Itinerary domain `D_ω` of bi-infinite sequences `(x_k, y_k)` in `I_{ω k} × B_E(0, r_s)`
equipped with the weighted sup metric `d_c(z, z') = sup_k max(|x_k - x'_k|, c ‖y_k - y'_k‖)`. -/
structure ItinerarySeq (E : Type*) [NormedAddCommGroup E]
    (lo hi : Fin 2 → ℝ) (r_s c : ℝ) (ω : Word) where
  x : ℤ → ℝ
  y : ℤ → E
  hx : ∀ k : ℤ, x k ∈ Icc (lo (ω k)) (hi (ω k))
  hy : ∀ k : ℤ, ‖y k‖ ≤ r_s

namespace ItinerarySeq

variable {E : Type*} [NormedAddCommGroup E] {lo hi : Fin 2 → ℝ} {r_s c : ℝ} {ω : Word}

@[ext]
lemma ext {z w : ItinerarySeq E lo hi r_s c ω} (hx : z.x = w.x) (hy : z.y = w.y) : z = w := by
  cases z; cases w; cases hx; cases hy; rfl

/-- Coordinatewise weighted distance at index `k`. -/
noncomputable def coordDist (c : ℝ) (z w : ItinerarySeq E lo hi r_s c ω) (k : ℤ) : ℝ :=
  max |z.x k - w.x k| (c * ‖z.y k - w.y k‖)

lemma coordDist_nonneg (_hc : 0 < c) (z w : ItinerarySeq E lo hi r_s c ω) (k : ℤ) :
    0 ≤ coordDist c z w k :=
  le_max_of_le_left (abs_nonneg _)

lemma coordDist_le_diam (hc : 0 < c) (hI : ∀ b, lo b ∈ Icc (-1 : ℝ) 1 ∧ hi b ∈ Icc (-1 : ℝ) 1)
    (z w : ItinerarySeq E lo hi r_s c ω) (k : ℤ) :
    coordDist c z w k ≤ max 2 (2 * c * r_s) := by
  unfold coordDist
  refine max_le ?_ ?_
  · have hzk := z.hx k
    have hwk := w.hx k
    have hb := hI (ω k)
    have hz1 : -1 ≤ z.x k ∧ z.x k ≤ 1 := ⟨le_trans hb.1.1 hzk.1, le_trans hzk.2 hb.2.2⟩
    have hw1 : -1 ≤ w.x k ∧ w.x k ≤ 1 := ⟨le_trans hb.1.1 hwk.1, le_trans hwk.2 hb.2.2⟩
    exact le_trans (abs_le.mpr ⟨by linarith, by linarith⟩) (le_max_left _ _)
  · have hny : ‖z.y k - w.y k‖ ≤ 2 * r_s := by
      calc ‖z.y k - w.y k‖ ≤ ‖z.y k‖ + ‖w.y k‖ := norm_sub_le _ _
        _ ≤ r_s + r_s := add_le_add (z.hy k) (w.hy k)
        _ = 2 * r_s := by ring
    calc c * ‖z.y k - w.y k‖ ≤ c * (2 * r_s) := mul_le_mul_of_nonneg_left hny hc.le
      _ = 2 * c * r_s := by ring
      _ ≤ max 2 (2 * c * r_s) := le_max_right _ _

/-- Weighted supremum distance on `ItinerarySeq`. -/
noncomputable def supDist (c : ℝ) (z w : ItinerarySeq E lo hi r_s c ω) : ℝ :=
  ⨆ k : ℤ, coordDist c z w k

lemma bddAbove_coordDist (hc : 0 < c)
    (hI : ∀ b, lo b ∈ Icc (-1 : ℝ) 1 ∧ hi b ∈ Icc (-1 : ℝ) 1)
    (z w : ItinerarySeq E lo hi r_s c ω) :
    BddAbove (Set.range (coordDist c z w)) :=
  ⟨max 2 (2 * c * r_s), by rintro _ ⟨k, rfl⟩; exact coordDist_le_diam hc hI z w k⟩

lemma coordDist_le_supDist (hc : 0 < c)
    (hI : ∀ b, lo b ∈ Icc (-1 : ℝ) 1 ∧ hi b ∈ Icc (-1 : ℝ) 1)
    (z w : ItinerarySeq E lo hi r_s c ω) (k : ℤ) :
    coordDist c z w k ≤ supDist c z w :=
  le_ciSup (bddAbove_coordDist hc hI z w) k

lemma supDist_le_iff (hc : 0 < c)
    (hI : ∀ b, lo b ∈ Icc (-1 : ℝ) 1 ∧ hi b ∈ Icc (-1 : ℝ) 1)
    (z w : ItinerarySeq E lo hi r_s c ω) {M : ℝ} (_hM : 0 ≤ M) :
    supDist c z w ≤ M ↔ ∀ k : ℤ, coordDist c z w k ≤ M := by
  constructor
  · intro h k; exact (coordDist_le_supDist hc hI z w k).trans h
  · intro h; exact ciSup_le h

end ItinerarySeq

/-- **Positive Theorem H2b (V02-V04: Unique Complete Banach Itinerary, Finite-Propagation
Cylinder Modulus `D * kappa^m`, Exact Shift Covariance, and Periodic-Word Realization):**
Given inverse branches `h_i : [-1, 1] × B → I_i ⊆ [-1, 1]` and forward stable maps
`g_i : I_i × B → B` on ANY real Banach space `E` satisfying the mixed-gain inequalities
`1/m + L/(m*c) ≤ kappa < 1` and `c*p + q ≤ kappa < 1`, there exists a UNIQUE complete
return orbit `z_ω : ℤ → ℝ × E` in `I_{ω k} × B` for every `ω : Word`, with:
1. Finite-propagation continuity modulus `max(|Δx_0|, c ‖Δy_0‖) ≤ D * kappa^m` whenever
   `AgreeOn ω ω' m`;
2. Exact shift covariance `z_{shiftWord ω} k = z_ω (k + 1)` with zero radius creep;
3. Exact periodic-word realization: `shiftWord^[N] ω = ω → z_ω (k + N) = z_ω k`. -/
theorem inverse_branch_coding_locality_shift_periodic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (lo hi : Fin 2 → ℝ) (hlo_le : ∀ b, lo b ≤ hi b)
    (hI : ∀ b, lo b ∈ Icc (-1 : ℝ) 1 ∧ hi b ∈ Icc (-1 : ℝ) 1)
    {r_s c m L p q kappa : ℝ}
    (hrs : 0 ≤ r_s) (hc : 0 < c) (hm : 1 < m) (hL : 0 ≤ L) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hkap_nn : 0 ≤ kappa) (hkap_lt : kappa < 1)
    (hgain1 : 1 / m + L / (m * c) ≤ kappa)
    (hgain2 : c * p + q ≤ kappa)
    (h_inv : Fin 2 → ℝ → E → ℝ) (g : Fin 2 → ℝ → E → E)
    (hh_mem : ∀ b ξ y, ξ ∈ Icc (-1 : ℝ) 1 → ‖y‖ ≤ r_s → h_inv b ξ y ∈ Icc (lo b) (hi b))
    (hh_lip : ∀ b ξ ξ' y y', ξ ∈ Icc (-1 : ℝ) 1 → ξ' ∈ Icc (-1 : ℝ) 1 →
      ‖y‖ ≤ r_s → ‖y'‖ ≤ r_s →
      |h_inv b ξ y - h_inv b ξ' y'| ≤ (1 / m) * |ξ - ξ'| + (L / m) * ‖y - y'‖)
    (hg_mem : ∀ b x y, x ∈ Icc (lo b) (hi b) → ‖y‖ ≤ r_s → ‖g b x y‖ ≤ r_s)
    (hg_lip : ∀ b x x' y y', x ∈ Icc (lo b) (hi b) → x' ∈ Icc (lo b) (hi b) →
      ‖y‖ ≤ r_s → ‖y'‖ ≤ r_s →
      ‖g b x y - g b x' y'‖ ≤ p * |x - x'| + q * ‖y - y'‖) :
    let D : ℝ := max 2 (2 * c * r_s)
    ∃ z : Word → ℤ → ℝ × E,
      (∀ ω k, (z ω k).1 ∈ Icc (lo (ω k)) (hi (ω k)) ∧ ‖(z ω k).2‖ ≤ r_s) ∧
      (∀ ω k, (z ω k).1 = h_inv (ω k) (z ω (k + 1)).1 (z ω k).2 ∧
              (z ω (k + 1)).2 = g (ω k) (z ω k).1 (z ω k).2) ∧
      (∀ ω (w : ℤ → ℝ × E),
        (∀ k, (w k).1 ∈ Icc (lo (ω k)) (hi (ω k)) ∧ ‖(w k).2‖ ≤ r_s) →
        (∀ k, (w k).1 = h_inv (ω k) (w (k + 1)).1 (w k).2 ∧
              (w (k + 1)).2 = g (ω k) (w k).1 (w k).2) →
        w = z ω) ∧
      (∀ ω ω' (n : ℕ), AgreeOn ω ω' n →
        max |(z ω 0).1 - (z ω' 0).1| (c * ‖(z ω 0).2 - (z ω' 0).2‖) ≤ D * kappa ^ n) ∧
      (∀ ω k, z (shiftWord ω) k = z ω (k + 1)) ∧
      (∀ ω (N : ℕ), shiftWord^[N] ω = ω → ∀ k : ℤ, z ω (k + N) = z ω k) := by
  intro D
  have hD_nn : 0 ≤ D := le_max_of_le_left (by norm_num)
  have hI_sub : ∀ b x, x ∈ Icc (lo b) (hi b) → x ∈ Icc (-1 : ℝ) 1 := fun b x hx =>
    ⟨le_trans (hI b).1.1 hx.1, le_trans hx.2 (hI b).2.2⟩
  -- For each word `ω`, build `T_ω` on `ItinerarySeq` and prove Picard convergence via Cauchy series!
  let stepT (ω : Word) (s : ItinerarySeq E lo hi r_s c ω) : ItinerarySeq E lo hi r_s c ω :=
    { x := fun k => h_inv (ω k) (s.x (k + 1)) (s.y k)
      y := fun k => g (ω (k - 1)) (s.x (k - 1)) (s.y (k - 1))
      hx := fun k => hh_mem (ω k) (s.x (k + 1)) (s.y k) (hI_sub _ _ (s.hx (k + 1))) (s.hy k)
      hy := fun k => hg_mem (ω (k - 1)) (s.x (k - 1)) (s.y (k - 1)) (s.hx (k - 1)) (s.hy (k - 1)) }
  have hT_contr : ∀ ω (u v : ItinerarySeq E lo hi r_s c ω),
      ItinerarySeq.supDist c (stepT ω u) (stepT ω v) ≤ kappa * ItinerarySeq.supDist c u v := by
    intro ω u v
    have hsup_nn : 0 ≤ ItinerarySeq.supDist c u v :=
      (ItinerarySeq.coordDist_nonneg hc u v 0).trans (ItinerarySeq.coordDist_le_supDist hc hI u v 0)
    rw [ItinerarySeq.supDist_le_iff hc hI _ _ (mul_nonneg hkap_nn hsup_nn)]
    intro k
    unfold ItinerarySeq.coordDist stepT
    dsimp only
    refine max_le ?_ ?_
    · have hl := hh_lip (ω k) (u.x (k + 1)) (v.x (k + 1)) (u.y k) (v.y k)
        (hI_sub _ _ (u.hx (k + 1))) (hI_sub _ _ (v.hx (k + 1))) (u.hy k) (v.hy k)
      have hx1 : |u.x (k + 1) - v.x (k + 1)| ≤ ItinerarySeq.supDist c u v :=
        (le_max_left _ _).trans (ItinerarySeq.coordDist_le_supDist hc hI u v (k + 1))
      have hy0 : c * ‖u.y k - v.y k‖ ≤ ItinerarySeq.supDist c u v :=
        (le_max_right _ _).trans (ItinerarySeq.coordDist_le_supDist hc hI u v k)
      have hy0' : ‖u.y k - v.y k‖ ≤ ItinerarySeq.supDist c u v / c :=
        (le_div_iff₀ hc).mpr (by linarith)
      have hm_pos : 0 < m := lt_trans zero_lt_one hm
      calc |h_inv (ω k) (u.x (k + 1)) (u.y k) - h_inv (ω k) (v.x (k + 1)) (v.y k)|
          ≤ (1 / m) * |u.x (k + 1) - v.x (k + 1)| + (L / m) * ‖u.y k - v.y k‖ := hl
        _ ≤ (1 / m) * ItinerarySeq.supDist c u v +
              (L / m) * (ItinerarySeq.supDist c u v / c) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hx1 (by positivity))
              (mul_le_mul_of_nonneg_left hy0' (by positivity))
        _ = (1 / m + L / (m * c)) * ItinerarySeq.supDist c u v := by
            field_simp [hm_pos.ne', hc.ne']
        _ ≤ kappa * ItinerarySeq.supDist c u v :=
            mul_le_mul_of_nonneg_right hgain1 hsup_nn
    · have hl := hg_lip (ω (k - 1)) (u.x (k - 1)) (v.x (k - 1)) (u.y (k - 1)) (v.y (k - 1))
        (u.hx (k - 1)) (v.hx (k - 1)) (u.hy (k - 1)) (v.hy (k - 1))
      have hx1 : |u.x (k - 1) - v.x (k - 1)| ≤ ItinerarySeq.supDist c u v :=
        (le_max_left _ _).trans (ItinerarySeq.coordDist_le_supDist hc hI u v (k - 1))
      have hy1 : c * ‖u.y (k - 1) - v.y (k - 1)‖ ≤ ItinerarySeq.supDist c u v :=
        (le_max_right _ _).trans (ItinerarySeq.coordDist_le_supDist hc hI u v (k - 1))
      calc c * ‖g (ω (k - 1)) (u.x (k - 1)) (u.y (k - 1)) -
              g (ω (k - 1)) (v.x (k - 1)) (v.y (k - 1))‖
          ≤ c * (p * |u.x (k - 1) - v.x (k - 1)| + q * ‖u.y (k - 1) - v.y (k - 1)‖) :=
            mul_le_mul_of_nonneg_left hl hc.le
        _ = (c * p) * |u.x (k - 1) - v.x (k - 1)| + q * (c * ‖u.y (k - 1) - v.y (k - 1)‖) := by ring
        _ ≤ (c * p) * ItinerarySeq.supDist c u v + q * ItinerarySeq.supDist c u v :=
            add_le_add
              (mul_le_mul_of_nonneg_left hx1 (mul_nonneg hc.le hp))
              (mul_le_mul_of_nonneg_left hy1 hq)
        _ = (c * p + q) * ItinerarySeq.supDist c u v := by ring
        _ ≤ kappa * ItinerarySeq.supDist c u v :=
            mul_le_mul_of_nonneg_right hgain2 hsup_nn
  -- Construct fixed point for each `ω` by coordinatewise Cauchy completeness in `ℝ` and `E`!
  have hex_fp : ∀ ω : Word, ∃ s : ItinerarySeq E lo hi r_s c ω, stepT ω s = s := by
    intro ω
    let s0 : ItinerarySeq E lo hi r_s c ω :=
      { x := fun k => lo (ω k)
        y := fun _ => 0
        hx := fun k => ⟨le_rfl, hlo_le (ω k)⟩
        hy := fun _ => by simpa using hrs }
    let seq : ℕ → ItinerarySeq E lo hi r_s c ω := fun n => (stepT ω)^[n] s0
    have hstep_dist : ∀ n : ℕ, ItinerarySeq.supDist c (seq n) (seq (n + 1)) ≤ D * kappa ^ n := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, mul_one]
        exact (ItinerarySeq.supDist_le_iff hc hI _ _ hD_nn).mpr
          (ItinerarySeq.coordDist_le_diam hc hI _ _)
      | succ n ih =>
        have hstep : seq (n + 1) = stepT ω (seq n) := Function.iterate_succ_apply' (stepT ω) n s0
        have hstep2 : seq (n + 2) = stepT ω (seq (n + 1)) :=
          Function.iterate_succ_apply' (stepT ω) (n + 1) s0
        rw [hstep, hstep2]
        calc ItinerarySeq.supDist c (stepT ω (seq n)) (stepT ω (seq (n + 1)))
            ≤ kappa * ItinerarySeq.supDist c (seq n) (seq (n + 1)) := hT_contr ω _ _
          _ ≤ kappa * (D * kappa ^ n) := mul_le_mul_of_nonneg_left ih hkap_nn
          _ = D * kappa ^ (n + 1) := by rw [pow_succ]; ring
    have hcauchy_x : ∀ k : ℤ, CauchySeq (fun n => (seq n).x k) := fun k =>
      cauchySeq_of_le_geometric kappa D hkap_lt fun n => by
        rw [Real.dist_eq]
        exact ((le_max_left _ _).trans (ItinerarySeq.coordDist_le_supDist hc hI _ _ k)).trans
          (hstep_dist n)
    have hcauchy_y : ∀ k : ℤ, CauchySeq (fun n => (seq n).y k) := fun k =>
      cauchySeq_of_le_geometric kappa (D / c) hkap_lt fun n => by
        rw [dist_eq_norm]
        have h1 : c * ‖(seq n).y k - (seq (n + 1)).y k‖ ≤ D * kappa ^ n :=
          ((le_max_right _ _).trans (ItinerarySeq.coordDist_le_supDist hc hI _ _ k)).trans
            (hstep_dist n)
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        linarith
    let xLim : ℤ → ℝ := fun k => limUnder atTop (fun n => (seq n).x k)
    let yLim : ℤ → E := fun k => limUnder atTop (fun n => (seq n).y k)
    have hx_tend : ∀ k : ℤ, Tendsto (fun n => (seq n).x k) atTop (𝓝 (xLim k)) := fun k =>
      (cauchySeq_tendsto_of_complete (hcauchy_x k)).choose_spec |> fun h =>
        tendsto_nhds_limUnder ⟨_, h⟩
    have hy_tend : ∀ k : ℤ, Tendsto (fun n => (seq n).y k) atTop (𝓝 (yLim k)) := fun k =>
      (cauchySeq_tendsto_of_complete (hcauchy_y k)).choose_spec |> fun h =>
        tendsto_nhds_limUnder ⟨_, h⟩
    have hx_mem : ∀ k : ℤ, xLim k ∈ Icc (lo (ω k)) (hi (ω k)) := fun k =>
      isClosed_Icc.mem_of_tendsto (hx_tend k) (Eventually.of_forall fun n => (seq n).hx k)
    have hy_mem : ∀ k : ℤ, ‖yLim k‖ ≤ r_s := fun k =>
      isClosed_le continuous_norm continuous_const |>.mem_of_tendsto (hy_tend k)
        (Eventually.of_forall fun n => (seq n).hy k)
    let sLim : ItinerarySeq E lo hi r_s c ω := ⟨xLim, yLim, hx_mem, hy_mem⟩
    have hsup_tend : ∀ n : ℕ, ItinerarySeq.supDist c (seq n) sLim ≤
        (D / (1 - kappa)) * kappa ^ n := by
      intro n
      have h1k : 0 < 1 - kappa := sub_pos.mpr hkap_lt
      rw [ItinerarySeq.supDist_le_iff hc hI _ _ (by positivity)]
      intro k
      unfold ItinerarySeq.coordDist
      refine max_le ?_ ?_
      · have hdist := dist_le_of_le_geometric_of_tendsto kappa D hkap_lt
          (fun j => by
            rw [Real.dist_eq]
            exact ((le_max_left _ _).trans (ItinerarySeq.coordDist_le_supDist hc hI _ _ k)).trans
              (hstep_dist j)) (hx_tend k) n
        rw [Real.dist_eq] at hdist
        have : D * kappa ^ n / (1 - kappa) = D / (1 - kappa) * kappa ^ n := by ring
        linarith
      · have hdist := dist_le_of_le_geometric_of_tendsto kappa (D / c) hkap_lt
          (fun j => by
            rw [dist_eq_norm]
            have h1 : c * ‖(seq j).y k - (seq (j + 1)).y k‖ ≤ D * kappa ^ j :=
              ((le_max_right _ _).trans (ItinerarySeq.coordDist_le_supDist hc hI _ _ k)).trans
                (hstep_dist j)
            rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith) (hy_tend k) n
        rw [dist_eq_norm] at hdist
        have hmul := mul_le_mul_of_nonneg_left hdist hc.le
        have hrew : c * (D / c * kappa ^ n / (1 - kappa)) = D / (1 - kappa) * kappa ^ n := by
          field_simp [hc.ne', h1k.ne']
        linarith
    have hfp_eq : stepT ω sLim = sLim := by
      refine ItinerarySeq.ext (funext fun k => ?_) (funext fun k => ?_)
      · have h1 : Tendsto (fun n => (seq (n + 1)).x k) atTop (𝓝 (xLim k)) :=
          (hx_tend k).comp (tendsto_add_atTop_nat 1)
        have h2 : Tendsto (fun n => (seq (n + 1)).x k) atTop (𝓝 ((stepT ω sLim).x k)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          have h1k : 0 < 1 - kappa := sub_pos.mpr hkap_lt
          have hgeom : Tendsto (fun n : ℕ => kappa * ((D / (1 - kappa)) * kappa ^ n)) atTop (𝓝 0) := by
            have := (tendsto_pow_atTop_nhds_zero_of_lt_one hkap_nn hkap_lt).const_mul
              (kappa * (D / (1 - kappa)))
            simpa [mul_assoc] using this
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hgeom) ε hε
          refine ⟨N, fun n hn => ?_⟩
          have hstep : seq (n + 1) = stepT ω (seq n) := Function.iterate_succ_apply' (stepT ω) n s0
          rw [Real.dist_eq, hstep]
          have hle : |(stepT ω (seq n)).x k - (stepT ω sLim).x k| ≤
              kappa * ((D / (1 - kappa)) * kappa ^ n) :=
            ((le_max_left _ _).trans (ItinerarySeq.coordDist_le_supDist hc hI _ _ k)).trans
              ((hT_contr ω (seq n) sLim).trans (mul_le_mul_of_nonneg_left (hsup_tend n) hkap_nn))
          have hlt := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
          exact lt_of_le_of_lt hle hlt
        exact tendsto_nhds_unique h2 h1
      · have h1 : Tendsto (fun n => (seq (n + 1)).y k) atTop (𝓝 (yLim k)) :=
          (hy_tend k).comp (tendsto_add_atTop_nat 1)
        have h2 : Tendsto (fun n => (seq (n + 1)).y k) atTop (𝓝 ((stepT ω sLim).y k)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          have h1k : 0 < 1 - kappa := sub_pos.mpr hkap_lt
          have hgeom : Tendsto (fun n : ℕ => (kappa * ((D / (1 - kappa)) * kappa ^ n)) / c) atTop (𝓝 0) := by
            have hrew : (fun n : ℕ => (kappa * ((D / (1 - kappa)) * kappa ^ n)) / c) =
                fun n : ℕ => (kappa * (D / (1 - kappa)) / c) * kappa ^ n := by
              ext n; ring
            rw [hrew]
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hkap_nn hkap_lt).const_mul
              (kappa * (D / (1 - kappa)) / c)
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hgeom) ε hε
          refine ⟨N, fun n hn => ?_⟩
          have hstep : seq (n + 1) = stepT ω (seq n) := Function.iterate_succ_apply' (stepT ω) n s0
          rw [dist_eq_norm, hstep]
          have hle : c * ‖(stepT ω (seq n)).y k - (stepT ω sLim).y k‖ ≤
              kappa * ((D / (1 - kappa)) * kappa ^ n) :=
            ((le_max_right _ _).trans (ItinerarySeq.coordDist_le_supDist hc hI _ _ k)).trans
              ((hT_contr ω (seq n) sLim).trans (mul_le_mul_of_nonneg_left (hsup_tend n) hkap_nn))
          have hle' : ‖(stepT ω (seq n)).y k - (stepT ω sLim).y k‖ ≤
              (kappa * ((D / (1 - kappa)) * kappa ^ n)) / c :=
            (le_div_iff₀ hc).mpr (by linarith)
          have hlt := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
          exact lt_of_le_of_lt hle' hlt
        exact tendsto_nhds_unique h2 h1
    exact ⟨sLim, hfp_eq⟩
  -- Uniqueness of fixed point of `stepT ω`:
  have hfp_uniq : ∀ ω (u v : ItinerarySeq E lo hi r_s c ω),
      stepT ω u = u → stepT ω v = v → u = v := by
    intro ω u v hu hv
    have hd_le : ItinerarySeq.supDist c u v ≤ kappa * ItinerarySeq.supDist c u v := by
      conv_lhs => rw [← hu, ← hv]
      exact hT_contr ω u v
    have hd_nn : 0 ≤ ItinerarySeq.supDist c u v :=
      (ItinerarySeq.coordDist_nonneg hc u v 0).trans (ItinerarySeq.coordDist_le_supDist hc hI u v 0)
    have hd_zero : ItinerarySeq.supDist c u v = 0 := by nlinarith
    refine ItinerarySeq.ext (funext fun k => ?_) (funext fun k => ?_)
    · have hle : |u.x k - v.x k| ≤ 0 := by
        rw [← hd_zero]; exact (le_max_left _ _).trans (ItinerarySeq.coordDist_le_supDist hc hI u v k)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
    · have hle : c * ‖u.y k - v.y k‖ ≤ 0 := by
        rw [← hd_zero]; exact (le_max_right _ _).trans (ItinerarySeq.coordDist_le_supDist hc hI u v k)
      have hn0 : ‖u.y k - v.y k‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hc
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hn0)
  let fp : ∀ ω : Word, ItinerarySeq E lo hi r_s c ω := fun ω => Classical.choose (hex_fp ω)
  have hfp_spec : ∀ ω : Word, stepT ω (fp ω) = fp ω := fun ω => Classical.choose_spec (hex_fp ω)
  let z : Word → ℤ → ℝ × E := fun ω k => ((fp ω).x k, (fp ω).y k)
  have hz_eqs : ∀ ω k, (z ω k).1 = h_inv (ω k) (z ω (k + 1)).1 (z ω k).2 ∧
      (z ω (k + 1)).2 = g (ω k) (z ω k).1 (z ω k).2 := by
    intro ω k
    have hfx : h_inv (ω k) (z ω (k + 1)).1 (z ω k).2 = (z ω k).1 :=
      congrFun (congrArg ItinerarySeq.x (hfp_spec ω)) k
    have hfy : g (ω k) (z ω k).1 (z ω k).2 = (z ω (k + 1)).2 := by
      have h := congrFun (congrArg ItinerarySeq.y (hfp_spec ω)) (k + 1)
      dsimp only [stepT] at h
      rw [add_sub_cancel_right] at h
      exact h
    exact ⟨hfx.symm, hfy.symm⟩
  have hz_uniq : ∀ ω (w : ℤ → ℝ × E),
      (∀ k, (w k).1 ∈ Icc (lo (ω k)) (hi (ω k)) ∧ ‖(w k).2‖ ≤ r_s) →
      (∀ k, (w k).1 = h_inv (ω k) (w (k + 1)).1 (w k).2 ∧
            (w (k + 1)).2 = g (ω k) (w k).1 (w k).2) →
      w = z ω := by
    intro ω w hw_mem hw_eq
    let sw : ItinerarySeq E lo hi r_s c ω :=
      ⟨fun k => (w k).1, fun k => (w k).2, fun k => (hw_mem k).1, fun k => (hw_mem k).2⟩
    have hsw : stepT ω sw = sw := by
      refine ItinerarySeq.ext (funext fun k => ?_) (funext fun k => ?_)
      · exact (hw_eq k).1.symm
      · have h := (hw_eq (k - 1)).2; rw [sub_add_cancel] at h; exact h.symm
    have heq := hfp_uniq ω sw (fp ω) hsw (hfp_spec ω)
    ext k
    · exact congrFun (congrArg ItinerarySeq.x heq) k
    · exact congrFun (congrArg ItinerarySeq.y heq) k
  -- Finite-propagation cylinder modulus by induction on `n`!
  have hloc_all : ∀ (n : ℕ) (ω ω' : Word) (k : ℤ),
      (∀ j : ℤ, (j - k).natAbs ≤ n → ω j = ω' j) →
      max |(z ω k).1 - (z ω' k).1| (c * ‖(z ω k).2 - (z ω' k).2‖) ≤ D * kappa ^ n := by
    intro n
    induction n with
    | zero =>
      intro ω ω' k _
      rw [pow_zero, mul_one]
      refine max_le ?_ ?_
      · have h1 := hI_sub _ _ ((fp ω).hx k)
        have h2 := hI_sub _ _ ((fp ω').hx k)
        exact (abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩).trans (le_max_left _ _)
      · have hn : ‖(fp ω).y k - (fp ω').y k‖ ≤ 2 * r_s := by
          calc ‖(fp ω).y k - (fp ω').y k‖ ≤ ‖(fp ω).y k‖ + ‖(fp ω').y k‖ := norm_sub_le _ _
            _ ≤ r_s + r_s := add_le_add ((fp ω).hy k) ((fp ω').hy k)
            _ = 2 * r_s := by ring
        calc c * ‖(fp ω).y k - (fp ω').y k‖ ≤ c * (2 * r_s) := mul_le_mul_of_nonneg_left hn hc.le
          _ = 2 * c * r_s := by ring
          _ ≤ D := le_max_right _ _
    | succ n ih =>
      intro ω ω' k hag
      have h_prev : ω (k - 1) = ω' (k - 1) := hag (k - 1) (by omega)
      have h_curr : ω k = ω' k := hag k (by omega)
      have h_ih_k : max |(z ω k).1 - (z ω' k).1| (c * ‖(z ω k).2 - (z ω' k).2‖) ≤ D * kappa ^ n :=
        ih ω ω' k fun j hj => hag j (by omega)
      have h_ih_km1 : max |(z ω (k - 1)).1 - (z ω' (k - 1)).1| (c * ‖(z ω (k - 1)).2 - (z ω' (k - 1)).2‖) ≤ D * kappa ^ n :=
        ih ω ω' (k - 1) fun j hj => hag j (by omega)
      have h_ih_kp1 : max |(z ω (k + 1)).1 - (z ω' (k + 1)).1| (c * ‖(z ω (k + 1)).2 - (z ω' (k + 1)).2‖) ≤ D * kappa ^ n :=
        ih ω ω' (k + 1) fun j hj => hag j (by omega)
      have hM_nn : 0 ≤ D * kappa ^ n := mul_nonneg hD_nn (pow_nonneg hkap_nn n)
      refine max_le ?_ ?_
      · rw [(hz_eqs ω k).1, (hz_eqs ω' k).1, h_curr]
        have hl := hh_lip (ω' k) (z ω (k + 1)).1 (z ω' (k + 1)).1 (z ω k).2 (z ω' k).2
          (hI_sub _ _ ((fp ω).hx (k + 1))) (hI_sub _ _ ((fp ω').hx (k + 1)))
          ((fp ω).hy k) ((fp ω').hy k)
        have hx1 : |(z ω (k + 1)).1 - (z ω' (k + 1)).1| ≤ D * kappa ^ n :=
          (le_max_left _ _).trans h_ih_kp1
        have hy0 : ‖(z ω k).2 - (z ω' k).2‖ ≤ (D * kappa ^ n) / c :=
          (le_div_iff₀ hc).mpr (by linarith [(le_max_right _ _).trans h_ih_k])
        have hm_pos : 0 < m := lt_trans zero_lt_one hm
        calc |h_inv (ω' k) (z ω (k + 1)).1 (z ω k).2 - h_inv (ω' k) (z ω' (k + 1)).1 (z ω' k).2|
            ≤ (1 / m) * |(z ω (k + 1)).1 - (z ω' (k + 1)).1| +
                (L / m) * ‖(z ω k).2 - (z ω' k).2‖ := hl
          _ ≤ (1 / m) * (D * kappa ^ n) + (L / m) * ((D * kappa ^ n) / c) :=
              add_le_add (mul_le_mul_of_nonneg_left hx1 (by positivity))
                (mul_le_mul_of_nonneg_left hy0 (by positivity))
          _ = (1 / m + L / (m * c)) * (D * kappa ^ n) := by field_simp [hm_pos.ne', hc.ne']
          _ ≤ kappa * (D * kappa ^ n) := mul_le_mul_of_nonneg_right hgain1 hM_nn
          _ = D * kappa ^ (n + 1) := by rw [pow_succ]; ring
      · have h1 := (hz_eqs ω (k - 1)).2; rw [sub_add_cancel] at h1
        have h2 := (hz_eqs ω' (k - 1)).2; rw [sub_add_cancel] at h2
        rw [h1, h2, h_prev]
        have hl := hg_lip (ω' (k - 1)) (z ω (k - 1)).1 (z ω' (k - 1)).1 (z ω (k - 1)).2 (z ω' (k - 1)).2
          (h_prev ▸ (fp ω).hx (k - 1)) ((fp ω').hx (k - 1)) ((fp ω).hy (k - 1)) ((fp ω').hy (k - 1))
        have hx1 : |(z ω (k - 1)).1 - (z ω' (k - 1)).1| ≤ D * kappa ^ n :=
          (le_max_left _ _).trans h_ih_km1
        have hy1 : c * ‖(z ω (k - 1)).2 - (z ω' (k - 1)).2‖ ≤ D * kappa ^ n :=
          (le_max_right _ _).trans h_ih_km1
        calc c * ‖g (ω' (k - 1)) (z ω (k - 1)).1 (z ω (k - 1)).2 -
                g (ω' (k - 1)) (z ω' (k - 1)).1 (z ω' (k - 1)).2‖
            ≤ c * (p * |(z ω (k - 1)).1 - (z ω' (k - 1)).1| +
                q * ‖(z ω (k - 1)).2 - (z ω' (k - 1)).2‖) := mul_le_mul_of_nonneg_left hl hc.le
          _ = (c * p) * |(z ω (k - 1)).1 - (z ω' (k - 1)).1| +
                q * (c * ‖(z ω (k - 1)).2 - (z ω' (k - 1)).2‖) := by ring
          _ ≤ (c * p) * (D * kappa ^ n) + q * (D * kappa ^ n) :=
              add_le_add (mul_le_mul_of_nonneg_left hx1 (mul_nonneg hc.le hp))
                (mul_le_mul_of_nonneg_left hy1 hq)
          _ = (c * p + q) * (D * kappa ^ n) := by ring
          _ ≤ kappa * (D * kappa ^ n) := mul_le_mul_of_nonneg_right hgain2 hM_nn
          _ = D * kappa ^ (n + 1) := by rw [pow_succ]; ring
  -- Exact shift covariance without radius creep!
  have hshift : ∀ ω k, z (shiftWord ω) k = z ω (k + 1) := by
    intro ω
    have hfun : (fun k => z ω (k + 1)) = z (shiftWord ω) :=
      hz_uniq (shiftWord ω) (fun k => z ω (k + 1))
        (fun k => ⟨(fp ω).hx (k + 1), (fp ω).hy (k + 1)⟩)
        (fun k => hz_eqs ω (k + 1))
    intro k; exact (congrFun hfun k).symm
  have hshift_iter : ∀ (N : ℕ) (ω : Word) (k : ℤ), z (shiftWord^[N] ω) k = z ω (k + N) := by
    intro N
    induction N with
    | zero => intro ω k; simp
    | succ N ih =>
      intro ω k
      rw [Function.iterate_succ_apply', hshift, ih]
      push_cast; ring_nf
  refine ⟨z, fun ω k => ⟨(fp ω).hx k, (fp ω).hy k⟩, hz_eqs, hz_uniq, ?_, hshift, ?_⟩
  · intro ω ω' n hag
    exact hloc_all n ω ω' 0 fun j hj => hag j (by simpa using hj)
  · intro ω N hper k
    have h := hshift_iter N ω k
    rw [hper] at h
    exact h.symm

/-- **Positive Theorem H2c (C07: Backward-Uniqueness First-Return Injectivity):**
If two marked section states `x, y ∈ Σ` have equal first-return images `S(τ x) x = S(τ y) y`
under a semiflow satisfying backward uniqueness on the tube, and neither trajectory meets `Σ`
at any strictly intermediate positive time, then `τ x = τ y` and `x = y`. -/
theorem first_return_backward_uniqueness_injective
    {X : Type*} (S : ℝ → X → X) (SigmaSet : Set X) (τ : X → ℝ)
    (hS_zero : ∀ u, S 0 u = u)
    (hS_add : ∀ s t u, 0 ≤ s → 0 ≤ t → S (s + t) u = S s (S t u))
    (hback : ∀ t u v, 0 ≤ t → S t u = S t v → u = v)
    (hfirst : ∀ u ∈ SigmaSet, 0 < τ u ∧ ∀ s, 0 < s → s < τ u → S s u ∉ SigmaSet)
    {x y : X} (hx : x ∈ SigmaSet) (hy : y ∈ SigmaSet) (heq : S (τ x) x = S (τ y) y) :
    τ x = τ y ∧ x = y := by
  have haux : ∀ {a b : X}, a ∈ SigmaSet → b ∈ SigmaSet → S (τ a) a = S (τ b) b → τ a ≤ τ b →
      τ a = τ b ∧ a = b := by
    intro a b ha hb hab hle
    have hta : 0 < τ a := (hfirst a ha).1
    have hdiff : 0 ≤ τ b - τ a := sub_nonneg.mpr hle
    have hsplit : S (τ a) (S (τ b - τ a) b) = S (τ b) b := by
      rw [← hS_add (τ a) (τ b - τ a) b hta.le hdiff, add_sub_cancel]
    have hmatch : S (τ b - τ a) b = a := hback (τ a) _ a hta.le (hsplit.trans hab.symm)
    by_cases hlt : τ a < τ b
    · exfalso
      have hpos : 0 < τ b - τ a := sub_pos.mpr hlt
      have hlt_b : τ b - τ a < τ b := by linarith
      exact (hfirst b hb).2 (τ b - τ a) hpos hlt_b (hmatch.symm ▸ ha)
    · have hteq : τ a = τ b := le_antisymm hle (not_lt.mp hlt)
      rw [hteq, sub_self, hS_zero] at hmatch
      exact ⟨hteq, hmatch.symm⟩
  rcases le_total (τ x) (τ y) with hle | hle
  · exact haux hx hy heq hle
  · obtain ⟨h1, h2⟩ := haux hy hx heq.symm hle
    exact ⟨h1.symm, h2.symm⟩

/-- **Counterexample H2-CE1 (Stable-Fiber Contraction Without Mixed Gain Fails Uniqueness):**
The polynomial map `F(x, y) = (3 x + y, (8/11)(4 x^3 - 3 x))` has strict unstable endpoint
covering on `[-1, 1]`, maps `[-1, 1]²` into `[-8/11, 8/11]` in `y`, and has zero stable-fiber
Lipschitz constant (`q = 0`), yet has THREE distinct fixed points `(0, 0)`, `(1/4, -1/2)`,
and `(-1/4, 1/2)`. -/
theorem stable_fiber_contraction_nonunique_fixed_points_refutation :
    let F : ℝ × ℝ → ℝ × ℝ := fun p => (3 * p.1 + p.2, (8 / 11 : ℝ) * (4 * p.1 ^ 3 - 3 * p.1))
    (∀ y ∈ Icc (-1 : ℝ) 1, (F (-1, y)).1 ≤ -2 ∧ 2 ≤ (F (1, y)).1) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, ∀ y : ℝ, (F (x, y)).2 ∈ Icc (-8 / 11 : ℝ) (8 / 11)) ∧
    (∀ x y y', (F (x, y)).2 = (F (x, y')).2) ∧
    F (0, 0) = (0, 0) ∧ F (1 / 4, -1 / 2) = (1 / 4, -1 / 2) ∧ F (-1 / 4, 1 / 2) = (-1 / 4, 1 / 2) := by
  intro F
  refine ⟨fun y hy => ⟨by dsimp only [F]; linarith [hy.2], by dsimp only [F]; linarith [hy.1]⟩,
    fun x hx y => ?_, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · dsimp only [F]
    have hlo : -1 ≤ 4 * x ^ 3 - 3 * x := by
      have hfac : 4 * x ^ 3 - 3 * x + 1 = (1 + x) * (2 * x - 1) ^ 2 := by ring
      have hnn : 0 ≤ (1 + x) * (2 * x - 1) ^ 2 := mul_nonneg (by linarith [hx.1]) (sq_nonneg _)
      linarith
    have hhi : 4 * x ^ 3 - 3 * x ≤ 1 := by
      have hfac : 1 - (4 * x ^ 3 - 3 * x) = (1 - x) * (2 * x + 1) ^ 2 := by ring
      have hnn : 0 ≤ (1 - x) * (2 * x + 1) ^ 2 := mul_nonneg (by linarith [hx.2]) (sq_nonneg _)
      linarith
    exact ⟨by linarith, by linarith⟩
  · ext <;> norm_num [F]
  · ext <;> norm_num [F]
  · ext <;> norm_num [F]

/-- **Counterexample H2-CE2 (Unique Full Itinerary Does Not Imply Central-State Injectivity):**
The separated strips `R_0(x, y) = (4 x + 12/5, 0)` on `[-9/10, -3/10]` and
`R_1(x, y) = (4 x - 12/5, 0)` on `[3/10, 9/10]` satisfy strict coverage and zero-coupling
mixed gain, yet two distinct bi-infinite words agreeing for all `k ≥ 0` and differing at `k = -1`
have the IDENTICAL central state `(-4/5, 0)`. -/
theorem unique_itinerary_noninjective_central_state_refutation :
    let R : Fin 2 → ℝ × ℝ → ℝ × ℝ := fun b p =>
      if b = 0 then (4 * p.1 + 12 / 5, 0) else (4 * p.1 - 12 / 5, 0)
    let strip : Fin 2 → Set ℝ := fun b =>
      if b = 0 then Icc (-9 / 10 : ℝ) (-3 / 10) else Icc (3 / 10 : ℝ) (9 / 10)
    let ω0 : Word := fun _ => 0
    let ω1 : Word := fun k => if k = -1 then 1 else 0
    let z0 : ℤ → ℝ × ℝ := fun _ => (-4 / 5, 0)
    let z1 : ℤ → ℝ × ℝ := fun k =>
      if k < 0 then (-4 / 5 + (6 / 5 : ℝ) / (4 : ℝ) ^ (-1 - k).toNat, 0) else (-4 / 5, 0)
    ω0 ≠ ω1 ∧ z0 0 = z1 0 ∧
    (∀ k : ℤ, (z0 k).1 ∈ strip (ω0 k) ∧ R (ω0 k) (z0 k) = z0 (k + 1)) ∧
    (∀ k : ℤ, (z1 k).1 ∈ strip (ω1 k) ∧ R (ω1 k) (z1 k) = z1 (k + 1)) := by
  intro R strip ω0 ω1 z0 z1
  refine ⟨fun h => by have := congrFun h (-1); simp [ω0, ω1] at this, rfl, ?_, ?_⟩
  · intro k
    refine ⟨by dsimp only [strip, ω0, z0]; norm_num, ?_⟩
    ext <;> norm_num [R, ω0, z0]
  · intro k
    by_cases hk1 : k = -1
    · subst hk1
      refine ⟨by dsimp only [strip, ω1, z1]; norm_num, ?_⟩
      ext <;> norm_num [R, ω1, z1]
    · by_cases hkneg : k < 0
      · have hk_lt : k < -1 := by omega
        have hk1_neg : k + 1 < 0 := by omega
        have hn_pos : 1 ≤ (-1 - k).toNat := by omega
        have hstep_nat : (-1 - k).toNat = (-1 - (k + 1)).toNat + 1 := by omega
        have hpow_ge : (4 : ℝ) ≤ (4 : ℝ) ^ (-1 - k).toNat := by
          calc (4 : ℝ) = (4 : ℝ) ^ 1 := by norm_num
            _ ≤ (4 : ℝ) ^ (-1 - k).toNat :=
              pow_le_pow_right₀ (by norm_num) hn_pos
        have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ (-1 - k).toNat := by positivity
        have hfrac_pos : (0 : ℝ) < (6 / 5 : ℝ) / (4 : ℝ) ^ (-1 - k).toNat := by positivity
        have hfrac_le : (6 / 5 : ℝ) / (4 : ℝ) ^ (-1 - k).toNat ≤ 3 / 10 := by
          rw [div_le_iff₀ hpow_pos]
          linarith
        refine ⟨?_, ?_⟩
        · dsimp only [strip, ω1, z1]
          rw [if_neg hk1, if_pos rfl, if_pos hkneg]
          exact ⟨by linarith, by linarith⟩
        · dsimp only [R, ω1, z1]
          rw [if_neg hk1, if_pos rfl, if_pos hkneg, if_pos hk1_neg]
          ext
          · dsimp only
            rw [hstep_nat, pow_succ]
            have hne : (4 : ℝ) ^ (-1 - (k + 1)).toNat ≠ 0 := by positivity
            field_simp [hne]
            ring
          · rfl
      · have hk1_nn : ¬ (k + 1 < 0) := by omega
        refine ⟨?_, ?_⟩
        · dsimp only [strip, ω1, z1]
          rw [if_neg hk1, if_pos rfl, if_neg hkneg]
          norm_num
        · dsimp only [R, ω1, z1]
          rw [if_neg hk1, if_pos rfl, if_neg hkneg, if_neg hk1_nn]
          ext <;> norm_num

/-- **Counterexample H2-CE3 (Nonlocal Zero-Contraction Is Discontinuous in Product Topology):**
Setting `z_ω k = 1` if `∃ i, ω i = 1` else `0` gives a family with contraction constant `0`,
yet for every radius `m : ℕ` there exists `ω'` agreeing with `0` on `[-m, m]` whose central
output jumps from `0` to `1`. -/
theorem nonlocal_zero_contraction_discontinuous_refutation :
    ∃ sol : Word → ℝ,
      let ωZero : Word := fun _ => 0
      sol ωZero = 0 ∧ ∀ m : ℕ, ∃ ω' : Word, AgreeOn ωZero ω' m ∧ |sol ωZero - sol ω'| = 1 := by
  classical
  let sol : Word → ℝ := fun ω => if ∃ i : ℤ, ω i = 1 then 1 else 0
  let ωZero : Word := fun _ => 0
  refine ⟨sol, by dsimp only [sol, ωZero]; simp, fun m => ?_⟩
  let ω' : Word := fun k => if k = (m : ℤ) + 1 then 1 else 0
  refine ⟨ω', fun k hk => ?_, ?_⟩
  · have hne : k ≠ (m : ℤ) + 1 := by omega
    dsimp only [ωZero, ω']; rw [if_neg hne]
  · have hex : ∃ i : ℤ, ω' i = 1 := ⟨(m : ℤ) + 1, by dsimp only [ω']; rw [if_pos rfl]⟩
    have h0 : ¬ ∃ i : ℤ, ωZero i = 1 := by simp [ωZero]
    dsimp only [sol]; rw [if_neg h0, if_pos hex]; norm_num

/-- **Counterexample H2-CE4 (Semiconjugacy Onto Shift Does Not Lift Periodic Points):**
The product of `shiftWord` with an irrational translation `θ ↦ θ + α` on `ℝ / ℤ` factors
equivariantly onto `(Word, shiftWord)` yet has zero periodic points of any positive period. -/
theorem irrational_circle_factor_no_periodic_points_refutation
    {α : ℝ} (hirr : Irrational α) :
    let F : Word × ℝ → Word × ℝ := fun p => (shiftWord p.1, p.2 + α)
    (∀ p, (F p).1 = shiftWord p.1) ∧
    ∀ (N : ℕ) (p : Word × ℝ) (k : ℤ), 0 < N → (F^[N] p).2 ≠ p.2 + (k : ℝ) := by
  intro F
  refine ⟨fun _ => rfl, fun N p k hN heq => ?_⟩
  have hiter : ∀ n : ℕ, (F^[n] p).2 = p.2 + (n : ℝ) * α := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change (F^[n] p).2 + α = p.2 + ((n + 1 : ℕ) : ℝ) * α
      rw [ih]; push_cast; ring
  rw [hiter N] at heq
  have hmul : (N : ℝ) * α = (k : ℝ) := by linarith
  have hrat : (((k : ℚ) / (N : ℚ) : ℚ) : ℝ) = α := by
    push_cast
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    rw [div_eq_iff hNne]; linarith
  exact hirr ⟨(k : ℚ) / (N : ℚ), hrat⟩

/-- **Counterexample H2-CE5 (Increasing-Weight Norm Diverges on Bounded Unit Tails):**
For `0 < η < 1`, any sequence equal to `1` outside `[-m, m]` has unbounded increasing weights
`η^(-|k|) * |z_k|`. -/
theorem increasing_weight_unbounded_on_unit_tail_refutation
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (m : ℕ) (B : ℝ) :
    let z : ℤ → ℝ := fun k => if k.natAbs ≤ m then 0 else 1
    ∃ k : ℤ, B < η ^ (-(k.natAbs : ℤ)) * |z k| := by
  intro z
  have hinv_gt : 1 < η⁻¹ := (one_lt_inv₀ hη0).mpr hη1
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hinv_gt) (max B 0 + 1)).exists
  let K : ℕ := max (m + 1) N
  refine ⟨(K : ℤ), ?_⟩
  have hKgt : ¬ ((K : ℤ).natAbs ≤ m) := by simp [K]; omega
  have hpow : (η⁻¹) ^ N ≤ (η⁻¹) ^ K := pow_le_pow_right₀ hinv_gt.le (le_max_right _ _)
  have hrew : η ^ (-((K : ℤ).natAbs : ℤ)) = (η⁻¹) ^ K := by
    simp [zpow_neg, inv_pow]
  rw [hrew]
  dsimp only [z]
  rw [if_neg hKgt, abs_one, mul_one]
  linarith [le_max_left B 0, hN]

/-- **Counterexample H2-CE6 (`E_1` Convergence Does Not Imply `E_2` Convergence):**
On a diagonal scale with eigenvalues `n^2`, `v_n = e_n / n^2` satisfies `‖v_n‖_{E_1} = 1 / n → 0`
while `‖v_n‖_{E_2} = 1` for every `n ≥ 1`. -/
theorem hilbert_e1_convergence_not_e2_refutation :
    let e1Norm : ℕ → ℝ := fun n => (n : ℝ) * (1 / (n : ℝ) ^ 2)
    let e2Norm : ℕ → ℝ := fun n => (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 2)
    Tendsto e1Norm atTop (𝓝 0) ∧ ∀ n : ℕ, 1 ≤ n → e2Norm n = 1 := by
  intro e1Norm e2Norm
  refine ⟨?_, fun n hn => by
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [e2Norm]; field_simp [hne]⟩
  have hcongr : e1Norm =ᶠ[atTop] fun n : ℕ => (n : ℝ)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [e1Norm]; field_simp [hne]
  exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.congr' hcongr.symm

/-! ## H3: Elementary Square-Phase / Binary-Bump Variable-Roof Suspension Entropy Into Mathlib `Dynamics.coverEntropy` -/

/-- Piecewise-affine square phase on `[0, 1]`, extended 1-periodically via `Int.fract`. -/
noncomputable def squarePhaseUnit (u : ℝ) : ℝ × ℝ :=
  if u ≤ 1 / 4 then (4 * u, 0)
  else if u ≤ 1 / 2 then (1, 4 * u - 1)
  else if u ≤ 3 / 4 then (3 - 4 * u, 1)
  else (0, 4 - 4 * u)

noncomputable def squarePhase (r : ℝ) : ℝ × ℝ :=
  squarePhaseUnit (Int.fract r)

/-- Continuous binary symbol plateau bump on `[0, 1]`, vanishing at `0, 1` and equal to `1` on `[1/4, 3/4]`. -/
def symbolBump (u : ℝ) : ℝ :=
  min 1 (min (4 * u) (4 * (1 - u)))

lemma symbolBump_on_plateau {u : ℝ} (h1 : 1 / 4 ≤ u) (h2 : u ≤ 3 / 4) :
    symbolBump u = 1 := by
  unfold symbolBump
  rw [min_eq_left]
  exact le_min (by linarith) (by linarith)

lemma squarePhase_periodic (r : ℝ) : squarePhase (r + 1) = squarePhase r := by
  unfold squarePhase; rw [Int.fract_add_one]

/-- **Positive Theorem H3a (Quarter-Turn Lemma):**
For every real `r`, shifting the 1-periodic square phase by `± 1/4` changes `squarePhase`
by at least `1/2` in the `l^infty` norm on `ℝ²`. -/
theorem squarePhase_quarter_turn_ge_half (r : ℝ) :
    (1 / 2 : ℝ) ≤ max |(squarePhase (r + 1 / 4)).1 - (squarePhase r).1|
                      |(squarePhase (r + 1 / 4)).2 - (squarePhase r).2| ∧
    (1 / 2 : ℝ) ≤ max |(squarePhase (r - 1 / 4)).1 - (squarePhase r).1|
                      |(squarePhase (r - 1 / 4)).2 - (squarePhase r).2| := by
  have hplus : ∀ t : ℝ, (1 / 2 : ℝ) ≤
      max |(squarePhase (t + 1 / 4)).1 - (squarePhase t).1|
          |(squarePhase (t + 1 / 4)).2 - (squarePhase t).2| := by
    intro t
    set u := Int.fract t
    have hu0 : 0 ≤ u := Int.fract_nonneg t
    have hu1 : u < 1 := Int.fract_lt_one t
    have hfr_plus : Int.fract (t + 1 / 4) = if u < 3 / 4 then u + 1 / 4 else u - 3 / 4 := by
      have hdecomp : t = ↑⌊t⌋ + u := (Int.floor_add_fract t).symm
      split_ifs with hlt
      · have h1 : t + 1 / 4 = ↑⌊t⌋ + (u + 1 / 4) := by linarith
        rw [h1, Int.fract_intCast_add]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      · have h1 : t + 1 / 4 = ↑(⌊t⌋ + 1) + (u - 3 / 4) := by push_cast; linarith
        rw [h1, Int.fract_intCast_add]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    change (1 / 2 : ℝ) ≤ max |(squarePhaseUnit (Int.fract (t + 1 / 4))).1 - (squarePhaseUnit u).1|
      |(squarePhaseUnit (Int.fract (t + 1 / 4))).2 - (squarePhaseUnit u).2|
    rw [hfr_plus]
    have hmax : ∀ a b : ℝ, 1 ≤ |a| + |b| → (1 / 2 : ℝ) ≤ max |a| |b| := fun a b hab => by
      linarith [le_max_left |a| |b|, le_max_right |a| |b|]
    by_cases h1 : u ≤ 1 / 4
    · have hlt34 : u < 3 / 4 := by linarith
      rw [if_pos hlt34]
      by_cases h0 : u = 0
      · rw [h0]; unfold squarePhaseUnit; norm_num
      · have hgt0 : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
        have hp1 : squarePhaseUnit (u + 1 / 4) = (1, 4 * (u + 1 / 4) - 1) := by
          unfold squarePhaseUnit; rw [if_neg (by linarith), if_pos (by linarith)]
        have hp0 : squarePhaseUnit u = (4 * u, 0) := by
          unfold squarePhaseUnit; rw [if_pos h1]
        rw [hp1, hp0]; dsimp only
        refine hmax _ _ ?_
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · by_cases h2 : u ≤ 1 / 2
      · have hlt34 : u < 3 / 4 := by linarith
        rw [if_pos hlt34]
        have hp1 : squarePhaseUnit (u + 1 / 4) = (3 - 4 * (u + 1 / 4), 1) := by
          unfold squarePhaseUnit; rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
        have hp0 : squarePhaseUnit u = (1, 4 * u - 1) := by
          unfold squarePhaseUnit; rw [if_neg h1, if_pos h2]
        rw [hp1, hp0]; dsimp only
        refine hmax _ _ ?_
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
      · by_cases h3 : u < 3 / 4
        · rw [if_pos h3]
          have hp1 : squarePhaseUnit (u + 1 / 4) = (0, 4 - 4 * (u + 1 / 4)) := by
            unfold squarePhaseUnit; rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
          have hp0 : squarePhaseUnit u = (3 - 4 * u, 1) := by
            unfold squarePhaseUnit; rw [if_neg h1, if_neg h2, if_pos (le_of_lt h3)]
          rw [hp1, hp0]; dsimp only
          refine hmax _ _ ?_
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [if_neg h3]
          have hp1 : squarePhaseUnit (u - 3 / 4) = (4 * (u - 3 / 4), 0) := by
            unfold squarePhaseUnit; rw [if_pos (by linarith)]
          by_cases h3eq : u = 3 / 4
          · rw [hp1, h3eq]; unfold squarePhaseUnit; norm_num
          · have hgt34 : 3 / 4 < u := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h3eq)
            have hp0 : squarePhaseUnit u = (0, 4 - 4 * u) := by
              unfold squarePhaseUnit; rw [if_neg h1, if_neg h2, if_neg (not_le.mpr hgt34)]
            rw [hp1, hp0]; dsimp only
            refine hmax _ _ ?_
            rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
  refine ⟨hplus r, ?_⟩
  have h := hplus (r - 1 / 4)
  have heq : r - 1 / 4 + 1 / 4 = r := by ring
  rw [heq] at h
  simpa [abs_sub_comm] using h

/-- Cumulative return times `t_j(ω) = ∑_{i < j} τ(shiftWord^[i] ω)`. -/
def cumRoof (τ : Word → ℝ) (ω : Word) : ℕ → ℝ
  | 0 => 0
  | j + 1 => cumRoof τ ω j + τ (shiftWord^[j] ω)

lemma cumRoof_strictMono {τ : Word → ℝ} {τMin : ℝ} (hτMin : 0 < τMin)
    (hlo : ∀ ω, τMin ≤ τ ω) (ω : Word) : StrictMono (cumRoof τ ω) :=
  strictMono_nat_of_lt_succ fun j => by
    show cumRoof τ ω j < cumRoof τ ω j + τ (shiftWord^[j] ω)
    linarith [hlo (shiftWord^[j] ω)]

lemma cumRoof_ge_mul {τ : Word → ℝ} {τMin : ℝ} (hlo : ∀ ω, τMin ≤ τ ω) (ω : Word) (j : ℕ) :
    (j : ℝ) * τMin ≤ cumRoof τ ω j := by
  induction j with
  | zero => simp [cumRoof]
  | succ j ih =>
    unfold cumRoof; push_cast; linarith [hlo (shiftWord^[j] ω)]

lemma cumRoof_le_mul {τ : Word → ℝ} {τMax : ℝ} (hhi : ∀ ω, τ ω ≤ τMax) (ω : Word) (j : ℕ) :
    cumRoof τ ω j ≤ (j : ℝ) * τMax := by
  induction j with
  | zero => simp [cumRoof]
  | succ j ih =>
    unfold cumRoof; push_cast; linarith [hhi (shiftWord^[j] ω)]

/-- **Positive Theorem H3b (Unwrapped-Clock IVT No-Drift Lemma):**
For any continuous unwrapped phase clocks `q1, q2 : ℝ → ℝ` starting at `0`, if their
square-phase observables remain `< 1/2` apart on `[0, T]`, then `|q1 t - q2 t| < 1/4`
for ALL `t ∈ [0, T]` (zero cumulative drift!). -/
theorem unwrapped_phase_clock_no_drift
    {q1 q2 : ℝ → ℝ} {T : ℝ} (_hT : 0 ≤ T)
    (hc1 : ContinuousOn q1 (Icc 0 T)) (hc2 : ContinuousOn q2 (Icc 0 T))
    (h0 : q1 0 = 0 ∧ q2 0 = 0)
    (hobs : ∀ t ∈ Icc 0 T,
      max |(squarePhase (q1 t)).1 - (squarePhase (q2 t)).1|
          |(squarePhase (q1 t)).2 - (squarePhase (q2 t)).2| < 1 / 2) :
    ∀ t ∈ Icc 0 T, |q1 t - q2 t| < 1 / 4 := by
  intro t ht
  by_contra hge
  push Not at hge
  let d : ℝ → ℝ := fun s => q1 s - q2 s
  have hd_cont : ContinuousOn d (Icc 0 t) :=
    (hc1.mono (Icc_subset_Icc_right ht.2)).sub (hc2.mono (Icc_subset_Icc_right ht.2))
  have hd0 : d 0 = 0 := by simp [d, h0.1, h0.2]
  rcases le_abs.mp hge with hpos | hneg
  · obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc ht.1 hd_cont
      (show (1 / 4 : ℝ) ∈ Icc (d 0) (d t) by rw [hd0]; exact ⟨by norm_num, hpos⟩)
    have hq1 : q1 s = q2 s + 1 / 4 := by dsimp only [d] at hs_eq; linarith
    have hqt := (squarePhase_quarter_turn_ge_half (q2 s)).1
    have hob := hobs s ⟨hs_mem.1, hs_mem.2.trans ht.2⟩
    rw [hq1] at hob
    linarith
  · obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' ht.1 hd_cont
      (show (-1 / 4 : ℝ) ∈ Icc (d t) (d 0) by rw [hd0]; exact ⟨by linarith, by norm_num⟩)
    have hq1 : q1 s = q2 s - 1 / 4 := by dsimp only [d] at hs_eq; linarith
    have hqt := (squarePhase_quarter_turn_ge_half (q2 s)).2
    have hob := hobs s ⟨hs_mem.1, hs_mem.2.trans ht.2⟩
    rw [hq1] at hob
    linarith

/-- **Positive Theorem H3c (Elementary Variable-Roof Suspension Entropy Directly Into
Mathlib's `Dynamics.coverEntropy`):**
Given a metric space `X`, a forward-invariant subset `K ⊆ X` under a semiflow `S : ℝ → X → X`,
section-started points `φ : Word → X` in `K`, continuous unwrapped phase clocks `q : Word → ℝ → ℝ`,
and observables `A : X → ℝ × ℝ`, `B : X → ℝ`, this theorem proves directly
`((Real.log 2 / τMax : ℝ) : EReal) ≤ Dynamics.coverEntropy (S 1) K` with zero measure theory,
zero Variational Principle, and zero Abramov formula.

Caller obligations discharged upstream (e.g., from a certified return map and collar observables):
1. Uniform fractional-time Lipschitz continuity `hS_lip` of `S s` on `K` for all `s ∈ [0, 1]`
   with constant `C_lip > 0` (not merely at `s = 1`).
2. Continuous unwrapped phase clocks `hq_cont`, `hq_zero` (`q ω 0 = 0`) with explicit midpoint
   deadlines `hq_mid`: for every `ω` and `j : ℕ`, some `tStar ∈ [0, (j + 1) * τMax)` satisfies
   `q ω tStar = j + 1/2`.
3. Phase-clock readout `hA_clock`: `A (S t (φ ω)) = squarePhase (q ω t)` for all `t ≥ 0`.
4. Symbol-plateau readout `hB_plateau`: `B (S t (φ ω)) = ω j` whenever
   `q ω t ∈ [j + 1/4, j + 3/4]`.
5. Uniform observable separation `hOBS`: `dist x y < ε_C` on `K` forces both `A` and `B`
   to vary by strictly less than `1/2`. -/
theorem elementary_variable_roof_coverEntropy_ge
    {X : Type*} [PseudoMetricSpace X]
    (S : ℝ → X → X) (K : Set X) (φ : Word → X) (q : Word → ℝ → ℝ)
    (A : X → ℝ × ℝ) (B : X → ℝ)
    {τMax C_lip ε_C : ℝ}
    (hτMax : 0 < τMax) (hClip : 0 < C_lip) (hεC : 0 < ε_C)
    (hφK : ∀ ω, φ ω ∈ K)
    (hS_inv : ∀ t ≥ 0, ∀ x ∈ K, S t x ∈ K)
    (hS_zero : ∀ x, S 0 x = x)
    (hS_add : ∀ s t x, 0 ≤ s → 0 ≤ t → S (s + t) x = S s (S t x))
    (hS_lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ y ∈ K, dist (S s x) (S s y) ≤ C_lip * dist x y)
    (hq_cont : ∀ ω, ContinuousOn (q ω) (Ici 0))
    (hq_zero : ∀ ω, q ω 0 = 0)
    (hq_mid : ∀ ω (j : ℕ), ∃ tStar : ℝ, 0 ≤ tStar ∧ tStar < (j + 1 : ℝ) * τMax ∧
      q ω tStar = (j : ℝ) + 1 / 2)
    (hA_clock : ∀ ω (t : ℝ), 0 ≤ t → A (S t (φ ω)) = squarePhase (q ω t))
    (hB_plateau : ∀ ω (j : ℕ) (t : ℝ), 0 ≤ t →
      (j : ℝ) + 1 / 4 ≤ q ω t → q ω t ≤ (j : ℝ) + 3 / 4 →
      B (S t (φ ω)) = ((ω j : ℕ) : ℝ))
    (hOBS : ∀ x ∈ K, ∀ y ∈ K, dist x y < ε_C →
      max |(A x).1 - (A y).1| |(A x).2 - (A y).2| < 1 / 2 ∧ |B x - B y| < 1 / 2) :
    ((Real.log 2 / τMax : ℝ) : EReal) ≤ Dynamics.coverEntropy (S 1) K := by
  -- Step 1: Build the discrete metric entourage `U` of radius `δ = ε_C / (4 * C_lip)` so that
  -- disjoint dynamical balls follow from `dist (S k x) (S k y) ≥ ε_C / (2 * C_lip)`.
  set δ : ℝ := ε_C / (4 * C_lip)
  have hδ_pos : 0 < δ := by positivity
  let U : SetRel X X := {p : X × X | dist p.1 p.2 < δ}
  have hU_uni : U ∈ 𝓤 X := Metric.mem_uniformity_dist.mpr ⟨δ, hδ_pos, fun _ _ h => h⟩
  -- Iterates of `S 1` equal `S (k : ℝ)`.
  have hS_iter : ∀ (k : ℕ) (x : X), (S 1)^[k] x = S (k : ℝ) x := by
    intro k
    induction k with
    | zero => intro x; simp [hS_zero]
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', ih, ← hS_add 1 (k : ℝ) x zero_le_one (Nat.cast_nonneg k)]
      push_cast; ring_nf
  -- Step 2: For any `m ≥ 2`, construct a `(U, m)`-dynamical net of cardinality `2^N`
  -- where `N = Nat.floor ((m - 1 : ℝ) / τMax)`.
  have hnet_card : ∀ m : ℕ, 2 ≤ m →
      ((2 ^ Nat.floor (((m - 1 : ℝ) / τMax)) : ℕ) : ℕ∞) ≤ netMaxcard (S 1) K U m := by
    intro m hm
    set N : ℕ := Nat.floor (((m - 1 : ℝ) / τMax))
    let extWord : (Fin N → Fin 2) → Word := fun w k =>
      if hk : 0 ≤ k ∧ k.toNat < N then w ⟨k.toNat, hk.2⟩ else 0
    let pts : Finset (Fin N → Fin 2) := Finset.univ
    let imgFn : (Fin N → Fin 2) → X := fun w => φ (extWord w)
    -- Prove any two distinct `w1 ≠ w2` are separated at some integer `k < m` by at least `2 * δ`!
    have hsep : ∀ w1 w2 : Fin N → Fin 2, w1 ≠ w2 →
        ∃ k : ℕ, k < m ∧ 2 * δ ≤ dist ((S 1)^[k] (imgFn w1)) ((S 1)^[k] (imgFn w2)) := by
      intro w1 w2 hne
      by_contra hclose
      push Not at hclose
      have hne_idx : ∃ j : Fin N, w1 j ≠ w2 j := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨j, hj⟩ := hne_idx
      set ω1 := extWord w1
      set ω2 := extWord w2
      have hT_nn : (0 : ℝ) ≤ (m - 1 : ℝ) := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      -- Continuous-time closeness on `[0, m - 1]`:
      have hcont_close : ∀ t ∈ Icc (0 : ℝ) (m - 1 : ℝ),
          dist (S t (φ ω1)) (S t (φ ω2)) < ε_C := by
        intro t ht
        let k : ℕ := Nat.floor t
        have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht.1
        have ht_lt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
        have hk_lt_m : k < m := by
          have hk_le_m1 : (k : ℝ) ≤ (m - 1 : ℝ) := hk_le.trans ht.2
          have : (k : ℝ) < (m : ℝ) := by linarith
          exact_mod_cast this
        have hs_mem : t - (k : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hSt1 : S t (φ ω1) = S (t - (k : ℝ)) (S (k : ℝ) (φ ω1)) := by
          rw [← hS_add (t - (k : ℝ)) (k : ℝ) _ hs_mem.1 (Nat.cast_nonneg k), sub_add_cancel]
        have hSt2 : S t (φ ω2) = S (t - (k : ℝ)) (S (k : ℝ) (φ ω2)) := by
          rw [← hS_add (t - (k : ℝ)) (k : ℝ) _ hs_mem.1 (Nat.cast_nonneg k), sub_add_cancel]
        rw [hSt1, hSt2]
        have hk_close := hclose k hk_lt_m
        rw [hS_iter k, hS_iter k] at hk_close
        have hlip := hS_lip (t - (k : ℝ)) hs_mem
          (S (k : ℝ) (φ ω1)) (hS_inv _ (Nat.cast_nonneg k) _ (hφK ω1))
          (S (k : ℝ) (φ ω2)) (hS_inv _ (Nat.cast_nonneg k) _ (hφK ω2))
        have hbound : C_lip * (2 * δ) = ε_C / 2 := by
          dsimp only [δ]; field_simp [hClip.ne']; ring
        have hlt : C_lip * dist (S (k : ℝ) (φ ω1)) (S (k : ℝ) (φ ω2)) < C_lip * (2 * δ) :=
          mul_lt_mul_of_pos_left hk_close hClip
        linarith
      have hobs_all : ∀ t ∈ Icc (0 : ℝ) (m - 1 : ℝ),
          max |(squarePhase (q ω1 t)).1 - (squarePhase (q ω2 t)).1|
              |(squarePhase (q ω1 t)).2 - (squarePhase (q ω2 t)).2| < 1 / 2 := by
        intro t ht
        rw [← hA_clock ω1 t ht.1, ← hA_clock ω2 t ht.1]
        exact (hOBS _ (hS_inv t ht.1 _ (hφK ω1)) _ (hS_inv t ht.1 _ (hφK ω2))
          (hcont_close t ht)).1
      have hnodrift := unwrapped_phase_clock_no_drift hT_nn
        ((hq_cont ω1).mono fun t ht => ht.1)
        ((hq_cont ω2).mono fun t ht => ht.1)
        ⟨hq_zero ω1, hq_zero ω2⟩ hobs_all
      obtain ⟨tStar, ht0, ht_lt, hq1_mid⟩ := hq_mid ω1 j.val
      have ht_le_m1 : tStar ≤ (m - 1 : ℝ) := by
        have hj1 : (j.val + 1 : ℕ) ≤ N := j.isLt
        have hj1_r : ((j.val : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hj1
        have hN_le : (N : ℝ) ≤ (m - 1 : ℝ) / τMax := Nat.floor_le (div_nonneg hT_nn hτMax.le)
        have hmul : ((j.val : ℝ) + 1) * τMax ≤ (m - 1 : ℝ) := by
          have := mul_le_mul_of_nonneg_right (hj1_r.trans hN_le) hτMax.le
          rwa [div_mul_cancel₀ _ hτMax.ne'] at this
        linarith
      have hdrift := hnodrift tStar ⟨ht0, ht_le_m1⟩
      rw [hq1_mid] at hdrift
      have hq2_band : (j.val : ℝ) + 1 / 4 ≤ q ω2 tStar ∧ q ω2 tStar ≤ (j.val : ℝ) + 3 / 4 := by
        have habs := abs_lt.mp hdrift
        exact ⟨by linarith, by linarith⟩
      have hB1 : B (S tStar (φ ω1)) = ((ω1 j.val : ℕ) : ℝ) :=
        hB_plateau ω1 j.val tStar ht0 (by rw [hq1_mid]; linarith) (by rw [hq1_mid]; linarith)
      have hB2 : B (S tStar (φ ω2)) = ((ω2 j.val : ℕ) : ℝ) :=
        hB_plateau ω2 j.val tStar ht0 hq2_band.1 hq2_band.2
      have hB_obs := (hOBS _ (hS_inv tStar ht0 _ (hφK ω1)) _ (hS_inv tStar ht0 _ (hφK ω2))
        (hcont_close tStar ⟨ht0, ht_le_m1⟩)).2
      rw [hB1, hB2] at hB_obs
      have hω1j : ω1 j.val = w1 j := by
        dsimp only [ω1, extWord]; rw [dif_pos ⟨Int.natCast_nonneg _, by simp [j.isLt]⟩]; rfl
      have hω2j : ω2 j.val = w2 j := by
        dsimp only [ω2, extWord]; rw [dif_pos ⟨Int.natCast_nonneg _, by simp [j.isLt]⟩]; rfl
      rw [hω1j, hω2j] at hB_obs
      have hdiff1 : |((w1 j : ℕ) : ℝ) - ((w2 j : ℕ) : ℝ)| = 1 := by
        match h1 : w1 j, h2 : w2 j with
        | 0, 0 => exact absurd (h1.trans h2.symm) hj
        | 0, 1 => norm_num
        | 1, 0 => norm_num
        | 1, 1 => exact absurd (h1.trans h2.symm) hj
      linarith
    have hinj : Function.Injective imgFn := by
      intro w1 w2 heq
      by_contra hne
      obtain ⟨k, _, hge⟩ := hsep w1 w2 hne
      rw [heq, dist_self] at hge
      linarith
    classical
    let netFin : Finset X := pts.image imgFn
    have hcard_eq : netFin.card = 2 ^ N := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
    have hnet : IsDynNetIn (S 1) K U m (netFin : Set X) := by
      refine ⟨?_, ?_⟩
      · rintro x hx
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨w, _, rfl⟩
        exact hφK (extWord w)
      · intro x hx y hy hxy
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨w1, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨w2, _, rfl⟩
        have hwne : w1 ≠ w2 := fun h => hxy (congrArg imgFn h)
        obtain ⟨k, hkm, hge⟩ := hsep w1 w2 hwne
        change Disjoint _ _
        rw [Set.disjoint_left]
        intro z hzx hzy
        have hzxk : dist ((S 1)^[k] (imgFn w1)) ((S 1)^[k] z) < δ :=
          (mem_ball_dynEntourage.mp hzx) k hkm
        have hzyk : dist ((S 1)^[k] (imgFn w2)) ((S 1)^[k] z) < δ :=
          (mem_ball_dynEntourage.mp hzy) k hkm
        have htri : dist ((S 1)^[k] (imgFn w1)) ((S 1)^[k] (imgFn w2)) ≤
            dist ((S 1)^[k] (imgFn w1)) ((S 1)^[k] z) +
            dist ((S 1)^[k] (imgFn w2)) ((S 1)^[k] z) := by
          simpa [dist_comm] using
            dist_triangle ((S 1)^[k] (imgFn w1)) ((S 1)^[k] z) ((S 1)^[k] (imgFn w2))
        linarith
    have hle := hnet.card_le_netMaxcard
    rwa [hcard_eq] at hle
  -- Step 3: Conclude `Real.log 2 / τMax ≤ netEntropyInfEntourage ≤ coverEntropy`.
  rw [coverEntropy_eq_iSup_netEntropyEntourage]
  refine le_trans ?_ (le_iSup₂_of_le U hU_uni (netEntropyInfEntourage_le_netEntropyEntourage (S 1) K U))
  -- Show every real `a < Real.log 2 / τMax` is `≤ netEntropyInfEntourage (S 1) K U`.
  have hle_all : ∀ a : ℝ, a < Real.log 2 / τMax → (a : EReal) ≤ netEntropyInfEntourage (S 1) K U := by
    intro a ha
    have hgap : 0 < Real.log 2 / τMax - a := sub_pos.mpr ha
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    let C0 : ℝ := Real.log 2 * (1 / τMax + 1)
    obtain ⟨M0, hM0⟩ := exists_nat_gt (C0 / (Real.log 2 / τMax - a))
    unfold netEntropyInfEntourage
    apply _root_.Eventually.le_expGrowthInf
    filter_upwards [eventually_ge_atTop (max 2 M0)] with m hm
    have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hm
    have hmM : M0 ≤ m := le_trans (le_max_right _ _) hm
    have hcard_m := hnet_card m hm2
    have hcard_enn : ((2 ^ Nat.floor (((m - 1 : ℝ) / τMax)) : ℕ) : ℝ≥0∞) ≤
        (netMaxcard (S 1) K U m).toENNReal := by
      have := ENat.toENNReal_mono hcard_m
      simpa using this
    refine le_trans ?_ hcard_enn
    have hfloor_gt : ((m - 1 : ℝ) / τMax) - 1 < (Nat.floor (((m - 1 : ℝ) / τMax)) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hm_gt : C0 / (Real.log 2 / τMax - a) < (m : ℝ) :=
      lt_of_lt_of_le hM0 (by exact_mod_cast hmM)
    have hC0_lt : C0 < (Real.log 2 / τMax - a) * (m : ℝ) := by
      have := (div_lt_iff₀ hgap).mp hm_gt
      linarith
    have hexp_le : a * (m : ℝ) ≤ (Nat.floor (((m - 1 : ℝ) / τMax)) : ℝ) * Real.log 2 := by
      have h1 : (((m - 1 : ℝ) / τMax) - 1) * Real.log 2 =
          (Real.log 2 / τMax) * (m : ℝ) - C0 := by
        dsimp only [C0]; field_simp [hτMax.ne']; ring
      have h2 : (((m - 1 : ℝ) / τMax) - 1) * Real.log 2 <
          (Nat.floor (((m - 1 : ℝ) / τMax)) : ℝ) * Real.log 2 :=
        mul_lt_mul_of_pos_right hfloor_gt hlog2_pos
      linarith
    have hreal_le : Real.exp (a * (m : ℝ)) ≤
        ((2 ^ Nat.floor (((m - 1 : ℝ) / τMax)) : ℕ) : ℝ) := by
      calc Real.exp (a * (m : ℝ))
          ≤ Real.exp ((Nat.floor (((m - 1 : ℝ) / τMax)) : ℝ) * Real.log 2) :=
            Real.exp_le_exp.mpr hexp_le
        _ = (2 : ℝ) ^ Nat.floor (((m - 1 : ℝ) / τMax)) := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        _ = ((2 ^ Nat.floor (((m - 1 : ℝ) / τMax)) : ℕ) : ℝ) := by push_cast; rfl
    have henn_eq : ENNReal.ofReal (Real.exp (a * (m : ℝ))) =
        EReal.exp ((a : EReal) * (m : ℕ)) := by
      rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]
    rw [← henn_eq]
    calc ENNReal.ofReal (Real.exp (a * (m : ℝ)))
        ≤ ENNReal.ofReal ((2 ^ Nat.floor (((m - 1 : ℝ) / τMax)) : ℕ) : ℝ) :=
          ENNReal.ofReal_le_ofReal hreal_le
      _ = ((2 ^ Nat.floor (((m - 1 : ℝ) / τMax)) : ℕ) : ℝ≥0∞) :=
          ENNReal.ofReal_natCast _
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha1, ha2⟩ := EReal.exists_between_coe_real hlt
  exact not_lt_of_ge (hle_all a (EReal.coe_lt_coe_iff.mp ha2)) ha1

/-- **Positive Theorem H3d (Purely Rational Lower Bound for `Real.log 2`):**
`53056 / 76545 < Real.log 2` (`= 2 * (1/3 + 1/(3*3^3) + 1/(5*3^5) + 1/(7*3^7))`),
certifying strictly positive rational entropy lower bounds without floating-point logarithms. -/
theorem log_two_gt_rational_series :
    (53056 / 76545 : ℝ) < Real.log 2 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  set x : ℝ := (53056 / 76545 : ℝ)
  have hx_abs : |x| ≤ 1 := by
    rw [abs_of_pos (by norm_num [x])]; norm_num [x]
  have hbd := Real.exp_bound hx_abs (n := 10) (by norm_num)
  have hle : Real.exp x ≤ (∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℝ)) +
      |x| ^ 10 * ((10 + 1 : ℝ) / ((10 : ℕ).factorial * 10)) := by
    have h1 := (abs_le.mp hbd).2
    push_cast at h1
    linarith
  have hx_nonneg : 0 ≤ x := by norm_num [x]
  rw [abs_of_nonneg hx_nonneg] at hle
  have hnum : (∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℝ)) +
      x ^ 10 * ((10 + 1 : ℝ) / ((10 : ℕ).factorial * 10)) < 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, x]
    norm_num
  linarith

/-- **Counterexample H3-CE1 (Future-Dependent Roof Desynchronizes Equal-Prefix Words):**
The continuous roof `τ(ω) = 2 + ∑' j : ℕ, (1/2)^(j + 2) * (ω (j + 1) : ℝ)` gives strictly
different FIRST return times for words agreeing on `[0, m]`, refuting prefix-synchronized clocks. -/
theorem future_dependent_roof_desync_refutation (m : ℕ) :
    let τ : Word → ℝ := fun ω => 2 + ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 2) * ((ω (j + 1) : ℕ) : ℝ)
    let ω0 : Word := fun _ => 0
    let ω1 : Word := fun k => if k = (m : ℤ) + 1 then 1 else 0
    AgreeOn ω0 ω1 m ∧ τ ω0 < τ ω1 := by
  intro τ ω0 ω1
  refine ⟨fun k hk => by
    have hne : k ≠ (m : ℤ) + 1 := by omega
    simp [ω0, ω1, hne], ?_⟩
  have h0 : τ ω0 = 2 := by simp [τ, ω0]
  have h1 : τ ω1 = 2 + (1 / 2 : ℝ) ^ (m + 2) := by
    dsimp only [τ]
    congr 1
    rw [tsum_eq_single m]
    · simp [ω1]
    · intro j hj
      have hne : ((j : ℤ) + 1) ≠ (m : ℤ) + 1 := by omega
      simp [ω1, hne]
  rw [h0, h1]
  linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 2) by positivity]

/-- **Counterexample H3-CE2 (Return Time Does Not Descend Through an Arbitrary Factor):**
If two distinct points in one symbolic fiber have unequal return times `r1 ≠ r2`, no function
`τ` on the symbolic base satisfies `τ (π x) = r x` for both points. -/
theorem roof_non_descent_on_factor_fiber_refutation
    {X Y : Type*} (proj : X → Y) (r : X → ℝ) {x1 x2 : X}
    (hfiber : proj x1 = proj x2) (hne : r x1 ≠ r x2) :
    ¬ ∃ τ : Y → ℝ, τ (proj x1) = r x1 ∧ τ (proj x2) = r x2 := by
  rintro ⟨τ, h1, h2⟩
  rw [hfiber] at h1
  exact hne (h1.symm.trans h2)

/-! ## H4: Quantitative Collar Crossing Re-Locking & Two-Dwell Duration Separation -/

/-- **Positive Theorem H4a (Quantitative Crossing Collar Existence and Uniqueness):**
Under the nested-ball speed/transversality inequalities `r_core + ε + V * h < r_Sigma`,
`L_ell * ε < aStar * δ`, `0 < δ < h`, if trajectory `y` is within `ε` of a marked state
`x0` (`ell(x0 - uStar) = 0`, `‖x0 - uStar‖ ≤ r_core`) at time `t`, has speed bound `V`,
and satisfies oriented transversality `ell(y(s2) - y(s1)) ≥ aStar * (s2 - s1)` inside the
marker ball, then `y` stays inside the marker ball on `[t - h, t + h]` and has a UNIQUE
crossing `s ∈ (t - δ, t + δ)`. -/
theorem quantitative_collar_crossing_exists_unique
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (uStar x0 : X) (y : ℝ → X) (ell : X →L[ℝ] ℝ)
    {t r_core r_Sigma V h δ ε aStar L_ell : ℝ}
    (hδ : 0 < δ) (hδh : δ < h) (hV : 0 ≤ V) (haStar : 0 < aStar)
    (hball_guard : r_core + ε + V * h < r_Sigma)
    (hcross_guard : L_ell * ε < aStar * δ)
    (hell_norm : ‖ell‖ ≤ L_ell)
    (hx0_sec : ell (x0 - uStar) = 0)
    (hx0_core : ‖x0 - uStar‖ ≤ r_core)
    (hy_close : ‖y t - x0‖ < ε)
    (hy_speed : ∀ s1 s2, ‖y s2 - y s1‖ ≤ V * |s2 - s1|)
    (hy_cont : ContinuousOn (fun s => ell (y s - uStar)) (Icc (t - δ) (t + δ)))
    (hy_mono : ∀ s1 s2, s1 ∈ Icc (t - h) (t + h) → s2 ∈ Icc (t - h) (t + h) →
      s1 ≤ s2 → (∀ s ∈ Icc s1 s2, ‖y s - uStar‖ < r_Sigma) →
      aStar * (s2 - s1) ≤ ell (y s2 - uStar) - ell (y s1 - uStar)) :
    (∀ s ∈ Icc (t - h) (t + h), ‖y s - uStar‖ < r_Sigma) ∧
    ∃! s : ℝ, s ∈ Ioo (t - δ) (t + δ) ∧ ell (y s - uStar) = 0 := by
  have hin_ball : ∀ s ∈ Icc (t - h) (t + h), ‖y s - uStar‖ < r_Sigma := by
    intro s hs
    have habs : |s - t| ≤ h := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hyt : ‖y t - uStar‖ < r_core + ε := by
      have htri : ‖y t - uStar‖ ≤ ‖y t - x0‖ + ‖x0 - uStar‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (y t - x0) (x0 - uStar)
      linarith
    have hsp : ‖y s - y t‖ ≤ V * h :=
      (hy_speed t s).trans (mul_le_mul_of_nonneg_left habs hV)
    have htri2 : ‖y s - uStar‖ ≤ ‖y s - y t‖ + ‖y t - uStar‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y s - y t) (y t - uStar)
    linarith
  have hval_t : |ell (y t - uStar)| ≤ L_ell * ε := by
    have hsub : ell (y t - uStar) = ell (y t - x0) := by
      have : y t - uStar = (y t - x0) + (x0 - uStar) := by abel
      rw [this, map_add, hx0_sec, add_zero]
    rw [hsub]
    calc |ell (y t - x0)| = ‖ell (y t - x0)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ell‖ * ‖y t - x0‖ := ell.le_opNorm _
      _ ≤ L_ell * ε := mul_le_mul hell_norm hy_close.le (norm_nonneg _)
          (le_trans (norm_nonneg ell) hell_norm)
  have hneg : ell (y (t - δ) - uStar) < 0 := by
    have hm := hy_mono (t - δ) t ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith) fun s hs => hin_ball s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := (abs_le.mp hval_t).2
    linarith
  have hpos : 0 < ell (y (t + δ) - uStar) := by
    have hm := hy_mono t (t + δ) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith) fun s hs => hin_ball s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := (abs_le.mp hval_t).1
    linarith
  obtain ⟨s0, hs0_mem, hs0_eq⟩ := intermediate_value_Icc (by linarith : t - δ ≤ t + δ) hy_cont
    ⟨hneg.le, hpos.le⟩
  dsimp only at hs0_eq
  have hs0_open : s0 ∈ Ioo (t - δ) (t + δ) := by
    refine ⟨lt_of_le_of_ne hs0_mem.1 fun heq => by rw [← heq] at hs0_eq; linarith,
            lt_of_le_of_ne hs0_mem.2 fun heq => by rw [heq] at hs0_eq; linarith⟩
  refine ⟨hin_ball, s0, ⟨hs0_open, hs0_eq⟩, ?_⟩
  rintro s ⟨hs_open, hs_eq⟩
  rcases le_total s s0 with hle | hle
  · have hm := hy_mono s s0 ⟨by linarith [hs_open.1], by linarith [hs_open.2]⟩
      ⟨by linarith [hs0_open.1], by linarith [hs0_open.2]⟩ hle fun u hu =>
      hin_ball u ⟨by linarith [hu.1, hs_open.1], by linarith [hu.2, hs0_open.2]⟩
    rw [hs0_eq, hs_eq, sub_self] at hm
    nlinarith
  · have hm := hy_mono s0 s ⟨by linarith [hs0_open.1], by linarith [hs0_open.2]⟩
      ⟨by linarith [hs_open.1], by linarith [hs_open.2]⟩ hle fun u hu =>
      hin_ball u ⟨by linarith [hu.1, hs0_open.1], by linarith [hu.2, hs_open.2]⟩
    rw [hs0_eq, hs_eq, sub_self] at hm
    nlinarith

/-- **Positive Theorem H4b (Two-Dwell Duration Gap Forces Exact Symbol Agreement):**
When consecutive crossings are synchronized within `δ` (`|t_1 - s_1| < δ`, `|t_2 - s_2| < δ`),
branch durations lie in `[T_0 + b * P - r_τ, T_0 + b * P + r_τ]` (`b : Fin 2`), and
`2 * δ < P - 2 * r_τ`, the two branch symbols must be equal (`b_x = b_y`). -/
theorem two_dwell_duration_gap_forces_same_symbol
    {t1 t2 s1 s2 T0 P r_τ δ : ℝ} (bx by_ : Fin 2)
    (hgap : 2 * δ < P - 2 * r_τ)
    (h1 : |t1 - s1| < δ) (h2 : |t2 - s2| < δ)
    (hdx : t2 - t1 ∈ Icc (T0 + (bx.val : ℝ) * P - r_τ) (T0 + (bx.val : ℝ) * P + r_τ))
    (hdy : s2 - s1 ∈ Icc (T0 + (by_.val : ℝ) * P - r_τ) (T0 + (by_.val : ℝ) * P + r_τ)) :
    bx = by_ := by
  have hdiff : |(t2 - t1) - (s2 - s1)| < 2 * δ := by
    have hrew : (t2 - t1) - (s2 - s1) = (t2 - s2) - (t1 - s1) := by ring
    rw [hrew]
    calc |(t2 - s2) - (t1 - s1)| ≤ |t2 - s2| + |t1 - s1| := abs_sub _ _
      _ < δ + δ := add_lt_add h2 h1
      _ = 2 * δ := by ring
  have habs := abs_lt.mp hdiff
  fin_cases bx <;> fin_cases by_
  · rfl
  · exfalso; simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero] at hdx hdy
    linarith [hdx.2, hdy.1]
  · exfalso; simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero] at hdx hdy
    linarith [hdx.1, hdy.2]
  · rfl

end Navier.InverseBranchSymbolicDynamicsAndSuspensionEntropyHypotheses
