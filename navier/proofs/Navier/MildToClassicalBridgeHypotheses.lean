import Mathlib

/-!
# Mild-to-Classical Bridge, Derivative-Free Dissipation, and Block-Coupling Hypotheses

Competing mathematical hypotheses and falsifying counterexamples governing the
constructive mild-to-classical bridge for 3D periodic Navier-Stokes on the unit
torus `T_1^3` (`q_k = 2 * pi * |k|`, fundamental frequency `q_* = 2 * pi`):

- **H1 (Two-Inequality Radii-Polynomial Contraction vs. Self-Map-Only & Nonexpansive Refutations)**:
  Refutes self-map-only radii checks via `T(x) = x^2` on `[-1, 1]` (`Y = Z1 = 0, Z2 = 1, r = 1`,
  `theta = 2`, two fixed points `0` and `1`), refutes nonexpansive incoming-data sensitivity via
  `u'(t) = u(t)` (`e > 1`), proves the exact uniform-contraction sensitivity bound `C / (1 - theta)`,
  and verifies the tightened slab-endpoint recurrence `rho_{j+1} = min(r_j, ...) + eps_j`.
- **H2 (Modewise Duhamel Kernel `Phi(q, h)` & Dyadic Exponential Brackets vs. `C_t A_0` & Divergence-Form Derivative Refutations)**:
  Proves the exact Duhamel heat-derivative integral `Phi(q, h) = (1 - exp(-nu * q^2 * h)) / (nu * q)`,
  its triple envelope `min(q * h, 1 / (nu * q), 2 * q * h / (2 + nu * q^2 * h))`, the uniform
  smoothing ceiling `min(sqrt(h / (2 * nu)), 1 / (2 * pi * nu))`, exact real-arithmetic
  repeated-squaring exponential brackets `(1 - x / 2^m)^(2^m) <= exp(-x) <= (1 + x / 2^m)^(-2^m)`,
  the explicit continuous 2-frequency `C_t A_0` counterexample with complementary ramp forcing
  beating `1` (plus its unit-torus Fourier-lattice rescaling), and unboundedness of two additional
  spatial derivatives `q^2 * Phi(q, h)` on divergence-form input across the unit-torus frequency
  lattice `q = 2 * pi * n`.
- **H3 (Derivative-Free `eps`-Regularized Norms, Unit-Torus Poincare Decay, & Elementary `A_2` Persistence)**:
  Eliminates zero-crossing differentiability gaps for Fourier-mode norms `t -> |z(t)|` via
  `v_eps(t) = sqrt(|z(t)|^2 + eps^2) -> |z(t)|`, proves a purely continuous interval-integral
  exponential decay comparison requiring zero pointwise differentiability, establishes unit-torus
  (`q_* = 2 * pi`) exponential decay `exp(-4 * pi^2 * (nu - gamma * b) * t)` parameterized by
  an externally proved bilinear dissipation constant `gamma >= 0` (such as `1` for unsymmetrized
  Lei-Lin, or sharper constants once proved on the relevant field class), and proves
  `A_0 * A_3 <= A_{-1} * A_4` from the elementary symmetric identity `(x - y) * (x^4 - y^4) >= 0`.
- **H4 (Explicit Fourier Pressure Sign & Banach-Valued `A_0` Integral Time-Differentiability / Knot Gluing)**:
  Proves the exact Leray-pressure identity `g_k + (2 * pi * I * p_k) * k = P_k(g_k)` and
  `q_k * |p_k| <= |g_k|`, certifies the explicit 2-mode pressure witness `(A = 3/2, B = 5/3)` fixing
  the `-1 / |k|^2` sign, and proves that a Banach-valued integral identity `u(t) = u(a) + int_a^t R(s) ds`
  yields `HasDerivWithinAt` on all of `[a, b]` (including endpoints) plus `C^1` knot gluing.
- **H5 (Low-High Block Coupling & Analytic Chebyshev Obstructions vs. Weighted 2-Block Contraction)**:
  Refutes omitting high-high-to-low quadratic coupling via the exact solenoidal triad
  `h = (17, 0, 0), m = (-17, 1, 0) -> k = (0, 1, 0)` with projected convection `(1, 0, 0) != 0`,
  refutes uniform analytic Chebyshev temporal weights on infinite-mode balls via exponential blowup
  at `x = -(eta + eta^(-1)) / 2`, and proves positive-weight 2x2 block contraction `K d < d`.
-/

namespace Navier.MildToClassicalBridgeHypotheses

open scoped BigOperators

/-! ## H1: Radii-Polynomial Contraction vs. Self-Map-Only and Nonexpansive Refutations -/

/-- Counterexample to self-map-only radii checks: `T(x) = x^2` satisfies `Y + Z1*r + Z2*r^2 <= r`
at `Y = 0, Z1 = 0, Z2 = 1, r = 1`, yet `Z1 + 2*Z2*r = 2 >= 1`, `T` has two distinct fixed points
`0` and `1` in `[-1, 1]`, and `T` fails to be 1-Lipschitz on `[0, 1]`. -/
theorem self_map_without_contraction_fails_uniqueness :
    let T : ℝ → ℝ := fun x => x ^ 2
    let Y : ℝ := 0
    let Z1 : ℝ := 0
    let Z2 : ℝ := 1
    let r : ℝ := 1
    Y + Z1 * r + Z2 * r ^ 2 ≤ r ∧
      1 < Z1 + 2 * Z2 * r ∧
      (∀ x ∈ Set.Icc (-r) r, T x ∈ Set.Icc (-r) r) ∧
      (0 : ℝ) ∈ Set.Icc (-r) r ∧ (1 : ℝ) ∈ Set.Icc (-r) r ∧
      T 0 = 0 ∧ T 1 = 1 ∧ (0 : ℝ) ≠ 1 ∧
      |1 - (1 / 2 : ℝ)| < |T 1 - T (1 / 2)| := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  intro x hx
  constructor <;> nlinarith [hx.1, hx.2]

/-- Counterexample to nonexpansive finite-slab incoming sensitivity: exact solutions
`u_a(t) = a * exp t` of `u' = u` amplify distinct initial data by `exp 1 > 1` on `[0, 1]`. -/
theorem linear_ode_refutes_nonexpansive_sensitivity {a b : ℝ} (hab : a ≠ b) :
    let u : ℝ → ℝ → ℝ := fun c t => c * Real.exp t
    (∀ c t, HasDerivAt (u c) (u c t) t) ∧
      (∀ c, u c 0 = c) ∧
      |a - b| < |u a 1 - u b 1| := by
  refine ⟨fun c t => ?_, fun c => by simp, ?_⟩
  · simpa [mul_comm] using (Real.hasDerivAt_exp t).const_mul c
  · have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
    have hexp : (1 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hEq : |a * Real.exp 1 - b * Real.exp 1| = |a - b| * Real.exp 1 := by
      rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos 1)]
    rw [hEq]
    nlinarith

/-- Uniform-contraction perturbation sensitivity: if fixed points `u, v` of `theta`-contractions
`Phi_a, Phi_b` satisfy `dist (Phi_a v) (Phi_b v) <= C * delta`, then
`dist u v <= (C / (1 - theta)) * delta`. -/
theorem uniform_incoming_ball_sensitivity_bound
    {X : Type*} [PseudoMetricSpace X] {Phi_a Phi_b : X → X} {u v : X}
    {theta C delta : ℝ} (htheta : theta < 1)
    (hu : Phi_a u = u) (hv : Phi_b v = v)
    (hlip : dist (Phi_a u) (Phi_a v) ≤ theta * dist u v)
    (hdata : dist (Phi_a v) (Phi_b v) ≤ C * delta) :
    dist u v ≤ (C / (1 - theta)) * delta := by
  have htri : dist u v ≤ theta * dist u v + C * delta := by
    calc dist u v = dist (Phi_a u) (Phi_b v) := by rw [hu, hv]
      _ ≤ dist (Phi_a u) (Phi_a v) + dist (Phi_a v) (Phi_b v) := dist_triangle _ _ _
      _ ≤ theta * dist u v + C * delta := add_le_add hlip hdata
  have h1m : 0 < 1 - theta := sub_pos.mpr htheta
  have hmul : (1 - theta) * dist u v ≤ C * delta := by linarith
  calc dist u v = ((1 - theta) * dist u v) / (1 - theta) := by field_simp [ne_of_gt h1m]
    _ ≤ (C * delta) / (1 - theta) := div_le_div_of_nonneg_right hmul (le_of_lt h1m)
    _ = (C / (1 - theta)) * delta := by ring

/-- Exact slab-endpoint error propagation bound: combining the ball bound `||w(h)|| <= r` with
the Duhamel endpoint bound `||w(h)|| <= e_gap * rho + Y_R + D_h * (2 * V0 * r + r^2)` and
knot mismatch `||v(h) - b_next|| <= eps` yields the tightened minimum recurrence. -/
theorem slab_endpoint_propagation_recurrence
    {err_end err_ball mismatch r e_gap rho Y_R D_h V0 eps : ℝ}
    (htri : err_end ≤ err_ball + mismatch)
    (hball : err_ball ≤ r)
    (hduh : err_ball ≤ e_gap * rho + Y_R + D_h * (2 * V0 * r + r ^ 2))
    (hmis : mismatch ≤ eps) :
    err_end ≤ min r (e_gap * rho + Y_R + D_h * (2 * V0 * r + r ^ 2)) + eps := by
  have hmin : err_ball ≤ min r (e_gap * rho + Y_R + D_h * (2 * V0 * r + r ^ 2)) :=
    le_min hball hduh
  linarith

/-! ## H2: Modewise Duhamel Kernel `Phi(q, h)`, Dyadic Brackets, and Order-of-Norms Refutations -/

/-- Modewise Duhamel heat-derivative smoothing multiplier
`Phi(nu, q, h) = (1 - exp(-nu * q^2 * h)) / (nu * q)`. -/
noncomputable def duhamelPhi (nu q h : ℝ) : ℝ :=
  (1 - Real.exp (-(nu * q ^ 2 * h))) / (nu * q)

/-- Exact calculus identity: `integral_0^h q * exp(-nu * q^2 * s) ds = Phi(nu, q, h)`. -/
theorem duhamel_phi_exact_integral {nu q h : ℝ} (hnu : 0 < nu) (hq : 0 < q) :
    (∫ s in (0 : ℝ)..h, q * Real.exp (-(nu * q ^ 2 * s))) = duhamelPhi nu q h := by
  have hnuq : nu * q ≠ 0 := ne_of_gt (mul_pos hnu hq)
  have hF : ∀ s ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt (fun x => -Real.exp (-(nu * q ^ 2 * x)) / (nu * q))
        (q * Real.exp (-(nu * q ^ 2 * s))) s := by
    intro s _
    have h1 : HasDerivAt (fun x => -(nu * q ^ 2 * x)) (-(nu * q ^ 2)) s := by
      have := ((hasDerivAt_id s).const_mul (nu * q ^ 2)).fun_neg
      simpa using this
    have h2 : HasDerivAt (fun x => -Real.exp (-(nu * q ^ 2 * x)))
        (-(Real.exp (-(nu * q ^ 2 * s)) * (-(nu * q ^ 2)))) s :=
      ((Real.hasDerivAt_exp _).comp s h1).fun_neg
    have h3 := h2.div_const (nu * q)
    refine h3.congr_deriv ?_
    field_simp [ne_of_gt hnu, ne_of_gt hq]
  have hint : IntervalIntegrable (fun s => q * Real.exp (-(nu * q ^ 2 * s)))
      MeasureTheory.volume 0 h :=
    (Continuous.intervalIntegrable (by fun_prop) 0 h)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp only [duhamelPhi, mul_zero, neg_zero, Real.exp_zero]
  ring

/-- Elementary Pade upper bound `(1 - exp(-x)) <= 2 * x / (2 + x)` for all `x >= 0`. -/
theorem one_sub_exp_neg_le_two_div_two_add {x : ℝ} (hx : 0 ≤ x) :
    1 - Real.exp (-x) ≤ 2 * x / (2 + x) := by
  have hden : 0 < 2 + x := by linarith
  rw [le_div_iff₀ hden]
  -- Prove `f(x) = (2 + x) * exp(-x) - (2 - x) >= 0` via `f'(x) = 1 - (1 + x) * exp(-x) >= 0`.
  let f : ℝ → ℝ := fun t => (2 + t) * Real.exp (-t) - (2 - t)
  have hf_deriv : ∀ t, HasDerivAt f (1 - (1 + t) * Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun s => 2 + s) 1 t := (hasDerivAt_id t).const_add 2
    have h2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      have := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).fun_neg
      simpa [Function.comp_def] using this
    have h3 : HasDerivAt (fun s => (2 + s) * Real.exp (-s))
        (1 * Real.exp (-t) + (2 + t) * (-Real.exp (-t))) t := h1.fun_mul h2
    have h4 : HasDerivAt (fun s => 2 - s) (-1) t := by
      simpa using (hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id t)
    refine (h3.fun_sub h4).congr_deriv ?_
    ring
  have hf_nonneg_deriv : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ 1 - (1 + t) * Real.exp (-t) := by
    intro t _
    have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have h2 : (1 + t) * Real.exp (-t) ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ hexp_pos]
      simpa using h1
    linarith
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hf_deriv t).deriv]
        exact hf_nonneg_deriv t (interior_subset ht))
  have hf0 : f 0 = 0 := by simp [f]
  have hfx : 0 ≤ f x := by
    rw [← hf0]
    exact hmono (Set.self_mem_Ici) hx hx
  dsimp only [f] at hfx
  linarith

/-- Triple exact upper envelope for `Phi(nu, q, h)` plus the frequency-independent smoothing
ceiling `sqrt(h / (2 * nu))` and unit-torus Poincare ceiling `1 / (2 * pi * nu)`. -/
theorem duhamel_phi_triple_envelope {nu q h : ℝ} (hnu : 0 < nu) (hq : 0 < q) (hh : 0 ≤ h) :
    duhamelPhi nu q h ≤ q * h ∧
      duhamelPhi nu q h ≤ 1 / (nu * q) ∧
      duhamelPhi nu q h ≤ 2 * q * h / (2 + nu * q ^ 2 * h) ∧
      duhamelPhi nu q h ≤ Real.sqrt (h / (2 * nu)) ∧
      (2 * Real.pi ≤ q → duhamelPhi nu q h ≤ 1 / (2 * Real.pi * nu)) := by
  have hnuq : 0 < nu * q := mul_pos hnu hq
  have hx : 0 ≤ nu * q ^ 2 * h := by positivity
  have hpade : duhamelPhi nu q h ≤ 2 * q * h / (2 + nu * q ^ 2 * h) := by
    unfold duhamelPhi
    have h1 := one_sub_exp_neg_le_two_div_two_add hx
    have h2 : (1 - Real.exp (-(nu * q ^ 2 * h))) / (nu * q) ≤
        (2 * (nu * q ^ 2 * h) / (2 + nu * q ^ 2 * h)) / (nu * q) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hnuq)
    calc (1 - Real.exp (-(nu * q ^ 2 * h))) / (nu * q)
        ≤ (2 * (nu * q ^ 2 * h) / (2 + nu * q ^ 2 * h)) / (nu * q) := h2
      _ = 2 * q * h / (2 + nu * q ^ 2 * h) := by
          field_simp [ne_of_gt hnu, ne_of_gt hq]
  have hlin : duhamelPhi nu q h ≤ q * h := by
    have hden : (2 : ℝ) ≤ 2 + nu * q ^ 2 * h := by linarith
    calc duhamelPhi nu q h ≤ 2 * q * h / (2 + nu * q ^ 2 * h) := hpade
      _ ≤ 2 * q * h / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = q * h := by ring
  have hinv : duhamelPhi nu q h ≤ 1 / (nu * q) := by
    unfold duhamelPhi
    have hexp : 0 < Real.exp (-(nu * q ^ 2 * h)) := Real.exp_pos _
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hnuq)
  have hsqrt : duhamelPhi nu q h ≤ Real.sqrt (h / (2 * nu)) := by
    have hden_pos : 0 < 2 + nu * q ^ 2 * h := by positivity
    have hsq_nonneg : 0 ≤ h / (2 * nu) := by positivity
    have hamgm : 2 * q * h ≤ Real.sqrt (h / (2 * nu)) * (2 + nu * q ^ 2 * h) := by
      have hmul_sq : (2 * q * h) ^ 2 ≤ (Real.sqrt (h / (2 * nu)) * (2 + nu * q ^ 2 * h)) ^ 2 := by
        rw [mul_pow (Real.sqrt (h / (2 * nu))), Real.sq_sqrt hsq_nonneg]
        have hdiff :
            (h / (2 * nu)) * (2 + nu * q ^ 2 * h) ^ 2 - (2 * q * h) ^ 2 =
            (h / (2 * nu)) * (2 - nu * q ^ 2 * h) ^ 2 := by
          field_simp [ne_of_gt hnu]
          ring
        have hnn : 0 ≤ (h / (2 * nu)) * (2 - nu * q ^ 2 * h) ^ 2 := by positivity
        linarith
      nlinarith [sq_nonneg (2 * q * h), mul_nonneg (Real.sqrt_nonneg (h / (2 * nu))) (le_of_lt hden_pos)]
    exact le_trans hpade ((div_le_iff₀ hden_pos).mpr hamgm)
  refine ⟨hlin, hinv, hpade, hsqrt, fun hqpi => ?_⟩
  have hpi_pos : 0 < 2 * Real.pi * nu := by positivity
  calc duhamelPhi nu q h ≤ 1 / (nu * q) := hinv
    _ ≤ 1 / (2 * Real.pi * nu) := by
        apply one_div_le_one_div_of_le hpi_pos
        nlinarith

/-- Exact real-arithmetic dyadic repeated-squaring exponential brackets: for `0 <= x < 2^m`,
`(1 - x / 2^m)^(2^m) <= exp(-x) <= (1 + x / 2^m)^(-2^m)`. -/
theorem exp_neg_dyadic_repeated_squaring_bracket {x : ℝ} {m : ℕ}
    (hx : 0 ≤ x) (hxm : x < (2 : ℝ) ^ m) :
    (1 - x / (2 : ℝ) ^ m) ^ (2 ^ m) ≤ Real.exp (-x) ∧
      Real.exp (-x) ≤ ((1 + x / (2 : ℝ) ^ m) ^ (2 ^ m))⁻¹ := by
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2m_ne : ((2 : ℝ) ^ m) ≠ 0 := ne_of_gt h2m_pos
  have hbase_lo : 0 ≤ 1 - x / (2 : ℝ) ^ m := by
    have : x / (2 : ℝ) ^ m < 1 := (div_lt_one h2m_pos).mpr hxm
    linarith
  have hstep_lo : 1 - x / (2 : ℝ) ^ m ≤ Real.exp (-(x / (2 : ℝ) ^ m)) := by
    linarith [Real.add_one_le_exp (-(x / (2 : ℝ) ^ m))]
  have hstep_hi : 1 + x / (2 : ℝ) ^ m ≤ Real.exp (x / (2 : ℝ) ^ m) := by
    linarith [Real.add_one_le_exp (x / (2 : ℝ) ^ m)]
  have hpow_exp : ∀ (a : ℝ), (Real.exp (a / (2 : ℝ) ^ m)) ^ (2 ^ m) = Real.exp a := by
    intro a
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp [h2m_ne]
  constructor
  · calc (1 - x / (2 : ℝ) ^ m) ^ (2 ^ m)
        ≤ (Real.exp (-(x / (2 : ℝ) ^ m))) ^ (2 ^ m) :=
          pow_le_pow_left₀ hbase_lo hstep_lo (2 ^ m)
      _ = Real.exp (-x) := by
          have := hpow_exp (-x)
          simpa [neg_div] using this
  · have hpos_hi : 0 < (1 + x / (2 : ℝ) ^ m) ^ (2 ^ m) := by positivity
    have hpow_hi : (1 + x / (2 : ℝ) ^ m) ^ (2 ^ m) ≤ Real.exp x := by
      calc (1 + x / (2 : ℝ) ^ m) ^ (2 ^ m)
          ≤ (Real.exp (x / (2 : ℝ) ^ m)) ^ (2 ^ m) :=
            pow_le_pow_left₀ (by positivity) hstep_hi (2 ^ m)
        _ = Real.exp x := hpow_exp x
    rw [Real.exp_neg]
    exact inv_anti₀ hpos_hi hpow_hi

/-- Explicit continuous 2-frequency `C_t A_0` counterexample refuting the `1 / (nu * q)` bound
when norms are ordered `sup_t sum_k` instead of `sum_k sup_t`: with `nu = 1`, `q_1 = 1`, `q_2 = 2`,
`t_1 = 4`, ramp width `delta = 1/100`, `t_0 = t_1 + delta`, `tau = log 2 / 3`, the continuous
complementary ramp forcing `f_1(s) = max 0 (min 1 ((t_0 - s) / delta))`, `f_2(s) = 1 - f_1(s)`
satisfies `Continuous f_1`, `Continuous f_2`, and `|f_1(s)| + |f_2(s)| = 1` for all `s`, yet the
sum of the two exact Duhamel integrals on `[0, t_0 + tau]` strictly exceeds `1` (lower-bounded by
`exp(-delta) * exp(-tau) * Phi(1, 1, t_1) + Phi(1, 2, tau) >= 1/2 + (217/320) * 2^(-1/3) > 1`,
and limiting as `delta -> 0, t_1 -> infinity` to `1/2 + (3/4) * 2^(-1/3) > 1`). -/
theorem ct_a0_two_frequency_refutes_one_over_nu_q :
    let nu : ℝ := 1
    let q1 : ℝ := 1
    let q2 : ℝ := 2
    let t1 : ℝ := 4
    let delta : ℝ := 1 / 100
    let t0 : ℝ := t1 + delta
    let tau : ℝ := Real.log 2 / 3
    let c : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ))
    let f1 : ℝ → ℝ := fun s => max 0 (min 1 ((t0 - s) / delta))
    let f2 : ℝ → ℝ := fun s => 1 - f1 s
    Continuous f1 ∧ Continuous f2 ∧
      (∀ s, |f1 s| + |f2 s| = 1) ∧
      0 < tau ∧
      (1 : ℝ) < 1 / 2 + (3 / 4 : ℝ) * c ∧
      Real.exp (-(nu * q1 ^ 2 * (delta + tau))) * duhamelPhi nu q1 t1 ≤
        (∫ s in (0 : ℝ)..(t0 + tau), q1 * Real.exp (-(nu * q1 ^ 2 * (t0 + tau - s))) * f1 s) ∧
      duhamelPhi nu q2 tau ≤
        (∫ s in (0 : ℝ)..(t0 + tau), q2 * Real.exp (-(nu * q2 ^ 2 * (t0 + tau - s))) * f2 s) ∧
      (1 : ℝ) <
        (∫ s in (0 : ℝ)..(t0 + tau), q1 * Real.exp (-(nu * q1 ^ 2 * (t0 + tau - s))) * f1 s) +
        (∫ s in (0 : ℝ)..(t0 + tau), q2 * Real.exp (-(nu * q2 ^ 2 * (t0 + tau - s))) * f2 s) := by
  intro nu q1 q2 t1 delta t0 tau c f1 f2
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc_cube : c ^ 3 = (1 / 2 : ℝ) := by
    change ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) = 1 / 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hlim : (1 : ℝ) < 1 / 2 + (3 / 4 : ℝ) * c := by
    by_contra hle
    push Not at hle
    have h3c : 3 * c ≤ 2 := by linarith
    have hpow : (3 * c) ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h3c 3
    have hlhs : (3 * c) ^ 3 = 27 / 2 := by
      calc (3 * c) ^ 3 = 27 * c ^ 3 := by ring
        _ = 27 * (1 / 2 : ℝ) := by rw [hc_cube]
        _ = 27 / 2 := by ring
    linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
  have htau_pos : 0 < tau := by
    dsimp only [tau]
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hf1_cont : Continuous f1 := by
    dsimp only [f1]
    exact continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const delta))
  have hf2_cont : Continuous f2 := continuous_const.sub hf1_cont
  have hf1_bounds : ∀ s, 0 ≤ f1 s ∧ f1 s ≤ 1 := by
    intro s
    dsimp only [f1]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hf_unit : ∀ s, |f1 s| + |f2 s| = 1 := by
    intro s
    have hb := hf1_bounds s
    have h2 : 0 ≤ f2 s := by dsimp only [f2]; linarith
    rw [abs_of_nonneg hb.1, abs_of_nonneg h2]
    dsimp only [f2]; ring
  -- Lower-bound the first Duhamel integral by restricting to `[0, t1]` where `f1 = 1`.
  have h_int1_ge :
      Real.exp (-(nu * q1 ^ 2 * (delta + tau))) * duhamelPhi nu q1 t1 ≤
        (∫ s in (0 : ℝ)..(t0 + tau), q1 * Real.exp (-(nu * q1 ^ 2 * (t0 + tau - s))) * f1 s) := by
    have hcont1 : Continuous (fun s => q1 * Real.exp (-(nu * q1 ^ 2 * (t0 + tau - s))) * f1 s) :=
      (by fun_prop : Continuous (fun s => q1 * Real.exp (-(nu * q1 ^ 2 * (t0 + tau - s))))).mul hf1_cont
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont1.intervalIntegrable (μ := MeasureTheory.volume) 0 t1)
      (hcont1.intervalIntegrable (μ := MeasureTheory.volume) t1 (t0 + tau))
    have h_tail_nn :
        0 ≤ ∫ s in t1..(t0 + tau), q1 * Real.exp (-(nu * q1 ^ 2 * (t0 + tau - s))) * f1 s := by
      apply intervalIntegral.integral_nonneg (by dsimp only [t0, delta]; linarith)
      intro s _
      exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (Real.exp_pos _))) (hf1_bounds s).1
    have h_left_eq :
        Set.EqOn (fun s => q1 * Real.exp (-(nu * q1 ^ 2 * (t0 + tau - s))) * f1 s)
          (fun s => q1 * Real.exp (-(nu * q1 ^ 2 * (t0 + tau - s)))) (Set.uIcc 0 t1) := by
      intro s hs
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ t1)] at hs
      have hge1 : (1 : ℝ) ≤ (t0 - s) / delta := by
        dsimp only [t0, t1, delta] at hs ⊢
        linarith [hs.2]
      have hf1_eq : f1 s = 1 := by
        dsimp only [f1]
        rw [min_eq_left hge1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
      dsimp only
      rw [hf1_eq, mul_one]
    have h_left_val :
        (∫ s in (0 : ℝ)..t1, q1 * Real.exp (-(nu * q1 ^ 2 * (t0 + tau - s))) * f1 s) =
          Real.exp (-(nu * q1 ^ 2 * (delta + tau))) * duhamelPhi nu q1 t1 := by
      rw [intervalIntegral.integral_congr h_left_eq]
      have hfactor :
          (fun s => q1 * Real.exp (-(nu * q1 ^ 2 * (t0 + tau - s)))) =
            fun s => Real.exp (-(nu * q1 ^ 2 * (delta + tau))) * (q1 * Real.exp (-(nu * q1 ^ 2 * (t1 - s)))) := by
        funext s
        rw [mul_left_comm, ← Real.exp_add]
        congr 2; dsimp only [t0]; ring
      rw [hfactor, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun u => q1 * Real.exp (-(nu * q1 ^ 2 * u))) t1,
        sub_self, sub_zero, duhamel_phi_exact_integral (by norm_num : (0 : ℝ) < nu) (by norm_num : (0 : ℝ) < q1)]
    linarith
  -- Lower-bound the second Duhamel integral by restricting to `[t0, t0 + tau]` where `f2 = 1`.
  have h_int2_ge :
      duhamelPhi nu q2 tau ≤
        (∫ s in (0 : ℝ)..(t0 + tau), q2 * Real.exp (-(nu * q2 ^ 2 * (t0 + tau - s))) * f2 s) := by
    have hcont2 : Continuous (fun s => q2 * Real.exp (-(nu * q2 ^ 2 * (t0 + tau - s))) * f2 s) :=
      (by fun_prop : Continuous (fun s => q2 * Real.exp (-(nu * q2 ^ 2 * (t0 + tau - s))))).mul hf2_cont
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont2.intervalIntegrable (μ := MeasureTheory.volume) 0 t0)
      (hcont2.intervalIntegrable (μ := MeasureTheory.volume) t0 (t0 + tau))
    have h_head_nn :
        0 ≤ ∫ s in (0 : ℝ)..t0, q2 * Real.exp (-(nu * q2 ^ 2 * (t0 + tau - s))) * f2 s := by
      apply intervalIntegral.integral_nonneg (by dsimp only [t0, t1, delta]; norm_num)
      intro s _
      have hf2_nn : 0 ≤ f2 s := by dsimp only [f2]; linarith [(hf1_bounds s).2]
      exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (Real.exp_pos _))) hf2_nn
    have h_right_eq :
        Set.EqOn (fun s => q2 * Real.exp (-(nu * q2 ^ 2 * (t0 + tau - s))) * f2 s)
          (fun s => q2 * Real.exp (-(nu * q2 ^ 2 * (t0 + tau - s)))) (Set.uIcc t0 (t0 + tau)) := by
      intro s hs
      rw [Set.uIcc_of_le (by linarith : t0 ≤ t0 + tau)] at hs
      have hle0 : (t0 - s) / delta ≤ 0 := by
        dsimp only [delta]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hs.1]) (by norm_num)
      have hf1_eq : f1 s = 0 := by
        dsimp only [f1]
        have hmin : min 1 ((t0 - s) / delta) ≤ 0 := le_trans (min_le_right _ _) hle0
        exact max_eq_left hmin
      have hf2_eq : f2 s = 1 := by dsimp only [f2]; linarith
      dsimp only
      rw [hf2_eq, mul_one]
    have h_right_val :
        (∫ s in t0..(t0 + tau), q2 * Real.exp (-(nu * q2 ^ 2 * (t0 + tau - s))) * f2 s) =
          duhamelPhi nu q2 tau := by
      rw [intervalIntegral.integral_congr h_right_eq,
        intervalIntegral.integral_comp_sub_left (fun u => q2 * Real.exp (-(nu * q2 ^ 2 * u))) (t0 + tau),
        sub_self, show t0 + tau - t0 = tau by ring,
        duhamel_phi_exact_integral (by norm_num : (0 : ℝ) < nu) (by norm_num : (0 : ℝ) < q2)]
    linarith
  -- Relate `exp(-tau) = c`, `exp(-4 * tau) = (1/2) * c`, `exp(-4) <= 1/16`, and `exp(-1/100) >= 99/100`.
  have hexp_tau : Real.exp (-tau) = c := by
    dsimp only [tau, c]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hexp_4tau : Real.exp (-(4 * tau)) = (1 / 2 : ℝ) * c := by
    have hrew : Real.exp (-(4 * tau)) = Real.exp (-tau) ^ 3 * Real.exp (-tau) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    rw [hrew, hexp_tau, hc_cube]
  have hexp_4 : Real.exp (-4) ≤ (1 / 16 : ℝ) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h16 : (16 : ℝ) ≤ Real.exp 4 := by
      have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      exact hpow
    rw [Real.exp_neg]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 16) h16
    simpa [one_div] using this
  have hexp_delta : (99 / 100 : ℝ) ≤ Real.exp (-delta) := by
    dsimp only [delta]
    linarith [Real.add_one_le_exp (-(1 / 100 : ℝ))]
  have hc_gt : (79 / 100 : ℝ) < c := by
    by_contra hle
    push Not at hle
    have hpow : c ^ 3 ≤ (79 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hc_pos) hle 3
    rw [hc_cube] at hpow
    norm_num at hpow
  have hduhamel : (1 : ℝ) <
      Real.exp (-(nu * q1 ^ 2 * (delta + tau))) * duhamelPhi nu q1 t1 + duhamelPhi nu q2 tau := by
    have hsplit_exp :
        Real.exp (-(nu * q1 ^ 2 * (delta + tau))) = Real.exp (-delta) * c := by
      dsimp only [nu, q1]
      rw [← hexp_tau, ← Real.exp_add]
      congr 1; ring
    rw [hsplit_exp]
    dsimp only [duhamelPhi, nu, q1, q2, t1]
    norm_num
    rw [show -(4 * tau) = -(4 * tau) from rfl, hexp_4tau]
    have hterm1 : (99 / 100 : ℝ) * c * (15 / 16) ≤ Real.exp (-delta) * c * (1 - Real.exp (-4)) := by
      have h1 : (99 / 100 : ℝ) * c ≤ Real.exp (-delta) * c :=
        mul_le_mul_of_nonneg_right hexp_delta (le_of_lt hc_pos)
      have h2 : (15 / 16 : ℝ) ≤ 1 - Real.exp (-4) := by linarith
      exact mul_le_mul h1 h2 (by norm_num) (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hc_pos))
    linarith
  refine ⟨hf1_cont, hf2_cont, hf_unit, htau_pos, hlim, h_int1_ge, h_int2_ge, ?_⟩
  linarith

/-- Unit-torus Fourier-lattice rescaling of `ct_a0_two_frequency_refutes_one_over_nu_q`:
taking actual unit-torus frequencies `q_1 = 2 * pi` (`|k_1| = 1`) and `q_2 = 4 * pi` (`|k_2| = 2`)
with `nu = 1 / (2 * pi)^2` preserves the exponential rates (`nu * q_1^2 = 1`, `nu * q_2^2 = 4`)
and scales both the Duhamel sum and the proposed bound `1 / (nu * q_1) = 2 * pi` by `2 * pi`,
refuting the `1 / (nu * q_*)` bound directly on the unit-torus Fourier lattice. -/
theorem ct_a0_unit_torus_lattice_refutes_one_over_nu_q :
    let nu : ℝ := 1 / (2 * Real.pi) ^ 2
    let q1 : ℝ := 2 * Real.pi
    let q2 : ℝ := 4 * Real.pi
    let t1 : ℝ := 4
    let delta : ℝ := 1 / 100
    let t0 : ℝ := t1 + delta
    let tau : ℝ := Real.log 2 / 3
    let f1 : ℝ → ℝ := fun s => max 0 (min 1 ((t0 - s) / delta))
    let f2 : ℝ → ℝ := fun s => 1 - f1 s
    Continuous f1 ∧ Continuous f2 ∧
      (∀ s, |f1 s| + |f2 s| = 1) ∧
      0 < nu ∧
      1 / (nu * q1) = 2 * Real.pi ∧
      1 / (nu * q1) <
        (∫ s in (0 : ℝ)..(t0 + tau), q1 * Real.exp (-(nu * q1 ^ 2 * (t0 + tau - s))) * f1 s) +
        (∫ s in (0 : ℝ)..(t0 + tau), q2 * Real.exp (-(nu * q2 ^ 2 * (t0 + tau - s))) * f2 s) := by
  intro nu q1 q2 t1 delta t0 tau f1 f2
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpi_ne : 2 * Real.pi ≠ 0 := ne_of_gt hpi
  have hnu_pos : 0 < nu := by dsimp only [nu]; positivity
  have hbound_eq : 1 / (nu * q1) = 2 * Real.pi := by
    dsimp only [nu, q1]
    field_simp [hpi_ne]
  have hbase := ct_a0_two_frequency_refutes_one_over_nu_q
  rcases hbase with ⟨hf1_c, hf2_c, hf_unit, _, _, _, _, hsum_gt⟩
  have hrate1 : nu * q1 ^ 2 = 1 := by
    dsimp only [nu, q1]; field_simp [hpi_ne]
  have hrate2 : nu * q2 ^ 2 = 4 := by
    dsimp only [nu, q2]; field_simp [hpi_ne]; norm_num
  have hint1 :
      (∫ s in (0 : ℝ)..(t0 + tau), q1 * Real.exp (-(nu * q1 ^ 2 * (t0 + tau - s))) * f1 s) =
        (2 * Real.pi) *
          (∫ s in (0 : ℝ)..(t0 + tau), 1 * Real.exp (-(1 * 1 ^ 2 * (t0 + tau - s))) * f1 s) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext s
    rw [hrate1]; dsimp only [q1]; ring
  have hint2 :
      (∫ s in (0 : ℝ)..(t0 + tau), q2 * Real.exp (-(nu * q2 ^ 2 * (t0 + tau - s))) * f2 s) =
        (2 * Real.pi) *
          (∫ s in (0 : ℝ)..(t0 + tau), 2 * Real.exp (-(1 * 2 ^ 2 * (t0 + tau - s))) * f2 s) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext s
    rw [hrate2]; dsimp only [q2]
    have h4 : (1 : ℝ) * 2 ^ 2 = 4 := by norm_num
    rw [h4]; ring
  refine ⟨hf1_c, hf2_c, hf_unit, hnu_pos, hbound_eq, ?_⟩
  rw [hbound_eq, hint1, hint2, ← mul_add]
  have hgt :
      1 <
        (∫ s in (0 : ℝ)..(t0 + tau), 1 * Real.exp (-(1 * 1 ^ 2 * (t0 + tau - s))) * f1 s) +
        (∫ s in (0 : ℝ)..(t0 + tau), 2 * Real.exp (-(1 * 2 ^ 2 * (t0 + tau - s))) * f2 s) := by
    dsimp only [t0, t1, delta, tau, f1, f2]
    exact hsum_gt
  nlinarith

/-- Refutation of two additional spatial derivatives on divergence-form Duhamel input
(`q^2 * Phi(nu, q, h)`) across the unit-torus Fourier lattice `q = 2 * pi * n`: for any
`nu > 0`, `h > 0`, and threshold `M`, there exists a positive integer frequency `n >= 1`
with `(2 * pi * n)^2 * Phi(nu, 2 * pi * n, h) > M`. -/
theorem divergence_form_two_additional_derivatives_unbounded {nu h : ℝ} (hnu : 0 < nu) (hh : 0 < h)
    (M : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ M < (2 * Real.pi * (n : ℝ)) ^ 2 * duhamelPhi nu (2 * Real.pi * (n : ℝ)) h := by
  have h1 : 0 < nu * h := mul_pos hnu hh
  have h2pi : 0 < 2 * Real.pi := by positivity
  let q0 : ℝ := Real.sqrt (1 / (nu * h))
  let q_target : ℝ := max (q0 + 1) (2 * nu * (max M 0 + 1))
  let n : ℕ := Nat.ceil (q_target / (2 * Real.pi)) + 1
  have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  let q : ℝ := 2 * Real.pi * (n : ℝ)
  have hq_ge_target : q_target ≤ q := by
    have hceil : q_target / (2 * Real.pi) ≤ (Nat.ceil (q_target / (2 * Real.pi)) : ℝ) :=
      Nat.le_ceil _
    have hn_ge : (Nat.ceil (q_target / (2 * Real.pi)) : ℝ) ≤ (n : ℝ) := by
      dsimp only [n]; push_cast; linarith
    have hmul := mul_le_mul_of_nonneg_left (le_trans hceil hn_ge) (le_of_lt h2pi)
    rw [mul_div_cancel₀ _ (ne_of_gt h2pi)] at hmul
    exact hmul
  have hq_pos : 0 < q := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (le_max_right _ _)) hq_ge_target
  have hq_ge1 : q0 ≤ q := le_trans (le_trans (by linarith) (le_max_left _ _)) hq_ge_target
  have hq_ge2 : 2 * nu * (max M 0 + 1) ≤ q := le_trans (le_max_right _ _) hq_ge_target
  have harg : 1 ≤ nu * q ^ 2 * h := by
    have hsq : q0 ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hq_ge1 2
    have hq0sq : q0 ^ 2 = 1 / (nu * h) := Real.sq_sqrt (by positivity)
    rw [hq0sq] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (le_of_lt h1)
    have hsimp : nu * h * (1 / (nu * h)) = 1 := by field_simp [ne_of_gt h1]
    nlinarith
  have hexp_le : Real.exp (-(nu * q ^ 2 * h)) ≤ (1 / 2 : ℝ) := by
    have hle1 : Real.exp (-(nu * q ^ 2 * h)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith)
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) he2
    exact le_trans hle1 hinv
  have hphi_eq : q ^ 2 * duhamelPhi nu q h = q * (1 - Real.exp (-(nu * q ^ 2 * h))) / nu := by
    unfold duhamelPhi
    field_simp [ne_of_gt hnu, ne_of_gt hq_pos]
  refine ⟨n, hn1, ?_⟩
  change M < q ^ 2 * duhamelPhi nu q h
  rw [hphi_eq]
  have hhalf : (1 / 2 : ℝ) ≤ 1 - Real.exp (-(nu * q ^ 2 * h)) := by linarith
  have hnum : (q * (1 / 2 : ℝ)) / nu ≤ q * (1 - Real.exp (-(nu * q ^ 2 * h))) / nu :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf (le_of_lt hq_pos)) (le_of_lt hnu)
  have hlow : max M 0 + 1 ≤ (q * (1 / 2 : ℝ)) / nu := by
    rw [le_div_iff₀ hnu]
    linarith
  have hM : M < max M 0 + 1 := lt_of_le_of_lt (le_max_left M 0) (by linarith)
  exact lt_of_lt_of_le hM (le_trans hlow hnum)

/-! ## H3: Derivative-Free `eps`-Regularized Norms, Unit-Torus Decay, & Elementary `A_2` Persistence -/

/-- Squared Euclidean norm of a complex 3-vector `z : Fin 3 -> C`. -/
def cvecNormSq (z : Fin 3 → ℂ) : ℝ :=
  ∑ i : Fin 3, Complex.normSq (z i)

/-- Euclidean norm of a complex 3-vector `z : Fin 3 -> C`. -/
noncomputable def cvecNorm (z : Fin 3 → ℂ) : ℝ :=
  Real.sqrt (cvecNormSq z)

/-- `eps`-regularized Euclidean norm `sqrt(|z|^2 + eps^2)`, smooth across `z = 0` for `eps > 0`. -/
noncomputable def cvecNormEps (eps : ℝ) (z : Fin 3 → ℂ) : ℝ :=
  Real.sqrt (cvecNormSq z + eps ^ 2)

lemma cvecNormSq_nonneg (z : Fin 3 → ℂ) : 0 ≤ cvecNormSq z :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (z i)

/-- Exact two-sided sandwich `|z| <= v_eps(z) <= |z| + eps` for all `eps >= 0`. -/
theorem cvecNormEps_bounds {eps : ℝ} (heps : 0 ≤ eps) (z : Fin 3 → ℂ) :
    cvecNorm z ≤ cvecNormEps eps z ∧ cvecNormEps eps z ≤ cvecNorm z + eps := by
  have hns : 0 ≤ cvecNormSq z := cvecNormSq_nonneg z
  constructor
  · exact Real.sqrt_le_sqrt (by nlinarith)
  · have hnn : 0 ≤ cvecNorm z + eps := add_nonneg (Real.sqrt_nonneg _) heps
    rw [cvecNormEps, Real.sqrt_le_left hnn, add_sq]
    have hsq : cvecNorm z ^ 2 = cvecNormSq z := by
      unfold cvecNorm
      exact Real.sq_sqrt hns
    have : 0 ≤ 2 * cvecNorm z * eps :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) heps
    linarith

/-- Real inner product `Re(sum_i conj(z_i) * w_i)` for complex 3-vectors. -/
def cvecRealInner (z w : Fin 3 → ℂ) : ℝ :=
  ∑ i : Fin 3, ((z i).re * (w i).re + (z i).im * (w i).im)

/-- Cauchy-Schwarz inequality `cvecRealInner z w <= cvecNorm z * cvecNorm w`. -/
theorem cvecRealInner_le_mul_norm (z w : Fin 3 → ℂ) :
    cvecRealInner z w ≤ cvecNorm z * cvecNorm w := by
  have hcs : (cvecRealInner z w) ^ 2 ≤ cvecNormSq z * cvecNormSq w := by
    unfold cvecRealInner cvecNormSq
    simp only [Fin.sum_univ_three, Complex.normSq_apply]
    nlinarith [
      sq_nonneg ((z 0).re * (w 0).im - (z 0).im * (w 0).re),
      sq_nonneg ((z 1).re * (w 1).im - (z 1).im * (w 1).re),
      sq_nonneg ((z 2).re * (w 2).im - (z 2).im * (w 2).re),
      sq_nonneg ((z 0).re * (w 1).re - (z 1).re * (w 0).re),
      sq_nonneg ((z 0).re * (w 1).im - (z 1).im * (w 0).re),
      sq_nonneg ((z 0).im * (w 1).re - (z 1).re * (w 0).im),
      sq_nonneg ((z 0).im * (w 1).im - (z 1).im * (w 0).im),
      sq_nonneg ((z 0).re * (w 2).re - (z 2).re * (w 0).re),
      sq_nonneg ((z 0).re * (w 2).im - (z 2).im * (w 0).re),
      sq_nonneg ((z 0).im * (w 2).re - (z 2).re * (w 0).im),
      sq_nonneg ((z 0).im * (w 2).im - (z 2).im * (w 0).im),
      sq_nonneg ((z 1).re * (w 2).re - (z 2).re * (w 1).re),
      sq_nonneg ((z 1).re * (w 2).im - (z 2).im * (w 1).re),
      sq_nonneg ((z 1).im * (w 2).re - (z 2).re * (w 1).im),
      sq_nonneg ((z 1).im * (w 2).im - (z 2).im * (w 1).im)]
  have hnn : 0 ≤ cvecNorm z * cvecNorm w := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq_eq : (cvecNorm z * cvecNorm w) ^ 2 = cvecNormSq z * cvecNormSq w := by
    rw [mul_pow, cvecNorm, cvecNorm, Real.sq_sqrt (cvecNormSq_nonneg z),
      Real.sq_sqrt (cvecNormSq_nonneg w)]
  nlinarith [sq_nonneg (cvecRealInner z w - cvecNorm z * cvecNorm w)]

/-- Exact smooth derivative of `t -> cvecNormEps eps (z t)` for any `eps > 0` and any
differentiable complex 3-vector curve `z` (even when `z t = 0`). -/
theorem hasDerivAt_cvecNormEps {z z' : ℝ → Fin 3 → ℂ} {eps t : ℝ} (heps : 0 < eps)
    (hz : ∀ i : Fin 3, HasDerivAt (fun s => z s i) (z' t i) t) :
    HasDerivAt (fun s => cvecNormEps eps (z s))
      (cvecRealInner (z t) (z' t) / cvecNormEps eps (z t)) t := by
  have hterm : ∀ i : Fin 3,
      HasDerivAt (fun s => Complex.normSq (z s i))
        (2 * ((z t i).re * (z' t i).re + (z t i).im * (z' t i).im)) t := by
    intro i
    have hre : HasDerivAt (fun s => (z s i).re) (z' t i).re t :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hz i))
    have him : HasDerivAt (fun s => (z s i).im) (z' t i).im t :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hz i))
    have hsq := (hre.fun_mul hre).fun_add (him.fun_mul him)
    have hfun : (fun s => Complex.normSq (z s i)) =
        (fun s => (z s i).re * (z s i).re + (z s i).im * (z s i).im) := by
      ext s; exact Complex.normSq_apply (z s i)
    rw [hfun]
    refine hsq.congr_deriv ?_
    ring
  have hsum : HasDerivAt (fun s => cvecNormSq (z s) + eps ^ 2)
      (2 * cvecRealInner (z t) (z' t)) t := by
    have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
    have hadd := hs.add_const (eps ^ 2)
    refine hadd.congr_deriv ?_
    unfold cvecRealInner
    rw [Finset.mul_sum]
  have hpos : 0 < cvecNormSq (z t) + eps ^ 2 := by
    have := cvecNormSq_nonneg (z t)
    positivity
  have hsqrt := hsum.sqrt (ne_of_gt hpos)
  refine hsqrt.congr_deriv ?_
  unfold cvecNormEps
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]

/-- Derivative-free integrated modewise dissipation inequality: if `z'(s) = -lam * z(s) + f(s)`
on `(a, b)` with continuous `z, f` on `[a, b]` and `lam >= 0`, then
`|z(b)| - |z(a)| <= int_a^b (-lam*|z(s)| + |f(s)|) ds`, without requiring `t -> |z(t)|` to be
differentiable at zeros of `z` or requiring two-sided derivatives at the endpoints `a, b`
(composing directly with `HasDerivWithinAt` on `[a, b]` from the Banach integral theorem). -/
theorem eps_regularized_mode_integral_ineq {z f : ℝ → Fin 3 → ℂ} {lam a b : ℝ}
    (hlam : 0 ≤ lam) (hab : a ≤ b)
    (hzc : ∀ i : Fin 3, ContinuousOn (fun s => z s i) (Set.Icc a b))
    (hfc : ∀ i : Fin 3, ContinuousOn (fun s => f s i) (Set.Icc a b))
    (hode : ∀ s ∈ Set.Ioo a b, ∀ i : Fin 3,
      HasDerivAt (fun t => z t i) (-(lam : ℂ) * z s i + f s i) s) :
    cvecNorm (z b) - cvecNorm (z a) ≤
      ∫ s in a..b, (-lam * cvecNorm (z s) + cvecNorm (f s)) := by
  have hnorm_cont : ContinuousOn (fun s => cvecNorm (z s)) (Set.Icc a b) := by
    apply ContinuousOn.sqrt
    apply continuousOn_finsetSum
    intro i _
    exact Complex.continuous_normSq.comp_continuousOn (hzc i)
  have hf_norm_cont : ContinuousOn (fun s => cvecNorm (f s)) (Set.Icc a b) := by
    apply ContinuousOn.sqrt
    apply continuousOn_finsetSum
    intro i _
    exact Complex.continuous_normSq.comp_continuousOn (hfc i)
  -- Show for every `eps > 0`, `|z b| - |z a| <= int_a^b (-lam*|z s| + |f s|) ds + (1 + lam*(b-a))*eps`
  have h_all_eps : ∀ eps : ℝ, 0 < eps →
      cvecNorm (z b) - cvecNorm (z a) ≤
        (∫ s in a..b, (-lam * cvecNorm (z s) + cvecNorm (f s))) +
          (1 + lam * (b - a)) * eps := by
    intro eps heps
    let z' : ℝ → Fin 3 → ℂ := fun s i => -(lam : ℂ) * z s i + f s i
    let g : ℝ → ℝ := fun s => cvecRealInner (z s) (z' s) / cvecNormEps eps (z s)
    have hveps_pos : ∀ s, 0 < cvecNormEps eps (z s) := fun s =>
      Real.sqrt_pos.mpr (by linarith [cvecNormSq_nonneg (z s), sq_pos_of_pos heps])
    have hveps_cont : ContinuousOn (fun t => cvecNormEps eps (z t)) (Set.Icc a b) := by
      apply ContinuousOn.sqrt
      apply ContinuousOn.add _ continuousOn_const
      apply continuousOn_finsetSum
      intro i _
      exact Complex.continuous_normSq.comp_continuousOn (hzc i)
    have hderiv_Ioo : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun t => cvecNormEps eps (z t)) (g s) s :=
      fun s hs => hasDerivAt_cvecNormEps heps (hode s hs)
    have hg_cont : ContinuousOn g (Set.Icc a b) := by
      apply ContinuousOn.div
      · apply continuousOn_finsetSum
        intro i _
        have hzr : ContinuousOn (fun s => (z s i).re) (Set.Icc a b) :=
          Complex.continuous_re.comp_continuousOn (hzc i)
        have hzi : ContinuousOn (fun s => (z s i).im) (Set.Icc a b) :=
          Complex.continuous_im.comp_continuousOn (hzc i)
        have hfr : ContinuousOn (fun s => (f s i).re) (Set.Icc a b) :=
          Complex.continuous_re.comp_continuousOn (hfc i)
        have hfi : ContinuousOn (fun s => (f s i).im) (Set.Icc a b) :=
          Complex.continuous_im.comp_continuousOn (hfc i)
        have hz'r : ContinuousOn (fun s => (z' s i).re) (Set.Icc a b) := by
          have : (fun s => (z' s i).re) = fun s => (-lam) * (z s i).re + (f s i).re := by
            ext s; simp [z']
          rw [this]
          exact (continuousOn_const.mul hzr).add hfr
        have hz'i : ContinuousOn (fun s => (z' s i).im) (Set.Icc a b) := by
          have : (fun s => (z' s i).im) = fun s => (-lam) * (z s i).im + (f s i).im := by
            ext s; simp [z']
          rw [this]
          exact (continuousOn_const.mul hzi).add hfi
        exact (hzr.mul hz'r).add (hzi.mul hz'i)
      · exact hveps_cont
      · intro s _; exact ne_of_gt (hveps_pos s)
    have hg_int : IntervalIntegrable g MeasureTheory.volume a b :=
      hg_cont.intervalIntegrable_of_Icc hab
    have hftc : (∫ s in a..b, g s) = cvecNormEps eps (z b) - cvecNormEps eps (z a) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hveps_cont hderiv_Ioo hg_int
    -- Pointwise bound: `g s <= -lam * |z s| + |f s| + lam * eps`
    have hpt : ∀ s ∈ Set.Icc a b,
        g s ≤ -lam * cvecNorm (z s) + cvecNorm (f s) + lam * eps := by
      intro s _
      have hvp : 0 < cvecNormEps eps (z s) := hveps_pos s
      have hinner : cvecRealInner (z s) (z' s) =
          -lam * cvecNormSq (z s) + cvecRealInner (z s) (f s) := by
        unfold cvecRealInner cvecNormSq z'
        simp only [Fin.sum_univ_three, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
      have hcs := cvecRealInner_le_mul_norm (z s) (f s)
      have hlo_hi := cvecNormEps_bounds (le_of_lt heps) (z s)
      have hfrac_f : cvecRealInner (z s) (f s) / cvecNormEps eps (z s) ≤ cvecNorm (f s) := by
        rw [div_le_iff₀ hvp]
        calc cvecRealInner (z s) (f s) ≤ cvecNorm (z s) * cvecNorm (f s) := hcs
          _ ≤ cvecNormEps eps (z s) * cvecNorm (f s) :=
              mul_le_mul_of_nonneg_right hlo_hi.1 (Real.sqrt_nonneg _)
          _ = cvecNorm (f s) * cvecNormEps eps (z s) := mul_comm _ _
      have hfrac_z : -lam * cvecNormSq (z s) / cvecNormEps eps (z s) ≤
          -lam * cvecNorm (z s) + lam * eps := by
        -- Enough to prove `cvecNorm z - eps <= cvecNormSq z / cvecNormEps eps z`
        -- Since `(cvecNorm z - eps) * cvecNormEps <= (cvecNorm z - eps) * (cvecNorm z + eps) = cvecNormSq z - eps^2 <= cvecNormSq z`
        have hstep : cvecNorm (z s) - eps ≤ cvecNormSq (z s) / cvecNormEps eps (z s) := by
          rw [le_div_iff₀ hvp]
          by_cases hsign : 0 ≤ cvecNorm (z s) - eps
          · calc (cvecNorm (z s) - eps) * cvecNormEps eps (z s)
                ≤ (cvecNorm (z s) - eps) * (cvecNorm (z s) + eps) :=
                  mul_le_mul_of_nonneg_left hlo_hi.2 hsign
              _ = (cvecNorm (z s)) ^ 2 - eps ^ 2 := by ring
              _ = cvecNormSq (z s) - eps ^ 2 := by rw [cvecNorm, Real.sq_sqrt (cvecNormSq_nonneg _)]
              _ ≤ cvecNormSq (z s) := by nlinarith
          · push Not at hsign
            have hneg : (cvecNorm (z s) - eps) * cvecNormEps eps (z s) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (le_of_lt hsign) (le_of_lt hvp)
            exact le_trans hneg (cvecNormSq_nonneg _)
        have hmul := mul_le_mul_of_nonneg_left hstep hlam
        have hrew : -lam * cvecNormSq (z s) / cvecNormEps eps (z s) =
            -(lam * (cvecNormSq (z s) / cvecNormEps eps (z s))) := by ring
        rw [hrew]
        linarith
      dsimp only [g]
      rw [hinner, add_div]
      linarith
    have hrhs_cont : ContinuousOn (fun s => -lam * cvecNorm (z s) + cvecNorm (f s) + lam * eps)
        (Set.Icc a b) :=
      ((continuousOn_const.mul hnorm_cont).add hf_norm_cont).add continuousOn_const
    have hint_le := intervalIntegral.integral_mono_on hab hg_int
      (hrhs_cont.intervalIntegrable_of_Icc hab) hpt
    have hrhs_split :
        (∫ s in a..b, (-lam * cvecNorm (z s) + cvecNorm (f s) + lam * eps)) =
          (∫ s in a..b, (-lam * cvecNorm (z s) + cvecNorm (f s))) + lam * eps * (b - a) := by
      have hc1 : IntervalIntegrable (fun s => -lam * cvecNorm (z s) + cvecNorm (f s))
          MeasureTheory.volume a b :=
        ((continuousOn_const.mul hnorm_cont).add hf_norm_cont).intervalIntegrable_of_Icc hab
      rw [intervalIntegral.integral_add hc1 intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hb_lo := (cvecNormEps_bounds (le_of_lt heps) (z b)).1
    have ha_hi := (cvecNormEps_bounds (le_of_lt heps) (z a)).2
    linarith
  -- Send `eps -> 0+`
  by_contra hgt
  push Not at hgt
  let gap := cvecNorm (z b) - cvecNorm (z a) -
    ∫ s in a..b, (-lam * cvecNorm (z s) + cvecNorm (f s))
  have hgap : 0 < gap := sub_pos.mpr hgt
  have hfac : 0 < 1 + lam * (b - a) := by nlinarith
  let eps := gap / (2 * (1 + lam * (b - a)))
  have heps : 0 < eps := by positivity
  have hcontra := h_all_eps eps heps
  have hprod : (1 + lam * (b - a)) * eps = gap / 2 := by
    dsimp only [eps]
    field_simp [ne_of_gt hfac]
  dsimp only [gap] at hprod hgap
  linarith

/-- Helper: `(1 - u) * exp(u + u^2) >= 1` for `0 <= u <= 1/2`, giving `exp(-u - u^2) <= 1 - u`. -/
lemma exp_neg_sub_sq_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-u - u ^ 2) ≤ 1 - u := by
  let g : ℝ → ℝ := fun x => (1 - x) * Real.exp (x + x ^ 2)
  have hg_deriv : ∀ x, HasDerivAt g (x * (1 - 2 * x) * Real.exp (x + x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun s => 1 - s) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun s => s + s ^ 2) (1 + 2 * x) x := by
      have hsq : HasDerivAt (fun s => s ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      exact (hasDerivAt_id x).fun_add hsq
    have h3 := h1.fun_mul ((Real.hasDerivAt_exp (x + x ^ 2)).comp x h2)
    refine h3.congr_deriv ?_
    dsimp only [Function.comp_def]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hg_deriv x).deriv]
        have hx' := interior_subset hx
        have hpos : 0 ≤ Real.exp (x + x ^ 2) := le_of_lt (Real.exp_pos _)
        have hx1 : 0 ≤ x := hx'.1
        have hx2 : 0 ≤ 1 - 2 * x := by linarith [hx'.2]
        positivity)
  have hg0 : g 0 = 1 := by simp [g]
  have hgu : 1 ≤ g u := by
    rw [← hg0]
    exact hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  have hpos : 0 < Real.exp (u + u ^ 2) := Real.exp_pos _
  have hneg : Real.exp (-u - u ^ 2) = (Real.exp (u + u ^ 2))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1; ring
  rw [hneg, inv_le_iff_one_le_mul₀ hpos]
  dsimp only [g] at hgu
  linarith

/-- Purely continuous interval-integral exponential decay comparison: if `E` is continuous on
`[0, T]` and obeys `E(b) - E(a) <= -c * int_a^b E(s) ds` on every subinterval `[a, b] <= [0, T]`
with `c >= 0`, then `E(t) <= E(0) * exp(-c * t)` on `[0, T]` with zero differentiability
assumption on `E`. -/
theorem continuous_integral_decay_comparison {E : ℝ → ℝ} {c T : ℝ}
    (hc : 0 ≤ c)
    (hcont : ContinuousOn E (Set.Icc 0 T))
    (hineq : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → E b - E a ≤ -c * ∫ s in a..b, E s) :
    ∀ t ∈ Set.Icc 0 T, E t ≤ E 0 * Real.exp (-c * t) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have := hineq 0 t le_rfl ht.1 ht.2
    simpa using this
  have huc : UniformContinuousOn E (Set.Icc 0 t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (hcont.mono (Set.Icc_subset_Icc_right ht.2))
  have h_eps : ∀ eps : ℝ, 0 < eps → E t ≤ E 0 * Real.exp (-c * t) + eps := by
    intro eps heps
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨delta, hdelta_pos, hdelta⟩ := huc (eps / 2) (by linarith)
    let boundN : ℝ := max (max (t / delta) (2 * c * t))
      (2 * (c * t) ^ 2 * |E 0| / eps)
    obtain ⟨N, hN⟩ := exists_nat_gt boundN
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      have hpos : 0 < boundN :=
        lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (le_max_left _ _)) (le_max_left _ _)
      rw [hN0] at hN
      norm_num at hN
      linarith
    have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    let h : ℝ := t / N
    have hh_pos : 0 < h := div_pos ht_pos hN_real
    have hh_delta : h < delta := by
      have h1 : t / delta < N :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN
      dsimp only [h]
      rw [div_lt_iff₀ hN_real]
      have h2 := (div_lt_iff₀ hdelta_pos).mp h1
      linarith
    have hch_half : c * h ≤ 1 / 2 := by
      have h1 : 2 * c * t < N :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN
      dsimp only [h]
      have h2 : c * (t / N) = (c * t) / N := by ring
      rw [h2, div_le_iff₀ hN_real]
      linarith
    have h1mch_nonneg : 0 ≤ 1 - c * h := by linarith
    have hstep : ∀ k : ℕ, k < N →
        E (((k + 1 : ℕ) : ℝ) * h) - eps / 2 ≤
          (1 - c * h) * (E ((k : ℝ) * h) - eps / 2) := by
      intro k hk
      set a : ℝ := (k : ℝ) * h
      set b : ℝ := ((k + 1 : ℕ) : ℝ) * h
      have hba : b - a = h := by
        dsimp only [a, b]; push_cast; ring
      have ha0 : 0 ≤ a := by positivity
      have hab : a ≤ b := by linarith
      have hb_le_t : b ≤ t := by
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hk)
        calc b = ((k + 1 : ℕ) : ℝ) * (t / N) := rfl
          _ ≤ (N : ℝ) * (t / N) := mul_le_mul_of_nonneg_right hk1 (le_of_lt hh_pos)
          _ = t := by field_simp [ne_of_gt hN_real]
      have hb_le_T : b ≤ T := le_trans hb_le_t ht.2
      have hlow : ∀ s ∈ Set.Icc a b, E a - eps / 2 ≤ E s := by
        intro s hs
        have hdist : dist s a < delta := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          have : s - a ≤ h := by linarith [hs.2]
          linarith
        have hEs := hdelta s ⟨le_trans ha0 hs.1, le_trans hs.2 hb_le_t⟩
          a ⟨ha0, le_trans hab hb_le_t⟩ hdist
        rw [Real.dist_eq] at hEs
        linarith [(abs_lt.mp hEs).1]
      have hint_low : (E a - eps / 2) * h ≤ ∫ s in a..b, E s := by
        have hcE : IntervalIntegrable E MeasureTheory.volume a b :=
          (hcont.mono (Set.Icc_subset_Icc ha0 hb_le_T)).intervalIntegrable_of_Icc hab
        have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hcE hlow
        rw [intervalIntegral.integral_const, smul_eq_mul, hba] at hmono
        linarith
      have hdec := hineq a b ha0 hab hb_le_T
      have hmul := mul_le_mul_of_nonneg_left hint_low hc
      nlinarith
    have hind : ∀ k : ℕ, k ≤ N →
        E ((k : ℝ) * h) - eps / 2 ≤ (1 - c * h) ^ k * (E 0 - eps / 2) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < N := Nat.lt_of_succ_le hk
        calc E (((k + 1 : ℕ) : ℝ) * h) - eps / 2
            ≤ (1 - c * h) * (E ((k : ℝ) * h) - eps / 2) := hstep k hk_lt
          _ ≤ (1 - c * h) * ((1 - c * h) ^ k * (E 0 - eps / 2)) :=
              mul_le_mul_of_nonneg_left (ih (le_of_lt hk_lt)) h1mch_nonneg
          _ = (1 - c * h) ^ (k + 1) * (E 0 - eps / 2) := by ring
    have hfin := hind N le_rfl
    have hNh : (N : ℝ) * h = t := by
      dsimp only [h]
      field_simp [ne_of_gt hN_real]
    rw [hNh] at hfin
    have hpow_le_exp : (1 - c * h) ^ N ≤ Real.exp (-c * t) := by
      have h1 : 1 - c * h ≤ Real.exp (-(c * h)) := by linarith [Real.add_one_le_exp (-(c * h))]
      calc (1 - c * h) ^ N ≤ (Real.exp (-(c * h))) ^ N := pow_le_pow_left₀ h1mch_nonneg h1 N
        _ = Real.exp (-(N : ℝ) * (c * h)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ = Real.exp (-c * t) := by congr 1; rw [← hNh]; ring
    have hpow_ge_exp : Real.exp (-c * t) * (1 - (c * t) ^ 2 / N) ≤ (1 - c * h) ^ N := by
      have hstep_lb := exp_neg_sub_sq_le_one_sub (by positivity : 0 ≤ c * h) hch_half
      have hpow_lb : (Real.exp (-(c * h) - (c * h) ^ 2)) ^ N ≤ (1 - c * h) ^ N :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hstep_lb N
      have hexp_eq : (Real.exp (-(c * h) - (c * h) ^ 2)) ^ N =
          Real.exp (-c * t) * Real.exp (-((c * t) ^ 2 / N)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        dsimp only [h]
        field_simp [ne_of_gt hN_real]
        ring
      have hlin : 1 - (c * t) ^ 2 / N ≤ Real.exp (-((c * t) ^ 2 / N)) := by
        linarith [Real.add_one_le_exp (-((c * t) ^ 2 / N))]
      calc Real.exp (-c * t) * (1 - (c * t) ^ 2 / N)
          ≤ Real.exp (-c * t) * Real.exp (-((c * t) ^ 2 / N)) :=
            mul_le_mul_of_nonneg_left hlin (le_of_lt (Real.exp_pos _))
        _ = (Real.exp (-(c * h) - (c * h) ^ 2)) ^ N := hexp_eq.symm
        _ ≤ (1 - c * h) ^ N := hpow_lb
    have hexp_le_one : Real.exp (-c * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    have hgap_pow : Real.exp (-c * t) - (1 - c * h) ^ N ≤ (c * t) ^ 2 / N := by
      have hnn : 0 ≤ (c * t) ^ 2 / N := by positivity
      have h1 : Real.exp (-c * t) * ((c * t) ^ 2 / N) ≤ (c * t) ^ 2 / N := by nlinarith
      linarith
    have hE0_err : (1 - c * h) ^ N * E 0 ≤ Real.exp (-c * t) * E 0 + eps / 2 := by
      have hdiff_le : ((1 - c * h) ^ N - Real.exp (-c * t)) * E 0 ≤
          (Real.exp (-c * t) - (1 - c * h) ^ N) * |E 0| := by
        have h1 := le_abs_self (-E 0)
        rw [abs_neg] at h1
        have hnonneg : 0 ≤ Real.exp (-c * t) - (1 - c * h) ^ N := sub_nonneg.mpr hpow_le_exp
        nlinarith
      have hbound_N : (c * t) ^ 2 / N * |E 0| ≤ eps / 2 := by
        have hN_gt : 2 * (c * t) ^ 2 * |E 0| / eps < N :=
          lt_of_le_of_lt (le_max_right _ _) hN
        have hmul_eps := (div_lt_iff₀ heps).mp hN_gt
        have hrew : (c * t) ^ 2 / N * |E 0| = ((c * t) ^ 2 * |E 0|) / N := by ring
        rw [hrew, div_le_iff₀ hN_real]
        linarith
      have hmul_abs : (Real.exp (-c * t) - (1 - c * h) ^ N) * |E 0| ≤ (c * t) ^ 2 / N * |E 0| :=
        mul_le_mul_of_nonneg_right hgap_pow (abs_nonneg _)
      linarith
    have hpow_nonneg : 0 ≤ (1 - c * h) ^ N := pow_nonneg h1mch_nonneg N
    nlinarith
  by_contra hgt
  push Not at hgt
  let eps := (E t - E 0 * Real.exp (-c * t)) / 2
  have heps : 0 < eps := by dsimp only [eps]; linarith
  have hle := h_eps eps heps
  dsimp only [eps] at hle
  linarith

/-- Unit-torus (`q_* = 2 * pi`) nonlinear Lei-Lin basin bootstrap, derivative-free exponential
tail decay, and integrated `A_1` budget, parameterized by a bilinear constant `gamma >= 0`
supplied by a separately proved dissipation inequality (for example `gamma = 1` for unsymmetrized
Lei-Lin, or sharper constants such as `2 / (3 * sqrt 3)` on orthogonal pairs when separately
established for the relevant class of fields).
Starting from the NONLINEAR integral dissipation inequality
`A_{-1}(t) - A_{-1}(a) <= -integral_a^t (nu - gamma * A_{-1}(s)) * A_1(s) ds`,
continuity bootstrapping first derives basin invariance `A_{-1}(t) <= b` on `[0, T]`, then
deduces exponential decay and the `L^1_t A_1` budget. -/
theorem unit_torus_poincare_tail_decay {A_neg1 A_1 : ℝ → ℝ} {nu gamma b T : ℝ}
    (hT : 0 ≤ T)
    (hgamma : 0 ≤ gamma)
    (hbasin : gamma * b < nu)
    (hcont_neg1 : ContinuousOn A_neg1 (Set.Icc 0 T))
    (hcont_1 : ContinuousOn A_1 (Set.Icc 0 T))
    (hnonneg_neg1 : ∀ t ∈ Set.Icc 0 T, 0 ≤ A_neg1 t)
    (hnonneg_1 : ∀ t ∈ Set.Icc 0 T, 0 ≤ A_1 t)
    (hinit : A_neg1 0 ≤ b)
    (hpoincare : ∀ t ∈ Set.Icc 0 T, (2 * Real.pi) ^ 2 * A_neg1 t ≤ A_1 t)
    (hdiss_nl : ∀ a t, 0 ≤ a → a ≤ t → t ≤ T →
      A_neg1 t - A_neg1 a ≤ -∫ s in a..t, (nu - gamma * A_neg1 s) * A_1 s) :
    (∀ t ∈ Set.Icc 0 T, A_neg1 t ≤ b) ∧
      (∀ t ∈ Set.Icc 0 T,
        A_neg1 t ≤ b * Real.exp (-(4 * Real.pi ^ 2 * (nu - gamma * b)) * t)) ∧
      (∫ s in (0 : ℝ)..T, A_1 s) ≤ b / (nu - gamma * b) := by
  have hd_pos : 0 < nu - gamma * b := sub_pos.mpr hbasin
  -- Step 1: Continuity bootstrap from the nonlinear inequality: `A_neg1 t <= b` on `[0, T]`.
  have hinv_delta : ∀ delta > 0, gamma * (b + delta) < nu →
      ∀ t ∈ Set.Icc 0 T, A_neg1 t ≤ b + delta := by
    intro delta hdelta hbd
    by_contra hex
    push Not at hex
    rcases hex with ⟨t1, ht1_mem, ht1_gt⟩
    let S : Set ℝ := {t ∈ Set.Icc 0 T | b + delta ≤ A_neg1 t}
    have hS_ne : S.Nonempty := ⟨t1, ht1_mem, le_of_lt ht1_gt⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ ht => ht.1.1⟩
    have hS_closed : IsClosed S := by
      have hpre : S = Set.Icc 0 T ∩ A_neg1 ⁻¹' Set.Ici (b + delta) := rfl
      rw [hpre]
      exact hcont_neg1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tstar : ℝ := sInf S
    have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have htstar_Icc : tstar ∈ Set.Icc 0 T := htstar_mem.1
    have htstar_ge : b + delta ≤ A_neg1 tstar := htstar_mem.2
    have htstar_pos : 0 < tstar := by
      rcases eq_or_lt_of_le htstar_Icc.1 with h0 | hpos
      · exfalso; rw [← h0] at htstar_ge; linarith
      · exact hpos
    have hle_on : ∀ s ∈ Set.Icc 0 tstar, A_neg1 s ≤ b + delta := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hslt
      · -- By continuity from the left on `[0, tstar]`, `A_neg1 tstar <= b + delta`.
        by_contra hgt_s
        push Not at hgt_s
        have hcont_at := Metric.continuousWithinAt_iff.mp (hcont_neg1 tstar htstar_Icc)
          ((A_neg1 tstar - (b + delta)) / 2) (by linarith)
        rcases hcont_at with ⟨r, hr_pos, hr⟩
        let x0 : ℝ := max 0 (tstar - r / 2)
        have hx0_lt : x0 < tstar := max_lt htstar_pos (by linarith)
        have hx0_Icc : x0 ∈ Set.Icc 0 T := ⟨le_max_left _ _, le_trans (le_of_lt hx0_lt) htstar_Icc.2⟩
        have hx0_dist : dist x0 tstar < r := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx0_lt)]
          have : tstar - r / 2 ≤ x0 := le_max_right _ _
          linarith
        have hx0_val := hr hx0_Icc hx0_dist
        rw [Real.dist_eq] at hx0_val
        have hx0_gt : b + delta < A_neg1 x0 := by
          have := (abs_lt.mp hx0_val).1
          linarith
        have hx0_in : x0 ∈ S := ⟨hx0_Icc, le_of_lt hx0_gt⟩
        have hle_inf : tstar ≤ x0 := csInf_le hS_bdd hx0_in
        linarith
      · by_contra hgt_s
        push Not at hgt_s
        have hs_in : s ∈ S := ⟨⟨hs.1, le_trans (le_of_lt hslt) htstar_Icc.2⟩, le_of_lt hgt_s⟩
        have hle_inf : tstar ≤ s := csInf_le hS_bdd hs_in
        linarith
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..tstar, (nu - gamma * A_neg1 s) * A_1 s := by
      refine intervalIntegral.integral_nonneg htstar_Icc.1 fun s hs => ?_
      have hs_Icc : s ∈ Set.Icc 0 T := ⟨hs.1, le_trans hs.2 htstar_Icc.2⟩
      have hcoeff : 0 ≤ nu - gamma * A_neg1 s := by
        have h1 : gamma * A_neg1 s ≤ gamma * (b + delta) :=
          mul_le_mul_of_nonneg_left (hle_on s hs) hgamma
        linarith
      exact mul_nonneg hcoeff (hnonneg_1 s hs_Icc)
    have hstep := hdiss_nl 0 tstar le_rfl htstar_Icc.1 htstar_Icc.2
    linarith
  have hbasin_inv : ∀ t ∈ Set.Icc 0 T, A_neg1 t ≤ b := by
    intro t ht
    by_contra hgt
    push Not at hgt
    let delta : ℝ := min ((A_neg1 t - b) / 2) ((nu - gamma * b) / (2 * (gamma + 1)))
    have hdelta_pos : 0 < delta := lt_min (by linarith) (by positivity)
    have hdelta_bd : gamma * (b + delta) < nu := by
      have hd_le : delta ≤ (nu - gamma * b) / (2 * (gamma + 1)) := min_le_right _ _
      have hg_le : gamma ≤ gamma + 1 := by linarith
      have hmul : gamma * delta ≤ (nu - gamma * b) / 2 := by
        calc gamma * delta ≤ gamma * ((nu - gamma * b) / (2 * (gamma + 1))) :=
              mul_le_mul_of_nonneg_left hd_le hgamma
          _ = (gamma / (gamma + 1)) * ((nu - gamma * b) / 2) := by
              have hgp : gamma + 1 ≠ 0 := by linarith
              field_simp [hgp]
          _ ≤ 1 * ((nu - gamma * b) / 2) := by
              have hdiv : gamma / (gamma + 1) ≤ 1 := (div_le_one (by positivity)).mpr hg_le
              exact mul_le_mul_of_nonneg_right hdiv (by positivity)
          _ = (nu - gamma * b) / 2 := one_mul _
      linarith
    have hle := hinv_delta delta hdelta_pos hdelta_bd t ht
    have hd_lt : delta ≤ (A_neg1 t - b) / 2 := min_le_left _ _
    linarith
  -- Step 2: Deduce the linearized dissipation bound from basin invariance `A_neg1 s <= b`.
  have hdiss : ∀ a t, 0 ≤ a → a ≤ t → t ≤ T →
      A_neg1 t - A_neg1 a ≤ -(nu - gamma * b) * ∫ s in a..t, A_1 s := by
    intro a t ha hat htT
    have hsub : Set.Icc a t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha htT
    have hint_1 : IntervalIntegrable A_1 MeasureTheory.volume a t :=
      (hcont_1.mono hsub).intervalIntegrable_of_Icc hat
    have hcont_nl : ContinuousOn (fun s => (nu - gamma * A_neg1 s) * A_1 s) (Set.Icc a t) :=
      ((continuousOn_const.sub (continuousOn_const.mul (hcont_neg1.mono hsub))).mul
        (hcont_1.mono hsub))
    have hint_nl : IntervalIntegrable (fun s => (nu - gamma * A_neg1 s) * A_1 s)
        MeasureTheory.volume a t := hcont_nl.intervalIntegrable_of_Icc hat
    have hmono := intervalIntegral.integral_mono_on hat (hint_1.const_mul (nu - gamma * b)) hint_nl
      (fun s hs => by
        have hle := mul_le_mul_of_nonneg_left (hbasin_inv s (hsub hs)) hgamma
        exact mul_le_mul_of_nonneg_right (by linarith) (hnonneg_1 s (hsub hs)))
    rw [intervalIntegral.integral_const_mul] at hmono
    have hnl := hdiss_nl a t ha hat htT
    linarith
  have hc_nonneg : 0 ≤ 4 * Real.pi ^ 2 * (nu - gamma * b) := by positivity
  have hineq_E : ∀ a t, 0 ≤ a → a ≤ t → t ≤ T →
      A_neg1 t - A_neg1 a ≤ -(4 * Real.pi ^ 2 * (nu - gamma * b)) * ∫ s in a..t, A_neg1 s := by
    intro a t ha hat htT
    have hsub : Set.Icc a t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ha htT
    have hint_neg1 : IntervalIntegrable A_neg1 MeasureTheory.volume a t :=
      (hcont_neg1.mono hsub).intervalIntegrable_of_Icc hat
    have hint_1 : IntervalIntegrable A_1 MeasureTheory.volume a t :=
      (hcont_1.mono hsub).intervalIntegrable_of_Icc hat
    have hmono := intervalIntegral.integral_mono_on hat
      (hint_neg1.const_mul ((2 * Real.pi) ^ 2)) hint_1
      (fun s hs => hpoincare s (hsub hs))
    rw [intervalIntegral.integral_const_mul] at hmono
    have hstep := hdiss a t ha hat htT
    have hmul := mul_le_mul_of_nonneg_left hmono (le_of_lt hd_pos)
    have h4pi : (2 * Real.pi) ^ 2 = 4 * Real.pi ^ 2 := by ring
    nlinarith
  have hdec := continuous_integral_decay_comparison hc_nonneg hcont_neg1 hineq_E
  refine ⟨hbasin_inv, ?_, ?_⟩
  · intro t ht
    have h1 := hdec t ht
    have h2 : A_neg1 0 * Real.exp (-(4 * Real.pi ^ 2 * (nu - gamma * b)) * t) ≤
        b * Real.exp (-(4 * Real.pi ^ 2 * (nu - gamma * b)) * t) :=
      mul_le_mul_of_nonneg_right hinit (le_of_lt (Real.exp_pos _))
    exact le_trans h1 h2
  · have hfull := hdiss 0 T le_rfl hT le_rfl
    have hET_nn : 0 ≤ A_neg1 T := hnonneg_neg1 T ⟨hT, le_rfl⟩
    have hmul : (nu - gamma * b) * ∫ s in (0 : ℝ)..T, A_1 s ≤ b := by linarith
    exact (le_div_iff₀ hd_pos).mpr (by linarith)

/-- Elementary nonnegativity identity `(x - y) * (x^4 - y^4) >= 0` for `x, y >= 0` (used to prove
`A_0 * A_3 <= A_{-1} * A_4` for `A_2` persistence with zero Holder or `rpow` machinery). -/
theorem elementary_quartic_chebyshev_pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ (x - y) * (x ^ 4 - y ^ 4) := by
  have hfac : (x - y) * (x ^ 4 - y ^ 4) =
      (x - y) ^ 2 * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) := by ring
  rw [hfac]
  positivity

/-- Elementary `A_2` persistence interpolation inequality: for any finite family of nonnegative
amplitudes `u_k >= 0` and positive frequencies `q_k > 0`, `A_0 * A_3 <= A_{-1} * A_4`. -/
theorem a2_persistence_a0_a3_le_aneg1_a4 {ι : Type*} (s : Finset ι)
    (q u : ι → ℝ) (hq : ∀ i ∈ s, 0 < q i) (hu : ∀ i ∈ s, 0 ≤ u i) :
    (∑ i ∈ s, u i) * (∑ j ∈ s, (q j) ^ 3 * u j) ≤
      (∑ i ∈ s, (q i)⁻¹ * u i) * (∑ j ∈ s, (q j) ^ 4 * u j) := by
  -- Double the difference and symmetrize `(i, j)` pairs:
  -- `2 * (RHS - LHS) = sum_{i, j} (u_i * u_j / (q_i * q_j)) * (q_i - q_j) * (q_i^4 - q_j^4) >= 0`
  suffices hdiff : 0 ≤ 2 * ((∑ i ∈ s, (q i)⁻¹ * u i) * (∑ j ∈ s, (q j) ^ 4 * u j) -
      (∑ i ∈ s, u i) * (∑ j ∈ s, (q j) ^ 3 * u j)) by linarith
  have hsum_id :
      2 * ((∑ i ∈ s, (q i)⁻¹ * u i) * (∑ j ∈ s, (q j) ^ 4 * u j) -
        (∑ i ∈ s, u i) * (∑ j ∈ s, (q j) ^ 3 * u j)) =
      ∑ i ∈ s, ∑ j ∈ s,
        (u i * u j) / (q i * q j) * ((q i - q j) * ((q i) ^ 4 - (q j) ^ 4)) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
    have hswap1 :
        ∑ i ∈ s, ∑ j ∈ s, (q i)⁻¹ * u i * ((q j) ^ 4 * u j) =
        ∑ i ∈ s, ∑ j ∈ s, (q j)⁻¹ * u j * ((q i) ^ 4 * u i) := by
      rw [Finset.sum_comm]
    have hswap2 :
        ∑ i ∈ s, ∑ j ∈ s, u i * ((q j) ^ 3 * u j) =
        ∑ i ∈ s, ∑ j ∈ s, u j * ((q i) ^ 3 * u i) := by
      rw [Finset.sum_comm]
    have h2 :
        2 * ((∑ i ∈ s, ∑ j ∈ s, (q i)⁻¹ * u i * ((q j) ^ 4 * u j)) -
          (∑ i ∈ s, ∑ j ∈ s, u i * ((q j) ^ 3 * u j))) =
        (∑ i ∈ s, ∑ j ∈ s, (q i)⁻¹ * u i * ((q j) ^ 4 * u j)) +
          (∑ i ∈ s, ∑ j ∈ s, (q j)⁻¹ * u j * ((q i) ^ 4 * u i)) -
          ((∑ i ∈ s, ∑ j ∈ s, u i * ((q j) ^ 3 * u j)) +
            (∑ i ∈ s, ∑ j ∈ s, u j * ((q i) ^ 3 * u i))) := by
      linarith [hswap1, hswap2]
    rw [h2]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hqi : q i ≠ 0 := ne_of_gt (hq i hi)
    have hqj : q j ≠ 0 := ne_of_gt (hq j hj)
    field_simp [hqi, hqj]
    ring
  rw [hsum_id]
  refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
  have h1 : 0 ≤ (u i * u j) / (q i * q j) := by
    have := hq i hi; have := hq j hj; have := hu i hi; have := hu j hj
    positivity
  have h2 := elementary_quartic_chebyshev_pair (le_of_lt (hq i hi)) (le_of_lt (hq j hj))
  exact mul_nonneg h1 h2

/-! ## H4: Explicit Fourier Pressure Sign & Banach-Valued `A_0` Integral Time-Differentiability -/

/-- Complex dot product `sum_i (k_i : C) * g_i` for a real wavevector `k : Fin 3 -> R`. -/
def kDotC (k : Fin 3 → ℝ) (g : Fin 3 → ℂ) : ℂ :=
  ∑ i : Fin 3, (k i : ℂ) * g i

/-- Squared Euclidean norm `|k|^2` of a real wavevector `k : Fin 3 -> R`. -/
def kNormSq (k : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (k i) ^ 2

/-- Leray projection `P_k(g) = g - ((k . g) / |k|^2) * k` on mode `k != 0`. -/
noncomputable def lerayProj (k : Fin 3 → ℝ) (g : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => g i - (kDotC k g / (kNormSq k : ℂ)) * (k i : ℂ)

/-- Explicit Fourier pressure mode `p_k = I * (k . g_k) / (2 * pi * |k|^2)`. -/
noncomputable def fourierPressureMode (k : Fin 3 → ℝ) (g : Fin 3 → ℂ) : ℂ :=
  Complex.I * kDotC k g / ((2 * Real.pi * kNormSq k : ℝ) : ℂ)

/-- Exact Leray-pressure identity, divergence-free property, and `q_k * |p_k| <= |g_k|` bound
for any nonzero wavevector `k` (`q_k = 2 * pi * sqrt(|k|^2)`). -/
theorem fourier_pressure_leray_identity {k : Fin 3 → ℝ} (hk : 0 < kNormSq k) (g : Fin 3 → ℂ) :
    (∀ i : Fin 3,
      g i + ((2 * Real.pi : ℝ) : ℂ) * Complex.I * fourierPressureMode k g * (k i : ℂ) =
        lerayProj k g i) ∧
      kDotC k (lerayProj k g) = 0 ∧
      2 * Real.pi * Real.sqrt (kNormSq k) * ‖fourierPressureMode k g‖ ≤ cvecNorm g := by
  have hk_ne : (kNormSq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hk)
  have hpi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold fourierPressureMode lerayProj
    push_cast
    field_simp [hk_ne, hpi_ne]
    rw [Complex.I_sq]
    ring
  · unfold lerayProj
    unfold kDotC
    simp only [Fin.sum_univ_three, mul_sub]
    have hkn : (kNormSq k : ℂ) = (k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2 := by
      unfold kNormSq
      simp only [Fin.sum_univ_three]
      push_cast; ring
    field_simp [hk_ne]
    rw [hkn]
    ring
  · have hnorm_p : ‖fourierPressureMode k g‖ =
        ‖kDotC k g‖ / (2 * Real.pi * kNormSq k) := by
      unfold fourierPressureMode
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hcs_sq : ‖kDotC k g‖ ^ 2 ≤ kNormSq k * cvecNormSq g := by
      rw [← Complex.normSq_eq_norm_sq]
      unfold kDotC kNormSq cvecNormSq
      simp only [Fin.sum_univ_three, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, add_zero]
      nlinarith [
        sq_nonneg (k 0 * (g 1).re - k 1 * (g 0).re),
        sq_nonneg (k 0 * (g 1).im - k 1 * (g 0).im),
        sq_nonneg (k 0 * (g 2).re - k 2 * (g 0).re),
        sq_nonneg (k 0 * (g 2).im - k 2 * (g 0).im),
        sq_nonneg (k 1 * (g 2).re - k 2 * (g 1).re),
        sq_nonneg (k 1 * (g 2).im - k 2 * (g 1).im)]
    have hcs : ‖kDotC k g‖ ≤ Real.sqrt (kNormSq k) * cvecNorm g := by
      have hsq : (Real.sqrt (kNormSq k) * cvecNorm g) ^ 2 = kNormSq k * cvecNormSq g := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hk), cvecNorm, Real.sq_sqrt (cvecNormSq_nonneg g)]
      have hnn : 0 ≤ Real.sqrt (kNormSq k) * cvecNorm g :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg (‖kDotC k g‖ - Real.sqrt (kNormSq k) * cvecNorm g), norm_nonneg (kDotC k g)]
    rw [hnorm_p]
    have hsqrt_pos : 0 < Real.sqrt (kNormSq k) := Real.sqrt_pos.mpr hk
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have hsimp : 2 * Real.pi * Real.sqrt (kNormSq k) *
        (‖kDotC k g‖ / (2 * Real.pi * kNormSq k)) =
        ‖kDotC k g‖ / Real.sqrt (kNormSq k) := by
      have hsq : Real.sqrt (kNormSq k) * Real.sqrt (kNormSq k) = kNormSq k :=
        Real.mul_self_sqrt (le_of_lt hk)
      have hne_s : Real.sqrt (kNormSq k) ≠ 0 := ne_of_gt hsqrt_pos
      have hne_k : kNormSq k ≠ 0 := ne_of_gt hk
      field_simp [ne_of_gt hpi_pos, hne_s, hne_k]
      rw [Real.sq_sqrt (le_of_lt hk)]
      ring
    rw [hsimp, div_le_iff₀ hsqrt_pos]
    linarith

/-- Explicit 2-mode solenoidal pressure witness with `A = 3/2, B = 5/3`:
`u_1 = (0, A, 0)` on `e_1 = (1, 0, 0)` and `u_2 = (B, 0, 0)` on `e_2 = (0, 1, 0)` produce
exact convective mode `g_{e1+e2} = 2 * pi * I * (A * B, A * B, 0)` and exact negative-signed
pressure mode `p_{e1+e2} = -(A * B) = -5/2`, matching `-(1 / |k|^2) * 2 * (k . u_1)(k . u_2)`. -/
theorem two_mode_pressure_exact_witness :
    let A : ℝ := 3 / 2
    let B : ℝ := 5 / 3
    let e1 : Fin 3 → ℝ := ![1, 0, 0]
    let e2 : Fin 3 → ℝ := ![0, 1, 0]
    let k : Fin 3 → ℝ := ![1, 1, 0]
    let u1 : Fin 3 → ℂ := ![0, (A : ℂ), 0]
    let u2 : Fin 3 → ℂ := ![(B : ℂ), 0, 0]
    let g : Fin 3 → ℂ := fun i =>
      ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (kDotC e2 u1 * u2 i + kDotC e1 u2 * u1 i)
    kDotC e1 u1 = 0 ∧
      kDotC e2 u2 = 0 ∧
      kNormSq k = 2 ∧
      fourierPressureMode k g = -((A * B : ℝ) : ℂ) ∧
      -((A * B : ℝ) : ℂ) = -((5 / 2 : ℝ) : ℂ) := by
  intro A B e1 e2 k u1 u2 g
  have h1 : kDotC e1 u1 = 0 := by simp [kDotC, e1, u1, Fin.sum_univ_three]
  have h2 : kDotC e2 u2 = 0 := by simp [kDotC, e2, u2, Fin.sum_univ_three]
  have hkn : kNormSq k = 2 := by
    simp [kNormSq, k, Fin.sum_univ_three]
    norm_num
  have hp : fourierPressureMode k g = -((A * B : ℝ) : ℂ) := by
    unfold fourierPressureMode
    rw [hkn]
    have hdot : kDotC k g = ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (2 * ((A * B : ℝ) : ℂ)) := by
      simp [kDotC, g, k, e1, e2, u1, u2, Fin.sum_univ_three]
      ring
    rw [hdot]
    have hpi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
    push_cast
    field_simp [hpi_ne]
    rw [Complex.I_sq]
    ring
  have hval : -((A * B : ℝ) : ℂ) = -((5 / 2 : ℝ) : ℂ) := by
    norm_num [A, B]
  exact ⟨h1, h2, hkn, hp, hval⟩

/-- Banach-valued integral identity gives `HasDerivWithinAt` at ALL points of `[a, b]`
(both interior AND endpoints `a, b`) without needing open-set `hasDerivAt_tsum_of_isPreconnected`. -/
theorem banach_integral_identity_hasDerivWithinAt_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u R : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hR : ContinuousOn R (Set.Icc a b))
    (hu : ∀ t ∈ Set.Icc a b, u t = u a + ∫ s in a..t, R s) :
    ∀ t ∈ Set.Icc a b, HasDerivWithinAt u (R t) (Set.Icc a b) t := by
  intro t ht
  -- Extend `R` continuously to all of `ℝ` by clamping to `[a, b]`
  let clamp : ℝ → ℝ := fun s => max a (min b s)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Set.Icc a b := by
    intro s
    constructor
    · exact le_max_left _ _
    · exact max_le hab (min_le_left _ _)
  have hclamp_id : ∀ s ∈ Set.Icc a b, clamp s = s := by
    intro s hs
    dsimp only [clamp]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  let Rext : ℝ → E := fun s => R (clamp s)
  have hRext_cont : Continuous Rext :=
    hR.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  have hderiv_ext : HasDerivAt (fun x => ∫ s in a..x, Rext s) (Rext t) t :=
    intervalIntegral.integral_hasDerivAt_right (hRext_cont.intervalIntegrable a t)
      (hRext_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
      hRext_cont.continuousAt
  have hderiv_within : HasDerivWithinAt (fun x => u a + ∫ s in a..x, Rext s) (R t) (Set.Icc a b) t := by
    have h1 := ((hasDerivAt_const t (u a)).fun_add hderiv_ext).hasDerivWithinAt (s := Set.Icc a b)
    have hRt : Rext t = R t := by dsimp only [Rext]; rw [hclamp_id t ht]
    simpa [hRt] using h1
  have hcongr : Set.EqOn u (fun x => u a + ∫ s in a..x, Rext s) (Set.Icc a b) := by
    intro x hx
    rw [hu x hx]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hx.1] at hs
    dsimp only [Rext]
    rw [hclamp_id s ⟨hs.1, le_trans hs.2 hx.2⟩]
  exact hderiv_within.congr hcongr (hcongr ht)

/-- Seamless `C^1` knot gluing: if `u` satisfies the Banach-valued integral identity on two
adjacent slabs `[t0, t1]` and `[t1, t2]` with matching continuous integrands `R1 t1 = R2 t1`,
then `u` has a full two-sided `HasDerivAt u (R1 t1) t1` at the interior knot `t1`. -/
theorem banach_slab_knot_gluing_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u R1 R2 : ℝ → E} {t0 t1 t2 : ℝ} (h01 : t0 < t1) (h12 : t1 < t2)
    (hR1 : ContinuousOn R1 (Set.Icc t0 t1))
    (hR2 : ContinuousOn R2 (Set.Icc t1 t2))
    (hmatch : R1 t1 = R2 t1)
    (hu1 : ∀ t ∈ Set.Icc t0 t1, u t = u t0 + ∫ s in t0..t, R1 s)
    (hu2 : ∀ t ∈ Set.Icc t1 t2, u t = u t1 + ∫ s in t1..t, R2 s) :
    HasDerivAt u (R1 t1) t1 := by
  have hL : HasDerivWithinAt u (R1 t1) (Set.Icc t0 t1) t1 :=
    banach_integral_identity_hasDerivWithinAt_Icc (le_of_lt h01) hR1 hu1 t1 ⟨le_of_lt h01, le_rfl⟩
  have hR : HasDerivWithinAt u (R1 t1) (Set.Icc t1 t2) t1 := by
    rw [hmatch]
    exact banach_integral_identity_hasDerivWithinAt_Icc (le_of_lt h12) hR2 hu2 t1
      ⟨le_rfl, le_of_lt h12⟩
  have hunion : HasDerivWithinAt u (R1 t1) (Set.Icc t0 t1 ∪ Set.Icc t1 t2) t1 :=
    hL.union hR
  have hmem : Set.Icc t0 t1 ∪ Set.Icc t1 t2 ∈ nhds t1 := by
    rw [Set.Icc_union_Icc_eq_Icc (le_of_lt h01) (le_of_lt h12)]
    exact Icc_mem_nhds h01 h12
  exact hunion.hasDerivAt hmem

/-! ## H5: Low-High Block Coupling & Analytic Chebyshev Obstructions vs. Weighted Contraction -/

/-- Exact high-high-to-low quadratic triad witness: for cutoff `M = 16`, high modes
`h = (17, 0, 0)` and `m = (-17, 1, 0)` sum to low mode `k = (0, 1, 0)`, both `v_h = (0, 1, 0)`
and `v_m = (1, 17, 0)` are divergence-free (`h . v_h = 0`, `m . v_m = 0`), yet the Leray-projected
convective interaction `P_k((k . v_h) * v_m + (k . v_m) * v_h)` equals `(1, 0, 0) != 0`. -/
theorem high_high_to_low_triad_nonzero :
    let h : Fin 3 → ℝ := ![17, 0, 0]
    let m : Fin 3 → ℝ := ![-17, 1, 0]
    let k : Fin 3 → ℝ := ![0, 1, 0]
    let vh : Fin 3 → ℂ := ![0, 1, 0]
    let vm : Fin 3 → ℂ := ![1, 17, 0]
    let conv : Fin 3 → ℂ := fun i => kDotC k vh * vm i + kDotC k vm * vh i
    (∀ i, h i + m i = k i) ∧
      kDotC h vh = 0 ∧
      kDotC m vm = 0 ∧
      lerayProj k conv = ![1, 0, 0] ∧
      lerayProj k conv 0 ≠ 0 := by
  intro h m k vh vm conv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [h, m, k]
  · simp [kDotC, h, vh, Fin.sum_univ_three]
  · simp [kDotC, m, vm, Fin.sum_univ_three]
  · ext i
    fin_cases i <;>
      simp [lerayProj, conv, kDotC, kNormSq, k, vh, vm, Fin.sum_univ_three]
  · simp [lerayProj, conv, kDotC, kNormSq, k, vh, vm, Fin.sum_univ_three]

/-- Refutation of uniform analytic Chebyshev temporal weights on infinite-mode incoming balls:
for any ellipse parameter `eta > 1` (`a_eta = (eta + eta^(-1)) / 2 > 1`), fixed `h > 0`, and
threshold `M`, there exists `lam > 0` such that `exp(-lam * h * (-a_eta + 1) / 2) > M`. -/
theorem chebyshev_analytic_weight_blowup {eta h : ℝ} (heta : 1 < eta) (hh : 0 < h) (M : ℝ) :
    let a_eta : ℝ := (eta + eta⁻¹) / 2
    1 < a_eta ∧
      ∃ lam : ℝ, 0 < lam ∧ M < Real.exp (-(lam * h * (-a_eta + 1) / 2)) := by
  intro a_eta
  have heta_pos : 0 < eta := by linarith
  have ha_gt : 1 < a_eta := by
    dsimp only [a_eta]
    have hsq : 0 < (eta - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have h1 : 2 < eta + eta⁻¹ := by
      have := mul_lt_mul_of_pos_right (show 0 < (eta - 1) ^ 2 by exact hsq)
        (inv_pos.mpr heta_pos)
      have hrew : (eta - 1) ^ 2 * eta⁻¹ = eta + eta⁻¹ - 2 := by
        field_simp [ne_of_gt heta_pos]; ring
      linarith
    linarith
  refine ⟨ha_gt, ?_⟩
  let rate : ℝ := h * (a_eta - 1) / 2
  have hrate : 0 < rate := by
    have : 0 < a_eta - 1 := by linarith
    positivity
  let lam : ℝ := (max M 0 + 1) / rate
  have hlam : 0 < lam := by positivity
  refine ⟨lam, hlam, ?_⟩
  have harg : -(lam * h * (-a_eta + 1) / 2) = max M 0 + 1 := by
    dsimp only [lam, rate]
    have ha1_ne : a_eta - 1 ≠ 0 := ne_of_gt (sub_pos.mpr ha_gt)
    have hh_ne : h ≠ 0 := ne_of_gt hh
    field_simp [ne_of_gt hrate, ha1_ne, hh_ne]
    ring
  rw [harg]
  have h1 : max M 0 + 1 < Real.exp (max M 0 + 1) := by
    have := Real.add_one_lt_exp (ne_of_gt (by positivity : (0 : ℝ) < max M 0 + 1))
    linarith
  have h2 : M ≤ max M 0 := le_max_left M 0
  linarith

/-- Positive-weight 2-block contraction certificate: if a nonnegative 2x2 operator matrix `K`
satisfies `(K d)_1 < d_1` and `(K d)_2 < d_2` for positive weights `d_1, d_2 > 0`, then
`theta = max((K d)_1 / d_1, (K d)_2 / d_2) < 1` and `K` strictly contracts the weighted
`l_infty` norm `max(|x_1|/d_1, |x_2|/d_2)`. -/
theorem block2_weighted_contraction_implies_spectral_bound
    {k11 k12 k21 k22 d1 d2 x1 x2 : ℝ}
    (hk11 : 0 ≤ k11) (hk12 : 0 ≤ k12) (hk21 : 0 ≤ k21) (hk22 : 0 ≤ k22)
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hrow1 : k11 * d1 + k12 * d2 < d1)
    (hrow2 : k21 * d1 + k22 * d2 < d2) :
    let theta := max ((k11 * d1 + k12 * d2) / d1) ((k21 * d1 + k22 * d2) / d2)
    let wnorm := fun (y1 y2 : ℝ) => max (|y1| / d1) (|y2| / d2)
    theta < 1 ∧
      wnorm (k11 * x1 + k12 * x2) (k21 * x1 + k22 * x2) ≤ theta * wnorm x1 x2 := by
  intro theta wnorm
  have hth1 : (k11 * d1 + k12 * d2) / d1 < 1 := (div_lt_one hd1).mpr hrow1
  have hth2 : (k21 * d1 + k22 * d2) / d2 < 1 := (div_lt_one hd2).mpr hrow2
  refine ⟨max_lt hth1 hth2, ?_⟩
  have hx1 : |x1| ≤ wnorm x1 x2 * d1 := by
    have : |x1| / d1 ≤ wnorm x1 x2 := le_max_left _ _
    exact (div_le_iff₀ hd1).mp this
  have hx2 : |x2| ≤ wnorm x1 x2 * d2 := by
    have : |x2| / d2 ≤ wnorm x1 x2 := le_max_right _ _
    exact (div_le_iff₀ hd2).mp this
  have hwn_nn : 0 ≤ wnorm x1 x2 := le_trans (by positivity) (le_max_left _ _)
  apply max_le
  · rw [div_le_iff₀ hd1]
    have htri : |k11 * x1 + k12 * x2| ≤ k11 * |x1| + k12 * |x2| := by
      calc |k11 * x1 + k12 * x2| ≤ |k11 * x1| + |k12 * x2| := abs_add_le _ _
        _ = k11 * |x1| + k12 * |x2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hk11, abs_of_nonneg hk12]
    have hbd : k11 * |x1| + k12 * |x2| ≤ (k11 * d1 + k12 * d2) * wnorm x1 x2 := by
      nlinarith
    have hth_ge : (k11 * d1 + k12 * d2) / d1 ≤ theta := le_max_left _ _
    have hmul : k11 * d1 + k12 * d2 ≤ theta * d1 := (div_le_iff₀ hd1).mp hth_ge
    nlinarith
  · rw [div_le_iff₀ hd2]
    have htri : |k21 * x1 + k22 * x2| ≤ k21 * |x1| + k22 * |x2| := by
      calc |k21 * x1 + k22 * x2| ≤ |k21 * x1| + |k22 * x2| := abs_add_le _ _
        _ = k21 * |x1| + k22 * |x2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hk21, abs_of_nonneg hk22]
    have hbd : k21 * |x1| + k22 * |x2| ≤ (k21 * d1 + k22 * d2) * wnorm x1 x2 := by
      nlinarith
    have hth_ge : (k21 * d1 + k22 * d2) / d2 ≤ theta := le_max_right _ _
    have hmul : k21 * d1 + k22 * d2 ≤ theta * d2 := (div_le_iff₀ hd2).mp hth_ge
    nlinarith

end Navier.MildToClassicalBridgeHypotheses
