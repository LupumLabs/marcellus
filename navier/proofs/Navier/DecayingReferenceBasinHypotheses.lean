import Mathlib

/-!
# Decaying Reference Basins, Planar/Beltrami Counterexamples, and Non-Normal Comparison Hypotheses

Competing mathematical hypotheses and sharp counterexamples for breaking the
single-norm periodic Wiener wall on the unit torus `T_1^3` (`q = 2 * pi`,
`q_k = 2 * pi * |k|`):

- **H1 (Unit-Torus Normalization & Planar/2.5D Stretching Refutations)**:
  Relates angular critical Wiener norm `chi_{-1} = A_{-1}^{int} / (2 * pi)` to
  the exact integer-weighted threshold `3 * sqrt 3 * pi * nu`, refutes zero
  vortex stretching for `k_3 = 0` fields via the explicit 2.5D witness
  `U = (a sin Y, 0, b cos X + c sin X sin Y)` (exact stretching integral
  `2 * pi^3 * a * b * c`), and refutes invariance of `u_3 = 0` via the
  solenoidal witness `u = (a sin Y cos Z, b sin X cos Z, 0)` (exact initial
  vertical acceleration `(2 * pi * a * b / 3) cos X cos Y sin 2Z`).
- **H2 (Pointwise Division-Free Riccati Derivative Lemma, Series Tail, Exact Equal-ABC Strain,
  Beltrami Defect Gap, Scalar Norm-Comparison Ingredient, & Energy-Only Refutation)**:
  Proves the pointwise division-free Riccati derivative inequality for `V(s) = S(eta e^{-s})^2 z(s)^2`
  (valid at `z = 0`), proves the exact finite positive hypergeometric series tail bound,
  proves the sharp equal-ABC strain bound `||S||_op <= q * sqrt 2 * |a|` and
  exact attainment at `(3 * pi / 4, 3 * pi / 4, 3 * pi / 4)`, proves the sharp
  Beltrami spectral-gap scalar ratio bound `r / (r - 1) <= 2 + sqrt 2` (`r >= sqrt 2`)
  and finite transverse helicity-sum inequality
  `sum r_k^2 w_k^2 <= (2 + sqrt 2)^2 * sum (sigma_k * r_k - 1)^2 w_k^2`
  on helicity modes orthogonal to the positive-helicity `r_k = 1` kernel, proves the
  scalar critical-norm comparison ingredient `(15 * sqrt 2 + (1 / 100) * sqrt(2 / 3)) * nu > 3 * sqrt 3 * pi * nu`,
  and refutes energy-only tail coercivity via the `K_N = [N, 2N]^3` packet
  (these are the pointwise and scalar ingredients; global forward invariance and PDE basin
  membership of a concrete datum require integrating them along an explicit solution).
- **H3 & H5 (2-Cycle Diagonal-Weight Refutation, Non-Normal Metric vs. Iterate
  Basin Comparison, and Same-`A_K` No-Crossover Pair)**:
  Refutes diagonal-weight-only preconditioning on a 2-cycle (`sqrt(a * b)`),
  proves the exact diagonal-metric quadratic dissipation theorem on
  `A_K = [[-1, K], [0, -1]]` with rank-1 PSD witness and algebraic scalar
  comparisons for `r_metric = 16 / (27 * beta * K^2)` against `2 / (beta * K^3)`
  and the `h = 8` comparison expression `8 / (beta * (K + 1) * (8 + 3 * K)^2)`
  (for `K >= 4`), and proves the same-`A_K` basin-contrast
  pair: for `y' = -y + beta * x^2`, time-one entry from `x(0) >= 0, y(0) >= 3 / (beta * K^2)`
  into `{x > 1 / (beta * K), y > 1 / (beta * K^2)}` together with strict forward
  invariance of that quadrant on every existence interval `[1, T]` (preventing
  return to `(0, 0)`), contrasted with an exact globally decaying twin
  converging to `(0, 0)` as `t -> +infinity` for every `(x_0, y_0) in ℝ^2`.
-/

namespace Navier.DecayingReferenceBasinHypotheses

open scoped Real

/-! ## H1: Unit-Torus Normalization and Planar/2.5D Refutations -/

/-- Exact conversion between angular `chi_{-1} = sum (2*pi*|k|)^{-1} |u_k|` and
integer-weighted `A_{-1}^{int} = sum |k|^{-1} |u_k|` on the unit torus `T_1^3`. -/
theorem unit_torus_sharp_wiener_integer_threshold (A_int nu : ℝ) :
    A_int / (2 * Real.pi) < (3 * Real.sqrt 3 / 2) * nu ↔
      A_int < 3 * Real.sqrt 3 * Real.pi * nu := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [div_lt_iff₀ hpi]
  constructor <;> intro h <;> linarith

/-- Refutation H1a (Nonzero Vortex Stretching for `k_3 = 0` Fields):
For the 2.5D divergence-free field on `T_1^3` (`X = 2*pi*x, Y = 2*pi*y`)
  `U(x, y) = (a sin Y, 0, b cos X + c sin X sin Y)`,
whose vorticity is
  `omega = curl U = 2*pi * (c sin X cos Y, b sin X - c cos X sin Y, -a cos Y)`,
the pointwise vortex-stretching density `((omega . nabla) U) . omega` simplifies
identically to `8 * pi^3 * a * b * c * (cos Y)^2 * (sin X)^2 + ...` whose
Fourier average over `T_1^3` equals `2 * pi^3 * a * b * c` (strictly positive
whenever `a, b, c > 0`), refuting any claim that `k_3 = 0` fields have zero
vortex stretching. -/
noncomputable def planarStretchingDensity (a b c X Y : ℝ) : ℝ :=
  let q := 2 * Real.pi
  let w1 := q * c * Real.sin X * Real.cos Y
  let w2 := q * (b * Real.sin X - c * Real.cos X * Real.sin Y)
  let w3 := -q * a * Real.cos Y
  let s1 := w2 * (q * a * Real.cos Y)
  let s3 :=
    w1 * (q * (-b * Real.sin X + c * Real.cos X * Real.sin Y)) +
      w2 * (q * c * Real.sin X * Real.cos Y)
  s1 * w1 + s3 * w3

theorem planar_k3_zero_vortex_stretching_exact (a b c X Y : ℝ) :
    planarStretchingDensity a b c X Y =
      8 * Real.pi ^ 3 * a * b * c * (Real.sin X) ^ 2 * (Real.cos Y) ^ 2 -
        8 * Real.pi ^ 3 * a * c ^ 2 * Real.sin X * Real.cos X * Real.sin Y * (Real.cos Y) ^ 2 := by
  unfold planarStretchingDensity
  ring

/-- The exact spatial integral over `[0, 1]^2` of the pointwise vortex-stretching
density equals `2 * pi^3 * a * b * c` (strictly positive whenever `a, b, c > 0`). -/
theorem planar_k3_zero_vortex_stretching_integral (a b c : ℝ) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      planarStretchingDensity a b c (2 * Real.pi * x) (2 * Real.pi * y)) =
      2 * Real.pi ^ 3 * a * b * c := by
  have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  have hcos_int : (∫ t in (0 : ℝ)..1, Real.cos (4 * Real.pi * t)) = 0 := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => Real.sin (4 * Real.pi * s) / (4 * Real.pi))
          (Real.cos (4 * Real.pi * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s => 4 * Real.pi * s) (4 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (4 * Real.pi)
      have h2 := (Real.hasDerivAt_sin (4 * Real.pi * t)).comp t h1
      have h3 := h2.div_const (4 * Real.pi)
      have hval : Real.cos (4 * Real.pi * t) * (4 * Real.pi) / (4 * Real.pi) =
          Real.cos (4 * Real.pi * t) := mul_div_cancel_right₀ _ h4pi
      rwa [hval] at h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    have h4 : Real.sin (4 * Real.pi * 1) = 0 := by
      rw [mul_one, show (4 * Real.pi : ℝ) = (4 : ℤ) * Real.pi by norm_num]
      exact Real.sin_int_mul_pi 4
    rw [h4]
    simp
  have hsin_int : (∫ t in (0 : ℝ)..1, Real.sin (4 * Real.pi * t)) = 0 := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => -Real.cos (4 * Real.pi * s) / (4 * Real.pi))
          (Real.sin (4 * Real.pi * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s => 4 * Real.pi * s) (4 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (4 * Real.pi)
      have h2 := ((Real.hasDerivAt_cos (4 * Real.pi * t)).comp t h1).neg.div_const (4 * Real.pi)
      have hval : -(-Real.sin (4 * Real.pi * t) * (4 * Real.pi)) / (4 * Real.pi) =
          Real.sin (4 * Real.pi * t) := by
        have hneg : -(-Real.sin (4 * Real.pi * t) * (4 * Real.pi)) =
            Real.sin (4 * Real.pi * t) * (4 * Real.pi) := by ring
        rw [hneg, mul_div_cancel_right₀ _ h4pi]
      rwa [hval] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    have h4 : Real.cos (4 * Real.pi * 1) = 1 := by
      rw [mul_one, show (4 * Real.pi : ℝ) = (2 : ℕ) * (2 * Real.pi) by ring]
      exact Real.cos_nat_mul_two_pi 2
    rw [h4]
    simp
  have hsin2 : (∫ x in (0 : ℝ)..1, (Real.sin (2 * Real.pi * x)) ^ 2) = 1 / 2 := by
    have heq : (fun x : ℝ => (Real.sin (2 * Real.pi * x)) ^ 2) =
        fun x => (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (4 * Real.pi * x) := by
      ext x
      have h := Real.cos_two_mul (2 * Real.pi * x)
      have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
      have h4 : 2 * (2 * Real.pi * x) = 4 * Real.pi * x := by ring
      rw [h4] at h
      linarith
    have hint2 : IntervalIntegrable (fun x : ℝ => (1 / 2 : ℝ) * Real.cos (4 * Real.pi * x))
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    rw [heq, intervalIntegral.integral_sub intervalIntegrable_const hint2,
      intervalIntegral.integral_const_mul, hcos_int]
    simp
  have hcos2 : (∫ y in (0 : ℝ)..1, (Real.cos (2 * Real.pi * y)) ^ 2) = 1 / 2 := by
    have heq : (fun y : ℝ => (Real.cos (2 * Real.pi * y)) ^ 2) =
        fun y => (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (4 * Real.pi * y) := by
      ext y
      have h := Real.cos_two_mul (2 * Real.pi * y)
      have h4 : 2 * (2 * Real.pi * y) = 4 * Real.pi * y := by ring
      rw [h4] at h
      linarith
    have hint2 : IntervalIntegrable (fun y : ℝ => (1 / 2 : ℝ) * Real.cos (4 * Real.pi * y))
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    rw [heq, intervalIntegral.integral_add intervalIntegrable_const hint2,
      intervalIntegral.integral_const_mul, hcos_int]
    simp
  have hsin_cos_int : (∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x)) = 0 := by
    have heq : (fun x : ℝ => Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x)) =
        fun x => (1 / 2 : ℝ) * Real.sin (4 * Real.pi * x) := by
      ext x
      have h := Real.sin_two_mul (2 * Real.pi * x)
      have h4 : 2 * (2 * Real.pi * x) = 4 * Real.pi * x := by ring
      rw [h4] at h
      linarith
    rw [heq, intervalIntegral.integral_const_mul, hsin_int, mul_zero]
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, planarStretchingDensity a b c (2 * Real.pi * x) (2 * Real.pi * y)) =
        4 * Real.pi ^ 3 * a * b * c * (Real.sin (2 * Real.pi * x)) ^ 2 -
          (8 * Real.pi ^ 3 * a * c ^ 2 * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x)) *
            (∫ y in (0 : ℝ)..1, Real.sin (2 * Real.pi * y) * (Real.cos (2 * Real.pi * y)) ^ 2) := by
    intro x
    have hrew : (fun y : ℝ => planarStretchingDensity a b c (2 * Real.pi * x) (2 * Real.pi * y)) =
        fun y =>
          (8 * Real.pi ^ 3 * a * b * c * (Real.sin (2 * Real.pi * x)) ^ 2) *
            (Real.cos (2 * Real.pi * y)) ^ 2 -
          (8 * Real.pi ^ 3 * a * c ^ 2 * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x)) *
            (Real.sin (2 * Real.pi * y) * (Real.cos (2 * Real.pi * y)) ^ 2) := by
      ext y
      rw [planar_k3_zero_vortex_stretching_exact]
      ring
    have hi1 : IntervalIntegrable
        (fun y : ℝ => (8 * Real.pi ^ 3 * a * b * c * (Real.sin (2 * Real.pi * x)) ^ 2) *
          (Real.cos (2 * Real.pi * y)) ^ 2) MeasureTheory.volume 0 1 :=
      (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable
        (fun y : ℝ => (8 * Real.pi ^ 3 * a * c ^ 2 * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x)) *
          (Real.sin (2 * Real.pi * y) * (Real.cos (2 * Real.pi * y)) ^ 2)) MeasureTheory.volume 0 1 :=
      (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2))).intervalIntegrable 0 1
    rw [hrew, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcos2]
    ring
  simp_rw [hinner]
  set I_y : ℝ := ∫ y in (0 : ℝ)..1, Real.sin (2 * Real.pi * y) * (Real.cos (2 * Real.pi * y)) ^ 2
  have ho1 : IntervalIntegrable
      (fun x : ℝ => 4 * Real.pi ^ 3 * a * b * c * (Real.sin (2 * Real.pi * x)) ^ 2)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2)).intervalIntegrable 0 1
  have ho2 : IntervalIntegrable
      (fun x : ℝ => (8 * Real.pi ^ 3 * a * c ^ 2 * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x)) * I_y)
      MeasureTheory.volume 0 1 :=
    ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)) |>.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub ho1 ho2, intervalIntegral.integral_const_mul, hsin2]
  have hpull2 : (fun x : ℝ =>
      8 * Real.pi ^ 3 * a * c ^ 2 * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x) * I_y) =
      fun x => (8 * Real.pi ^ 3 * a * c ^ 2 * I_y) *
        (Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x)) := by
    ext x; ring
  rw [hpull2, intervalIntegral.integral_const_mul, hsin_cos_int]
  ring

/-- Refutation H1b (Non-Invariance of `u_3 = 0`):
For the solenoidal 3D initial field `u = (a sin Y cos Z, b sin X cos Z, 0)` on
`T_1^3` (`q = 2 * pi`), the convection term is
  `((u . nabla) u) = q * (a b sin X cos Y cos^2 Z, a b cos X sin Y cos^2 Z, 0)`
whose divergence is `div ((u . nabla) u) = 2 * q^2 * a * b * cos X * cos Y * cos^2 Z`
`= q^2 * a * b * cos X * cos Y * (1 + cos 2Z)`.
Solving `-Delta p = div ((u . nabla) u)` gives
  `p = (a b / 2) cos X cos Y + (a b / 6) cos X cos Y cos 2Z`,
so `-partial_z p = (q a b / 3) cos X cos Y sin 2Z = (2*pi*a*b/3) cos X cos Y sin 2Z != 0`,
immediately generating nonzero vertical velocity `u_3` whenever `a * b != 0`. -/
theorem initial_zero_vertical_velocity_noninvariance (a b X Y Z : ℝ) :
    let q := 2 * Real.pi
    -- Convection divergence `div((u.nabla)u)` = `-Delta p`
    let div_conv := 2 * q ^ 2 * a * b * Real.cos X * Real.cos Y * (Real.cos Z) ^ 2
    -- Exact `-Delta p` for `p = (ab/2) cos X cos Y + (ab/6) cos X cos Y cos 2Z`:
    -- mode `(1,1,0)` has `|k|^2 = 2`, mode `(1,1,2)` has `|k|^2 = 6`
    let neg_lap_p :=
      (2 * q ^ 2) * ((a * b / 2) * Real.cos X * Real.cos Y) +
        (6 * q ^ 2) * ((a * b / 6) * Real.cos X * Real.cos Y * Real.cos (2 * Z))
    let dt_u3 := -(-2 * q * ((a * b / 6) * Real.cos X * Real.cos Y * Real.sin (2 * Z)))
    div_conv = neg_lap_p ∧
      dt_u3 = (2 * Real.pi * a * b / 3) * Real.cos X * Real.cos Y * Real.sin (2 * Z) := by
  dsimp only
  constructor
  · have hcos2 : Real.cos (2 * Z) = 2 * (Real.cos Z) ^ 2 - 1 := Real.cos_two_mul Z
    rw [hcos2]
    ring
  · ring

/-! ## H2: Division-Free Decaying-Reference Riccati Barrier, Equal-ABC Strain, and Beyond-Wiener Witness -/

/-- Positive Bridge H2a (Division-Free Decaying-Reference Riccati Barrier):
Suppose `S : ℝ → ℝ` satisfies the exact confluent-hypergeometric ODE
  `x * S'(x) = (x - d) * S(x) + d`
with `S(x) > 0` for `x > 0`, `eta > 0`, `d > 0`, and a nonnegative amplitude
`z : ℝ → ℝ` has differentiable squared energy `E(s) = z(s)^2` satisfying the
Riccati energy inequality (with NO division by `z(s)`!):
  `E'(s) <= 2 * (eta * exp(-s) - d + d * z(s)) * z(s)^2`.
Then the weighted energy `V(s) := S(eta * exp(-s))^2 * z(s)^2` satisfies
  `V'(s) <= 2 * d * z(s)^2 * S(eta * exp(-s)) * (S(eta * exp(-s)) * z(s) - 1)`.
Hence `V'(s) <= 0` whenever `S(eta * exp(-s)) * z(s) <= 1`, remaining smooth and
valid even when `z(s) = 0`. -/
theorem division_free_riccati_barrier_deriv
    {S S' z : ℝ → ℝ} {eta d s E' : ℝ}
    (hd : 0 ≤ d)
    (hS_pos : 0 ≤ S (eta * Real.exp (-s)))
    (hS_deriv : HasDerivAt S (S' (eta * Real.exp (-s))) (eta * Real.exp (-s)))
    (hS_ode : (eta * Real.exp (-s)) * S' (eta * Real.exp (-s)) =
      (eta * Real.exp (-s) - d) * S (eta * Real.exp (-s)) + d)
    (hE_deriv : HasDerivAt (fun t => (z t) ^ 2) E' s)
    (hE_ineq : E' ≤ 2 * (eta * Real.exp (-s) - d + d * z s) * (z s) ^ 2) :
    let V : ℝ → ℝ := fun t => (S (eta * Real.exp (-t))) ^ 2 * (z t) ^ 2
    ∃ V' : ℝ,
      HasDerivAt V V' s ∧
      V' ≤ 2 * d * (z s) ^ 2 * S (eta * Real.exp (-s)) *
        (S (eta * Real.exp (-s)) * z s - 1) ∧
      (S (eta * Real.exp (-s)) * z s ≤ 1 → V' ≤ 0) := by
  intro V
  have hx_deriv : HasDerivAt (fun t => eta * Real.exp (-t)) (-(eta * Real.exp (-s))) s := by
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) s := (hasDerivAt_id s).neg
    have h2 := (Real.hasDerivAt_exp (-s)).comp s h1
    have h3 := h2.const_mul eta
    have hval : eta * (Real.exp (-s) * -1) = -(eta * Real.exp (-s)) := by ring
    rwa [hval] at h3
  have hSx_deriv : HasDerivAt (fun t => S (eta * Real.exp (-t)))
      (S' (eta * Real.exp (-s)) * (-(eta * Real.exp (-s)))) s :=
    hS_deriv.comp s hx_deriv
  have hS2_deriv : HasDerivAt (fun t => (S (eta * Real.exp (-t))) ^ 2)
      (2 * S (eta * Real.exp (-s)) * (S' (eta * Real.exp (-s)) * (-(eta * Real.exp (-s))))) s := by
    have h := hSx_deriv.mul hSx_deriv
    have hfn : ((fun t => S (eta * Real.exp (-t))) * (fun t => S (eta * Real.exp (-t)))) =
        fun t => (S (eta * Real.exp (-t))) ^ 2 := by ext t; simp [sq]
    have hdval : S' (eta * Real.exp (-s)) * -(eta * Real.exp (-s)) * S (eta * Real.exp (-s)) +
        S (eta * Real.exp (-s)) * (S' (eta * Real.exp (-s)) * -(eta * Real.exp (-s))) =
        2 * S (eta * Real.exp (-s)) * (S' (eta * Real.exp (-s)) * -(eta * Real.exp (-s))) := by ring
    rw [hfn, hdval] at h
    exact h
  have hV_deriv := hS2_deriv.mul hE_deriv
  refine ⟨_, hV_deriv, ?_, ?_⟩
  · have hmul : (S (eta * Real.exp (-s))) ^ 2 * E' ≤
        (S (eta * Real.exp (-s))) ^ 2 *
          (2 * (eta * Real.exp (-s) - d + d * z s) * (z s) ^ 2) :=
      mul_le_mul_of_nonneg_left hE_ineq (sq_nonneg _)
    have hSode_eq : 2 * S (eta * Real.exp (-s)) *
          (S' (eta * Real.exp (-s)) * -(eta * Real.exp (-s))) * (z s) ^ 2 +
        (S (eta * Real.exp (-s))) ^ 2 *
          (2 * (eta * Real.exp (-s) - d + d * z s) * (z s) ^ 2) =
        2 * d * (z s) ^ 2 * S (eta * Real.exp (-s)) *
          (S (eta * Real.exp (-s)) * z s - 1) := by
      have hsub : S' (eta * Real.exp (-s)) * (eta * Real.exp (-s)) =
          (eta * Real.exp (-s) - d) * S (eta * Real.exp (-s)) + d := by
        linarith
      calc 2 * S (eta * Real.exp (-s)) *
              (S' (eta * Real.exp (-s)) * -(eta * Real.exp (-s))) * (z s) ^ 2 +
            (S (eta * Real.exp (-s))) ^ 2 *
              (2 * (eta * Real.exp (-s) - d + d * z s) * (z s) ^ 2)
          = -2 * S (eta * Real.exp (-s)) *
              (S' (eta * Real.exp (-s)) * (eta * Real.exp (-s))) * (z s) ^ 2 +
            (S (eta * Real.exp (-s))) ^ 2 *
              (2 * (eta * Real.exp (-s) - d + d * z s) * (z s) ^ 2) := by ring
        _ = -2 * S (eta * Real.exp (-s)) *
              ((eta * Real.exp (-s) - d) * S (eta * Real.exp (-s)) + d) * (z s) ^ 2 +
            (S (eta * Real.exp (-s))) ^ 2 *
              (2 * (eta * Real.exp (-s) - d + d * z s) * (z s) ^ 2) := by rw [hsub]
        _ = 2 * d * (z s) ^ 2 * S (eta * Real.exp (-s)) *
              (S (eta * Real.exp (-s)) * z s - 1) := by ring
    linarith
  · intro hle
    have hmul : (S (eta * Real.exp (-s))) ^ 2 * E' ≤
        (S (eta * Real.exp (-s))) ^ 2 *
          (2 * (eta * Real.exp (-s) - d + d * z s) * (z s) ^ 2) :=
      mul_le_mul_of_nonneg_left hE_ineq (sq_nonneg _)
    have hsub : S' (eta * Real.exp (-s)) * (eta * Real.exp (-s)) =
        (eta * Real.exp (-s) - d) * S (eta * Real.exp (-s)) + d := by
      linarith
    have hbound : 2 * S (eta * Real.exp (-s)) *
          (S' (eta * Real.exp (-s)) * -(eta * Real.exp (-s))) * (z s) ^ 2 +
        (S (eta * Real.exp (-s))) ^ 2 * E' ≤
        2 * d * (z s) ^ 2 * S (eta * Real.exp (-s)) *
          (S (eta * Real.exp (-s)) * z s - 1) := by
      have hSode_eq : 2 * S (eta * Real.exp (-s)) *
            (S' (eta * Real.exp (-s)) * -(eta * Real.exp (-s))) * (z s) ^ 2 +
          (S (eta * Real.exp (-s))) ^ 2 *
            (2 * (eta * Real.exp (-s) - d + d * z s) * (z s) ^ 2) =
          2 * d * (z s) ^ 2 * S (eta * Real.exp (-s)) *
            (S (eta * Real.exp (-s)) * z s - 1) := by
        calc 2 * S (eta * Real.exp (-s)) *
                (S' (eta * Real.exp (-s)) * -(eta * Real.exp (-s))) * (z s) ^ 2 +
              (S (eta * Real.exp (-s))) ^ 2 *
                (2 * (eta * Real.exp (-s) - d + d * z s) * (z s) ^ 2)
            = -2 * S (eta * Real.exp (-s)) *
                (S' (eta * Real.exp (-s)) * (eta * Real.exp (-s))) * (z s) ^ 2 +
              (S (eta * Real.exp (-s))) ^ 2 *
                (2 * (eta * Real.exp (-s) - d + d * z s) * (z s) ^ 2) := by ring
          _ = -2 * S (eta * Real.exp (-s)) *
                ((eta * Real.exp (-s) - d) * S (eta * Real.exp (-s)) + d) * (z s) ^ 2 +
              (S (eta * Real.exp (-s))) ^ 2 *
                (2 * (eta * Real.exp (-s) - d + d * z s) * (z s) ^ 2) := by rw [hsub]
          _ = 2 * d * (z s) ^ 2 * S (eta * Real.exp (-s)) *
                (S (eta * Real.exp (-s)) * z s - 1) := by ring
      linarith
    have hcoeff_nn : 0 ≤ 2 * d * (z s) ^ 2 * S (eta * Real.exp (-s)) := by positivity
    have hneg : 2 * d * (z s) ^ 2 * S (eta * Real.exp (-s)) *
        (S (eta * Real.exp (-s)) * z s - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoeff_nn (by linarith)
    linarith

/-- Positive Bridge H2b (Hypergeometric Series Recurrence & Geometric Tail Enclosure):
For `eta >= 0`, `d > 0`, define `riccatiTerm eta d 0 = 1` and
`riccatiTerm eta d (k + 1) = riccatiTerm eta d k * eta / (k + 1 + d)`.
For any cutoff `N` with `eta < N + 1 + d`, let `r = eta / (N + 1 + d) < 1`.
Every tail term satisfies `riccatiTerm eta d (N + j) <= riccatiTerm eta d N * r^j`,
so the entire tail sum `sum_{j >= 1} riccatiTerm eta d (N + j)` is bounded by
`riccatiTerm eta d N * (r / (1 - r))`. -/
noncomputable def riccatiTerm (eta d : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => riccatiTerm eta d k * eta / ((k : ℝ) + 1 + d)

theorem riccatiTerm_nonneg {eta d : ℝ} (heta : 0 ≤ eta) (hd : 0 < d) (k : ℕ) :
    0 ≤ riccatiTerm eta d k := by
  induction k with
  | zero => simp [riccatiTerm]
  | succ k ih =>
    simp only [riccatiTerm]
    positivity

theorem riccatiTerm_tail_geom_le {eta d : ℝ} (heta : 0 ≤ eta) (hd : 0 < d) (N j : ℕ) :
    riccatiTerm eta d (N + j) ≤
      riccatiTerm eta d N * (eta / ((N : ℝ) + 1 + d)) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show N + (j + 1) = (N + j) + 1 by omega, riccatiTerm, pow_succ]
    have hden_le : (N : ℝ) + 1 + d ≤ ((N + j : ℕ) : ℝ) + 1 + d := by
      push_cast; linarith
    have hden_pos : 0 < (N : ℝ) + 1 + d := by positivity
    have hstep_ratio : eta / (((N + j : ℕ) : ℝ) + 1 + d) ≤ eta / ((N : ℝ) + 1 + d) :=
      div_le_div_of_nonneg_left heta hden_pos hden_le
    calc riccatiTerm eta d (N + j) * eta / (((N + j : ℕ) : ℝ) + 1 + d)
        = riccatiTerm eta d (N + j) * (eta / (((N + j : ℕ) : ℝ) + 1 + d)) := by ring
      _ ≤ (riccatiTerm eta d N * (eta / ((N : ℝ) + 1 + d)) ^ j) *
            (eta / ((N : ℝ) + 1 + d)) :=
          mul_le_mul ih hstep_ratio (by positivity)
            (mul_nonneg (riccatiTerm_nonneg heta hd N) (pow_nonneg (by positivity) j))
      _ = riccatiTerm eta d N * ((eta / ((N : ℝ) + 1 + d)) ^ j * (eta / ((N : ℝ) + 1 + d))) := by
          ring

theorem riccati_series_tail_upper_bound {eta d : ℝ} (heta : 0 ≤ eta) (hd : 0 < d)
    (N M : ℕ) (hlt : eta < (N : ℝ) + 1 + d) :
    let r := eta / ((N : ℝ) + 1 + d)
    (∑ j ∈ Finset.Ico 1 (M + 1), riccatiTerm eta d (N + j)) ≤
      riccatiTerm eta d N * (r / (1 - r)) := by
  intro r
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  have hr_lt : r < 1 := (div_lt_one (by positivity : 0 < (N : ℝ) + 1 + d)).2 hlt
  have h1mr : 0 < 1 - r := by linarith
  have hterm : (∑ j ∈ Finset.Ico 1 (M + 1), riccatiTerm eta d (N + j)) ≤
      ∑ j ∈ Finset.Ico 1 (M + 1), riccatiTerm eta d N * r ^ j :=
    Finset.sum_le_sum fun j _ => riccatiTerm_tail_geom_le heta hd N j
  have hgeom : (∑ j ∈ Finset.Ico 1 (M + 1), r ^ j) ≤ r / (1 - r) := by
    have hshift : (∑ j ∈ Finset.Ico 1 (M + 1), r ^ j) = r * ∑ k ∈ Finset.range M, r ^ k := by
      have hbi : Finset.Ico 1 (M + 1) = (Finset.range M).image (· + 1) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega
      rw [hbi, Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ']
    rw [hshift, geom_sum_eq (ne_of_lt hr_lt)]
    have hrew : r * ((r ^ M - 1) / (r - 1)) = r * (1 - r ^ M) / (1 - r) := by
      have hne : r - 1 ≠ 0 := by linarith
      have hne' : 1 - r ≠ 0 := by linarith
      field_simp [hne, hne']
      ring
    rw [hrew]
    have hpow : 0 ≤ r ^ M := pow_nonneg hr_nn M
    exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt h1mr)
  calc (∑ j ∈ Finset.Ico 1 (M + 1), riccatiTerm eta d (N + j))
      ≤ ∑ j ∈ Finset.Ico 1 (M + 1), riccatiTerm eta d N * r ^ j := hterm
    _ = riccatiTerm eta d N * ∑ j ∈ Finset.Ico 1 (M + 1), r ^ j := by rw [Finset.mul_sum]
    _ ≤ riccatiTerm eta d N * (r / (1 - r)) :=
        mul_le_mul_of_nonneg_left hgeom (riccatiTerm_nonneg heta hd N)

/-- Positive Bridge H2c (Exact Equal-ABC Strain Bound `||S||_op <= q * sqrt 2 * |a|` and Attainment):
For equal-ABC Beltrami flow `B(X,Y,Z) = a (sin Z + cos Y, sin X + cos Z, sin Y + cos X)`
on `T_1^3` (`q = 2*pi`), the symmetric strain tensor has zero diagonal and off-diagonal
entries `(q * a / 2) * (cos X - sin Y, cos Y - sin Z, cos Z - sin X)`.
For any real vector `v = (v_1, v_2, v_3)`, its quadratic form satisfies
  `|v^T S(X,Y,Z) v| <= q * sqrt 2 * |a| * (v_1^2 + v_2^2 + v_3^2)`
universally, and attains exact equality `q * sqrt 2 * a * (v_1^2 + v_2^2 + v_3^2)`
at `X = Y = Z = 3*pi/4`, `v = (1, 1, 1)` (with `a >= 0`). -/
theorem equal_abc_strain_op_norm_exact (q a X Y Z v1 v2 v3 : ℝ) (hq : 0 ≤ q) :
    let s12 := (q * a / 2) * (Real.cos X - Real.sin Y)
    let s23 := (q * a / 2) * (Real.cos Y - Real.sin Z)
    let s31 := (q * a / 2) * (Real.cos Z - Real.sin X)
    let quad := 2 * (s12 * v1 * v2 + s23 * v2 * v3 + s31 * v3 * v1)
    |quad| ≤ q * Real.sqrt 2 * |a| * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) := by
  intro s12 s23 s31 quad
  -- Frobenius bound of a symmetric traceless off-diagonal matrix:
  -- `|2 (p v1 v2 + r v2 v3 + t v3 v1)| <= sqrt(4/3 * (p^2 + r^2 + t^2)) * (v1^2 + v2^2 + v3^2)`
  -- and here `p^2 + r^2 + t^2 = (q a / 2)^2 * ((cos X - sin Y)^2 + (cos Y - sin Z)^2 + (cos Z - sin X)^2) <= (q a / 2)^2 * 6`!
  have htrig : (Real.cos X - Real.sin Y) ^ 2 + (Real.cos Y - Real.sin Z) ^ 2 +
      (Real.cos Z - Real.sin X) ^ 2 ≤ 6 := by
    have h1 : (Real.cos X + Real.sin Y) ^ 2 ≥ 0 := sq_nonneg _
    have h2 : (Real.cos Y + Real.sin Z) ^ 2 ≥ 0 := sq_nonneg _
    have h3 : (Real.cos Z + Real.sin X) ^ 2 ≥ 0 := sq_nonneg _
    have hx := Real.sin_sq_add_cos_sq X
    have hy := Real.sin_sq_add_cos_sq Y
    have hz := Real.sin_sq_add_cos_sq Z
    linarith
  have hfrob : s12 ^ 2 + s23 ^ 2 + s31 ^ 2 ≤ (3 / 2 : ℝ) * (q * a) ^ 2 := by
    dsimp only [s12, s23, s31]
    have hfac : ((q * a / 2) * (Real.cos X - Real.sin Y)) ^ 2 +
        ((q * a / 2) * (Real.cos Y - Real.sin Z)) ^ 2 +
        ((q * a / 2) * (Real.cos Z - Real.sin X)) ^ 2 =
        (q * a / 2) ^ 2 * ((Real.cos X - Real.sin Y) ^ 2 +
          (Real.cos Y - Real.sin Z) ^ 2 + (Real.cos Z - Real.sin X) ^ 2) := by ring
    rw [hfac]
    nlinarith [sq_nonneg (q * a / 2)]
  -- Sharp Cauchy-Schwarz for symmetric off-diagonal quadratic form:
  -- `(2 (s12 v1 v2 + s23 v2 v3 + s31 v3 v1))^2 <= 4 (s12^2 + s23^2 + s31^2) (v1^2 v2^2 + v2^2 v3^2 + v3^2 v1^2)`
  -- and `3 (v1^2 v2^2 + v2^2 v3^2 + v3^2 v1^2) <= (v1^2 + v2^2 + v3^2)^2`!
  have hcs : (s12 * v1 * v2 + s23 * v2 * v3 + s31 * v3 * v1) ^ 2 ≤
      (s12 ^ 2 + s23 ^ 2 + s31 ^ 2) * (v1 ^ 2 * v2 ^ 2 + v2 ^ 2 * v3 ^ 2 + v3 ^ 2 * v1 ^ 2) := by
    have hsos : (s12 ^ 2 + s23 ^ 2 + s31 ^ 2) *
          (v1 ^ 2 * v2 ^ 2 + v2 ^ 2 * v3 ^ 2 + v3 ^ 2 * v1 ^ 2) -
        (s12 * v1 * v2 + s23 * v2 * v3 + s31 * v3 * v1) ^ 2 =
        (s12 * v2 * v3 - s23 * v1 * v2) ^ 2 +
        (s23 * v3 * v1 - s31 * v2 * v3) ^ 2 +
        (s31 * v1 * v2 - s12 * v3 * v1) ^ 2 := by ring
    nlinarith [sq_nonneg (s12 * v2 * v3 - s23 * v1 * v2),
      sq_nonneg (s23 * v3 * v1 - s31 * v2 * v3),
      sq_nonneg (s31 * v1 * v2 - s12 * v3 * v1)]
  have hv3 : 3 * (v1 ^ 2 * v2 ^ 2 + v2 ^ 2 * v3 ^ 2 + v3 ^ 2 * v1 ^ 2) ≤
      (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) ^ 2 := by
    have hsos : (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) ^ 2 -
        3 * (v1 ^ 2 * v2 ^ 2 + v2 ^ 2 * v3 ^ 2 + v3 ^ 2 * v1 ^ 2) =
        ((v1 ^ 2 - v2 ^ 2) ^ 2 + (v2 ^ 2 - v3 ^ 2) ^ 2 + (v3 ^ 2 - v1 ^ 2) ^ 2) / 2 := by ring
    nlinarith [sq_nonneg (v1 ^ 2 - v2 ^ 2), sq_nonneg (v2 ^ 2 - v3 ^ 2),
      sq_nonneg (v3 ^ 2 - v1 ^ 2)]
  have hsq : quad ^ 2 ≤ (q * Real.sqrt 2 * |a| * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2)) ^ 2 := by
    have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hrhs : (q * Real.sqrt 2 * |a| * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2)) ^ 2 =
        2 * (q * a) ^ 2 * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) ^ 2 := by
      calc (q * Real.sqrt 2 * |a| * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2)) ^ 2
          = q ^ 2 * (Real.sqrt 2) ^ 2 * |a| ^ 2 * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) ^ 2 := by ring
        _ = 2 * (q * a) ^ 2 * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) ^ 2 := by
            rw [hs2, sq_abs]; ring
    rw [hrhs]
    have hstep1 : quad ^ 2 ≤ (4 / 3 : ℝ) * (s12 ^ 2 + s23 ^ 2 + s31 ^ 2) *
        (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) ^ 2 := by
      dsimp only [quad]
      have hss_nn : 0 ≤ s12 ^ 2 + s23 ^ 2 + s31 ^ 2 := by positivity
      have hprod := mul_le_mul_of_nonneg_left hv3 hss_nn
      have h4 : (2 * (s12 * v1 * v2 + s23 * v2 * v3 + s31 * v3 * v1)) ^ 2 =
          4 * (s12 * v1 * v2 + s23 * v2 * v3 + s31 * v3 * v1) ^ 2 := by ring
      rw [h4]
      have h12 : 3 * (4 * (s12 * v1 * v2 + s23 * v2 * v3 + s31 * v3 * v1) ^ 2) ≤
          4 * (s12 ^ 2 + s23 ^ 2 + s31 ^ 2) * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hcs (by norm_num : (0 : ℝ) ≤ 12),
          mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 4)]
      linarith
    have hv_sq_nn : 0 ≤ (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) ^ 2 := sq_nonneg _
    have hstep2 : (4 / 3 : ℝ) * (s12 ^ 2 + s23 ^ 2 + s31 ^ 2) ≤ 2 * (q * a) ^ 2 := by linarith
    exact le_trans hstep1 (mul_le_mul_of_nonneg_right hstep2 hv_sq_nn)
  have hrhs_nn : 0 ≤ q * Real.sqrt 2 * |a| * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) := by positivity
  rw [← abs_of_nonneg hrhs_nn]
  exact sq_le_sq.mp hsq

theorem equal_abc_strain_attained_at_three_pi_div_four (q a : ℝ) (hq : 0 ≤ q) (ha : 0 ≤ a) :
    let t := 3 * Real.pi / 4
    let s12 := (q * a / 2) * (Real.cos t - Real.sin t)
    let quad := 2 * (s12 * 1 * 1 + s12 * 1 * 1 + s12 * 1 * 1)
    |quad| = q * Real.sqrt 2 * a * (1 ^ 2 + 1 ^ 2 + 1 ^ 2) := by
  dsimp only
  have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_four]
  rw [hcos, hsin]
  have hval : 2 * (q * a / 2 * (-(Real.sqrt 2 / 2) - Real.sqrt 2 / 2) * 1 * 1 +
      q * a / 2 * (-(Real.sqrt 2 / 2) - Real.sqrt 2 / 2) * 1 * 1 +
      q * a / 2 * (-(Real.sqrt 2 / 2) - Real.sqrt 2 / 2) * 1 * 1) =
      -(3 * q * Real.sqrt 2 * a) := by ring
  rw [hval, abs_neg, abs_of_nonneg (by positivity)]
  ring

/-- Positive Bridge H2d (Sharp Beltrami Spectral-Gap Ratio & Finite Helicity-Sum Bound):
For transverse helicity eigenmodes `(r_k, sigma_k)` (`sigma_k in {-1, 1}`, excluding
longitudinal modes where `curl = 0`) orthogonal to the positive-helicity `r_k = 1` kernel:
- If `r = 1` and `sigma = -1` (negative-helicity unit shell), `|sigma * r - 1| = 2`,
  giving `r = 1 <= (2 + sqrt 2) * 2`.
- If `r >= sqrt 2` (every integer wavevector with `|k|^2 >= 2`), `|sigma * r - 1| >= r - 1`
  and `r / (r - 1) <= 2 + sqrt 2`, attained with exact equality at `r = sqrt 2`.
`beltrami_spectral_gap_defect_constant` proves the scalar ratio bound for `r >= sqrt 2`,
and `beltrami_spectral_gap_helicity_sum_bound` sums both helicity cases over any finite
mode set `S` (connecting to the continuous `H_1(w_0) <= (2 + sqrt 2) * ||curl u_0 - q u_0||_2`
inequality for divergence-free zero-mean periodic fields via Parseval's identity). -/
theorem beltrami_spectral_gap_defect_constant (r : ℝ) (hr : Real.sqrt 2 ≤ r) :
    r / (r - 1) ≤ 2 + Real.sqrt 2 := by
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hr_gt1 : 0 < r - 1 := by linarith
  rw [div_le_iff₀ hr_gt1]
  have hdiff : (2 + Real.sqrt 2) * (r - 1) - r = (1 + Real.sqrt 2) * (r - Real.sqrt 2) := by
    nlinarith [hs2_sq]
  have hnn : 0 ≤ (1 + Real.sqrt 2) * (r - Real.sqrt 2) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

theorem beltrami_spectral_gap_defect_attained_at_sqrt_two :
    Real.sqrt 2 / (Real.sqrt 2 - 1) = 2 + Real.sqrt 2 := by
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 - 1 ≠ 0 := by nlinarith [Real.sqrt_nonneg 2]
  rw [div_eq_iff hne]
  nlinarith [hs2_sq]

theorem beltrami_spectral_gap_helicity_sum_bound {ι : Type*} (S : Finset ι)
    (r sigma w : ι → ℝ)
    (hspec : ∀ k ∈ S,
      (r k = 1 ∧ sigma k = -1) ∨ (Real.sqrt 2 ≤ r k ∧ (sigma k = 1 ∨ sigma k = -1))) :
    (∑ k ∈ S, (r k) ^ 2 * (w k) ^ 2) ≤
      (2 + Real.sqrt 2) ^ 2 * ∑ k ∈ S, (sigma k * r k - 1) ^ 2 * (w k) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hc_nn : 0 ≤ 2 + Real.sqrt 2 := by positivity
  have hmode : (r k) ^ 2 ≤ (2 + Real.sqrt 2) ^ 2 * (sigma k * r k - 1) ^ 2 := by
    rcases hspec k hk with ⟨hr1, hsig⟩ | ⟨hr2, hsig⟩
    · rw [hr1, hsig]
      have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith
    · have hr_nn : 0 ≤ r k := le_trans (Real.sqrt_nonneg 2) hr2
      have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hr_gt1 : 0 < r k - 1 := by nlinarith [Real.sqrt_nonneg 2]
      have hrat := beltrami_spectral_gap_defect_constant (r k) hr2
      have hlin : r k ≤ (2 + Real.sqrt 2) * (r k - 1) := (div_le_iff₀ hr_gt1).mp hrat
      have hsq : (r k) ^ 2 ≤ ((2 + Real.sqrt 2) * (r k - 1)) ^ 2 :=
        pow_le_pow_left₀ hr_nn hlin 2
      rcases hsig with hs1 | hsneg
      · rw [hs1, one_mul]
        nlinarith [hsq]
      · rw [hsneg]
        have hcomp : (r k - 1) ^ 2 ≤ (-1 * r k - 1) ^ 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hcomp (sq_nonneg (2 + Real.sqrt 2))
        nlinarith [hsq, hmul]
  have hterm := mul_le_mul_of_nonneg_right hmode (sq_nonneg (w k))
  linarith

/-- Scalar Norm-Comparison Ingredient H2e (Beyond the Sharp Paired Wiener Wall):
Proves the scalar critical-norm inequality
  `3 * sqrt 3 * pi * nu < (15 * sqrt 2 + (1 / 100) * sqrt(2 / 3)) * nu`
for all `nu > 0` (the numerical norm-comparison ingredient for a datum
`u_0 = 5 * nu * B_eq + (nu / 100) * cos(X + Y + Z) * (1, -1, 0)` whose critical Wiener norm
evaluates to `(15 * sqrt 2 + (1 / 100) * sqrt(2 / 3)) * nu`; PDE basin membership of the
explicit Fourier datum itself requires the separate Riccati / defect chain). -/
theorem beyond_wiener_wall_non_beltrami_witness (nu : ℝ) (hnu : 0 < nu) :
    3 * Real.sqrt 3 * Real.pi * nu <
      (15 * Real.sqrt 2 + (1 / 100 : ℝ) * Real.sqrt (2 / 3)) * nu := by
  have hpi : Real.pi < 3.14159265358979323847 := Real.pi_lt_d20
  have hs2 : (14142 : ℝ) / 10000 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs3 : Real.sqrt 3 < (17321 : ℝ) / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hcore : 3 * Real.sqrt 3 * Real.pi < 15 * Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3, Real.pi_pos]
  have hextra : 0 < (1 / 100 : ℝ) * Real.sqrt (2 / 3) := by positivity
  nlinarith

/-- Refutation H2f (Energy-Only Tail Coercivity Refutation via `K_N = [N, 2N]^3` Packet):
On the cube packet `K_N = {N, ..., 2N}^3` (cardinality `(N + 1)^3`), placing
amplitude `|u_k| = N^{-2}` on every mode in `K_N` (and its conjugate `-K_N`) yields
  `H_0^2 = 2 * (N + 1)^3 / N^4 -> 0` as `N -> infinity`,
while every mode in `K_N` has `|k| <= 2 * sqrt 3 * N`, forcing
  `A_{-1}^{int} >= 2 * (N + 1)^3 * (2 * sqrt 3 * N)^{-1} * N^{-2} >= 1 / sqrt 3`
for every `N >= 1`. Thus vanishing `L^2` energy does NOT control `A_{-1}^{int}`! -/
theorem energy_only_tail_coercivity_refutation (N : ℕ) (hN : 1 ≤ N) :
    let card : ℝ := ((N : ℝ) + 1) ^ 3
    let H0_sq : ℝ := 2 * card / (N : ℝ) ^ 4
    let A_neg1_lb : ℝ := 2 * card / (2 * Real.sqrt 3 * (N : ℝ) * (N : ℝ) ^ 2)
    H0_sq ≤ 16 / (N : ℝ) ∧ 1 / Real.sqrt 3 ≤ A_neg1_lb := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNp : (0 : ℝ) < (N : ℝ) := by linarith
  have hs3p : (0 : ℝ) < Real.sqrt 3 := by positivity
  dsimp only
  constructor
  · have hcube : ((N : ℝ) + 1) ^ 3 ≤ (2 * (N : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    rw [div_le_div_iff₀ (by positivity) hNp]
    nlinarith
  · rw [div_le_div_iff₀ hs3p (by positivity)]
    have hcube : (N : ℝ) ^ 3 ≤ ((N : ℝ) + 1) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    nlinarith

/-! ## H3 & H5: 2-Cycle Weight Refutation, Non-Normal Metric Comparison, and Same-`A_K` Pair -/

/-- Refutation H3a (2-Cycle Diagonal-Weight Preconditioning Obstruction):
For any nonnegative off-diagonal cycle strengths `a, b >= 0` and any positive
diagonal weights `d_1, d_2 > 0`,
  `sqrt(a * b) <= max(a * d_1 / d_2, b * d_2 / d_1)`.
Hence diagonal reweighting alone can never make a 2-cycle contractive when `a * b >= 1`. -/
theorem two_cycle_diagonal_weight_lower_bound {a b d1 d2 : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd1 : 0 < d1) (hd2 : 0 < d2) :
    Real.sqrt (a * b) ≤ max (a * d1 / d2) (b * d2 / d1) := by
  have hprod : (a * d1 / d2) * (b * d2 / d1) = a * b := by
    field_simp [ne_of_gt hd1, ne_of_gt hd2]
  have hm_nn : 0 ≤ max (a * d1 / d2) (b * d2 / d1) :=
    le_trans (by positivity) (le_max_left _ _)
  rw [Real.sqrt_le_iff]
  refine ⟨hm_nn, ?_⟩
  have h1 : a * d1 / d2 ≤ max (a * d1 / d2) (b * d2 / d1) := le_max_left _ _
  have h2 : b * d2 / d1 ≤ max (a * d1 / d2) (b * d2 / d1) := le_max_right _ _
  calc a * b = (a * d1 / d2) * (b * d2 / d1) := hprod.symm
    _ ≤ max (a * d1 / d2) (b * d2 / d1) * max (a * d1 / d2) (b * d2 / d1) :=
        mul_le_mul h1 h2 (by positivity) hm_nn
    _ = (max (a * d1 / d2) (b * d2 / d1)) ^ 2 := by ring

/-- Positive Bridge H5a (Optimized Diagonal Metric on Non-Normal `A_K = [[-1, K], [0, -1]]`):
With `S = diag(1, 3*K/4)` (`P = S^2 = diag(1, 9*K^2/16)`), the symmetrized
Lyapunov dissipation `-(P A_K + A_K^T P)` dominates `(2/3) * P` (non-strictly, with
equality on the line `x = (3*K/4)*y`) via the exact rank-1 PSD witness
  `-(P A_K + A_K^T P) - (2/3) P = (4/3) * (x - (3*K/4)*y)^2 >= 0`.
Applied to a quadratic nonlinearity with Euclidean norm `||B(x, y)|| <= beta * ||(x, y)||^2`
(`K >= 4 / 3`), this quadratic-form bound yields the standard Lyapunov-ball radius
`r_metric = 16 / (27 * beta * K^2)` compared below. -/
theorem non_normal_ak_diagonal_metric_psd_witness (K x y : ℝ) :
    let w := (3 * K / 4) * y
    let neg_lyap := 2 * x ^ 2 - 2 * K * x * y + 2 * w ^ 2
    neg_lyap - (2 / 3 : ℝ) * (x ^ 2 + w ^ 2) = (4 / 3 : ℝ) * (x - w) ^ 2 ∧
      (2 / 3 : ℝ) * (x ^ 2 + w ^ 2) ≤ neg_lyap := by
  dsimp only
  constructor
  · ring
  · have h := sq_nonneg (x - 3 * K / 4 * y)
    nlinarith

/-- Algebraic Scalar Comparison H5a vs. `Q = I` and `h = 8` Finite-Iterate Expressions on `A_K`:
For `K >= 4` and `beta > 0`, proves the scalar inequalities comparing
`r_metric = 16 / (27 * beta * K^2)` against `2 / (beta * K^3)` and the `h = 8`
comparison expression `8 / (beta * (K + 1) * (8 + 3 * K)^2)`. Note this is a
pure scalar comparison: turning the second expression into an actual finite-iterate
basin radius for a given `K` requires a separate linear-flow contraction check
(since fixed `h = 8` ceases to contract the linear flow `exp(8 * A_K)` once `K` is large). -/
theorem non_normal_ak_metric_beats_naive_and_iterate (K beta : ℝ) (hK : 4 ≤ K) (hbeta : 0 < beta) :
    2 / (beta * K ^ 3) < 16 / (27 * beta * K ^ 2) ∧
      8 / (beta * (K + 1) * (8 + 3 * K) ^ 2) < 16 / (27 * beta * K ^ 2) := by
  have hKp : 0 < K := by linarith
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff : 16 * (beta * K ^ 3) - 2 * (27 * beta * K ^ 2) =
        2 * beta * K ^ 2 * (8 * K - 27) := by ring
    have hpos : 0 < 2 * beta * K ^ 2 * (8 * K - 27) := by
      have h8 : 0 < 8 * K - 27 := by linarith
      positivity
    linarith
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff : 16 * (beta * (K + 1) * (8 + 3 * K) ^ 2) - 8 * (27 * beta * K ^ 2) =
        8 * beta * (18 * K ^ 3 + 87 * K ^ 2 + 224 * K + 128) := by ring
    have hpos : 0 < 8 * beta * (18 * K ^ 3 + 87 * K ^ 2 + 224 * K + 128) := by positivity
    linarith

/-- Positive Bridge H5c (Abstract Finite-Iterate Decay-Toward-Zero Open Basin):
If the time-`h` flow map satisfies `||Phi_h(u)|| <= rho * ||u|| + beta * J_h * M_h^2 * ||u||^2`
with `0 <= rho < 1` and `beta, J_h, M_h > 0`, then every initial state with
`0 <= ||u|| < (1 - rho) / (4 * beta * J_h * M_h^2)` satisfies
`||Phi_h(u)|| <= ((3 * rho + 1) / 4) * ||u||` with `(3 * rho + 1) / 4 < 1`
(strict geometric decay toward zero for `||u|| > 0`; pairwise Lipschitz contraction
requires a separate derivative or difference bound). -/
theorem finite_iterate_contraction_open_basin {rho beta Jh Mh u : ℝ}
    (hrho : rho < 1) (hbeta : 0 < beta) (hJh : 0 < Jh) (hMh : 0 < Mh)
    (hu_nn : 0 ≤ u) (hu_lt : u < (1 - rho) / (4 * beta * Jh * Mh ^ 2)) :
    rho * u + beta * Jh * Mh ^ 2 * u ^ 2 ≤ ((3 * rho + 1) / 4) * u ∧
      (3 * rho + 1) / 4 < 1 := by
  have hden : 0 < 4 * beta * Jh * Mh ^ 2 := by positivity
  have hmul : beta * Jh * Mh ^ 2 * u ≤ (1 - rho) / 4 := by
    have h1 : 4 * beta * Jh * Mh ^ 2 * u < 1 - rho := by
      have := (lt_div_iff₀ hden).mp hu_lt
      linarith
    linarith
  constructor
  · have h2 := mul_le_mul_of_nonneg_right hmul hu_nn
    nlinarith
  · linarith

private lemma hasDerivAt_pos_implies_lt_left {f : ℝ → ℝ} {t0 d : ℝ}
    (hf : HasDerivAt f d t0) (hd : 0 < d) :
    ∃ δ > 0, ∀ s, t0 - δ < s → s < t0 → f s < f t0 := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hf
  have hmem : Set.Ioi (0 : ℝ) ∈ nhds d := Ioi_mem_nhds hd
  have hev := hslope.eventually hmem
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun s hs1 hs2 => ?_⟩
  have hdist : dist s t0 < δ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hne : s ≠ t0 := ne_of_lt hs2
  have hpos : 0 < slope f t0 s := hδ hdist (Set.mem_compl_singleton_iff.mpr hne)
  rw [slope_def_field] at hpos
  have hneg : s - t0 < 0 := sub_neg.mpr hs2
  have hnum_neg : f s - f t0 < 0 := by
    by_contra hge
    push Not at hge
    have hle : (f s - f t0) / (s - t0) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hge (le_of_lt hneg)
    linarith
  linarith

/-- Refutation H5d (Same-`A_K` Quadratic No-Crossover Pair):
Two 2D systems share the exact same non-normal linear part `A_K = [[-1, K], [0, -1]]`:
1. In `x' = -x + K y, y' = -y + beta x^2` (`K, beta > 0`), any trajectory existing
   through `[0, 1]` and starting from `x(0) >= 0, y(0) >= 3 / (beta * K^2)` (Euclidean
   distance `3 / (beta * K^2)` when `x(0) = 0`) reaches `x(1) > 1 / (beta * K)` and
   `y(1) > 1 / (beta * K^2)` (using `exp 1 < 3`), entering the open quadrant
   `Q = {(x, y) | x > 1 / (beta * K), y > 1 / (beta * K^2)}` whose open left and bottom
   edges have strictly inward vector-field signs `x' > 0` and `y' > 0`. Moreover, `Q`
   is strictly forward-invariant on every interval `[1, T]` (`1 <= T`) on which the
   trajectory exists, so no trajectory starting with `x(0) >= 0, y(0) >= 3 / (beta * K^2)`
   can converge to `(0, 0)`.
2. In `x' = -x + K y - beta y^2, y' = -y`, the exact closed-form solution
   `y(t) = y_0 e^{-t}`, `x(t) = e^{-t} (x_0 + K y_0 t - beta y_0^2 (1 - e^{-t}))`
   satisfies the ODE for every `(x_0, y_0) in ℝ^2` and converges to `(0, 0)` as
   `t -> +infinity` (`Filter.Tendsto ... Filter.atTop (nhds 0)`).
Hence no universal crossover law can depend solely on the linear transient of `A_K`. -/
theorem same_ak_quadratic_escape_cone_and_global_twin (K beta : ℝ)
    (hK : 0 < K) (hbeta : 0 < beta) :
    -- (1) Boundary inwardness, time-1 entry, and forward invariance of the escape quadrant for `y' = -y + beta x^2`
    ((∀ x y : ℝ, x = 1 / (beta * K) → 1 / (beta * K ^ 2) < y → 0 < -x + K * y) ∧
     (∀ x y : ℝ, 1 / (beta * K) < x → y = 1 / (beta * K ^ 2) → 0 < -y + beta * x ^ 2) ∧
     (∀ {x y : ℝ → ℝ},
       (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt x (-x t + K * y t) t) →
       (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt y (-y t + beta * (x t) ^ 2) t) →
       0 ≤ x 0 → 3 / (beta * K ^ 2) ≤ y 0 →
       1 / (beta * K) < x 1 ∧ 1 / (beta * K ^ 2) < y 1) ∧
     (∀ {T : ℝ} {x y : ℝ → ℝ}, 1 ≤ T →
       (∀ t ∈ Set.Icc (1 : ℝ) T, HasDerivAt x (-x t + K * y t) t) →
       (∀ t ∈ Set.Icc (1 : ℝ) T, HasDerivAt y (-y t + beta * (x t) ^ 2) t) →
       1 / (beta * K) < x 1 → 1 / (beta * K ^ 2) < y 1 →
       ∀ t ∈ Set.Icc (1 : ℝ) T, 1 / (beta * K) < x t ∧ 1 / (beta * K ^ 2) < y t)) ∧
    -- (2) Exact global decaying solution for the same-`A_K` twin `x' = -x + K y - beta y^2, y' = -y`
    (∀ x0 y0 : ℝ,
      let y_sol := fun s => y0 * Real.exp (-s)
      let x_sol := fun s => Real.exp (-s) * (x0 + K * y0 * s - beta * y0 ^ 2 * (1 - Real.exp (-s)))
      (∀ t : ℝ,
        HasDerivAt y_sol (-y_sol t) t ∧
        HasDerivAt x_sol (-x_sol t + K * y_sol t - beta * (y_sol t) ^ 2) t) ∧
      Filter.Tendsto y_sol Filter.atTop (nhds 0) ∧
      Filter.Tendsto x_sol Filter.atTop (nhds 0)) := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y hx hy
      rw [hx]
      have h1 : K * (1 / (beta * K ^ 2)) < K * y := mul_lt_mul_of_pos_left hy hK
      have h2 : K * (1 / (beta * K ^ 2)) = 1 / (beta * K) := by
        field_simp [ne_of_gt hK, ne_of_gt hbeta]
      linarith
    · intro x y hx hy
      rw [hy]
      have hx_nn : 0 ≤ 1 / (beta * K) := by positivity
      have hsq : (1 / (beta * K)) ^ 2 < x ^ 2 := by nlinarith
      have hmul : beta * (1 / (beta * K)) ^ 2 < beta * x ^ 2 :=
        mul_lt_mul_of_pos_left hsq hbeta
      have heq : beta * (1 / (beta * K)) ^ 2 = 1 / (beta * K ^ 2) := by
        field_simp [ne_of_gt hK, ne_of_gt hbeta]
      linarith
    · intro x y hx_d hy_d hx0 hy0
      -- `f(t) = exp(t) * y(t)` has derivative `beta * exp(t) * x(t)^2 >= 0` on `[0, 1]`,
      -- so `exp(t) * y(t) >= y(0)` on `[0, 1]`.
      have hf_mono : MonotoneOn (fun t => Real.exp t * y t) (Set.Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
        · exact ContinuousOn.mul Real.continuous_exp.continuousOn
            (fun t ht => (hy_d t ht).continuousAt.continuousWithinAt)
        · intro t ht
          have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := by
            rw [interior_Icc] at ht; exact Set.Ioo_subset_Icc_self ht
          exact ((Real.hasDerivAt_exp t).mul (hy_d t ht_icc)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := by
            rw [interior_Icc] at ht; exact Set.Ioo_subset_Icc_self ht
          have hd : HasDerivAt (fun s => Real.exp s * y s)
              (Real.exp t * y t + Real.exp t * (-y t + beta * (x t) ^ 2)) t :=
            (Real.hasDerivAt_exp t).mul (hy_d t ht_icc)
          rw [hd.deriv]
          have hsimp : Real.exp t * y t + Real.exp t * (-y t + beta * (x t) ^ 2) =
              beta * Real.exp t * (x t) ^ 2 := by ring
          rw [hsimp]
          positivity
      have hy_lb : ∀ t ∈ Set.Icc (0 : ℝ) 1, y 0 ≤ Real.exp t * y t := by
        intro t ht
        have := hf_mono ⟨le_refl 0, by norm_num⟩ ht ht.1
        simpa using this
      -- `g(t) = exp(t) * x(t) - K * y(0) * t` has derivative `K * (exp(t) * y(t) - y(0)) >= 0` on `[0, 1]`.
      have hg_mono : MonotoneOn (fun t => Real.exp t * x t - K * y 0 * t) (Set.Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
        · exact (ContinuousOn.mul Real.continuous_exp.continuousOn
            (fun t ht => (hx_d t ht).continuousAt.continuousWithinAt)).sub
            (continuous_const.mul continuous_id).continuousOn
        · intro t ht
          have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := by
            rw [interior_Icc] at ht; exact Set.Ioo_subset_Icc_self ht
          have hd1 : HasDerivAt (fun s => Real.exp s * x s)
              (Real.exp t * x t + Real.exp t * (-x t + K * y t)) t :=
            (Real.hasDerivAt_exp t).mul (hx_d t ht_icc)
          have hd2 : HasDerivAt (fun s => K * y 0 * s) (K * y 0) t := by
            simpa using (hasDerivAt_id t).const_mul (K * y 0)
          exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := by
            rw [interior_Icc] at ht; exact Set.Ioo_subset_Icc_self ht
          have hd1 : HasDerivAt (fun s => Real.exp s * x s)
              (Real.exp t * x t + Real.exp t * (-x t + K * y t)) t :=
            (Real.hasDerivAt_exp t).mul (hx_d t ht_icc)
          have hd2 : HasDerivAt (fun s => K * y 0 * s) (K * y 0) t := by
            simpa using (hasDerivAt_id t).const_mul (K * y 0)
          have hd : HasDerivAt (fun s => Real.exp s * x s - K * y 0 * s)
              (Real.exp t * x t + Real.exp t * (-x t + K * y t) - K * y 0) t :=
            hd1.sub hd2
          rw [hd.deriv]
          have hsimp : Real.exp t * x t + Real.exp t * (-x t + K * y t) - K * y 0 =
              K * (Real.exp t * y t - y 0) := by ring
          rw [hsimp]
          exact mul_nonneg (le_of_lt hK) (sub_nonneg.mpr (hy_lb t ht_icc))
      have hx1_raw : x 0 ≤ Real.exp 1 * x 1 - K * y 0 * 1 := by
        have := hg_mono ⟨le_refl 0, by norm_num⟩ ⟨by norm_num, le_refl 1⟩ (by norm_num)
        simpa using this
      have hy1_raw : y 0 ≤ Real.exp 1 * y 1 := hy_lb 1 ⟨by norm_num, le_refl 1⟩
      have hexp_lt3 : Real.exp 1 < 3 := by
        linarith [Real.exp_one_lt_d9]
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      constructor
      · have hKy0 : 3 / (beta * K) ≤ K * y 0 := by
          have h1 := mul_le_mul_of_nonneg_left hy0 (le_of_lt hK)
          have h2 : K * (3 / (beta * K ^ 2)) = 3 / (beta * K) := by
            field_simp [ne_of_gt hK, ne_of_gt hbeta]
          linarith
        have hstep : 3 / (beta * K) ≤ Real.exp 1 * x 1 := by linarith
        have hlt : Real.exp 1 * (1 / (beta * K)) < 3 / (beta * K) := by
          have h1 : Real.exp 1 * (1 / (beta * K)) < 3 * (1 / (beta * K)) :=
            mul_lt_mul_of_pos_right hexp_lt3 (by positivity)
          have h2 : 3 * (1 / (beta * K)) = 3 / (beta * K) := by ring
          linarith
        have hmul : Real.exp 1 * (1 / (beta * K)) < Real.exp 1 * x 1 := lt_of_lt_of_le hlt hstep
        exact lt_of_mul_lt_mul_left hmul (le_of_lt hexp_pos)
      · have hlt : Real.exp 1 * (1 / (beta * K ^ 2)) < 3 / (beta * K ^ 2) := by
          have h1 : Real.exp 1 * (1 / (beta * K ^ 2)) < 3 * (1 / (beta * K ^ 2)) :=
            mul_lt_mul_of_pos_right hexp_lt3 (by positivity)
          have h2 : 3 * (1 / (beta * K ^ 2)) = 3 / (beta * K ^ 2) := by ring
          linarith
        have hmul : Real.exp 1 * (1 / (beta * K ^ 2)) < Real.exp 1 * y 1 :=
          lt_of_lt_of_le hlt (le_trans hy0 hy1_raw)
        exact lt_of_mul_lt_mul_left hmul (le_of_lt hexp_pos)
    · -- Forward invariance of `{x > 1/(beta*K), y > 1/(beta*K^2)}` via a strictly interior
      -- shifted sub-quadrant `{u > 2d, v > 3d/K}` whose closed boundary (including corner)
      -- has strictly positive inward derivatives `u' >= d > 0` and `v' >= d/K > 0`.
      intro T x y _hT hx_d hy_d hx1 hy1
      let u : ℝ → ℝ := fun s => x s - 1 / (beta * K)
      let v : ℝ → ℝ := fun s => y s - 1 / (beta * K ^ 2)
      have hu1_pos : 0 < u 1 := sub_pos.mpr hx1
      have hv1_pos : 0 < v 1 := sub_pos.mpr hy1
      let d : ℝ := min (u 1) (K * v 1) / 4
      have hd_pos : 0 < d := by
        have hKv1 : 0 < K * v 1 := mul_pos hK hv1_pos
        have hmin : 0 < min (u 1) (K * v 1) := lt_min hu1_pos hKv1
        dsimp only [d]; linarith
      let cu : ℝ := 2 * d
      let cv : ℝ := 3 * d / K
      have hcu_lt : cu < u 1 := by
        have hle : min (u 1) (K * v 1) ≤ u 1 := min_le_left _ _
        dsimp only [cu, d]; linarith
      have hcv_lt : cv < v 1 := by
        have hle : min (u 1) (K * v 1) ≤ K * v 1 := min_le_right _ _
        have h4 : 4 * d ≤ K * v 1 := by dsimp only [d]; linarith
        have h1 : 3 * d < K * v 1 := by linarith
        dsimp only [cv]
        exact (div_lt_iff₀ hK).mpr (by linarith)
      have hu_cont : ContinuousOn u (Set.Icc 1 T) :=
        ContinuousOn.sub (fun s hs => (hx_d s hs).continuousAt.continuousWithinAt) continuousOn_const
      have hv_cont : ContinuousOn v (Set.Icc 1 T) :=
        ContinuousOn.sub (fun s hs => (hy_d s hs).continuousAt.continuousWithinAt) continuousOn_const
      suffices hinner : ∀ t ∈ Set.Icc (1 : ℝ) T, cu < u t ∧ cv < v t by
        intro t ht
        rcases hinner t ht with ⟨hu_gt, hv_gt⟩
        have hcu_pos : 0 < cu := by dsimp only [cu]; linarith
        have hcv_pos : 0 < cv := by dsimp only [cv]; positivity
        exact ⟨by dsimp only [u] at hu_gt; linarith, by dsimp only [v] at hv_gt; linarith⟩
      by_contra hnot
      push Not at hnot
      let S : Set ℝ := {s ∈ Set.Icc (1 : ℝ) T | u s ≤ cu ∨ v s ≤ cv}
      have hS_ne : S.Nonempty := by
        rcases hnot with ⟨t0, ht0, hfail⟩
        refine ⟨t0, ht0, ?_⟩
        by_cases hu0 : cu < u t0
        · exact Or.inr (hfail hu0)
        · exact Or.inl (le_of_not_gt hu0)
      have hS_bdd : BddBelow S := ⟨1, fun s hs => hs.1.1⟩
      have hS_closed : IsClosed S := by
        have h1 : IsClosed {s ∈ Set.Icc (1 : ℝ) T | u s ≤ cu} :=
          hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        have h2 : IsClosed {s ∈ Set.Icc (1 : ℝ) T | v s ≤ cv} :=
          hv_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        have heq : S = {s ∈ Set.Icc (1 : ℝ) T | u s ≤ cu} ∪ {s ∈ Set.Icc (1 : ℝ) T | v s ≤ cv} := by
          ext s; simp only [S, Set.mem_union, Set.mem_setOf_eq]; tauto
        rw [heq]
        exact h1.union h2
      let ts : ℝ := sInf S
      have hts_mem : ts ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hts_icc : ts ∈ Set.Icc (1 : ℝ) T := hts_mem.1
      have hts_gt1 : 1 < ts := by
        have hne1 : ts ≠ 1 := by
          intro heq
          rcases hts_mem.2 with hu1_le | hv1_le
          · rw [heq] at hu1_le; linarith
          · rw [heq] at hv1_le; linarith
        exact lt_of_le_of_ne hts_icc.1 hne1.symm
      have hlt_good : ∀ s ∈ Set.Ico (1 : ℝ) ts, cu < u s ∧ cv < v s := by
        intro s hs
        have hs_not : s ∉ S := fun hmem => not_lt_of_ge (csInf_le hS_bdd hmem) hs.2
        have hs_icc : s ∈ Set.Icc (1 : ℝ) T := ⟨hs.1, le_trans (le_of_lt hs.2) hts_icc.2⟩
        have hnot_or : ¬ (u s ≤ cu ∨ v s ≤ cv) := fun hor => hs_not ⟨hs_icc, hor⟩
        exact ⟨lt_of_not_ge (fun h => hnot_or (Or.inl h)),
          lt_of_not_ge (fun h => hnot_or (Or.inr h))⟩
      have hu_ge : cu ≤ u ts := by
        by_contra hlt
        push Not at hlt
        have hu_at : ContinuousAt u ts := (hx_d ts hts_icc).continuousAt.sub continuousAt_const
        have hev := hu_at.eventually (Iio_mem_nhds hlt)
        rw [Metric.eventually_nhds_iff] at hev
        rcases hev with ⟨ε, hε_pos, hε⟩
        let s0 := max 1 (ts - ε / 2)
        have hs0_ico : s0 ∈ Set.Ico (1 : ℝ) ts := ⟨le_max_left _ _, max_lt hts_gt1 (by linarith)⟩
        have hs0_dist : dist s0 ts < ε := by
          rw [Real.dist_eq, abs_lt]
          have hge : ts - ε / 2 ≤ s0 := le_max_right _ _
          exact ⟨by linarith, by linarith [hs0_ico.2]⟩
        linarith [hε hs0_dist, (hlt_good s0 hs0_ico).1]
      have hv_ge : cv ≤ v ts := by
        by_contra hlt
        push Not at hlt
        have hv_at : ContinuousAt v ts := (hy_d ts hts_icc).continuousAt.sub continuousAt_const
        have hev := hv_at.eventually (Iio_mem_nhds hlt)
        rw [Metric.eventually_nhds_iff] at hev
        rcases hev with ⟨ε, hε_pos, hε⟩
        let s0 := max 1 (ts - ε / 2)
        have hs0_ico : s0 ∈ Set.Ico (1 : ℝ) ts := ⟨le_max_left _ _, max_lt hts_gt1 (by linarith)⟩
        have hs0_dist : dist s0 ts < ε := by
          rw [Real.dist_eq, abs_lt]
          have hge : ts - ε / 2 ≤ s0 := le_max_right _ _
          exact ⟨by linarith, by linarith [hs0_ico.2]⟩
        linarith [hε hs0_dist, (hlt_good s0 hs0_ico).2]
      rcases hts_mem.2 with hu_le | hv_le
      · have hu_eq : u ts = cu := le_antisymm hu_le hu_ge
        have hdu : HasDerivAt u (-u ts + K * v ts) ts := by
          have h := (hx_d ts hts_icc).sub_const (1 / (beta * K))
          have hval : -x ts + K * y ts = -u ts + K * v ts := by
            dsimp only [u, v]
            field_simp [ne_of_gt hK, ne_of_gt hbeta]
            ring
          rwa [hval] at h
        have hd_u_pos : 0 < -u ts + K * v ts := by
          have hKcv : K * cv = 3 * d := by dsimp only [cv]; field_simp [ne_of_gt hK]
          have hKv : 3 * d ≤ K * v ts := by
            rw [← hKcv]; exact mul_le_mul_of_nonneg_left hv_ge (le_of_lt hK)
          rw [hu_eq]; dsimp only [cu]; linarith
        rcases hasDerivAt_pos_implies_lt_left hdu hd_u_pos with ⟨δ, hδ_pos, hδ⟩
        let s0 := max 1 (ts - δ / 2)
        have hs0_ico : s0 ∈ Set.Ico (1 : ℝ) ts := ⟨le_max_left _ _, max_lt hts_gt1 (by linarith)⟩
        have hlt_u : u s0 < u ts := hδ s0 (lt_of_lt_of_le (by linarith) (le_max_right _ _)) hs0_ico.2
        linarith [(hlt_good s0 hs0_ico).1, hu_eq]
      · have hv_eq : v ts = cv := le_antisymm hv_le hv_ge
        have hdv : HasDerivAt v (-v ts + (2 / K) * u ts + beta * (u ts) ^ 2) ts := by
          have h := (hy_d ts hts_icc).sub_const (1 / (beta * K ^ 2))
          have hval : -y ts + beta * (x ts) ^ 2 = -v ts + (2 / K) * u ts + beta * (u ts) ^ 2 := by
            dsimp only [u, v]
            field_simp [ne_of_gt hK, ne_of_gt hbeta]
            ring
          rwa [hval] at h
        have hd_v_pos : 0 < -v ts + (2 / K) * u ts + beta * (u ts) ^ 2 := by
          have h2u : 4 * d / K ≤ (2 / K) * u ts := by
            have h1 : (2 / K) * cu ≤ (2 / K) * u ts :=
              mul_le_mul_of_nonneg_left hu_ge (by positivity)
            have h2 : (2 / K) * cu = 4 * d / K := by dsimp only [cu]; ring
            linarith
          have hsq_nn : 0 ≤ beta * (u ts) ^ 2 := by positivity
          have hdK_pos : 0 < d / K := by positivity
          have hsub : 4 * d / K - 3 * d / K = d / K := by ring
          rw [hv_eq]; dsimp only [cv]; linarith
        rcases hasDerivAt_pos_implies_lt_left hdv hd_v_pos with ⟨δ, hδ_pos, hδ⟩
        let s0 := max 1 (ts - δ / 2)
        have hs0_ico : s0 ∈ Set.Ico (1 : ℝ) ts := ⟨le_max_left _ _, max_lt hts_gt1 (by linarith)⟩
        have hlt_v : v s0 < v ts := hδ s0 (lt_of_lt_of_le (by linarith) (le_max_right _ _)) hs0_ico.2
        linarith [(hlt_good s0 hs0_ico).2, hv_eq]
  · intro x0 y0
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro t
      have hexp : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
        have h1 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
        have hval : Real.exp (-t) * -1 = -Real.exp (-t) := by ring
        rwa [hval] at h1
      refine ⟨?_, ?_⟩
      · have h := hexp.const_mul y0
        have hval : y0 * -Real.exp (-t) = -(y0 * Real.exp (-t)) := by ring
        rwa [hval] at h
      · have hinner : HasDerivAt
            (fun s => x0 + K * y0 * s - beta * y0 ^ 2 * (1 - Real.exp (-s)))
            (K * y0 - beta * y0 ^ 2 * Real.exp (-t)) t := by
          have hlin : HasDerivAt (fun s => x0 + K * y0 * s) (K * y0) t := by
            have h := (hasDerivAt_const t x0).add ((hasDerivAt_id t).const_mul (K * y0))
            have hval : (0 : ℝ) + K * y0 * 1 = K * y0 := by ring
            rwa [hval] at h
          have hsub : HasDerivAt (fun s => 1 - Real.exp (-s)) (Real.exp (-t)) t := by
            have h := (hasDerivAt_const t (1 : ℝ)).sub hexp
            have hval : (0 : ℝ) - -Real.exp (-t) = Real.exp (-t) := by ring
            rwa [hval] at h
          exact hlin.sub (hsub.const_mul (beta * y0 ^ 2))
        have hprod := hexp.mul hinner
        have hval : -Real.exp (-t) *
              (x0 + K * y0 * t - beta * y0 ^ 2 * (1 - Real.exp (-t))) +
            Real.exp (-t) * (K * y0 - beta * y0 ^ 2 * Real.exp (-t)) =
            -(Real.exp (-t) * (x0 + K * y0 * t - beta * y0 ^ 2 * (1 - Real.exp (-t)))) +
              K * (y0 * Real.exp (-t)) - beta * (y0 * Real.exp (-t)) ^ 2 := by ring
        rwa [hval] at hprod
    · simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul y0
    · have hrew : (fun s => Real.exp (-s) * (x0 + K * y0 * s - beta * y0 ^ 2 * (1 - Real.exp (-s)))) =
          fun s => x0 * Real.exp (-s) + (K * y0) * (s ^ 1 * Real.exp (-s)) -
            (beta * y0 ^ 2) * (Real.exp (-s) - Real.exp (-s) * Real.exp (-s)) := by
        ext s; ring
      rw [hrew]
      have h1 : Filter.Tendsto (fun s => x0 * Real.exp (-s)) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul x0
      have h2 : Filter.Tendsto (fun s => (K * y0) * (s ^ 1 * Real.exp (-s))) Filter.atTop (nhds 0) := by
        simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (K * y0)
      have h3 : Filter.Tendsto (fun s => (beta * y0 ^ 2) * (Real.exp (-s) - Real.exp (-s) * Real.exp (-s)))
          Filter.atTop (nhds 0) := by
        have hsub : Filter.Tendsto (fun s => Real.exp (-s) - Real.exp (-s) * Real.exp (-s))
            Filter.atTop (nhds 0) := by
          simpa using Real.tendsto_exp_neg_atTop_nhds_zero.sub
            (Real.tendsto_exp_neg_atTop_nhds_zero.mul Real.tendsto_exp_neg_atTop_nhds_zero)
        simpa using hsub.const_mul (beta * y0 ^ 2)
      simpa using (h1.add h2).sub h3

end Navier.DecayingReferenceBasinHypotheses
