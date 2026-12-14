import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Complex.Exponential

/-! Closed-interval continuation for an analytic-class error radius.

A scalar `R` whose right Dini slope is bounded by the cubic error polynomial stays below the
linear Gronwall barrier with the substep rate, provided the barrier itself stays below `b`.
The non-strict barrier check suffices; strictness is recovered by an exponential perturbation
using the local Lipschitz bound of the polynomial on `[0, b + 1]`. Substeps chain by handoff,
and an exact rational contract discharges the barrier and handoff checks through a Taylor
upper bound for the exponential. A convection factor `C > 0` scales the convection terms
(`rateC`, `polynomialC`, `SubstepContractC`, `ChainC`); at `C = 1` these are the unweighted
`rate`, `polynomial`, `SubstepContract` and `Chain`, which are unchanged. -/

namespace Navier.Stokes3Analytic.Continuation

open Set Filter Topology

theorem gronwallBound_nonneg {δ K ε x : ℝ} (radius : 0 ≤ δ) (forcing : 0 ≤ ε) (time : 0 ≤ x) :
    0 ≤ gronwallBound δ K ε x := by
  unfold gronwallBound
  split_ifs with zero
  · exact add_nonneg radius (mul_nonneg forcing time)
  · have ratio : 0 ≤ (Real.exp (K * x) - 1) / K := by
      rcases lt_or_gt_of_ne zero with negative | positive
      · exact div_nonneg_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg negative.le time))) negative.le
      · exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr
          (mul_nonneg positive.le time))) positive.le
    have split : ε / K * (Real.exp (K * x) - 1) = ε * ((Real.exp (K * x) - 1) / K) := by ring
    rw [split]
    exact add_nonneg (mul_nonneg radius (Real.exp_pos _).le) (mul_nonneg forcing ratio)

/-- The Gronwall bound is monotone in the rate at nonnegative times. -/
theorem gronwallBound_mono_rate {δ K₁ K₂ ε x : ℝ} (radius : 0 ≤ δ) (forcing : 0 ≤ ε)
    (time : 0 ≤ x) (rates : K₁ ≤ K₂) : gronwallBound δ K₁ ε x ≤ gronwallBound δ K₂ ε x := by
  have derivative := hasDerivAt_gronwallBound δ K₁ ε
  have bound := le_gronwallBound_of_liminf_deriv_right_le (f := gronwallBound δ K₁ ε)
    (f' := fun y => K₁ * gronwallBound δ K₁ ε y + ε) (δ := δ) (K := K₂) (ε := ε) (a := 0)
    (b := x) (fun y _ => (derivative y).continuousAt.continuousWithinAt)
    (fun y _ q above => by
      simpa only [slope_def_module, smul_eq_mul] using
        (derivative y).hasDerivWithinAt.liminf_right_slope_le above)
    (by rw [gronwallBound_x0])
    (fun y inside => by
      have := gronwallBound_nonneg (K := K₁) radius forcing inside.1
      nlinarith)
    x ⟨time, le_rfl⟩
  simpa using bound

/-- The substep rate `D + (V + b)² / (4ν)`. -/
noncomputable def rate (nu D V b : ℝ) : ℝ := D + (V + b) ^ 2 / (4 * nu)

/-- The exact error polynomial bounding the right slope of the radius at value `r`. -/
noncomputable def polynomial (nu D V ε r : ℝ) : ℝ := ε + (D + (V + r) ^ 2 / (4 * nu)) * r

theorem rate_nonneg {nu D V b : ℝ} (viscous : 0 < nu) (damping : 0 ≤ D) :
    0 ≤ rate nu D V b :=
  add_nonneg damping (div_nonneg (sq_nonneg _) (by linarith))

/-- Below the barrier the polynomial is dominated by the linear substep rate. -/
theorem polynomial_le {nu D V ε r b : ℝ} (viscous : 0 < nu) (velocity : 0 ≤ V)
    (radius : 0 ≤ r) (below : r ≤ b) : polynomial nu D V ε r ≤ rate nu D V b * r + ε := by
  unfold polynomial rate
  have square : (V + r) ^ 2 ≤ (V + b) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have quotient : (V + r) ^ 2 / (4 * nu) ≤ (V + b) ^ 2 / (4 * nu) :=
    div_le_div_of_nonneg_right square (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right quotient radius]

/-- One-sided Lipschitz bound of the polynomial on `[0, M]`. -/
theorem polynomial_sub_le {nu D V ε s r M : ℝ} (viscous : 0 < nu) (velocity : 0 ≤ V)
    (lower : 0 ≤ s) (ordered : s ≤ r) (upper : r ≤ M) :
    polynomial nu D V ε r - polynomial nu D V ε s ≤
      (D + 3 * (V + M) ^ 2 / (4 * nu)) * (r - s) := by
  have bracket : V ^ 2 + 2 * V * (r + s) + (r ^ 2 + r * s + s ^ 2) ≤ 3 * (V + M) ^ 2 := by
    nlinarith [mul_nonneg velocity (sub_nonneg.mpr upper),
      mul_nonneg velocity (sub_nonneg.mpr (ordered.trans upper)),
      mul_le_mul upper upper (lower.trans ordered) ((lower.trans ordered).trans upper),
      mul_le_mul upper (ordered.trans upper) lower ((lower.trans ordered).trans upper),
      mul_le_mul (ordered.trans upper) (ordered.trans upper) lower
        ((lower.trans ordered).trans upper)]
  have cubic : (V + r) ^ 2 * r - (V + s) ^ 2 * s ≤ 3 * (V + M) ^ 2 * (r - s) := by
    have factor : (V + r) ^ 2 * r - (V + s) ^ 2 * s =
        (r - s) * (V ^ 2 + 2 * V * (r + s) + (r ^ 2 + r * s + s ^ 2)) := by ring
    rw [factor]
    nlinarith [mul_le_mul_of_nonneg_left bracket (sub_nonneg.mpr ordered)]
  have quotient : ((V + r) ^ 2 * r - (V + s) ^ 2 * s) / (4 * nu) ≤
      3 * (V + M) ^ 2 * (r - s) / (4 * nu) := div_le_div_of_nonneg_right cubic (by linarith)
  have expand : polynomial nu D V ε r - polynomial nu D V ε s =
      D * (r - s) + ((V + r) ^ 2 * r - (V + s) ^ 2 * s) / (4 * nu) := by
    unfold polynomial
    ring
  have target : (D + 3 * (V + M) ^ 2 / (4 * nu)) * (r - s) =
      D * (r - s) + 3 * (V + M) ^ 2 * (r - s) / (4 * nu) := by ring
  rw [expand, target]
  linarith

/-- Barrier comparison on one closed substep.

The slope hypothesis is required at every point of `[t₀, t₀ + h)`, not only where `R` touches
the barrier, because the strict perturbed barriers touch `R` at other points. No sign
hypothesis on `R` is needed. -/
theorem barrier_comparison {nu D V ε r₀ b h t₀ : ℝ} {R : ℝ → ℝ}
    (viscous : 0 < nu) (damping : 0 ≤ D) (velocity : 0 ≤ V) (forcing : 0 ≤ ε) (radius : 0 ≤ r₀)
    (continuous : ContinuousOn R (Icc t₀ (t₀ + h))) (initial : R t₀ ≤ r₀)
    (slope_bound : ∀ x ∈ Ico t₀ (t₀ + h), ∀ q, polynomial nu D V ε (R x) < q →
      ∃ᶠ z in 𝓝[>] x, slope R x z < q)
    (check : gronwallBound r₀ (rate nu D V b) ε h ≤ b) :
    ∀ x ∈ Icc t₀ (t₀ + h), R x ≤ gronwallBound r₀ (rate nu D V b) ε (x - t₀) ∧ R x ≤ b := by
  set K := rate nu D V b with K_def
  set B : ℝ → ℝ := fun y => gronwallBound r₀ K ε (y - t₀) with B_def
  set L := D + 3 * (V + (b + 1)) ^ 2 / (4 * nu) with L_def
  have K_nonneg : 0 ≤ K := rate_nonneg viscous damping
  have L_nonneg : 0 ≤ L := add_nonneg damping (div_nonneg (by positivity) (by linarith))
  have B_le : ∀ x ∈ Icc t₀ (t₀ + h), B x ≤ b := fun x inside =>
    (gronwallBound_mono radius forcing K_nonneg (by linarith [inside.2])).trans check
  have B_nonneg : ∀ x ∈ Icc t₀ (t₀ + h), 0 ≤ B x := fun x inside =>
    gronwallBound_nonneg radius forcing (by linarith [inside.1])
  have growth : ∀ x ∈ Icc t₀ (t₀ + h),
      Real.exp ((L + 1) * (x - t₀)) ≤ Real.exp ((L + 1) * h) := fun x inside =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [inside.2]) (by linarith))
  have perturbed : ∀ η, 0 < η → η * Real.exp ((L + 1) * h) ≤ 1 →
      ∀ x ∈ Icc t₀ (t₀ + h), R x ≤ B x + η * Real.exp ((L + 1) * (x - t₀)) := by
    intro η positive small
    have exponential : ∀ y, HasDerivAt (fun y => Real.exp ((L + 1) * (y - t₀)))
        (Real.exp ((L + 1) * (y - t₀)) * ((L + 1) * 1)) y := fun y =>
      (((hasDerivAt_id y).sub_const t₀).const_mul (L + 1)).exp
    refine image_le_of_liminf_slope_right_lt_deriv_boundary (f' := fun x =>
        polynomial nu D V ε (R x)) continuous slope_bound
      (B' := fun y => (K * B y + ε) + η * (Real.exp ((L + 1) * (y - t₀)) * ((L + 1) * 1)))
      ?_ (fun y => (hasDerivAt_gronwallBound_shift r₀ K ε y t₀).add
        ((exponential y).const_mul η)) ?_
    · show R t₀ ≤ B t₀ + η * Real.exp ((L + 1) * (t₀ - t₀))
      simp only [B_def, sub_self, gronwallBound_x0, mul_zero, Real.exp_zero, mul_one]
      linarith
    · intro x inside touching
      have closed : x ∈ Icc t₀ (t₀ + h) := Ico_subset_Icc_self inside
      have bump := mul_le_mul_of_nonneg_left (growth x closed) positive.le
      have bump_pos : 0 < η * Real.exp ((L + 1) * (x - t₀)) :=
        mul_pos positive (Real.exp_pos _)
      have Lipschitz := polynomial_sub_le (ε := ε) (D := D) (M := b + 1) viscous velocity
        (B_nonneg x closed) (le_of_le_of_eq (le_add_of_nonneg_right bump_pos.le) touching.symm)
        (by rw [touching]; linarith [B_le x closed])
      have linear := polynomial_le (ε := ε) (D := D) viscous velocity (B_nonneg x closed)
        (B_le x closed)
      rw [← L_def, touching, add_sub_cancel_left] at Lipschitz
      rw [← K_def] at linear
      have expand : η * (Real.exp ((L + 1) * (x - t₀)) * ((L + 1) * 1)) =
          L * (η * Real.exp ((L + 1) * (x - t₀))) + η * Real.exp ((L + 1) * (x - t₀)) := by
        ring
      show polynomial nu D V ε (R x) < K * B x + ε +
        η * (Real.exp ((L + 1) * (x - t₀)) * ((L + 1) * 1))
      rw [touching, expand]
      linarith
  intro x inside
  have bounded : R x ≤ B x := by
    refine le_of_forall_pos_le_add fun δ δ_pos => ?_
    set η := min δ 1 * Real.exp (-((L + 1) * h)) with η_def
    have scaled : η * Real.exp ((L + 1) * h) = min δ 1 := by
      rw [η_def, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have η_pos : 0 < η := mul_pos (lt_min δ_pos one_pos) (Real.exp_pos _)
    have small := perturbed η η_pos (by rw [scaled]; exact min_le_right _ _) x inside
    have bump := mul_le_mul_of_nonneg_left (growth x inside) η_pos.le
    rw [scaled] at bump
    linarith [min_le_left δ 1]
  exact ⟨bounded, bounded.trans (B_le x inside)⟩

/-- Handoff: the substep endpoint radius is bounded by any upper of the barrier at `h`. -/
theorem substep_handoff {nu D V ε r₀ r₁ b h t₀ : ℝ} {R : ℝ → ℝ}
    (viscous : 0 < nu) (damping : 0 ≤ D) (velocity : 0 ≤ V) (forcing : 0 ≤ ε) (radius : 0 ≤ r₀)
    (duration : 0 ≤ h) (continuous : ContinuousOn R (Icc t₀ (t₀ + h))) (initial : R t₀ ≤ r₀)
    (slope_bound : ∀ x ∈ Ico t₀ (t₀ + h), ∀ q, polynomial nu D V ε (R x) < q →
      ∃ᶠ z in 𝓝[>] x, slope R x z < q)
    (check : gronwallBound r₀ (rate nu D V b) ε h ≤ b)
    (handoff_check : gronwallBound r₀ (rate nu D V b) ε h ≤ r₁) : R (t₀ + h) ≤ r₁ := by
  have endpoint := (barrier_comparison viscous damping velocity forcing radius continuous initial
    slope_bound check (t₀ + h) ⟨by linarith, le_rfl⟩).1
  rw [add_sub_cancel_left] at endpoint
  exact endpoint.trans handoff_check

/-- Real operands of one substep: start time, length, velocity, derivative and residual
uppers, incoming radius and barrier. -/
structure Substep where
  start : ℝ
  h : ℝ
  V : ℝ
  D : ℝ
  ε : ℝ
  r : ℝ
  b : ℝ

/-- Admission: positive length and nonnegative operands. -/
def Substep.Admitted (s : Substep) : Prop :=
  0 < s.h ∧ 0 ≤ s.V ∧ 0 ≤ s.D ∧ 0 ≤ s.ε ∧ 0 ≤ s.r

/-- The barrier value at the end of the substep. -/
noncomputable def Substep.bound (nu : ℝ) (s : Substep) : ℝ :=
  gronwallBound s.r (rate nu s.D s.V s.b) s.ε s.h

/-- A chain of `m` substeps. Index `m` carries only the terminal radius `(step m).r` and the
terminal time `(step m).start`. -/
structure Chain (nu : ℝ) (m : ℕ) where
  step : ℕ → Substep
  admitted : ∀ i < m, (step i).Admitted
  consecutive : ∀ i < m, (step (i + 1)).start = (step i).start + (step i).h
  barrier : ∀ i < m, (step i).bound nu ≤ (step i).b
  handoff : ∀ i < m, (step i).bound nu ≤ (step (i + 1)).r

namespace Chain

variable {nu : ℝ} {m : ℕ}

/-- The `i`-th checking time. -/
def time (c : Chain nu m) (i : ℕ) : ℝ := (c.step i).start

theorem time_mono (c : Chain nu m) {i j : ℕ} (ordered : i ≤ j) (bounded : j ≤ m) :
    c.time i ≤ c.time j := by
  induction j, ordered using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ previous =>
    have inside : j < m := bounded
    have step : c.time (j + 1) = c.time j + (c.step j).h := c.consecutive j inside
    linarith [previous inside.le, (c.admitted j inside).1]

theorem substep_subset (c : Chain nu m) {i : ℕ} (inside : i < m) :
    Icc (c.time i) (c.time i + (c.step i).h) ⊆ Icc (c.time 0) (c.time m) := by
  refine Icc_subset_Icc (c.time_mono (Nat.zero_le i) inside.le) ?_
  have step : c.time (i + 1) = c.time i + (c.step i).h := c.consecutive i inside
  rw [← step]
  exact c.time_mono inside le_rfl

/-- Chained continuation: every checking radius, including the terminal one, bounds `R` at
its time, and each barrier bounds `R` on its closed substep. -/
theorem continuation (c : Chain nu m) {R : ℝ → ℝ} (viscous : 0 < nu)
    (continuous : ContinuousOn R (Icc (c.time 0) (c.time m)))
    (slope_bound : ∀ i < m, ∀ x ∈ Ico (c.time i) (c.time i + (c.step i).h), ∀ q,
      polynomial nu (c.step i).D (c.step i).V (c.step i).ε (R x) < q →
        ∃ᶠ z in 𝓝[>] x, slope R x z < q)
    (initial : R (c.time 0) ≤ (c.step 0).r) :
    (∀ i ≤ m, R (c.time i) ≤ (c.step i).r) ∧
      ∀ i < m, ∀ x ∈ Icc (c.time i) (c.time i + (c.step i).h), R x ≤ (c.step i).b := by
  have radii : ∀ i ≤ m, R (c.time i) ≤ (c.step i).r := by
    intro i
    induction i with
    | zero => exact fun _ => initial
    | succ i previous =>
      intro bounded
      have inside : i < m := bounded
      obtain ⟨_, velocity, damping, forcing, radius⟩ := c.admitted i inside
      have step : c.time (i + 1) = c.time i + (c.step i).h := c.consecutive i inside
      rw [step]
      exact substep_handoff viscous damping velocity forcing radius (c.admitted i inside).1.le
        (continuous.mono (c.substep_subset inside)) (previous inside.le) (slope_bound i inside)
        (c.barrier i inside) (c.handoff i inside)
  refine ⟨radii, fun i inside x within => ?_⟩
  obtain ⟨_, velocity, damping, forcing, radius⟩ := c.admitted i inside
  exact (barrier_comparison viscous damping velocity forcing radius
    (continuous.mono (c.substep_subset inside)) (radii i inside.le) (slope_bound i inside)
    (c.barrier i inside) x within).2

/-- The terminal radius bounds `R` at the terminal time. -/
theorem terminal (c : Chain nu m) {R : ℝ → ℝ} (viscous : 0 < nu)
    (continuous : ContinuousOn R (Icc (c.time 0) (c.time m)))
    (slope_bound : ∀ i < m, ∀ x ∈ Ico (c.time i) (c.time i + (c.step i).h), ∀ q,
      polynomial nu (c.step i).D (c.step i).V (c.step i).ε (R x) < q →
        ∃ᶠ z in 𝓝[>] x, slope R x z < q)
    (initial : R (c.time 0) ≤ (c.step 0).r) : R (c.time m) ≤ (c.step m).r :=
  (c.continuation viscous continuous slope_bound initial).1 m le_rfl

end Chain

/-- Taylor polynomial of degree `n - 1` plus the Lagrange-type tail upper of `Real.exp_bound'`. -/
noncomputable def taylorUpper (n : ℕ) (x : ℝ) : ℝ :=
  (∑ m ∈ Finset.range n, x ^ m / m.factorial) + x ^ n * (n + 1) / (n.factorial * n)

theorem exp_le_taylorUpper {n : ℕ} {x : ℝ} (lower : 0 ≤ x) (upper : x ≤ 1) (positive : 0 < n) :
    Real.exp x ≤ taylorUpper n x :=
  Real.exp_bound' lower upper positive

/-- The (C1) sum form `E r₀ + ε J` bounds the Gronwall barrier. -/
theorem gronwallBound_le_sum {r₀ K ε h E J : ℝ} (radius : 0 ≤ r₀) (forcing : 0 ≤ ε)
    (rate_nonneg : 0 ≤ K) (exponential : Real.exp (K * h) ≤ E)
    (positive_rate : 0 < K → (E - 1) / K ≤ J) (zero_rate : K = 0 → h ≤ J) :
    gronwallBound r₀ K ε h ≤ E * r₀ + ε * J := by
  rcases rate_nonneg.eq_or_lt with zero | positive
  · subst zero
    have one : 1 ≤ E := by simpa using exponential
    rw [gronwallBound_K0]
    nlinarith [mul_le_mul_of_nonneg_left (zero_rate rfl) forcing]
  · rw [gronwallBound_of_K_ne_0 positive.ne']
    have ratio : (Real.exp (K * h) - 1) / K ≤ (E - 1) / K :=
      div_le_div_of_nonneg_right (by linarith) positive.le
    have split : r₀ * Real.exp (K * h) + ε / K * (Real.exp (K * h) - 1) =
        r₀ * Real.exp (K * h) + ε * ((Real.exp (K * h) - 1) / K) := by ring
    show r₀ * Real.exp (K * h) + ε / K * (Real.exp (K * h) - 1) ≤ E * r₀ + ε * J
    rw [split]
    nlinarith [mul_le_mul_of_nonneg_left (ratio.trans (positive_rate positive)) forcing,
      mul_le_mul_of_nonneg_left exponential radius]

/-- Rational copy of `taylorUpper`. -/
def taylorUpperQ (n : ℕ) (x : ℚ) : ℚ :=
  (∑ m ∈ Finset.range n, x ^ m / m.factorial) + x ^ n * (n + 1) / (n.factorial * n)

theorem taylorUpperQ_cast (n : ℕ) (x : ℚ) : ((taylorUpperQ n x : ℚ) : ℝ) = taylorUpper n x := by
  simp [taylorUpperQ, taylorUpper]

/-- Exact rational substep contract, matching the finite checker. The operand `alpha` is a
nonnegative rational upper for the rate. For `0 < alpha` the checks use the cleared form
`alpha * Z` of `Z = E r₀ + ε (E - 1) / alpha`; for `alpha = 0` they are `r₀ + ε h ≤ b` and
`r₀ + ε h ≤ r₁`. -/
structure SubstepContract (nu : ℚ) where
  h : ℚ
  V : ℚ
  D : ℚ
  ε : ℚ
  r₀ : ℚ
  b : ℚ
  r₁ : ℚ
  alpha : ℚ
  E : ℚ
  n : ℕ
  viscous : 0 < nu
  step_nonneg : 0 ≤ h
  velocity_nonneg : 0 ≤ V
  damping_nonneg : 0 ≤ D
  residual_nonneg : 0 ≤ ε
  radius_nonneg : 0 ≤ r₀
  barrier_nonneg : 0 ≤ b
  handoff_nonneg : 0 ≤ r₁
  order_pos : 0 < n
  alpha_nonneg : 0 ≤ alpha
  alpha_upper : (V + b) ^ 2 ≤ 4 * nu * (alpha - D)
  exponent : 0 ≤ h * alpha ∧ h * alpha ≤ 1
  exp_upper : taylorUpperQ n (h * alpha) ≤ E
  barrier : (0 < alpha ∧ alpha * E * r₀ + ε * (E - 1) ≤ alpha * b) ∨
    (alpha = 0 ∧ r₀ + ε * h ≤ b)
  handoff : (0 < alpha ∧ alpha * E * r₀ + ε * (E - 1) ≤ alpha * r₁) ∨
    (alpha = 0 ∧ r₀ + ε * h ≤ r₁)

/-- The contract's two-case check against a rational target `y` bounds the Gronwall barrier
with rate `alpha`. -/
theorem SubstepContract.bound_le {nu : ℚ} (c : SubstepContract nu) {y : ℚ}
    (check : (0 < c.alpha ∧ c.alpha * c.E * c.r₀ + c.ε * (c.E - 1) ≤ c.alpha * y) ∨
      (c.alpha = 0 ∧ c.r₀ + c.ε * c.h ≤ y)) :
    gronwallBound (c.r₀ : ℝ) c.alpha c.ε c.h ≤ y := by
  have radius : (0 : ℝ) ≤ c.r₀ := by exact_mod_cast c.radius_nonneg
  have forcing : (0 : ℝ) ≤ c.ε := by exact_mod_cast c.residual_nonneg
  have lower : (0 : ℝ) ≤ c.h * c.alpha := by exact_mod_cast c.exponent.1
  have unit : (c.h : ℝ) * c.alpha ≤ 1 := by exact_mod_cast c.exponent.2
  have taylor : taylorUpper c.n ((c.h : ℝ) * c.alpha) ≤ c.E := by
    have cast : ((taylorUpperQ c.n (c.h * c.alpha) : ℚ) : ℝ) ≤ c.E := by
      exact_mod_cast c.exp_upper
    rwa [taylorUpperQ_cast, Rat.cast_mul] at cast
  have exponential : Real.exp (c.alpha * c.h) ≤ c.E := by
    rw [mul_comm]
    exact (exp_le_taylorUpper lower unit c.order_pos).trans taylor
  rcases check with ⟨positive, cleared⟩ | ⟨zero, linear⟩
  · have alpha_pos : (0 : ℝ) < c.alpha := by exact_mod_cast positive
    have sum := gronwallBound_le_sum (J := ((c.E : ℝ) - 1) / c.alpha) radius forcing
      alpha_pos.le exponential (fun _ => le_rfl) (fun zero => absurd zero alpha_pos.ne')
    have cast : (c.alpha : ℝ) * c.E * c.r₀ + c.ε * (c.E - 1) ≤ c.alpha * y := by
      exact_mod_cast cleared
    have identity : (c.E : ℝ) * c.r₀ + c.ε * ((c.E - 1) / c.alpha) =
        ((c.alpha : ℝ) * c.E * c.r₀ + c.ε * (c.E - 1)) / c.alpha := by
      field_simp
    refine sum.trans ?_
    rw [identity, div_le_iff₀ alpha_pos]
    linarith
  · have zero_cast : (c.alpha : ℝ) = 0 := by exact_mod_cast zero
    rw [zero_cast, gronwallBound_K0]
    show (c.r₀ : ℝ) + c.ε * c.h ≤ y
    exact_mod_cast linear

/-- The cast contract discharges the real barrier and handoff checks. -/
theorem substep_real {nu : ℚ} (c : SubstepContract nu) :
    gronwallBound (c.r₀ : ℝ) (rate nu c.D c.V c.b) c.ε c.h ≤ c.b ∧
      gronwallBound (c.r₀ : ℝ) (rate nu c.D c.V c.b) c.ε c.h ≤ c.r₁ := by
  have viscous : (0 : ℝ) < nu := by exact_mod_cast c.viscous
  have radius : (0 : ℝ) ≤ c.r₀ := by exact_mod_cast c.radius_nonneg
  have forcing : (0 : ℝ) ≤ c.ε := by exact_mod_cast c.residual_nonneg
  have duration : (0 : ℝ) ≤ c.h := by exact_mod_cast c.step_nonneg
  have upper : ((c.V : ℝ) + c.b) ^ 2 ≤ 4 * nu * (c.alpha - c.D) := by
    exact_mod_cast c.alpha_upper
  have rate_le : rate nu c.D c.V c.b ≤ c.alpha := by
    unfold rate
    have : ((c.V : ℝ) + c.b) ^ 2 / (4 * nu) ≤ c.alpha - c.D :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have monotone := gronwallBound_mono_rate radius forcing duration rate_le
  exact ⟨monotone.trans (c.bound_le c.barrier), monotone.trans (c.bound_le c.handoff)⟩

/-- Probe: a zero-rate contract with zero operands is admitted and discharges its checks. -/
example : ∃ c : SubstepContract (1 / 20), c.alpha = 0 ∧
    gronwallBound (c.r₀ : ℝ) (rate ((1 / 20 : ℚ) : ℝ) c.D c.V c.b) c.ε c.h ≤ c.b ∧
      gronwallBound (c.r₀ : ℝ) (rate ((1 / 20 : ℚ) : ℝ) c.D c.V c.b) c.ε c.h ≤ c.r₁ :=
  let c : SubstepContract (1 / 20) :=
    { h := 1 / 800, V := 0, D := 0, ε := 0, r₀ := 0, b := 0, r₁ := 0, alpha := 0, E := 1,
      n := 1, viscous := by norm_num, step_nonneg := by norm_num, velocity_nonneg := le_rfl,
      damping_nonneg := le_rfl, residual_nonneg := le_rfl, radius_nonneg := le_rfl,
      barrier_nonneg := le_rfl, handoff_nonneg := le_rfl, order_pos := Nat.one_pos,
      alpha_nonneg := le_rfl, alpha_upper := by norm_num, exponent := by norm_num,
      exp_upper := by norm_num [taylorUpperQ], barrier := Or.inr ⟨rfl, by norm_num⟩,
      handoff := Or.inr ⟨rfl, by norm_num⟩ }
  ⟨c, rfl, substep_real c⟩

/-- A chain assembled from rational contracts at times `t` with `t (i + 1) = t i + h i`. -/
noncomputable def Chain.ofContracts {nu : ℚ} (m : ℕ) (c : ℕ → SubstepContract nu) (t : ℕ → ℝ)
    (consecutive : ∀ i < m, t (i + 1) = t i + (c i).h) (positive : ∀ i < m, 0 < (c i).h)
    (linked : ∀ i < m, (c i).r₁ = (c (i + 1)).r₀) : Chain nu m where
  step i := ⟨t i, (c i).h, (c i).V, (c i).D, (c i).ε, (c i).r₀, (c i).b⟩
  admitted i inside := ⟨Rat.cast_pos.mpr (positive i inside),
    Rat.cast_nonneg.mpr (c i).velocity_nonneg, Rat.cast_nonneg.mpr (c i).damping_nonneg,
    Rat.cast_nonneg.mpr (c i).residual_nonneg, Rat.cast_nonneg.mpr (c i).radius_nonneg⟩
  consecutive i inside := consecutive i inside
  barrier i _ := (substep_real (c i)).1
  handoff i inside := by
    have link : ((c i).r₁ : ℝ) = (c (i + 1)).r₀ := by exact_mod_cast linked i inside
    exact (substep_real (c i)).2.trans_eq link

/-- Terminal bound for a chain of rational contracts. -/
theorem Chain.terminal_ofContracts {nu : ℚ} (m : ℕ) (c : ℕ → SubstepContract nu) (t : ℕ → ℝ)
    (consecutive : ∀ i < m, t (i + 1) = t i + (c i).h) (positive : ∀ i < m, 0 < (c i).h)
    (linked : ∀ i < m, (c i).r₁ = (c (i + 1)).r₀) {R : ℝ → ℝ}
    (continuous : ContinuousOn R (Icc (t 0) (t m)))
    (slope_bound : ∀ i < m, ∀ x ∈ Ico (t i) (t i + (c i).h), ∀ q,
      polynomial nu (c i).D (c i).V (c i).ε (R x) < q → ∃ᶠ z in 𝓝[>] x, slope R x z < q)
    (initial : R (t 0) ≤ (c 0).r₀) : R (t m) ≤ (c m).r₀ :=
  (Chain.ofContracts m c t consecutive positive linked).terminal
    (by exact_mod_cast (c 0).viscous) continuous slope_bound initial

/-! ### Truncation -/

namespace Chain

variable {nu : ℝ} {m : ℕ}

/-- The first `j` substeps of a chain; index `j` keeps its start and radius. -/
def «prefix» (c : Chain nu m) (j : ℕ) (hj : j ≤ m) : Chain nu j where
  step := c.step
  admitted i hi := c.admitted i (lt_of_lt_of_le hi hj)
  consecutive i hi := c.consecutive i (lt_of_lt_of_le hi hj)
  barrier i hi := c.barrier i (lt_of_lt_of_le hi hj)
  handoff i hi := c.handoff i (lt_of_lt_of_le hi hj)

/-- Substeps of the chain cut at `t` inside substep `i`: earlier substeps unchanged, substep
`i` shortened to width `t - time i`, and a terminal node at `t` carrying the shortened
barrier value. -/
noncomputable def cutStep (c : Chain nu m) (i : ℕ) (t : ℝ) (j : ℕ) : Substep :=
  if j < i then c.step j
  else if j = i then { c.step i with h := t - c.time i }
  else { c.step i with start := t, r := Substep.bound nu { c.step i with h := t - c.time i } }

theorem cutStep_lt (c : Chain nu m) {i j : ℕ} (t : ℝ) (h : j < i) :
    c.cutStep i t j = c.step j := if_pos h

theorem cutStep_self (c : Chain nu m) (i : ℕ) (t : ℝ) :
    c.cutStep i t i = { c.step i with h := t - c.time i } := by
  simp [cutStep]

theorem cutStep_succ (c : Chain nu m) (i : ℕ) (t : ℝ) :
    c.cutStep i t (i + 1) =
      { c.step i with start := t, r := Substep.bound nu { c.step i with h := t - c.time i } } := by
  simp [cutStep]

/-- The chain cut at `t ∈ (time i, time i + h i]`. The shortened barrier value is at most the
full one by monotonicity of the Gronwall bound in time, hence at most `b i`. -/
noncomputable def cut (c : Chain nu m) (viscous : 0 < nu) {i : ℕ} (hi : i < m) {t : ℝ}
    (lower : c.time i < t) (upper : t ≤ c.time i + (c.step i).h) : Chain nu (i + 1) where
  step := c.cutStep i t
  admitted j hj := by
    rcases Nat.lt_or_ge j i with lt | ge
    · rw [cutStep_lt c t lt]
      exact c.admitted j (lt.trans hi)
    · obtain rfl : j = i := by omega
      rw [cutStep_self]
      obtain ⟨_, velocity, damping, forcing, radius⟩ := c.admitted j hi
      exact ⟨sub_pos.mpr lower, velocity, damping, forcing, radius⟩
  consecutive j hj := by
    rcases Nat.lt_or_ge j i with lt | ge
    · rw [cutStep_lt c t lt]
      rcases Nat.lt_or_ge (j + 1) i with lt' | ge'
      · rw [cutStep_lt c t lt']
        exact c.consecutive j (lt.trans hi)
      · obtain rfl : j + 1 = i := by omega
        rw [cutStep_self]
        exact c.consecutive j (lt.trans hi)
    · obtain rfl : j = i := by omega
      rw [cutStep_succ, cutStep_self]
      show t = c.time j + (t - c.time j)
      ring
  barrier j hj := by
    rcases Nat.lt_or_ge j i with lt | ge
    · rw [cutStep_lt c t lt]
      exact c.barrier j (lt.trans hi)
    · obtain rfl : j = i := by omega
      rw [cutStep_self]
      obtain ⟨_, _, damping, forcing, radius⟩ := c.admitted j hi
      exact (gronwallBound_mono radius forcing (rate_nonneg viscous damping)
        (show t - c.time j ≤ (c.step j).h by linarith)).trans (c.barrier j hi)
  handoff j hj := by
    rcases Nat.lt_or_ge j i with lt | ge
    · rw [cutStep_lt c t lt]
      rcases Nat.lt_or_ge (j + 1) i with lt' | ge'
      · rw [cutStep_lt c t lt']
        exact c.handoff j (lt.trans hi)
      · obtain rfl : j + 1 = i := by omega
        rw [cutStep_self]
        exact c.handoff j (lt.trans hi)
    · obtain rfl : j = i := by omega
      rw [cutStep_succ, cutStep_self]

/-- Every point of `(time 0, time m]` lies in `(time i, time i + h i]` for some `i < m`. -/
theorem locate (c : Chain nu m) {t : ℝ} (lower : c.time 0 < t) (upper : t ≤ c.time m) :
    ∃ i < m, c.time i < t ∧ t ≤ c.time i + (c.step i).h := by
  classical
  have exists_node : ∃ j, t ≤ c.time j ∧ j ≤ m := ⟨m, upper, le_rfl⟩
  have spec := Nat.find_spec exists_node
  have nonzero : Nat.find exists_node ≠ 0 := fun zero => by
    rw [zero] at spec
    linarith [spec.1]
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
  have below := Nat.find_min exists_node (show i < Nat.find exists_node by omega)
  rw [hi] at spec
  have inside : i < m := by omega
  refine ⟨i, inside, lt_of_not_ge fun h => below ⟨h, inside.le⟩, ?_⟩
  exact le_of_le_of_eq spec.1 (c.consecutive i inside)

/-- Cover: every point of `[time 0, time m]` lies in some closed substep, for `0 < m`. -/
theorem cover (c : Chain nu m) (positive : 0 < m) {x : ℝ}
    (hx : x ∈ Icc (c.time 0) (c.time m)) :
    ∃ i < m, x ∈ Icc (c.time i) (c.time i + (c.step i).h) := by
  rcases hx.1.eq_or_lt with start | later
  · exact ⟨0, positive, ⟨start.le, by linarith [(c.admitted 0 positive).1, start.ge]⟩⟩
  · obtain ⟨i, hi, below, above⟩ := c.locate later hx.2
    exact ⟨i, hi, below.le, above⟩

/-- Truncation at `t ∈ (time 0, time m]`: a chain of `i + 1` substeps ending exactly at `t`,
equal to `c` before `i`, with substep `i` cut to width `t - time i`, and whose closed substeps
lie in those of `c`. -/
theorem truncate (c : Chain nu m) (viscous : 0 < nu) {t : ℝ} (lower : c.time 0 < t)
    (upper : t ≤ c.time m) :
    ∃ i < m, c.time i < t ∧ t ≤ c.time i + (c.step i).h ∧ ∃ d : Chain nu (i + 1),
      d.time 0 = c.time 0 ∧ d.time (i + 1) = t ∧ (∀ j < i, d.step j = c.step j) ∧
      d.step i = { c.step i with h := t - c.time i } ∧
      ∀ j < i + 1, Icc (d.time j) (d.time j + (d.step j).h) ⊆
        Icc (c.time j) (c.time j + (c.step j).h) := by
  obtain ⟨i, hi, below, above⟩ := c.locate lower upper
  refine ⟨i, hi, below, above, c.cut viscous hi below above, ?_, ?_,
    fun j hj => c.cutStep_lt t hj, c.cutStep_self i t, fun j hj => ?_⟩
  · rcases Nat.eq_zero_or_pos i with zero | positive
    · subst zero
      show (c.cutStep 0 t 0).start = _
      rw [cutStep_self]
      rfl
    · show (c.cutStep i t 0).start = _
      rw [cutStep_lt c t positive]
      rfl
  · show (c.cutStep i t (i + 1)).start = t
    rw [cutStep_succ]
  · show Icc (c.cutStep i t j).start ((c.cutStep i t j).start + (c.cutStep i t j).h) ⊆ _
    rcases Nat.lt_or_ge j i with lt | ge
    · rw [cutStep_lt c t lt]
      rfl
    · obtain rfl : j = i := by omega
      rw [cutStep_self]
      exact Icc_subset_Icc le_rfl (show c.time j + (t - c.time j) ≤ _ by linarith)

/-- The error at `t ∈ (time 0, time m]` is at most the barrier of a substep containing `t`,
from continuity and the slope condition on `[time 0, t]` only. -/
theorem bound_at (c : Chain nu m) {R : ℝ → ℝ} (viscous : 0 < nu) {t : ℝ}
    (lower : c.time 0 < t) (upper : t ≤ c.time m)
    (continuous : ContinuousOn R (Icc (c.time 0) t))
    (slope_bound : ∀ i < m, ∀ x ∈ Ico (c.time i) (c.time i + (c.step i).h), x < t → ∀ q,
      polynomial nu (c.step i).D (c.step i).V (c.step i).ε (R x) < q →
        ∃ᶠ z in 𝓝[>] x, slope R x z < q)
    (initial : R (c.time 0) ≤ (c.step 0).r) :
    ∃ i < m, t ∈ Icc (c.time i) (c.time i + (c.step i).h) ∧ R t ≤ (c.step i).b := by
  obtain ⟨i, hi, below, above, d, start, finish, before, last, -⟩ :=
    c.truncate viscous lower upper
  have slope' : ∀ j < i + 1, ∀ x ∈ Ico (d.time j) (d.time j + (d.step j).h), ∀ q,
      polynomial nu (d.step j).D (d.step j).V (d.step j).ε (R x) < q →
        ∃ᶠ z in 𝓝[>] x, slope R x z < q := by
    intro j hj x hx q hq
    change x ∈ Ico (d.step j).start ((d.step j).start + (d.step j).h) at hx
    rcases Nat.lt_or_ge j i with lt | ge
    · rw [before j lt] at hx hq
      have node : c.time (j + 1) ≤ c.time i := c.time_mono lt hi.le
      have step : c.time (j + 1) = c.time j + (c.step j).h := c.consecutive j (lt.trans hi)
      have hstart : (c.step j).start = c.time j := rfl
      exact slope_bound j (lt.trans hi) x hx (by linarith [hx.2]) q hq
    · obtain rfl : j = i := by omega
      rw [last] at hx hq
      change x ∈ Ico (c.time j) (c.time j + (t - c.time j)) at hx
      exact slope_bound j hi x ⟨hx.1, by linarith [hx.2]⟩ (by linarith [hx.2]) q hq
  have initial' : R (d.time 0) ≤ (d.step 0).r := by
    rw [start]
    rcases Nat.eq_zero_or_pos i with zero | positive
    · subst zero
      rw [last]
      exact initial
    · rw [before 0 positive]
      exact initial
  have result := d.continuation viscous (by rw [start, finish]; exact continuous) slope'
    initial'
  have inside : t ∈ Icc (d.time i) (d.time i + (d.step i).h) := by
    change t ∈ Icc (d.step i).start ((d.step i).start + (d.step i).h)
    rw [last]
    change t ∈ Icc (c.time i) (c.time i + (t - c.time i))
    exact ⟨below.le, by linarith⟩
  have bound := result.2 i (Nat.lt_succ_self i) t inside
  rw [last] at bound
  exact ⟨i, hi, ⟨below.le, above⟩, bound⟩

end Chain

/-! ### The convection factor

The kernel factor `C` of `Kernel.bilinear_estimate_kernel` scales the three convection terms of
the majorant: `rateC nu C D V b = C D + (C (V + b))^2 / (4 nu)` and `polynomialC`, matching the
Rust check `(C (V + b))^2 ≤ 4 nu (alpha - C D)`. At `C = 1` they are `rate` and `polynomial`;
for `0 < C` they are `rate` and `polynomial` at viscosity `nu / C^2` and damping `C D`, which
transports the comparison theorems. -/

/-- The substep rate `C D + (C (V + b))² / (4ν)` with convection factor `C`. -/
noncomputable def rateC (nu C D V b : ℝ) : ℝ := C * D + (C * (V + b)) ^ 2 / (4 * nu)

/-- The error polynomial with convection factor `C`. -/
noncomputable def polynomialC (nu C D V ε r : ℝ) : ℝ :=
  ε + (C * D + (C * (V + r)) ^ 2 / (4 * nu)) * r

theorem rateC_one (nu D V b : ℝ) : rateC nu 1 D V b = rate nu D V b := by
  simp [rateC, rate]

theorem polynomialC_one (nu D V ε r : ℝ) : polynomialC nu 1 D V ε r = polynomial nu D V ε r := by
  simp [polynomialC, polynomial]

theorem rateC_eq {nu C D V b : ℝ} (positive : C ≠ 0) :
    rateC nu C D V b = rate (nu / C ^ 2) (C * D) V b := by
  unfold rateC rate
  field_simp

theorem polynomialC_eq (nu C D V ε r : ℝ) :
    polynomialC nu C D V ε r = polynomial (nu / C ^ 2) (C * D) V ε r := by
  unfold polynomialC polynomial
  field_simp

theorem rateC_nonneg {nu C D V b : ℝ} (viscous : 0 < nu) (positive : 0 < C) (damping : 0 ≤ D) :
    0 ≤ rateC nu C D V b := by
  rw [rateC_eq positive.ne']
  exact rate_nonneg (div_pos viscous (by positivity)) (mul_nonneg positive.le damping)

/-- `barrier_comparison` with convection factor `0 < C`. -/
theorem barrier_comparisonC {nu C D V ε r₀ b h t₀ : ℝ} {R : ℝ → ℝ}
    (viscous : 0 < nu) (positive : 0 < C) (damping : 0 ≤ D) (velocity : 0 ≤ V)
    (forcing : 0 ≤ ε) (radius : 0 ≤ r₀)
    (continuous : ContinuousOn R (Icc t₀ (t₀ + h))) (initial : R t₀ ≤ r₀)
    (slope_bound : ∀ x ∈ Ico t₀ (t₀ + h), ∀ q, polynomialC nu C D V ε (R x) < q →
      ∃ᶠ z in 𝓝[>] x, slope R x z < q)
    (check : gronwallBound r₀ (rateC nu C D V b) ε h ≤ b) :
    ∀ x ∈ Icc t₀ (t₀ + h), R x ≤ gronwallBound r₀ (rateC nu C D V b) ε (x - t₀) ∧ R x ≤ b := by
  simp only [polynomialC_eq] at slope_bound
  rw [rateC_eq positive.ne'] at check ⊢
  exact barrier_comparison (div_pos viscous (by positivity)) (mul_nonneg positive.le damping)
    velocity forcing radius continuous initial slope_bound check

/-- `substep_handoff` with convection factor `0 < C`. -/
theorem substep_handoffC {nu C D V ε r₀ r₁ b h t₀ : ℝ} {R : ℝ → ℝ}
    (viscous : 0 < nu) (positive : 0 < C) (damping : 0 ≤ D) (velocity : 0 ≤ V)
    (forcing : 0 ≤ ε) (radius : 0 ≤ r₀)
    (duration : 0 ≤ h) (continuous : ContinuousOn R (Icc t₀ (t₀ + h))) (initial : R t₀ ≤ r₀)
    (slope_bound : ∀ x ∈ Ico t₀ (t₀ + h), ∀ q, polynomialC nu C D V ε (R x) < q →
      ∃ᶠ z in 𝓝[>] x, slope R x z < q)
    (check : gronwallBound r₀ (rateC nu C D V b) ε h ≤ b)
    (handoff_check : gronwallBound r₀ (rateC nu C D V b) ε h ≤ r₁) : R (t₀ + h) ≤ r₁ := by
  simp only [polynomialC_eq] at slope_bound
  rw [rateC_eq positive.ne'] at check handoff_check
  exact substep_handoff (div_pos viscous (by positivity)) (mul_nonneg positive.le damping)
    velocity forcing radius duration continuous initial slope_bound check handoff_check

/-- The exact rational substep contract with convection factor `C ∈ (0, 1]`, matching
`check_continuation_substep`: the rate check is `(C (V + b))² ≤ 4ν (alpha - C D)`. -/
structure SubstepContractC (nu : ℚ) where
  h : ℚ
  V : ℚ
  D : ℚ
  ε : ℚ
  r₀ : ℚ
  b : ℚ
  r₁ : ℚ
  alpha : ℚ
  E : ℚ
  n : ℕ
  C : ℚ
  viscous : 0 < nu
  step_nonneg : 0 ≤ h
  velocity_nonneg : 0 ≤ V
  damping_nonneg : 0 ≤ D
  residual_nonneg : 0 ≤ ε
  radius_nonneg : 0 ≤ r₀
  barrier_nonneg : 0 ≤ b
  handoff_nonneg : 0 ≤ r₁
  order_pos : 0 < n
  C_pos : 0 < C
  C_le_one : C ≤ 1
  alpha_nonneg : 0 ≤ alpha
  alpha_upper : (C * (V + b)) ^ 2 ≤ 4 * nu * (alpha - C * D)
  exponent : 0 ≤ h * alpha ∧ h * alpha ≤ 1
  exp_upper : taylorUpperQ n (h * alpha) ≤ E
  barrier : (0 < alpha ∧ alpha * E * r₀ + ε * (E - 1) ≤ alpha * b) ∨
    (alpha = 0 ∧ r₀ + ε * h ≤ b)
  handoff : (0 < alpha ∧ alpha * E * r₀ + ε * (E - 1) ≤ alpha * r₁) ∨
    (alpha = 0 ∧ r₀ + ε * h ≤ r₁)

/-- A unit-factor contract: `SubstepContract` is `SubstepContractC` at `C = 1`. -/
def SubstepContract.toC {nu : ℚ} (c : SubstepContract nu) : SubstepContractC nu :=
  { c with
    C := 1, C_pos := one_pos, C_le_one := le_rfl,
    alpha_upper := by simpa using c.alpha_upper }

/-- The contract read at viscosity `nu / C²` and damping `C D`, where its rate check is the
unweighted one. -/
def SubstepContractC.effective {nu : ℚ} (c : SubstepContractC nu) :
    SubstepContract (nu / c.C ^ 2) :=
  { c with
    D := c.C * c.D, viscous := div_pos c.viscous (by have := c.C_pos; positivity),
    damping_nonneg := mul_nonneg c.C_pos.le c.damping_nonneg,
    alpha_upper := by
      have positive : 0 < c.C ^ 2 := by have := c.C_pos; positivity
      have upper := c.alpha_upper
      rw [mul_pow] at upper
      rw [show 4 * (nu / c.C ^ 2) * (c.alpha - c.C * c.D) =
        4 * nu * (c.alpha - c.C * c.D) / c.C ^ 2 by ring, le_div_iff₀ positive]
      linarith [upper] }

/-- The cast contract discharges the real barrier and handoff checks at rate `rateC`. -/
theorem substep_realC {nu : ℚ} (c : SubstepContractC nu) :
    gronwallBound (c.r₀ : ℝ) (rateC nu c.C c.D c.V c.b) c.ε c.h ≤ c.b ∧
      gronwallBound (c.r₀ : ℝ) (rateC nu c.C c.D c.V c.b) c.ε c.h ≤ c.r₁ := by
  have positive : (0 : ℝ) < c.C := by exact_mod_cast c.C_pos
  have real := substep_real c.effective
  have viscosity : (((nu / c.C ^ 2 : ℚ) : ℝ)) = (nu : ℝ) / (c.C : ℝ) ^ 2 := by push_cast; ring
  have damping : ((c.effective.D : ℚ) : ℝ) = (c.C : ℝ) * c.D := by
    show (((c.C * c.D : ℚ)) : ℝ) = _
    push_cast; ring
  rw [viscosity, damping] at real
  rw [rateC_eq positive.ne']
  exact real

/-- The barrier value at the end of the substep with convection factor `C`. -/
noncomputable def Substep.boundC (nu C : ℝ) (s : Substep) : ℝ :=
  gronwallBound s.r (rateC nu C s.D s.V s.b) s.ε s.h

/-- A chain of `m` substeps with convection factors `C i > 0`; `Chain` is the case `C = 1`
(`Chain.toC`). -/
structure ChainC (nu : ℝ) (m : ℕ) where
  step : ℕ → Substep
  C : ℕ → ℝ
  admitted : ∀ i < m, (step i).Admitted
  factor_pos : ∀ i < m, 0 < C i
  consecutive : ∀ i < m, (step (i + 1)).start = (step i).start + (step i).h
  barrier : ∀ i < m, (step i).boundC nu (C i) ≤ (step i).b
  handoff : ∀ i < m, (step i).boundC nu (C i) ≤ (step (i + 1)).r

/-- A `Chain` is a `ChainC` with unit factors. -/
def Chain.toC {nu : ℝ} {m : ℕ} (c : Chain nu m) : ChainC nu m where
  step := c.step
  C _ := 1
  admitted := c.admitted
  factor_pos _ _ := one_pos
  consecutive := c.consecutive
  barrier i hi := by rw [Substep.boundC, rateC_one]; exact c.barrier i hi
  handoff i hi := by rw [Substep.boundC, rateC_one]; exact c.handoff i hi

namespace ChainC

variable {nu : ℝ} {m : ℕ}

/-- The `i`-th checking time. -/
def time (c : ChainC nu m) (i : ℕ) : ℝ := (c.step i).start

theorem time_mono (c : ChainC nu m) {i j : ℕ} (ordered : i ≤ j) (bounded : j ≤ m) :
    c.time i ≤ c.time j := by
  induction j, ordered using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ previous =>
    have inside : j < m := bounded
    have step : c.time (j + 1) = c.time j + (c.step j).h := c.consecutive j inside
    linarith [previous inside.le, (c.admitted j inside).1]

theorem substep_subset (c : ChainC nu m) {i : ℕ} (inside : i < m) :
    Icc (c.time i) (c.time i + (c.step i).h) ⊆ Icc (c.time 0) (c.time m) := by
  refine Icc_subset_Icc (c.time_mono (Nat.zero_le i) inside.le) ?_
  have step : c.time (i + 1) = c.time i + (c.step i).h := c.consecutive i inside
  rw [← step]
  exact c.time_mono inside le_rfl

/-- `Chain.continuation` with per-substep convection factors. -/
theorem continuation (c : ChainC nu m) {R : ℝ → ℝ} (viscous : 0 < nu)
    (continuous : ContinuousOn R (Icc (c.time 0) (c.time m)))
    (slope_bound : ∀ i < m, ∀ x ∈ Ico (c.time i) (c.time i + (c.step i).h), ∀ q,
      polynomialC nu (c.C i) (c.step i).D (c.step i).V (c.step i).ε (R x) < q →
        ∃ᶠ z in 𝓝[>] x, slope R x z < q)
    (initial : R (c.time 0) ≤ (c.step 0).r) :
    (∀ i ≤ m, R (c.time i) ≤ (c.step i).r) ∧
      ∀ i < m, ∀ x ∈ Icc (c.time i) (c.time i + (c.step i).h), R x ≤ (c.step i).b := by
  have radii : ∀ i ≤ m, R (c.time i) ≤ (c.step i).r := by
    intro i
    induction i with
    | zero => exact fun _ => initial
    | succ i previous =>
      intro bounded
      have inside : i < m := bounded
      obtain ⟨_, velocity, damping, forcing, radius⟩ := c.admitted i inside
      have step : c.time (i + 1) = c.time i + (c.step i).h := c.consecutive i inside
      rw [step]
      exact substep_handoffC viscous (c.factor_pos i inside) damping velocity forcing radius
        (c.admitted i inside).1.le (continuous.mono (c.substep_subset inside))
        (previous inside.le) (slope_bound i inside) (c.barrier i inside) (c.handoff i inside)
  refine ⟨radii, fun i inside x within => ?_⟩
  obtain ⟨_, velocity, damping, forcing, radius⟩ := c.admitted i inside
  exact (barrier_comparisonC viscous (c.factor_pos i inside) damping velocity forcing radius
    (continuous.mono (c.substep_subset inside)) (radii i inside.le) (slope_bound i inside)
    (c.barrier i inside) x within).2

/-- The terminal radius bounds `R` at the terminal time. -/
theorem terminal (c : ChainC nu m) {R : ℝ → ℝ} (viscous : 0 < nu)
    (continuous : ContinuousOn R (Icc (c.time 0) (c.time m)))
    (slope_bound : ∀ i < m, ∀ x ∈ Ico (c.time i) (c.time i + (c.step i).h), ∀ q,
      polynomialC nu (c.C i) (c.step i).D (c.step i).V (c.step i).ε (R x) < q →
        ∃ᶠ z in 𝓝[>] x, slope R x z < q)
    (initial : R (c.time 0) ≤ (c.step 0).r) : R (c.time m) ≤ (c.step m).r :=
  (c.continuation viscous continuous slope_bound initial).1 m le_rfl

/-- `Chain.cutStep` with the factor of substep `i` in the shortened barrier value. -/
noncomputable def cutStep (c : ChainC nu m) (i : ℕ) (t : ℝ) (j : ℕ) : Substep :=
  if j < i then c.step j
  else if j = i then { c.step i with h := t - c.time i }
  else
    { c.step i with
      start := t, r := Substep.boundC nu (c.C i) { c.step i with h := t - c.time i } }

theorem cutStep_lt (c : ChainC nu m) {i j : ℕ} (t : ℝ) (h : j < i) :
    c.cutStep i t j = c.step j := if_pos h

theorem cutStep_self (c : ChainC nu m) (i : ℕ) (t : ℝ) :
    c.cutStep i t i = { c.step i with h := t - c.time i } := by
  simp [cutStep]

theorem cutStep_succ (c : ChainC nu m) (i : ℕ) (t : ℝ) :
    c.cutStep i t (i + 1) =
      { c.step i with
        start := t, r := Substep.boundC nu (c.C i) { c.step i with h := t - c.time i } } := by
  simp [cutStep]

/-- The chain cut at `t ∈ (time i, time i + h i]`, with the same factors. -/
noncomputable def cut (c : ChainC nu m) (viscous : 0 < nu) {i : ℕ} (hi : i < m) {t : ℝ}
    (lower : c.time i < t) (upper : t ≤ c.time i + (c.step i).h) : ChainC nu (i + 1) where
  step := c.cutStep i t
  C := c.C
  admitted j hj := by
    rcases Nat.lt_or_ge j i with lt | ge
    · rw [cutStep_lt c t lt]
      exact c.admitted j (lt.trans hi)
    · obtain rfl : j = i := by omega
      rw [cutStep_self]
      obtain ⟨_, velocity, damping, forcing, radius⟩ := c.admitted j hi
      exact ⟨sub_pos.mpr lower, velocity, damping, forcing, radius⟩
  factor_pos j hj := c.factor_pos j (by omega)
  consecutive j hj := by
    rcases Nat.lt_or_ge j i with lt | ge
    · rw [cutStep_lt c t lt]
      rcases Nat.lt_or_ge (j + 1) i with lt' | ge'
      · rw [cutStep_lt c t lt']
        exact c.consecutive j (lt.trans hi)
      · obtain rfl : j + 1 = i := by omega
        rw [cutStep_self]
        exact c.consecutive j (lt.trans hi)
    · obtain rfl : j = i := by omega
      rw [cutStep_succ, cutStep_self]
      show t = c.time j + (t - c.time j)
      ring
  barrier j hj := by
    rcases Nat.lt_or_ge j i with lt | ge
    · rw [cutStep_lt c t lt]
      exact c.barrier j (lt.trans hi)
    · obtain rfl : j = i := by omega
      rw [cutStep_self]
      obtain ⟨_, _, damping, forcing, radius⟩ := c.admitted j hi
      exact (gronwallBound_mono radius forcing (rateC_nonneg viscous (c.factor_pos j hi) damping)
        (show t - c.time j ≤ (c.step j).h by linarith)).trans (c.barrier j hi)
  handoff j hj := by
    rcases Nat.lt_or_ge j i with lt | ge
    · rw [cutStep_lt c t lt]
      rcases Nat.lt_or_ge (j + 1) i with lt' | ge'
      · rw [cutStep_lt c t lt']
        exact c.handoff j (lt.trans hi)
      · obtain rfl : j + 1 = i := by omega
        rw [cutStep_self]
        exact c.handoff j (lt.trans hi)
    · obtain rfl : j = i := by omega
      rw [cutStep_succ, cutStep_self]

/-- Every point of `(time 0, time m]` lies in `(time i, time i + h i]` for some `i < m`. -/
theorem locate (c : ChainC nu m) {t : ℝ} (lower : c.time 0 < t) (upper : t ≤ c.time m) :
    ∃ i < m, c.time i < t ∧ t ≤ c.time i + (c.step i).h := by
  classical
  have exists_node : ∃ j, t ≤ c.time j ∧ j ≤ m := ⟨m, upper, le_rfl⟩
  have spec := Nat.find_spec exists_node
  have nonzero : Nat.find exists_node ≠ 0 := fun zero => by
    rw [zero] at spec
    linarith [spec.1]
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
  have below := Nat.find_min exists_node (show i < Nat.find exists_node by omega)
  rw [hi] at spec
  have inside : i < m := by omega
  refine ⟨i, inside, lt_of_not_ge fun h => below ⟨h, inside.le⟩, ?_⟩
  exact le_of_le_of_eq spec.1 (c.consecutive i inside)

/-- `Chain.truncate` with per-substep convection factors. -/
theorem truncate (c : ChainC nu m) (viscous : 0 < nu) {t : ℝ} (lower : c.time 0 < t)
    (upper : t ≤ c.time m) :
    ∃ i < m, c.time i < t ∧ t ≤ c.time i + (c.step i).h ∧ ∃ d : ChainC nu (i + 1),
      d.C = c.C ∧ d.time 0 = c.time 0 ∧ d.time (i + 1) = t ∧ (∀ j < i, d.step j = c.step j) ∧
      d.step i = { c.step i with h := t - c.time i } := by
  obtain ⟨i, hi, below, above⟩ := c.locate lower upper
  refine ⟨i, hi, below, above, c.cut viscous hi below above, rfl, ?_, ?_,
    fun j hj => c.cutStep_lt t hj, c.cutStep_self i t⟩
  · rcases Nat.eq_zero_or_pos i with zero | positive
    · subst zero
      show (c.cutStep 0 t 0).start = _
      rw [cutStep_self]
      rfl
    · show (c.cutStep i t 0).start = _
      rw [cutStep_lt c t positive]
      rfl
  · show (c.cutStep i t (i + 1)).start = t
    rw [cutStep_succ]

/-- `Chain.bound_at` with per-substep convection factors. -/
theorem bound_at (c : ChainC nu m) {R : ℝ → ℝ} (viscous : 0 < nu) {t : ℝ}
    (lower : c.time 0 < t) (upper : t ≤ c.time m)
    (continuous : ContinuousOn R (Icc (c.time 0) t))
    (slope_bound : ∀ i < m, ∀ x ∈ Ico (c.time i) (c.time i + (c.step i).h), x < t → ∀ q,
      polynomialC nu (c.C i) (c.step i).D (c.step i).V (c.step i).ε (R x) < q →
        ∃ᶠ z in 𝓝[>] x, slope R x z < q)
    (initial : R (c.time 0) ≤ (c.step 0).r) :
    ∃ i < m, t ∈ Icc (c.time i) (c.time i + (c.step i).h) ∧ R t ≤ (c.step i).b := by
  obtain ⟨i, hi, below, above, d, factors, start, finish, before, last⟩ :=
    c.truncate viscous lower upper
  have slope' : ∀ j < i + 1, ∀ x ∈ Ico (d.time j) (d.time j + (d.step j).h), ∀ q,
      polynomialC nu (d.C j) (d.step j).D (d.step j).V (d.step j).ε (R x) < q →
        ∃ᶠ z in 𝓝[>] x, slope R x z < q := by
    intro j hj x hx q hq
    rw [factors] at hq
    change x ∈ Ico (d.step j).start ((d.step j).start + (d.step j).h) at hx
    rcases Nat.lt_or_ge j i with lt | ge
    · rw [before j lt] at hx hq
      have node : c.time (j + 1) ≤ c.time i := c.time_mono lt hi.le
      have step : c.time (j + 1) = c.time j + (c.step j).h := c.consecutive j (lt.trans hi)
      have hstart : (c.step j).start = c.time j := rfl
      exact slope_bound j (lt.trans hi) x hx (by linarith [hx.2]) q hq
    · obtain rfl : j = i := by omega
      rw [last] at hx hq
      change x ∈ Ico (c.time j) (c.time j + (t - c.time j)) at hx
      exact slope_bound j hi x ⟨hx.1, by linarith [hx.2]⟩ (by linarith [hx.2]) q hq
  have initial' : R (d.time 0) ≤ (d.step 0).r := by
    rw [start]
    rcases Nat.eq_zero_or_pos i with zero | positive
    · subst zero
      rw [last]
      exact initial
    · rw [before 0 positive]
      exact initial
  have result := d.continuation viscous (by rw [start, finish]; exact continuous) slope'
    initial'
  have inside : t ∈ Icc (d.time i) (d.time i + (d.step i).h) := by
    change t ∈ Icc (d.step i).start ((d.step i).start + (d.step i).h)
    rw [last]
    change t ∈ Icc (c.time i) (c.time i + (t - c.time i))
    exact ⟨below.le, by linarith⟩
  have bound := result.2 i (Nat.lt_succ_self i) t inside
  rw [last] at bound
  exact ⟨i, hi, ⟨below.le, above⟩, bound⟩

/-- A chain assembled from rational contracts with factors `C i`. -/
noncomputable def ofContracts {nu : ℚ} (m : ℕ) (c : ℕ → SubstepContractC nu) (t : ℕ → ℝ)
    (consecutive : ∀ i < m, t (i + 1) = t i + (c i).h) (positive : ∀ i < m, 0 < (c i).h)
    (linked : ∀ i < m, (c i).r₁ = (c (i + 1)).r₀) : ChainC nu m where
  step i := ⟨t i, (c i).h, (c i).V, (c i).D, (c i).ε, (c i).r₀, (c i).b⟩
  C i := (c i).C
  admitted i inside := ⟨Rat.cast_pos.mpr (positive i inside),
    Rat.cast_nonneg.mpr (c i).velocity_nonneg, Rat.cast_nonneg.mpr (c i).damping_nonneg,
    Rat.cast_nonneg.mpr (c i).residual_nonneg, Rat.cast_nonneg.mpr (c i).radius_nonneg⟩
  factor_pos i _ := Rat.cast_pos.mpr (c i).C_pos
  consecutive i inside := consecutive i inside
  barrier i _ := (substep_realC (c i)).1
  handoff i inside := by
    have link : ((c i).r₁ : ℝ) = (c (i + 1)).r₀ := by exact_mod_cast linked i inside
    exact (substep_realC (c i)).2.trans_eq link

/-- Terminal bound for a chain of rational contracts with factors `C i`. -/
theorem terminal_ofContracts {nu : ℚ} (m : ℕ) (c : ℕ → SubstepContractC nu) (t : ℕ → ℝ)
    (consecutive : ∀ i < m, t (i + 1) = t i + (c i).h) (positive : ∀ i < m, 0 < (c i).h)
    (linked : ∀ i < m, (c i).r₁ = (c (i + 1)).r₀) {R : ℝ → ℝ}
    (continuous : ContinuousOn R (Icc (t 0) (t m)))
    (slope_bound : ∀ i < m, ∀ x ∈ Ico (t i) (t i + (c i).h), ∀ q,
      polynomialC nu (c i).C (c i).D (c i).V (c i).ε (R x) < q →
        ∃ᶠ z in 𝓝[>] x, slope R x z < q)
    (initial : R (t 0) ≤ (c 0).r₀) : R (t m) ≤ (c m).r₀ :=
  (ofContracts m c t consecutive positive linked).terminal
    (by exact_mod_cast (c 0).viscous) continuous slope_bound initial

end ChainC

end Navier.Stokes3Analytic.Continuation

/-- info: 'Navier.Stokes3Analytic.Continuation.gronwallBound_mono_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.gronwallBound_mono_rate

/-- info: 'Navier.Stokes3Analytic.Continuation.polynomial_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.polynomial_le

/-- info: 'Navier.Stokes3Analytic.Continuation.barrier_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.barrier_comparison

/-- info: 'Navier.Stokes3Analytic.Continuation.substep_handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.substep_handoff

/-- info: 'Navier.Stokes3Analytic.Continuation.Chain.continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.Chain.continuation

/-- info: 'Navier.Stokes3Analytic.Continuation.Chain.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.Chain.terminal

/-- info: 'Navier.Stokes3Analytic.Continuation.gronwallBound_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.gronwallBound_le_sum

/-- info: 'Navier.Stokes3Analytic.Continuation.SubstepContract.bound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.SubstepContract.bound_le

/-- info: 'Navier.Stokes3Analytic.Continuation.substep_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.substep_real

/-- info: 'Navier.Stokes3Analytic.Continuation.Chain.ofContracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.Chain.ofContracts

/-- info: 'Navier.Stokes3Analytic.Continuation.Chain.terminal_ofContracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.Chain.terminal_ofContracts

/-- info: 'Navier.Stokes3Analytic.Continuation.Chain.prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.Chain.prefix

/-- info: 'Navier.Stokes3Analytic.Continuation.Chain.truncate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.Chain.truncate

/-- info: 'Navier.Stokes3Analytic.Continuation.Chain.bound_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.Chain.bound_at

/-- info: 'Navier.Stokes3Analytic.Continuation.rateC_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.rateC_one

/-- info: 'Navier.Stokes3Analytic.Continuation.polynomialC_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.polynomialC_one

/-- info: 'Navier.Stokes3Analytic.Continuation.rateC_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.rateC_eq

/-- info: 'Navier.Stokes3Analytic.Continuation.polynomialC_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.polynomialC_eq

/-- info: 'Navier.Stokes3Analytic.Continuation.barrier_comparisonC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.barrier_comparisonC

/-- info: 'Navier.Stokes3Analytic.Continuation.substep_handoffC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.substep_handoffC

/-- info: 'Navier.Stokes3Analytic.Continuation.SubstepContractC.effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.SubstepContractC.effective

/-- info: 'Navier.Stokes3Analytic.Continuation.substep_realC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.substep_realC

/-- info: 'Navier.Stokes3Analytic.Continuation.Chain.toC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.Chain.toC

/-- info: 'Navier.Stokes3Analytic.Continuation.ChainC.continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.ChainC.continuation

/-- info: 'Navier.Stokes3Analytic.Continuation.ChainC.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.ChainC.terminal

/-- info: 'Navier.Stokes3Analytic.Continuation.ChainC.truncate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.ChainC.truncate

/-- info: 'Navier.Stokes3Analytic.Continuation.ChainC.bound_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.ChainC.bound_at

/-- info: 'Navier.Stokes3Analytic.Continuation.ChainC.ofContracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.ChainC.ofContracts

/-- info: 'Navier.Stokes3Analytic.Continuation.ChainC.terminal_ofContracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.ChainC.terminal_ofContracts

/-- info: 'Navier.Stokes3Analytic.Continuation.rateC_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.rateC_nonneg

/-- info: 'Navier.Stokes3Analytic.Continuation.ChainC.time_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.ChainC.time_mono

/-- info: 'Navier.Stokes3Analytic.Continuation.ChainC.substep_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.ChainC.substep_subset

/-- info: 'Navier.Stokes3Analytic.Continuation.ChainC.cutStep_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.ChainC.cutStep_lt

/-- info: 'Navier.Stokes3Analytic.Continuation.ChainC.cutStep_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.ChainC.cutStep_self

/-- info: 'Navier.Stokes3Analytic.Continuation.ChainC.cutStep_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.ChainC.cutStep_succ

/-- info: 'Navier.Stokes3Analytic.Continuation.ChainC.locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Continuation.ChainC.locate
