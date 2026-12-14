import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

/-!
# Competing-Hypotheses Formalization and Counterexamples for Fixed-Width Dual and Sobolev Enclosures

Machine-checked refutations of six natural but unsound or structurally obstructed
mechanization hypotheses, paired with the positive soundness bridges that replace them:

1. **H1 (Inconsistent H-Form Epigraphs):**
   - Refutation (`inconsistent_hform_unsound_counterexample`): replacing `z^2` by `h >= z^2`
     in the vector equation while keeping `z^2` in the scalar inequality certifies the
     false lower bound `1/2 > 0` on the zero-action constant path `r(t) = 1/2` for
     `m(x) = 1 - x`.
   - Positive bridge (`consistent_hform_pointwise_sound`): using the same epigraph `h` in
     both the vector and scalar equations is unconditionally sound even for negative slopes.

2. **H2 (Rational Snapping of Free Guard Crossing Time):**
   - Refutation (`snapped_crossing_time_exceeds_free_infimum`): on the two-phase action
     `A(t) = 1/t + 2/(1 - t)`, every rational crossing time `t_q in Q cap (0, 1)` yields
     `A(t_q) > A(sqrt 2 - 1)`, proving a fixed-rational-knot dual bound can exceed the
     true free-crossing infimum.

3. **H3 (Universal Rational Primitives for Positive Rational Envelopes):**
   - Refutation (`no_rational_primitive_with_simple_pole`): the positive integrand
     `(1 + u) / (2 + u)^2` has no polynomial numerator `A in R[X]` solving
     `(X + 2) * A' - A = X + 1` at any degree.

4. **H4 (One-Row / Rank-Sized Rational Gram Factors for Rational PSD Matrices):**
   - Refutation (`rational_psd_no_rational_sqrt`): no `r in Q` satisfies `r^2 = 2`,
     refuting a one-row (rank-sized) rational Gram factor `R^T R` for `[2]` (and likewise
     a rank-1 rational factor for `diag(2, 0)`), in contrast to general multi-row rational
     Gram factorization (e.g. `(1, 1)^T` for `[2]` or two rows `(1, 0)` for `diag(2, 0)`)
     or pivoted rational `R^T W R` with diagonal weights `W`.

5. **H5 (Mesh-Refinement Rescue of Diagonal Heat-Only Space-Time Newton):**
   - Refutation (`diagonal_heat_inverse_mesh_independent_blowup`): from the exact
     inequality `2 a^2 <= -log (1 - a)` on `[0, 1)`, every finite partition `sum h_j = T`
     with per-step gain `a_j = 2 V_0 sqrt(h_j / nu) < 1` suffers the mesh-independent
     exponential amplification `prod (1 - a_j)^(-1) >= exp (8 V_0^2 T / nu)`.

6. **H6 (Low-Rank Metric Rescue of Sparse Nonnormal Operators):**
   - Refutation (`sparse_nonnormal_blocks_refute_low_rank_metric`): `r + 1` decoupled
     copies of the 2x2 nonnormal block `[[-1, 3], [0, -1]]` (row bandwidth `<= 2`, every
     eigenvalue `-1`) refute every rank-`r` symmetric metric correction `W = I + U C U^T`
     for every rate `mu < 1/2`.

7. **H7 (Positive Sobolev / Patch-Traction Bridges):**
   - `real_pressure_half_factor`: proves `(1 - d)(1 + d c^2) >= 0` and
     `d (1 - c^2) / (1 - d^2 c^2) <= 1`, justifying the sharp `1/2` factor in the real
     quadratic terminal pressure bound.
   - `signed_hermitian_cancellation_gain`: proves unsigned advection weights `k^2 + (k-1)^2`
     exceed the signed cancelled weight `k^2 - (k-1)^2` by at least a factor of `k - 1`.
-/

namespace Navier.EnclosureHypotheses

set_option autoImplicit false
open scoped Matrix

/-! ## H1: Inconsistent vs. Consistent H-Form Epigraphs -/

/-- Counterexample refuting inconsistent H-form epigraph substitution when mass slope `b < 0`.

With `m(x) = 1 - x > 0` on `[0, 1/2]`, `z = 0`, `h = 1 >= z^2`, `P(t) = t - 1`, and `Q = 0`:
- the inconsistent vector identity `P'(t) + b h = 0` holds;
- the inconsistent scalar inequality `Q - a z^2 >= 0` holds;
- the rate inequality `2 z - P(t) >= 0` holds on `[0, 1]`;
yet on the admissible constant path `r(t) = 1/2` (whose true action is `0`), the
resulting dual formula evaluates to `P(1) * (1/2) - P(0) * (1/2) - 0 = 1/2 > 0`. -/
theorem inconsistent_hform_unsound_counterexample :
    let a : ℝ := 1
    let b : ℝ := -1
    let z : ℝ := 0
    let h : ℝ := 1
    let P : ℝ → ℝ := fun t => t - 1
    let P' : ℝ := 1
    let Q : ℝ := 0
    let r0 : ℝ := 1 / 2
    (h ≥ z ^ 2)
      ∧ (P' + b * h = 0)
      ∧ (Q - a * z ^ 2 ≥ 0)
      ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, 2 * z - P t ≥ 0)
      ∧ (0 < a + b * r0)
      ∧ (P 1 * r0 - P 0 * r0 - Q > 0) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  intro t ht
  linarith [ht.2]

/-- Positive soundness theorem for consistent H-form epigraphs: using the exact same
epigraph witness `h >= z^2` in BOTH the vector identity (`P' + b h = lam * n`) and the
scalar inequality (`Q - a h - lam * c >= 0`) guarantees pointwise duality
`P' x + P v - Q <= v^2 / (a + b x)` regardless of the sign of `b`. -/
theorem consistent_hform_pointwise_sound
    {a b x v z h P P' Q lam n c : ℝ}
    (hm : 0 < a + b * x)
    (hv : 0 ≤ v)
    (hh : z ^ 2 ≤ h)
    (hlam : 0 ≤ lam)
    (hface : n * x ≤ c)
    (hrate : 0 ≤ 2 * z - P)
    (hvec : P' + b * h = lam * n)
    (hscal : 0 ≤ Q - a * h - lam * c) :
    P' * x + P * v - Q ≤ v ^ 2 / (a + b * x) := by
  have h1 : P * v ≤ 2 * z * v := by
    have : 0 ≤ (2 * z - P) * v := mul_nonneg hrate hv
    linarith
  have h2 : 2 * z * v - (a + b * x) * z ^ 2 ≤ v ^ 2 / (a + b * x) := by
    have hsq : 0 ≤ (v - (a + b * x) * z) ^ 2 / (a + b * x) :=
      div_nonneg (sq_nonneg _) (le_of_lt hm)
    have hid :
        (v - (a + b * x) * z) ^ 2 / (a + b * x)
          = v ^ 2 / (a + b * x) - (2 * z * v - (a + b * x) * z ^ 2) := by
      field_simp [ne_of_gt hm]
      ring
    linarith
  have h3 : (a + b * x) * z ^ 2 ≤ (a + b * x) * h :=
    mul_le_mul_of_nonneg_left hh (le_of_lt hm)
  have h4 : P' * x - Q ≤ -((a + b * x) * h) := by
    have hface_mul : lam * (n * x) ≤ lam * c := mul_le_mul_of_nonneg_left hface hlam
    have hvec_x : P' * x + b * h * x = lam * (n * x) := by
      calc
        P' * x + b * h * x = (P' + b * h) * x := by ring
        _ = (lam * n) * x := by rw [hvec]
        _ = lam * (n * x) := by ring
    linarith
  linarith

/-! ## H2: Free Crossing Time vs. Snapped Rational Crossing Time -/

/-- Exact two-phase action `A(t) = 1 / t + 2 / (1 - t)` strictly exceeds its free-crossing
minimum `3 + 2 sqrt 2` at every rational crossing time `t_q in Q cap (0, 1)`. -/
theorem snapped_crossing_time_exceeds_free_infimum
    (q : ℚ) (hq0 : (0 : ℝ) < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    let t_star : ℝ := Real.sqrt 2 - 1
    (1 / t_star + 2 / (1 - t_star)) < (1 / (q : ℝ) + 2 / (1 - (q : ℝ))) := by
  dsimp only
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    nlinarith [hsqrt2_sq, hsqrt2_pos]
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    nlinarith [hsqrt2_sq, hsqrt2_pos]
  have hts_pos : 0 < Real.sqrt 2 - 1 := by linarith
  have h1mts_pos : 0 < 1 - (Real.sqrt 2 - 1) := by linarith
  have h1mq_pos : 0 < 1 - (q : ℝ) := by linarith
  have hne : (q : ℝ) ≠ Real.sqrt 2 - 1 := by
    intro heq
    have hrat : Real.sqrt 2 = ((q + 1 : ℚ) : ℝ) := by
      push_cast
      linarith
    have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
    exact hirr ⟨q + 1, hrat.symm⟩
  have hopt : 1 / (Real.sqrt 2 - 1) + 2 / (1 - (Real.sqrt 2 - 1)) = 3 + 2 * Real.sqrt 2 := by
    field_simp [ne_of_gt hts_pos, ne_of_gt h1mts_pos]
    nlinarith [hsqrt2_sq]
  have hdiff :
      (1 / (q : ℝ) + 2 / (1 - (q : ℝ))) - (3 + 2 * Real.sqrt 2)
        = (1 + Real.sqrt 2) ^ 2 * ((q : ℝ) - (Real.sqrt 2 - 1)) ^ 2
            / ((q : ℝ) * (1 - (q : ℝ))) := by
    field_simp [ne_of_gt hq0, ne_of_gt h1mq_pos]
    nlinarith [hsqrt2_sq]
  have hpos_num : 0 < (1 + Real.sqrt 2) ^ 2 * ((q : ℝ) - (Real.sqrt 2 - 1)) ^ 2 := by
    have h1 : 0 < (1 + Real.sqrt 2) ^ 2 := sq_pos_of_pos (by linarith)
    have h2 : 0 < ((q : ℝ) - (Real.sqrt 2 - 1)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    exact mul_pos h1 h2
  have hpos_den : 0 < (q : ℝ) * (1 - (q : ℝ)) := mul_pos hq0 h1mq_pos
  have hgt : 0 < (1 / (q : ℝ) + 2 / (1 - (q : ℝ))) - (3 + 2 * Real.sqrt 2) := by
    rw [hdiff]
    exact div_pos hpos_num hpos_den
  linarith

/-! ## H3: Simple-Pole Residue Obstruction to Rational Primitives -/

/-- No polynomial `A in R[X]` of any degree solves the Wronskian primitive identity
`(X + 2) * A' - A = X + 1`, proving that the strictly positive rational envelope
`(1 + u) / (2 + u)^2` has no exact rational primitive of the form `A(u) / (2 + u)`. -/
theorem no_rational_primitive_with_simple_pole (A : Polynomial ℝ) :
    (Polynomial.X + Polynomial.C 2) * Polynomial.derivative A - A ≠
      Polynomial.X + Polynomial.C 1 := by
  intro h
  have hd := congrArg Polynomial.derivative h
  have h1 :
      Polynomial.derivative ((Polynomial.X + Polynomial.C 2) * Polynomial.derivative A - A)
        = (Polynomial.X + Polynomial.C 2) * Polynomial.derivative (Polynomial.derivative A) := by
    simp [Polynomial.derivative_mul]
  have h2 : Polynomial.derivative (Polynomial.X + Polynomial.C (1 : ℝ)) = 1 := by
    simp
  rw [h1, h2] at hd
  have heval := congrArg (fun p => Polynomial.eval (-2 : ℝ) p) hd
  simp at heval

/-! ## H4: Rational PSD Square-Root Nonexistence vs. Pivoted Rational LDL -/

/-- The 1x1 rational PSD matrix `[2]` has no rational square root `r^2 = 2`, so no
one-row (rank-sized) rational factor `R` satisfies `R^T R = [2]` (in contrast to
multi-row rational Gram factors such as `R = (1, 1)^T` or weighted `R^T W R`). -/
theorem rational_psd_no_rational_sqrt : ¬ ∃ r : ℚ, r ^ 2 = 2 := by
  rintro ⟨r, hr⟩
  have hreal : ((r : ℝ) ^ 2) = 2 := by exact_mod_cast hr
  have hsqrt : Real.sqrt 2 = |(r : ℝ)| := by
    rw [← hreal, Real.sqrt_sq_eq_abs]
  have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
  rw [hsqrt] at hirr
  exact hirr ⟨|r|, by push_cast; rfl⟩

/-! ## H5: Diagonal Heat-Only Space-Time Newton Mesh-Independent Blowup -/

/-- Exact elementary inequality `2 a^2 <= -log (1 - a)` for all `a in [0, 1)`.
Proved from monotonicity of `f(a) = -log (1 - a) - 2 a^2`, whose derivative is
`(1 - 2 a)^2 / (1 - a) >= 0`. -/
theorem two_sq_le_neg_log_one_sub {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    2 * a ^ 2 ≤ -Real.log (1 - a) := by
  let f : ℝ → ℝ := fun x => -Real.log (1 - x) - 2 * x ^ 2
  have hf_mono : MonotoneOn f (Set.Icc 0 a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 a) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (by fun_prop)
      refine ContinuousOn.neg ?_
      refine Real.continuousOn_log.comp (by fun_prop) ?_
      intro x hx
      have : 0 < 1 - x := by linarith [hx.2, ha1]
      exact ne_of_gt this
    · intro x hx
      have hx' := interior_subset hx
      have h1mx : 1 - x ≠ 0 := by linarith [hx'.2, ha1]
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) x :=
        (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
      have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((0 - 1) / (1 - x)) x :=
        h1.log h1mx
      have h2 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (2 * (↑2 * x ^ (2 - 1))) x :=
        (hasDerivAt_pow 2 x).const_mul (2 : ℝ)
      exact (hlog.neg.sub h2).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have h1mx_pos : 0 < 1 - x := by linarith [hx'.2, ha1]
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) x :=
        (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
      have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((0 - 1) / (1 - x)) x :=
        h1.log (ne_of_gt h1mx_pos)
      have h2 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (2 * (↑2 * x ^ (2 - 1))) x :=
        (hasDerivAt_pow 2 x).const_mul (2 : ℝ)
      have hderiv : deriv f x = -((0 - 1) / (1 - x)) - 2 * (↑2 * x ^ (2 - 1)) :=
        (hlog.neg.sub h2).deriv
      rw [hderiv]
      have hid : -((0 - 1) / (1 - x)) - 2 * ((2 : ℝ) * x ^ (2 - 1)) = (1 - 2 * x) ^ 2 / (1 - x) := by
        norm_num
        field_simp [ne_of_gt h1mx_pos]
        ring
      rw [hid]
      exact div_nonneg (sq_nonneg _) (le_of_lt h1mx_pos)
  have hle : f 0 ≤ f a := hf_mono (Set.left_mem_Icc.mpr ha0) (Set.right_mem_Icc.mpr ha0) ha0
  have hf0 : f 0 = 0 := by simp [f]
  dsimp only [f] at hle
  linarith

/-- Mesh-independent exponential blowup of a diagonal heat-only slab preconditioner:
for EVERY finite time partition `h_1, ..., h_N >= 0` with `sum h_j = T` and per-step
contraction factors `a_j = 2 V_0 sqrt(h_j / nu) < 1` (`V_0 >= 0`, `nu > 0`), the
cumulative amplification factor satisfies
`prod_j (1 - a_j)^(-1) >= exp (8 V_0^2 T / nu)`, regardless of how finely `h_j` is refined. -/
theorem diagonal_heat_inverse_mesh_independent_blowup
    {N : ℕ} {V0 nu T : ℝ} {h : Fin N → ℝ}
    (hV0 : 0 ≤ V0) (hnu : 0 < nu)
    (hh_nn : ∀ j, 0 ≤ h j)
    (hsum : ∑ j : Fin N, h j = T)
    (ha_lt1 : ∀ j, 2 * V0 * Real.sqrt (h j / nu) < 1) :
    Real.exp (8 * V0 ^ 2 * T / nu) ≤
      ∏ j : Fin N, (1 - 2 * V0 * Real.sqrt (h j / nu))⁻¹ := by
  have hterm :
      ∀ j : Fin N,
        Real.exp (8 * V0 ^ 2 * h j / nu) ≤ (1 - 2 * V0 * Real.sqrt (h j / nu))⁻¹ := by
    intro j
    set a := 2 * V0 * Real.sqrt (h j / nu) with ha_def
    have ha0 : 0 ≤ a := mul_nonneg (mul_nonneg (by norm_num) hV0) (Real.sqrt_nonneg _)
    have ha1 : a < 1 := ha_lt1 j
    have h1ma_pos : 0 < 1 - a := by linarith
    have hsq : 2 * a ^ 2 = 8 * V0 ^ 2 * h j / nu := by
      rw [ha_def]
      have hdiv_nn : 0 ≤ h j / nu := div_nonneg (hh_nn j) (le_of_lt hnu)
      have hsqrt_sq : (Real.sqrt (h j / nu)) ^ 2 = h j / nu := Real.sq_sqrt hdiv_nn
      calc
        2 * (2 * V0 * Real.sqrt (h j / nu)) ^ 2
            = 8 * V0 ^ 2 * (Real.sqrt (h j / nu)) ^ 2 := by ring
        _ = 8 * V0 ^ 2 * (h j / nu) := by rw [hsqrt_sq]
        _ = 8 * V0 ^ 2 * h j / nu := by ring
    have hlog : 8 * V0 ^ 2 * h j / nu ≤ -Real.log (1 - a) := by
      rw [← hsq]
      exact two_sq_le_neg_log_one_sub ha0 ha1
    calc
      Real.exp (8 * V0 ^ 2 * h j / nu)
          ≤ Real.exp (-Real.log (1 - a)) := Real.exp_le_exp.mpr hlog
      _ = (Real.exp (Real.log (1 - a)))⁻¹ := Real.exp_neg _
      _ = (1 - a)⁻¹ := by rw [Real.exp_log h1ma_pos]
  calc
    Real.exp (8 * V0 ^ 2 * T / nu)
        = Real.exp (∑ j : Fin N, (8 * V0 ^ 2 * h j / nu)) := by
          congr 1
          rw [← Finset.sum_div, ← Finset.mul_sum, hsum]
    _ = ∏ j : Fin N, Real.exp (8 * V0 ^ 2 * h j / nu) := Real.exp_sum _ _
    _ ≤ ∏ j : Fin N, (1 - 2 * V0 * Real.sqrt (h j / nu))⁻¹ := by
        refine Finset.prod_le_prod ?_ ?_
        · intro j _
          exact le_of_lt (Real.exp_pos _)
        · intro j _
          exact hterm j

/-! ## H6: Sparse Bandwidth Does Not Imply Low-Rank Metric Rescue -/

/-- Decoupled `r + 1` copies of the 2x2 nonnormal block `[[-1, 3], [0, -1]]`: every row
has at most 2 nonzero entries and every eigenvalue is `-1`, yet on the `(r + 1)`-dimensional
subspace spanned by block diagonals `v_j = (1, 1)` the symmetric quadratic form equals
`+1/2 * ||x||^2`. Consequently, EVERY rank-`r` metric correction `W = I + U C U^T`
vanishes on a nonzero vector `x` in `ker(U^T)`, refuting any growth rate `mu < 1/2`. -/
theorem sparse_nonnormal_blocks_refute_low_rank_metric
    (r : ℕ)
    (U : Matrix (Fin (r + 1) × Fin 2) (Fin r) ℝ)
    (C : Matrix (Fin r) (Fin r) ℝ)
    (mu : ℝ) (hmu : mu < 1 / 2) :
    let G : Matrix (Fin (r + 1) × Fin 2) (Fin (r + 1) × Fin 2) ℝ :=
      fun ⟨i, a⟩ ⟨j, b⟩ =>
        if i = j then
          if a = b then -1 else if a = 0 ∧ b = 1 then 3 else 0
        else 0
    let W : Matrix (Fin (r + 1) × Fin 2) (Fin (r + 1) × Fin 2) ℝ :=
      1 + U * C * Uᵀ
    ∃ x : (Fin (r + 1) × Fin 2) → ℝ,
      x ≠ 0 ∧
      dotProduct x ((W * G + Gᵀ * W).mulVec x) > 2 * mu * dotProduct x (W.mulVec x) := by
  intro G W
  -- Embed `c : Fin (r + 1) -> R` into the `(r + 1)`-dimensional unstable subspace `x(i, a) = c i`.
  let embed : (Fin (r + 1) → ℝ) →ₗ[ℝ] ((Fin (r + 1) × Fin 2) → ℝ) :=
    { toFun := fun c p => c p.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L : (Fin (r + 1) → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    (Matrix.mulVecLin Uᵀ).comp embed
  have hker_nontriv : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_nontriv
  have hUTx : Uᵀ.mulVec (embed c) = 0 := hc_mem
  let x : (Fin (r + 1) × Fin 2) → ℝ := embed c
  have hx_ne : x ≠ 0 := by
    intro hzero
    apply hc_ne
    ext i
    have := congrFun hzero (i, 0)
    exact this
  have hWx : W.mulVec x = x := by
    show (1 + U * C * Uᵀ).mulVec x = x
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hUTx, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  have hnorm_pos : 0 < dotProduct x x := by
    have hsum_pos : 0 < ∑ i : Fin (r + 1), c i ^ 2 := by
      have hne_i : ∃ i, c i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hc_ne (funext hall)
      obtain ⟨i0, hi0⟩ := hne_i
      exact Finset.sum_pos' (fun i _ => sq_nonneg (c i)) ⟨i0, Finset.mem_univ _, sq_pos_of_ne_zero hi0⟩
    have hdot : dotProduct x x = 2 * ∑ i : Fin (r + 1), c i ^ 2 := by
      unfold dotProduct
      rw [Fintype.sum_prod_type]
      simp only [x, embed, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    linarith
  have hquad_W : dotProduct x (W.mulVec x) = dotProduct x x := by rw [hWx]
  -- Evaluate `<x, (W G + G^T W) x> = <W^T x, G x> + <G x, W x> = 2 <x, G x>` since `x in ker(U^T)`.
  have hquad_WG :
      dotProduct x ((W * G + Gᵀ * W).mulVec x) = 2 * dotProduct x (G.mulVec x) := by
    have hWTx : Wᵀ.mulVec x = x := by
      show (1 + U * C * Uᵀ)ᵀ.mulVec x = x
      rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.add_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUTx, Matrix.mulVec_zero,
        Matrix.mulVec_zero, add_zero]
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hWx,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWTx,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm x (Gᵀ.mulVec x)]
    ring
  have hxGx : dotProduct x (G.mulVec x) = (1 / 2 : ℝ) * dotProduct x x := by
    have hG_eval :
        ∀ i : Fin (r + 1),
          G.mulVec x (i, 0) = 2 * c i ∧ G.mulVec x (i, 1) = -c i := by
      intro i
      constructor
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, G, x,
          embed, LinearMap.coe_mk, AddHom.coe_mk, Fin.zero_ne_one, ↓reduceIte, and_self,
          ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ]
        ring
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, G, x,
          embed, LinearMap.coe_mk, AddHom.coe_mk, Fin.zero_ne_one.symm, ↓reduceIte,
          ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ]
        norm_num
    have h1 : dotProduct x (G.mulVec x) = ∑ i : Fin (r + 1), c i ^ 2 := by
      unfold dotProduct
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Fin.sum_univ_two, (hG_eval i).1, (hG_eval i).2]
      simp only [x, embed, LinearMap.coe_mk, AddHom.coe_mk]
      ring
    have h2 : dotProduct x x = 2 * ∑ i : Fin (r + 1), c i ^ 2 := by
      unfold dotProduct
      rw [Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp only [Fin.sum_univ_two, x, embed, LinearMap.coe_mk, AddHom.coe_mk]
      ring
    linarith
  refine ⟨x, hx_ne, ?_⟩
  rw [hquad_WG, hxGx, hquad_W]
  nlinarith

/-! ## H7: Positive Sobolev and Real Quadratic Pressure Soundness Bridges -/

/-- Exact algebraic half-factor identity underlying the real quadratic terminal pressure
bound: for `a, b >= 0` not both zero, `d = 2 a b / (a^2 + b^2) in [0, 1]`, and `c in [-1, 1]`
with `d^2 c^2 < 1`, we have `d (1 - c^2) / (1 - d^2 c^2) <= 1`. -/
theorem real_pressure_half_factor
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a ^ 2 + b ^ 2)
    (hden : 0 < 1 - (2 * a * b / (a ^ 2 + b ^ 2)) ^ 2 * c ^ 2) :
    let d := 2 * a * b / (a ^ 2 + b ^ 2)
    d * (1 - c ^ 2) / (1 - d ^ 2 * c ^ 2) ≤ 1 := by
  intro d
  change 0 < 1 - d ^ 2 * c ^ 2 at hden
  have hd0 : 0 ≤ d := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hb) (le_of_lt hab)
  have hd1 : d ≤ 1 := by
    rw [div_le_one hab]
    nlinarith [sq_nonneg (a - b)]
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  have hident :
      1 - d * (1 - c ^ 2) / (1 - d ^ 2 * c ^ 2)
        = (1 - d) * (1 + d * c ^ 2) / (1 - d ^ 2 * c ^ 2) := by
    field_simp [ne_of_gt hden]
    ring
  have hnonneg : 0 ≤ (1 - d) * (1 + d * c ^ 2) / (1 - d ^ 2 * c ^ 2) :=
    div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (le_of_lt hden)
  linarith

/-- Signed vs. unsigned Hermitian row dominance separation: taking absolute values before
forming the signed advection cancellation `k^2 - (k - 1)^2` inflates the row weight by a
factor of at least `k - 1` (unbounded as `k -> infty`). -/
theorem signed_hermitian_cancellation_gain (k : ℕ) (hk : 2 ≤ k) :
    (k - 1) * (k ^ 2 - (k - 1) ^ 2) ≤ k ^ 2 + (k - 1) ^ 2 := by
  have hk1 : 1 ≤ k := by omega
  have hsq_nat : (k - 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (Nat.sub_le k 1) 2
  zify [hk1, hsq_nat]
  have hk_z : (2 : ℤ) ≤ k := by exact_mod_cast hk
  nlinarith

end Navier.EnclosureHypotheses
