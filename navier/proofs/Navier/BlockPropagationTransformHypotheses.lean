import Mathlib

/-!
# Block Propagation, Folded Modular Transforms, Rational Slabs, and Symmetry Obstruction Hypotheses

Competing mathematical hypotheses and sharp falsifying counterexamples integrating the core
mechanizable results on low-high block propagation, non-normal shear Lyapunov matrices,
Hilbert-Gevrey vs. Wiener transport, symmetry-folded modular transforms, shared-denominator
rational slabs, large-data symmetry obstructions, orthogonal-lattice quantization, and
DWR / shadowing refutations:

- **H1 (Denominator-Free Integer-Gram Lyapunov & Non-Normal Shear vs. Wrapping Loss)**:
  Exact pointwise denominator-free identity `G T' G + A^T P + P A = G T' G + K^T T G + G T K`
  (matching `P' + A^T P + P A` whenever `G` is fixed on each slab; a time-dependent `G` adds
  `G' T G + G T G'`) and forcing metric `y^T P y = r^T T r` for `P = G T G`, `G A = K`, `G y = r`;
  exact zero-growth degree-2 Lyapunov matrix `P(t) = [[1, -K t], [-K t, 1 + K^2 t^2]]` for non-normal shear
  vs. Euclidean logarithmic norm `|K| / 2` (attained by the Rayleigh quotient `K / 2` on `(1, 1)` for `K >= 0`); and shear-pair `q^2` wrapping loss counterexample.
- **H2 (Wiener Shear Transport Counterexample vs. Rational Exponential Taylor Sandwich)**:
  Explicit advection transport counterexample `v = (sin y_2, 0, 0)`, `w_0 = (0, 0, cos(n y_1))`
  with zero inviscid `L^2` inner product yet positive Wiener `A_{0,0}` growth `n - mu n^2`
  peaking at `1 / (4 * mu)`; paired with the exact rational Taylor `exp(x)` sandwich for `0 <= x < n + 2`.
- **H3 (Symmetry-Folded Modular Transform Algebra & Strict `L > 4 N` Padding Necessity)**:
  Midpoint aliasing counterexample `zeta^((2 n + 1) * 2 Q) + zeta^(-((2 n + 1) * 2 Q)) = 0` at
  `L = 4 N` in any commutative ring with `zeta^(4 Q) = -1`; exact stress-sector parity algebra
  `(E_u + O_u)(E_v + O_v)`; checkerboard sublattice equivalence `k_1 = k_2 = k_3 (mod 2)`;
  and half-period shift sign-flip on all-odd modes.
- **H4 (Shared-Denominator Rational Slabs: Cleared Residual & Differential Supersolution)**:
  Exact `HasDerivAt` cleared residual identity `Q^2 (v' + a v + b v^2 - f) = (Q P' - Q' P) + ...`
  and continuous differential supersolution comparison theorem (`Q^4 g^2 >= S => r <= b` on `[0, 1]`).
- **H5 (Large-Data Symmetry Obstructions, Gauss Lattice Quantization, & DWR / Shadowing Refutations)**:
  Explicit homochiral negative-helicity triad leak (`||P^- F||^2 = (14/5 - 6/sqrt(5))/2 > 0`),
  improper-isometry Beltrami distance floor (`||u - b||^2 >= ||u||^2 / 2`), cyclic-axis vertical
  floor (`1/3`), Gauss orthogonal lattice defect `3 a_0 b_0 <= 4 D` + Cartesian rounding refutation
  (`7203/5000 > 2503/5000`), DWR quadratic-remainder counterexample `y(T) = eps^2 (e^(2 l T) - e^(-l T)) / (3 l)`,
  and switched-scalar shadowing blowup `max(|x(0)|, |x(2 L)|) >= e^L - 1` for every initial value.
-/

namespace Navier.BlockPropagationTransformHypotheses

open scoped BigOperators Matrix

/-! ## H1: Denominator-Free Integer-Gram Lyapunov & Non-Normal Shear Counterexamples -/

/-- Denominator-free integer-Gram Lyapunov identity: if `G` and `T` are symmetric (`G^T = G`,
`T^T = T`) and `G * A = K`, then `P = G * T * G` satisfies
`G * T' * G + A^T * P + P * A = G * T' * G + K^T * T * G + G * T * K` without forming `G^{-1}`. -/
theorem gram_lyapunov_denominator_free_identity {n : Type*} [Fintype n] [DecidableEq n]
    (G T T' K A : Matrix n n ℝ)
    (hG : Gᵀ = G) (hK : G * A = K) :
    let P := G * T * G
    G * T' * G + Aᵀ * P + P * A = G * T' * G + Kᵀ * T * G + G * T * K := by
  dsimp only
  have hAtG : Aᵀ * G = Kᵀ := by
    calc
      Aᵀ * G = Aᵀ * Gᵀ := by rw [hG]
      _ = (G * A)ᵀ := (Matrix.transpose_mul G A).symm
      _ = Kᵀ := by rw [hK]
  have h1 : Aᵀ * (G * T * G) = Kᵀ * T * G := by
    calc
      Aᵀ * (G * T * G) = (Aᵀ * G) * T * G := by simp [Matrix.mul_assoc]
      _ = Kᵀ * T * G := by rw [hAtG]
  have h2 : (G * T * G) * A = G * T * K := by
    calc
      (G * T * G) * A = G * T * (G * A) := by simp [Matrix.mul_assoc]
      _ = G * T * K := by rw [hK]
  rw [h1, h2]

/-- Denominator-free forcing metric identity: if `G` is symmetric and `G *ᵥ y = r`, then
`y ⬝ᵥ ((G * T * G) *ᵥ y) = r ⬝ᵥ (T *ᵥ r)` without inverting `G`. -/
theorem gram_lyapunov_forcing_metric_identity {n : Type*} [Fintype n] [DecidableEq n]
    (G T : Matrix n n ℝ) (y r : n → ℝ)
    (hG : Gᵀ = G) (hr : G *ᵥ y = r) :
    dotProduct y ((G * T * G) *ᵥ y) = dotProduct r (T *ᵥ r) := by
  calc
    dotProduct y ((G * T * G) *ᵥ y)
        = dotProduct y (G *ᵥ (T *ᵥ (G *ᵥ y))) := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct (Gᵀ *ᵥ y) (T *ᵥ (G *ᵥ y)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = dotProduct r (T *ᵥ r) := by
          rw [hG, hr]

/-- Exact zero-growth degree-2 polynomial Lyapunov matrix for non-normal `2 x 2` shear
`A = !![0, K; 0, 0]`: `P(t) = !![1, -K t; -K t, 1 + K^2 t^2]` satisfies
`P'(t) + A^T P(t) + P(t) A = 0` and `Y(t)^T P(t) Y(t) = I` identically, while the symmetric
part `(A + A^T)/2` has quadratic form `K * v_1 * v_2` attaining `+K / 2` on unit vector `(1, 1)/sqrt 2`. -/
theorem nonnormal_shear_zero_growth_lyapunov_vs_log_norm (K t : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, K; 0, 0]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := !![1, K * t; 0, 1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, -(K * t); -(K * t), 1 + K ^ 2 * t ^ 2]
    let P' : Matrix (Fin 2) (Fin 2) ℝ := !![0, -K; -K, 2 * K ^ 2 * t]
    let v : Fin 2 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
    P' + Aᵀ * P + P * A = 0 ∧
    Yᵀ * P * Y = 1 ∧
    v 0 ^ 2 + v 1 ^ 2 = 1 ∧
    dotProduct v (A *ᵥ v) = K / 2 := by
  dsimp only
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; try ring)
  · ext i j
    fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; try ring)
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hne]
    rw [hsq]
    ring
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, mul_zero,
      add_zero]
    field_simp [hne]
    rw [hsq]
    ring

/-- Shear-pair wrapping counterexample: `S(q) * S(-q) = I` (exact norm `1`), yet the product of
their Frobenius norms squared is `(2 + q^2)^2`, growing as `q^4` (norm product `2 + q^2`). -/
theorem shear_pair_ball_wrapping_q_sq_loss (q : ℝ) :
    let Sq : Matrix (Fin 2) (Fin 2) ℝ := !![1, q; 0, 1]
    let Smq : Matrix (Fin 2) (Fin 2) ℝ := !![1, -q; 0, 1]
    Sq * Smq = 1 ∧
    (∑ i : Fin 2, ∑ j : Fin 2, (Sq i j) ^ 2) = 2 + q ^ 2 ∧
    (∑ i : Fin 2, ∑ j : Fin 2, (Smq i j) ^ 2) = 2 + q ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]; ring
  · simp [Fin.sum_univ_two]; ring

/-! ## H2: Wiener Shear Transport Counterexample vs. Rational `exp(x)` Taylor Sandwich -/

/-- Exact trigonometric product-to-sum identity and `A_{0,0}` Wiener sideband growth for shear
advection `(sin y_2) * d/dy_1 (cos(n y_1))`:
advecting `w_0 = (0, 0, cos(n y_1))` by `v = (sin y_2, 0, 0)` creates two sideband modes
`cos(n y_1 + y_2)` and `cos(n y_1 - y_2)` with amplitudes `+- n / 2` (exact `A_{0,0}` sideband
sum `|n / 2| + |-(n / 2)| = n`, giving viscous growth rate `n - mu n^2 > 0` for every positive
integer mode with `mu * n < 1`, e.g., `n = 1` whenever `mu < 1`, bounded above by `1 / (4 mu)`
with real optimizer `x = 1 / (2 mu)`), while remaining `L^2`-orthogonal to `w_0` over `[0, 2 pi]^2`. -/
theorem shear_wiener_transport_growth_refutes_h2_dominance (n : ℕ) (μ : ℝ) (hμ : 0 < μ) :
    (∀ y1 y2 : ℝ,
      Real.sin y2 * (-(n : ℝ) * Real.sin ((n : ℝ) * y1)) =
        ((n : ℝ) / 2) * Real.cos ((n : ℝ) * y1 + y2) -
          ((n : ℝ) / 2) * Real.cos ((n : ℝ) * y1 - y2)) ∧
    (|(n : ℝ) / 2| + |-((n : ℝ) / 2)| = (n : ℝ)) ∧
    (0 < n → μ * (n : ℝ) < 1 → 0 < (n : ℝ) - μ * (n : ℝ) ^ 2) ∧
    (μ < 1 → ∃ m : ℕ, 0 < m ∧ μ * (m : ℝ) < 1 ∧ 0 < (m : ℝ) - μ * (m : ℝ) ^ 2) ∧
    ((∫ y2 in (0 : ℝ)..(2 * Real.pi), Real.sin y2) = 0) ∧
    (∀ x : ℝ, x - μ * x ^ 2 ≤ 1 / (4 * μ)) ∧
    ((1 / (2 * μ)) - μ * (1 / (2 * μ)) ^ 2 = 1 / (4 * μ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y1 y2
    rw [Real.cos_add, Real.cos_sub]
    ring
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    ring
  · intro hn hmun
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 : (n : ℝ) - μ * (n : ℝ) ^ 2 = (n : ℝ) * (1 - μ * (n : ℝ)) := by ring
    rw [h1]
    exact mul_pos hn_pos (sub_pos.mpr hmun)
  · intro hμ1
    refine ⟨1, by omega, by simpa using hμ1, ?_⟩
    push_cast
    linarith
  · rw [integral_sin, Real.cos_zero, Real.cos_two_pi, sub_self]
  · intro x
    have hsq : 0 ≤ (2 * μ * x - 1) ^ 2 := sq_nonneg _
    have h1 : 4 * μ * (x - μ * x ^ 2) ≤ 1 := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    linarith
  · field_simp [ne_of_gt hμ]
    ring

/-- Exact rational Taylor sandwich for `exp(x)` on `0 <= x < n + 2`:
`sum_{k=0}^n x^k / k! <= exp(x) <= sum_{k=0}^n x^k / k! + (x^(n+1) / (n+1)!) * ((n + 2) / (n + 2 - x))`. -/
theorem rational_exp_taylor_sandwich {x : ℝ} (hx0 : 0 ≤ x) (n : ℕ) (hx_lt : x < (n : ℝ) + 2) :
    (∑ k ∈ Finset.range (n + 1), x ^ k / (Nat.factorial k : ℝ)) ≤ Real.exp x ∧
    Real.exp x ≤
      (∑ k ∈ Finset.range (n + 1), x ^ k / (Nat.factorial k : ℝ)) +
        (x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * (((n : ℝ) + 2) / ((n : ℝ) + 2 - x)) := by
  have hsum : HasSum (fun k : ℕ => x ^ k / (Nat.factorial k : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  have hnonneg : ∀ k : ℕ, 0 ≤ x ^ k / (Nat.factorial k : ℝ) := fun k => by positivity
  refine ⟨?_, ?_⟩
  · exact hsum.summable.sum_le_tsum (Finset.range (n + 1)) (fun k _ => hnonneg k) |>.trans_eq hsum.tsum_eq
  · -- Split `exp x = sum_{k < n+1} + sum_{j >= 0} x^(n+1+j) / (n+1+j)!` and dominate the tail by a geometric series.
    have htail_hasSum :
        HasSum (fun j : ℕ => x ^ (n + 1 + j) / (Nat.factorial (n + 1 + j) : ℝ))
          (Real.exp x - ∑ k ∈ Finset.range (n + 1), x ^ k / (Nat.factorial k : ℝ)) := by
      have h1 := (hasSum_nat_add_iff' (n + 1)).mpr hsum
      simpa only [add_comm (n + 1)] using h1
    set r : ℝ := x / ((n : ℝ) + 2)
    have hr0 : 0 ≤ r := div_nonneg hx0 (by positivity)
    have hr1 : r < 1 := (div_lt_one (by positivity)).mpr hx_lt
    have hgeom :
        HasSum (fun j : ℕ => (x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * r ^ j)
          ((x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
    have hdom : ∀ j : ℕ,
        x ^ (n + 1 + j) / (Nat.factorial (n + 1 + j) : ℝ) ≤
          (x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * r ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hden_ge : (n : ℝ) + 2 ≤ ((n + 1 + j + 1 : ℕ) : ℝ) := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
        have hden_pos : (0 : ℝ) < ((n + 1 + j + 1 : ℕ) : ℝ) := by positivity
        have hfrac_le : x / ((n + 1 + j + 1 : ℕ) : ℝ) ≤ r := by
          dsimp only [r]
          exact div_le_div_of_nonneg_left hx0 (by positivity) hden_ge
        calc
          x ^ (n + 1 + (j + 1)) / (Nat.factorial (n + 1 + (j + 1)) : ℝ)
              = (x ^ (n + 1 + j) / (Nat.factorial (n + 1 + j) : ℝ)) *
                  (x / ((n + 1 + j + 1 : ℕ) : ℝ)) := by
                rw [show n + 1 + (j + 1) = (n + 1 + j) + 1 by omega, pow_succ, Nat.factorial_succ]
                push_cast
                field_simp
          _ ≤ ((x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * r ^ j) * r := by
                exact mul_le_mul ih hfrac_le (div_nonneg hx0 (le_of_lt hden_pos))
                  (by positivity)
          _ = (x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * r ^ (j + 1) := by
                rw [pow_succ]; ring
    have htail_le := hasSum_le hdom htail_hasSum hgeom
    have hinv_eq : (1 - r)⁻¹ = ((n : ℝ) + 2) / ((n : ℝ) + 2 - x) := by
      dsimp only [r]
      have h1 : (n : ℝ) + 2 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx_lt)
      field_simp [h1, h2]
    rw [hinv_eq] at htail_le
    linarith

/-! ## H3: Symmetry-Folded Modular Transform Algebra & Strict `L > 4 N` Padding Necessity -/

/-- Midpoint aliasing counterexample at `L = 4 N`: in ANY commutative ring with unit `zeta`
satisfying `zeta^(4 Q) = -1` (in particular `ZMod p` for every odd prime `p` with `8 Q | (p - 1)`),
the folded cosine basis element vanishes identically at every odd multiple `(2 n + 1) * 2 Q`. -/
theorem folded_midpoint_aliasing_at_L_eq_4N {R : Type*} [CommRing R]
    (ζ ζinv : R) (Q : ℕ) (hinv : ζ * ζinv = 1) (hneg : ζ ^ (4 * Q) = -1) :
    ∀ n : ℕ, ζ ^ ((2 * n + 1) * (2 * Q)) + ζinv ^ ((2 * n + 1) * (2 * Q)) = 0 := by
  intro n
  have hpow_mul : ζ ^ (2 * Q) * ζinv ^ (2 * Q) = 1 := by
    rw [← mul_pow, hinv, one_pow]
  have hsq : (ζ ^ (2 * Q)) ^ 2 = -1 := by
    rw [← pow_mul, show 2 * Q * 2 = 4 * Q by omega]
    exact hneg
  have hbase : ζ ^ (2 * Q) + ζinv ^ (2 * Q) = 0 := by
    have hinv_eq : ζinv ^ (2 * Q) = -(ζ ^ (2 * Q)) := by
      calc
        ζinv ^ (2 * Q) = 1 * ζinv ^ (2 * Q) := (one_mul _).symm
        _ = (-(ζ ^ (2 * Q) * ζ ^ (2 * Q))) * ζinv ^ (2 * Q) := by
              rw [← sq, hsq, neg_neg]
        _ = -(ζ ^ (2 * Q) * (ζ ^ (2 * Q) * ζinv ^ (2 * Q))) := by ring
        _ = -(ζ ^ (2 * Q)) := by rw [hpow_mul, mul_one]
    rw [hinv_eq, add_neg_cancel]
  have hsq_inv : (ζinv ^ (2 * Q)) ^ 2 = -1 := by
    have h1 : (ζ ^ (2 * Q)) ^ 2 * (ζinv ^ (2 * Q)) ^ 2 = 1 := by
      rw [← mul_pow, hpow_mul, one_pow]
    rw [hsq] at h1
    calc
      (ζinv ^ (2 * Q)) ^ 2 = -(-1 * (ζinv ^ (2 * Q)) ^ 2) := by ring
      _ = -1 := by rw [h1]
  have hodd : ∀ m : ℕ, (ζ ^ (2 * Q)) ^ (2 * m + 1) + (ζinv ^ (2 * Q)) ^ (2 * m + 1) = 0 := by
    intro m
    induction m with
    | zero => simpa using hbase
    | succ m ih =>
      have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [h1, pow_add _ (2 * m + 1) 2, pow_add _ (2 * m + 1) 2, hsq, hsq_inv]
      calc
        (ζ ^ (2 * Q)) ^ (2 * m + 1) * (-1) + (ζinv ^ (2 * Q)) ^ (2 * m + 1) * (-1)
            = -((ζ ^ (2 * Q)) ^ (2 * m + 1) + (ζinv ^ (2 * Q)) ^ (2 * m + 1)) := by ring
        _ = 0 := by rw [ih, neg_zero]
  rw [mul_comm (2 * n + 1) (2 * Q), pow_mul ζ (2 * Q), pow_mul ζinv (2 * Q)]
  exact hodd n

/-- Exact tensor-stress sector multiplication algebra `(S16)`: for any reflection ring
homomorphism `refl : R ->+* R` fixing the even parts (`refl Eu = Eu`, `refl Ev = Ev`) and
negating the odd parts (`refl Ou = -Ou`, `refl Ov = -Ov`), multiplying two midpoint-sector
decompositions `(E_u + O_u) * (E_v + O_v)` separates into an even channel `E_u E_v + O_u O_v`
fixed by `refl` and an odd channel `E_u O_v + O_u E_v` negated by `refl` in any commutative ring. -/
theorem folded_stress_sector_parity_identity {R : Type*} [CommRing R]
    (refl : R →+* R) (Eu Ou Ev Ov : R)
    (hEu : refl Eu = Eu) (hOu : refl Ou = -Ou)
    (hEv : refl Ev = Ev) (hOv : refl Ov = -Ov) :
    ((Eu + Ou) * (Ev + Ov) = (Eu * Ev + Ou * Ov) + (Eu * Ov + Ou * Ev)) ∧
    (refl (Eu * Ev + Ou * Ov) = Eu * Ev + Ou * Ov) ∧
    (refl (Eu * Ov + Ou * Ev) = -(Eu * Ov + Ou * Ev)) := by
  refine ⟨by ring, ?_, ?_⟩
  · simp [map_add, map_mul, hEu, hOu, hEv, hOv]
  · simp [map_add, map_mul, hEu, hOu, hEv, hOv]; ring

/-- Checkerboard sublattice annihilator and half-period shift sign-flip:
`(k1 + k2), (k1 + k3), (k2 + k3)` are all even iff `k1, k2, k3` share parity mod 2, and
whenever all three are odd, `(-1)^(k1 + k2 + k3) = -1` (refuting invariance under `(1/2, 1/2, 1/2)`). -/
theorem checkerboard_annihilator_and_half_shift_negation (k1 k2 k3 : ℤ) :
    (2 ∣ (k1 + k2) ∧ 2 ∣ (k1 + k3) ∧ 2 ∣ (k2 + k3) ↔
      k1 % 2 = k2 % 2 ∧ k2 % 2 = k3 % 2) ∧
    (k1 % 2 = 1 → k2 % 2 = 1 → k3 % 2 = 1 →
      (-1 : ℤ) ^ (k1 + k2 + k3).natAbs = -1) := by
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨h12, h13, h23⟩
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_, ?_⟩ <;> omega
  · intro h1 h2 h3
    have hodd : Odd (k1 + k2 + k3).natAbs := by
      have hsum_odd : (k1 + k2 + k3) % 2 = 1 := by omega
      have habs_mod : ((k1 + k2 + k3).natAbs : ℤ) % 2 = 1 := by
        rcases le_or_gt 0 (k1 + k2 + k3) with hnn | hneg
        · rw [Int.natAbs_of_nonneg hnn]; exact hsum_odd
        · have hne : ((k1 + k2 + k3).natAbs : ℤ) = -(k1 + k2 + k3) := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
          rw [hne]; omega
      have hnat_mod : (k1 + k2 + k3).natAbs % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hnat_mod
    exact hodd.neg_one_pow

/-! ## H4: Shared-Denominator Rational Slabs: Cleared Residual & Differential Supersolution -/

/-- Exact cleared residual identity for shared-denominator rational slabs `v(z) = P(z) / Q(z)`:
clearing `Q(z)^2` eliminates division and produces the polynomial Wronskian residual
`Q P' - Q' P + a Q P + b P^2 - Q^2 f`. -/
theorem rational_slab_cleared_residual_identity {P P' Q Q' : ℝ → ℝ} {a b f : ℝ} {z : ℝ}
    (hP : HasDerivAt P (P' z) z) (hQ : HasDerivAt Q (Q' z) z) (hQne : Q z ≠ 0) :
    ∃ v' : ℝ,
      HasDerivAt (fun s => P s / Q s) v' z ∧
      Q z ^ 2 * (v' + a * (P z / Q z) + b * (P z / Q z) ^ 2 - f) =
        (Q z * P' z - Q' z * P z) + a * Q z * P z + b * P z ^ 2 - Q z ^ 2 * f := by
  have hdiv := hP.fun_div hQ hQne
  refine ⟨(P' z * Q z - P z * Q' z) / Q z ^ 2, hdiv, ?_⟩
  field_simp [hQne]

/-- Continuous differential supersolution comparison theorem for rational slabs (zero
transcendental integration of `1 / Q^2`): if `Q > 0`, `g = b' - a b - c b^2 >= 0`, and
`Q^4 g^2 >= S >= 0` on `[0, 1]`, while `r` satisfies `r(0) <= b(0)` and
`r'(z) <= a r(z) + c r(z)^2 + sqrt(S(z)) / Q(z)^2`, then `r(z) <= b(z)` for all `z in [0, 1]`. -/
theorem rational_slab_supersolution_comparison
    {r r' b b' Q S : ℝ → ℝ} {a c : ℝ}
    (hr : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt r (r' z) z)
    (hb : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt b (b' z) z)
    (hQ : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 < Q z)
    (hg_nonneg : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b' z - a * b z - c * b z ^ 2)
    (hsuper : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      S z ≤ Q z ^ 4 * (b' z - a * b z - c * b z ^ 2) ^ 2)
    (hr_ode : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      r' z ≤ a * r z + c * r z ^ 2 + Real.sqrt (S z) / Q z ^ 2)
    (hinit : r 0 ≤ b 0) :
    ∀ z ∈ Set.Icc (0 : ℝ) 1, r z ≤ b z := by
  -- Construct a uniform Lipschitz constant `L >= |a| + |c| * (|r z| + |b z|)` on compact `[0, 1]`.
  have hcont_r : ContinuousOn r (Set.Icc 0 1) := fun z hz => (hr z hz).continuousAt.continuousWithinAt
  have hcont_b : ContinuousOn b (Set.Icc 0 1) := fun z hz => (hb z hz).continuousAt.continuousWithinAt
  have hcont_sum : ContinuousOn (fun z => |r z| + |b z|) (Set.Icc 0 1) :=
    hcont_r.abs.add hcont_b.abs
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_sum
  set L : ℝ := |a| + |c| * max M 0
  have hL_bound : ∀ z ∈ Set.Icc (0 : ℝ) 1, a + c * (r z + b z) ≤ L := by
    intro z hz
    have hnorm := hM z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hnorm
    have habs : |r z + b z| ≤ max M 0 := le_trans (abs_add_le _ _) (le_trans hnorm (le_max_left _ _))
    have hc_le : c * (r z + b z) ≤ |c| * max M 0 := by
      calc
        c * (r z + b z) ≤ |c * (r z + b z)| := le_abs_self _
        _ = |c| * |r z + b z| := abs_mul _ _
        _ ≤ |c| * max M 0 := mul_le_mul_of_nonneg_left habs (abs_nonneg c)
    have ha_le : a ≤ |a| := le_abs_self a
    dsimp only [L]
    linarith
  -- Pointwise differential inequality for `w = r - b`: whenever `w z >= 0`, `w' z <= L * w z`.
  let w : ℝ → ℝ := fun z => r z - b z
  let w' : ℝ → ℝ := fun z => r' z - b' z
  have hw_deriv : ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt w (w' z) z := fun z hz =>
    (hr z hz).fun_sub (hb z hz)
  have hw_ineq : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w z → w' z ≤ L * w z := by
    intro z hz hw0
    have hQz : 0 < Q z := hQ z hz
    have hQ2 : 0 < Q z ^ 2 := sq_pos_of_pos hQz
    have hgz : 0 ≤ b' z - a * b z - c * b z ^ 2 := hg_nonneg z hz
    have hsqrt_le : Real.sqrt (S z) / Q z ^ 2 ≤ b' z - a * b z - c * b z ^ 2 := by
      rw [div_le_iff₀ hQ2]
      have hsq_eq : ((b' z - a * b z - c * b z ^ 2) * Q z ^ 2) ^ 2 =
          Q z ^ 4 * (b' z - a * b z - c * b z ^ 2) ^ 2 := by ring
      have hle_sq : Real.sqrt (S z) ≤ Real.sqrt (((b' z - a * b z - c * b z ^ 2) * Q z ^ 2) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [hsq_eq]
        exact hsuper z hz
      rwa [Real.sqrt_sq (mul_nonneg hgz (le_of_lt hQ2))] at hle_sq
    have hdiff : w' z ≤ (a + c * (r z + b z)) * w z := by
      have hode := hr_ode z hz
      dsimp only [w, w']
      nlinarith
    exact le_trans hdiff (mul_le_mul_of_nonneg_right (hL_bound z hz) hw0)
  -- Suppose `w T > 0` for some `T in [0, 1]`. Take the last zero `tstar = sSup {z in [0, T] | w z <= 0}`.
  intro T hT
  by_contra hgt
  push Not at hgt
  have hwT_pos : 0 < w T := sub_pos.mpr hgt
  let Z : Set ℝ := Set.Icc 0 T ∩ w ⁻¹' Set.Iic 0
  have hcont_w : ContinuousOn w (Set.Icc 0 T) := fun z hz =>
    (hw_deriv z ⟨hz.1, le_trans hz.2 hT.2⟩).continuousAt.continuousWithinAt
  have hZ_closed : IsClosed Z :=
    hcont_w.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have h0_mem : (0 : ℝ) ∈ Z := ⟨⟨le_refl 0, hT.1⟩, sub_nonpos.mpr hinit⟩
  have hZ_nonempty : Z.Nonempty := ⟨0, h0_mem⟩
  have hZ_bdd : BddAbove Z := ⟨T, fun z hz => hz.1.2⟩
  set tstar : ℝ := sSup Z
  have htstar_mem : tstar ∈ Z := hZ_closed.csSup_mem hZ_nonempty hZ_bdd
  have htstar_nonneg : 0 ≤ tstar := htstar_mem.1.1
  have htstar_le_T : tstar ≤ T := htstar_mem.1.2
  have hwtstar_le : w tstar ≤ 0 := htstar_mem.2
  have htstar_lt_T : tstar < T := by
    rcases eq_or_lt_of_le htstar_le_T with hEq | hlt
    · rw [hEq] at hwtstar_le; linarith
    · exact hlt
  -- On `(tstar, T]`, `w z > 0`, and by continuity `w tstar = 0`.
  have hw_pos_on : ∀ z ∈ Set.Ioc tstar T, 0 < w z := by
    intro z hz
    by_contra hle
    push Not at hle
    have hz_mem : z ∈ Z := ⟨⟨le_trans htstar_nonneg (le_of_lt hz.1), hz.2⟩, hle⟩
    have := le_csSup hZ_bdd hz_mem
    linarith [hz.1]
  have hw_nonneg_on : ∀ z ∈ Set.Icc tstar T, 0 ≤ w z := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with rfl | hlt
    · -- Show `w tstar >= 0` from right-continuity of `w` at `tstar` and `w > 0` on `(tstar, T]`.
      by_contra hneg
      push Not at hneg
      have hcont_at : ContinuousWithinAt w (Set.Icc 0 T) tstar :=
        hcont_w tstar ⟨htstar_nonneg, htstar_le_T⟩
      have hnhds : w ⁻¹' Set.Iio 0 ∈ nhdsWithin tstar (Set.Icc 0 T) :=
        hcont_at (Iio_mem_nhds hneg)
      rw [Metric.mem_nhdsWithin_iff] at hnhds
      obtain ⟨δ, hδ, hball⟩ := hnhds
      set z1 : ℝ := tstar + min (δ / 2) ((T - tstar) / 2)
      have hz1_gt : tstar < z1 := by
        dsimp only [z1]
        have : 0 < min (δ / 2) ((T - tstar) / 2) := lt_min (half_pos hδ) (half_pos (sub_pos.mpr htstar_lt_T))
        linarith
      have hz1_le_T : z1 ≤ T := by
        dsimp only [z1]
        have : min (δ / 2) ((T - tstar) / 2) ≤ (T - tstar) / 2 := min_le_right _ _
        linarith
      have hz1_in_ball : z1 ∈ Metric.ball tstar δ ∩ Set.Icc 0 T := by
        refine ⟨?_, ⟨le_trans htstar_nonneg (le_of_lt hz1_gt), hz1_le_T⟩⟩
        rw [Metric.mem_ball, Real.dist_eq]
        dsimp only [z1]
        have hpos : 0 < min (δ / 2) ((T - tstar) / 2) := lt_min (half_pos hδ) (half_pos (sub_pos.mpr htstar_lt_T))
        have hle : min (δ / 2) ((T - tstar) / 2) ≤ δ / 2 := min_le_left _ _
        rw [show tstar + min (δ / 2) ((T - tstar) / 2) - tstar = min (δ / 2) ((T - tstar) / 2) by ring,
          abs_of_pos hpos]
        linarith
      have hwz1_neg : w z1 < 0 := hball hz1_in_ball
      have hwz1_pos : 0 < w z1 := hw_pos_on z1 ⟨hz1_gt, hz1_le_T⟩
      linarith
    · exact le_of_lt (hw_pos_on z ⟨hlt, hz.2⟩)
  have hwtstar_zero : w tstar = 0 :=
    le_antisymm hwtstar_le (hw_nonneg_on tstar ⟨le_refl tstar, htstar_le_T⟩)
  -- Apply integrating-factor MVT to `G(z) = w(z) * exp(-L * z)` on `[tstar, T]`.
  let G : ℝ → ℝ := fun z => w z * Real.exp (-(L * z))
  let G' : ℝ → ℝ := fun z => (w' z - L * w z) * Real.exp (-(L * z))
  have hG_deriv : ∀ z ∈ Set.Icc tstar T, HasDerivAt G (G' z) z := by
    intro z hz
    have h1 := hw_deriv z ⟨le_trans htstar_nonneg hz.1, le_trans hz.2 hT.2⟩
    have hlin : HasDerivAt (fun u => -(L * u)) (-L) z := by
      simpa using ((hasDerivAt_id z).const_mul L).fun_neg
    have h2 : HasDerivAt (fun u => Real.exp (-(L * u))) (Real.exp (-(L * z)) * (-L)) z := by
      simpa using hlin.exp
    exact (h1.fun_mul h2).congr_deriv (by dsimp only [G']; ring)
  have hcont_G : ContinuousOn G (Set.Icc tstar T) := fun z hz =>
    (hG_deriv z hz).continuousAt.continuousWithinAt
  have hd_open : ∀ z ∈ Set.Ioo tstar T, HasDerivAt G (G' z) z := fun z hz =>
    hG_deriv z ⟨le_of_lt hz.1, le_of_lt hz.2⟩
  obtain ⟨ξ, hξ_mem, hξ_mvt⟩ := exists_hasDerivAt_eq_slope G G' htstar_lt_T hcont_G hd_open
  have hξ_icc : ξ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans htstar_nonneg (le_of_lt hξ_mem.1), le_trans (le_of_lt hξ_mem.2) hT.2⟩
  have hGξ_nonpos : G' ξ ≤ 0 := by
    have hle := hw_ineq ξ hξ_icc (hw_nonneg_on ξ ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (le_of_lt (Real.exp_pos _))
  have hslope : (G T - G tstar) / (T - tstar) ≤ 0 := hξ_mvt ▸ hGξ_nonpos
  have hGT_le : G T ≤ G tstar := by
    have hpos : 0 < T - tstar := sub_pos.mpr htstar_lt_T
    have h1 := mul_nonpos_of_nonpos_of_nonneg hslope (le_of_lt hpos)
    rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at h1
    linarith
  have hGtstar : G tstar = 0 := by simp [G, hwtstar_zero]
  rw [hGtstar] at hGT_le
  have hwT_nonpos : w T ≤ 0 := nonpos_of_mul_nonpos_left hGT_le (Real.exp_pos _)
  linarith

/-! ## H5: Large-Data Symmetry Obstructions, Gauss Lattice Quantization, & DWR / Shadowing Refutations -/

/-- Homochiral non-invariance refutation: on the positive-helicity triad `k = (1, 0, 0)`,
`l = (0, 2, 0)`, `p = (1, 2, 0)` with `a_k = (0, 1, i)` and `b_l = (i, 0, 1)` (both
solenoidal and positive-helicity `i k x a_k = |k| a_k`), the negative-helicity projection of
`F = i ((a_k . l) b_l + (b_l . k) a_k)` has exact squared norm `(14 / 5 - 6 / sqrt 5) / 2 > 0`. -/
theorem homochiral_triad_negative_helicity_leak :
    let a : Fin 3 → ℂ := ![0, 1, Complex.I]
    let b : Fin 3 → ℂ := ![Complex.I, 0, 1]
    -- `a . l = 2`, `b . k = i`, so `F = i * (2 b + i a) = (-2, -1, i)`.
    let F : Fin 3 → ℂ := ![-2, -1, Complex.I]
    -- Negative-helicity unit eigenvector at `p = (1, 2, 0)` (`|p| = sqrt 5`):
    -- `h_minus = (-2 / sqrt 5, 1 / sqrt 5, -i) / sqrt 2`, verified orthogonal to `p` and unit norm.
    let hm : Fin 3 → ℂ :=
      ![((-2 : ℝ) / Real.sqrt 10 : ℂ), ((1 : ℝ) / Real.sqrt 10 : ℂ),
        (-(1 : ℝ) / Real.sqrt 2 : ℂ) * Complex.I]
    -- 1. Solenoidality and positive-helicity eigen-equations `i k x a = |k| a`, `i l x b = |l| b`:
    (1 * a 0 + 0 * a 1 + 0 * a 2 = 0) ∧
    (0 * b 0 + 2 * b 1 + 0 * b 2 = 0) ∧
    (Complex.I * (0 * a 2 - 0 * a 1) = a 0 ∧
      Complex.I * (0 * a 0 - 1 * a 2) = a 1 ∧
      Complex.I * (1 * a 1 - 0 * a 0) = a 2) ∧
    (Complex.I * (2 * b 2 - 0 * b 1) = 2 * b 0 ∧
      Complex.I * (0 * b 0 - 0 * b 2) = 2 * b 1 ∧
      Complex.I * (0 * b 1 - 2 * b 0) = 2 * b 2) ∧
    -- 2. Derived forcing vector `F = i * ((a . l) b + (b . k) a)` with `a . l = 2`, `b . k = i`:
    (0 * a 0 + 2 * a 1 + 0 * a 2 = 2) ∧
    (1 * b 0 + 0 * b 1 + 0 * b 2 = Complex.I) ∧
    (∀ j : Fin 3, Complex.I * (2 * b j + Complex.I * a j) = F j) ∧
    -- 3. `hm` is orthogonal to `p = (1, 2, 0)`, unit-norm, and negative-helicity (`i p x hm = -sqrt 5 hm`):
    (1 * hm 0 + 2 * hm 1 + 0 * hm 2 = 0) ∧
    (∑ j : Fin 3, ‖hm j‖ ^ 2 = 1) ∧
    (Complex.I * (2 * hm 2 - 0 * hm 1) = -(Real.sqrt 5 : ℂ) * hm 0 ∧
      Complex.I * (0 * hm 0 - 1 * hm 2) = -(Real.sqrt 5 : ℂ) * hm 1 ∧
      Complex.I * (1 * hm 1 - 2 * hm 0) = -(Real.sqrt 5 : ℂ) * hm 2) ∧
    -- 4. Exact squared magnitude `|<hm, F>|^2 = (14 / 5 - 6 / sqrt 5) / 2 > 0`:
    ‖∑ j : Fin 3, starRingEnd ℂ (hm j) * F j‖ ^ 2 = (14 / 5 - 6 / Real.sqrt 5) / 2 ∧
    0 < (14 / 5 - 6 / Real.sqrt 5) / 2 := by
  dsimp only
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs10 : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs10_eq : Real.sqrt 10 = Real.sqrt 5 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  refine ⟨by simp, by simp, ?_, ?_, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp, ?_, by simp⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_sub, mul_neg]
    rw [Complex.I_mul_I]; norm_num
  · refine ⟨by simp; ring, by simp, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val, zero_mul, zero_sub, mul_neg]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-2 : ℂ) * hI2
  · intro j
    fin_cases j
    · simp; ring_nf; rw [Complex.I_sq]; norm_num
    · simp
    · simp; norm_num
  · simp
    ring
  · simp [Fin.sum_univ_three, div_pow, sq_abs, hsq10]
    norm_num
  · have hs5_ne : (Real.sqrt 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs5)
    have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs2)
    have hsq5_c : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by exact_mod_cast hsq5
    have hs10_c : (Real.sqrt 10 : ℂ) = (Real.sqrt 5 : ℂ) * (Real.sqrt 2 : ℂ) := by
      exact_mod_cast hs10_eq
    refine ⟨?_, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, sub_zero]
      rw [hs10_c]
      push_cast
      field_simp [hs5_ne, hs2_ne]
      rw [Complex.I_sq]; ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul,
        zero_sub]
      rw [hs10_c]
      push_cast
      field_simp [hs5_ne, hs2_ne]
      rw [Complex.I_sq]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
      rw [hs10_c]
      push_cast
      field_simp [hs5_ne, hs2_ne]
      rw [hsq5_c]; ring
  · simp only [Fin.sum_univ_three]
    have hip :
        starRingEnd ℂ (![((-2 : ℝ) / Real.sqrt 10 : ℂ), ((1 : ℝ) / Real.sqrt 10 : ℂ),
          (-(1 : ℝ) / Real.sqrt 2 : ℂ) * Complex.I] 0) * ![-2, -1, Complex.I] 0 +
        starRingEnd ℂ (![((-2 : ℝ) / Real.sqrt 10 : ℂ), ((1 : ℝ) / Real.sqrt 10 : ℂ),
          (-(1 : ℝ) / Real.sqrt 2 : ℂ) * Complex.I] 1) * ![-2, -1, Complex.I] 1 +
        starRingEnd ℂ (![((-2 : ℝ) / Real.sqrt 10 : ℂ), ((1 : ℝ) / Real.sqrt 10 : ℂ),
          (-(1 : ℝ) / Real.sqrt 2 : ℂ) * Complex.I] 2) * ![-2, -1, Complex.I] 2 =
        ((3 / Real.sqrt 10 - 1 / Real.sqrt 2 : ℝ) : ℂ) := by
      simp [map_ofNat]
      linear_combination ((1 : ℂ) / (Real.sqrt 2 : ℂ)) * Complex.I_sq
    rw [hip, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hs10_eq]
    field_simp [ne_of_gt hs5, ne_of_gt hs2]
    nlinarith [hsq5, hsq2]
  · have hlt : (6 : ℝ) / Real.sqrt 5 < 14 / 5 := by
      rw [div_lt_div_iff₀ hs5 (by norm_num : (0 : ℝ) < 5)]
      have hsq : (30 : ℝ) ^ 2 < (14 * Real.sqrt 5) ^ 2 := by
        rw [mul_pow, hsq5]
        norm_num
      nlinarith [hs5]
    linarith

/-- Improper-isometry Beltrami distance floor: if `u = u_plus + u_minus` with orthogonal
helicity sectors of equal norm (`||u_plus||^2 = ||u_minus||^2`), then EVERY purely
positive-chirality field `b` (`b_minus = 0`) has squared distance `>= ||u||^2 / 2`. -/
theorem improper_isometry_beltrami_distance_floor
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {uPlus uMinus bPlus : H}
    (horth_u : inner ℝ uPlus uMinus = 0)
    (horth_b : inner ℝ bPlus uMinus = 0)
    (heq : ‖uPlus‖ ^ 2 = ‖uMinus‖ ^ 2) :
    ‖uPlus + uMinus‖ ^ 2 / 2 ≤ ‖(uPlus + uMinus) - bPlus‖ ^ 2 := by
  have hu_sq : ‖uPlus + uMinus‖ ^ 2 = ‖uPlus‖ ^ 2 + ‖uMinus‖ ^ 2 := by
    rw [norm_add_sq_real, horth_u, mul_zero, add_zero]
  have hsub_orth : inner ℝ (uPlus - bPlus) uMinus = 0 := by
    rw [inner_sub_left, horth_u, horth_b, sub_self]
  have hdist_sq : ‖(uPlus + uMinus) - bPlus‖ ^ 2 = ‖uPlus - bPlus‖ ^ 2 + ‖uMinus‖ ^ 2 := by
    have hrew : (uPlus + uMinus) - bPlus = (uPlus - bPlus) + uMinus := by abel
    rw [hrew, norm_add_sq_real, hsub_orth, mul_zero, add_zero]
  have hnn : 0 ≤ ‖uPlus - bPlus‖ ^ 2 := sq_nonneg _
  linarith

/-- Cyclic axis-permutation vertical floor: equal directional energies `E1 = E2 = E3` enforce
vertical complement `E3 = (E1 + E2 + E3) / 3` and horizontal fraction `(E1 + E2) = (2/3) (E1 + E2 + E3)`. -/
theorem cyclic_axis_vertical_floor {E1 E2 E3 : ℝ} (h12 : E1 = E2) (h23 : E2 = E3) :
    E3 = (E1 + E2 + E3) / 3 ∧ E1 + E2 = 2 / 3 * (E1 + E2 + E3) := by
  constructor <;> linarith

/-- Gauss 2D orthogonal lattice defect bound (`3 a_0 b_0 <= 4 D`) and explicit dependent-coordinate
rounding counterexample on `kappa = (1, 1, 1)` at `z = (49/100, 49/100, -98/100)`: rounding the
first two coordinates `z_0, z_1` to nearest integers (`round(49/100) = 0`) and solving the plane
constraint `v_2 = -(v_0 + v_1)` yields `v_dep = (0, 0, 0)` with squared error `7203/5000`, whereas
the CVP lattice vector `v_cvp = (0, 1, -1)` gives squared error `2503/5000`. -/
theorem gauss_lattice_defect_and_cartesian_refutation :
    (∀ a0 b0 c0 D : ℝ, 0 < a0 → a0 ≤ b0 → 2 * |c0| ≤ a0 → a0 * b0 - c0 ^ 2 = D →
      3 * (a0 * b0) ≤ 4 * D) ∧
    (let z : Fin 3 → ℝ := ![49 / 100, 49 / 100, -(98 / 100)]
     let r0 : ℝ := (round (z 0) : ℝ)
     let r1 : ℝ := (round (z 1) : ℝ)
     let v_dep : Fin 3 → ℝ := ![r0, r1, -(r0 + r1)]
     let v_cvp : Fin 3 → ℝ := ![0, 1, -1]
     (v_dep = ![0, 0, 0]) ∧
     (v_dep 0 + v_dep 1 + v_dep 2 = 0) ∧
     (v_cvp 0 + v_cvp 1 + v_cvp 2 = 0) ∧
     (∑ i : Fin 3, (z i - v_dep i) ^ 2) = 7203 / 5000 ∧
     (∑ i : Fin 3, (z i - v_cvp i) ^ 2) = 2503 / 5000 ∧
     (∑ i : Fin 3, (z i - v_cvp i) ^ 2) < (∑ i : Fin 3, (z i - v_dep i) ^ 2)) := by
  refine ⟨?_, ?_⟩
  · intro a0 b0 c0 D ha0 hab hc hD
    have hcsq : 4 * c0 ^ 2 ≤ a0 ^ 2 := by
      have h1 : (2 * |c0|) ^ 2 ≤ a0 ^ 2 := by nlinarith [abs_nonneg c0]
      rw [mul_pow, sq_abs] at h1
      linarith
    have ha2_le : a0 ^ 2 ≤ a0 * b0 := by nlinarith
    linarith
  · dsimp only
    have hr49 : round (49 / 100 : ℝ) = 0 := by
      rw [round_eq, show (49 / 100 : ℝ) + 1 / 2 = 99 / 100 by norm_num]
      exact Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
    have hv_dep : (![(round (49 / 100 : ℝ) : ℝ), (round (49 / 100 : ℝ) : ℝ),
        -((round (49 / 100 : ℝ) : ℝ) + (round (49 / 100 : ℝ) : ℝ))] : Fin 3 → ℝ) = ![0, 0, 0] := by
      rw [hr49]; funext i; fin_cases i <;> simp
    refine ⟨by simpa using hv_dep, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hr49]
    · simp
    · simp [hr49, Fin.sum_univ_three]; norm_num
    · simp [Fin.sum_univ_three]; norm_num
    · simp [hr49, Fin.sum_univ_three]; norm_num

/-- DWR quadratic-remainder counterexample: for `x' = lam * x`, `y' = -lam * y + x^2` (`lam != 0`)
with `x(0) = eps, y(0) = 0`, the exact solution satisfies
`y(T) = eps^2 * (e^(2 lam T) - e^(-lam T)) / (3 lam)` (vanishing first variation in `eps`, with
`O(e^(2 lam T))` nonlinear growth for `lam > 0`). -/
theorem dwr_quadratic_remainder_counterexample {lam ε : ℝ} (hlam : lam ≠ 0) :
    let x : ℝ → ℝ := fun t => ε * Real.exp (lam * t)
    let y : ℝ → ℝ := fun t => ε ^ 2 * (Real.exp (2 * lam * t) - Real.exp (-(lam * t))) / (3 * lam)
    x 0 = ε ∧ y 0 = 0 ∧
    (∀ t : ℝ, HasDerivAt x (lam * x t) t) ∧
    (∀ t : ℝ, HasDerivAt y (-(lam * y t) + (x t) ^ 2) t) := by
  dsimp only
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro t
    have hlin : HasDerivAt (fun s => lam * s) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    have hexp : HasDerivAt (fun s => Real.exp (lam * s)) (Real.exp (lam * t) * lam) t := by
      simpa using hlin.exp
    exact (hexp.const_mul ε).congr_deriv (by ring)
  · intro t
    have h1 : HasDerivAt (fun s => Real.exp (2 * lam * s)) (Real.exp (2 * lam * t) * (2 * lam)) t := by
      have hlin : HasDerivAt (fun s => 2 * lam * s) (2 * lam) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * lam)
      simpa using hlin.exp
    have h2 : HasDerivAt (fun s => Real.exp (-(lam * s))) (Real.exp (-(lam * t)) * (-lam)) t := by
      have hlin : HasDerivAt (fun s => -(lam * s)) (-lam) t := by
        simpa using ((hasDerivAt_id t).const_mul lam).fun_neg
      simpa using hlin.exp
    have hsub := h1.fun_sub h2
    have hscaled := (hsub.const_mul (ε ^ 2)).div_const (3 * lam)
    refine hscaled.congr_deriv ?_
    have hexp_sq : Real.exp (lam * t) ^ 2 = Real.exp (2 * lam * t) := by
      rw [sq, ← Real.exp_add]
      congr 1; ring
    field_simp [hlam]
    nlinarith [hexp_sq]

/-- Switched-scalar shadowing refutation: for `x'(t) = -x(t) + 1` on `[0, L]` and
`x'(t) = +x(t) + 1` on `[L, 2 L]`, the exact endpoint jump is `x(2 L) - x(0) = 2 * (e^L - 1)`
independently of `x(0)`, forcing `max(|x(0)|, |x(2 L)|) >= e^L - 1` for EVERY initial datum. -/
theorem switched_scalar_refutes_free_initial_uniform_shadowing {L : ℝ} (hL : 0 ≤ L) (x0 : ℝ) :
    let x1 : ℝ → ℝ := fun t => 1 + (x0 - 1) * Real.exp (-t)
    let xL : ℝ := x1 L
    let x2 : ℝ → ℝ := fun t => -1 + (xL + 1) * Real.exp (t - L)
    x1 0 = x0 ∧
    x2 L = x1 L ∧
    (∀ t : ℝ, HasDerivAt x1 (-(x1 t) + 1) t) ∧
    (∀ t : ℝ, HasDerivAt x2 (x2 t + 1) t) ∧
    x2 (2 * L) - x1 0 = 2 * (Real.exp L - 1) ∧
    0 ≤ Real.exp L - 1 ∧
    Real.exp L - 1 ≤ max |x1 0| |x2 (2 * L)| := by
  dsimp only
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hexp : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * (-1)) t := by
      simpa using (hasDerivAt_id t).fun_neg.exp
    have h := (hasDerivAt_const t (1 : ℝ)).fun_add (hexp.const_mul (x0 - 1))
    exact h.congr_deriv (by ring)
  · intro t
    have hexp : HasDerivAt (fun s => Real.exp (s - L)) (Real.exp (t - L) * 1) t := by
      simpa using ((hasDerivAt_id t).sub_const L).exp
    have h := (hasDerivAt_const t (-1 : ℝ)).fun_add (hexp.const_mul (1 + (x0 - 1) * Real.exp (-L) + 1))
    exact h.congr_deriv (by ring)
  · have h2L : 2 * L - L = L := by ring
    rw [h2L]
    have hmul : Real.exp (-L) * Real.exp L = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    simp only [neg_zero, Real.exp_zero, mul_one]
    linear_combination (x0 - 1) * hmul
  · linarith [Real.one_le_exp hL]
  · have hjump : (-1 + (1 + (x0 - 1) * Real.exp (-L) + 1) * Real.exp (2 * L - L)) -
        (1 + (x0 - 1) * Real.exp (-0)) = 2 * (Real.exp L - 1) := by
      have h2L : 2 * L - L = L := by ring
      rw [h2L]
      have hmul : Real.exp (-L) * Real.exp L = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      simp only [neg_zero, Real.exp_zero, mul_one]
      linear_combination (x0 - 1) * hmul
    have h1 : 1 + (x0 - 1) * Real.exp (-0) ≤ |1 + (x0 - 1) * Real.exp (-0)| := le_abs_self _
    have h2 : -(1 + (x0 - 1) * Real.exp (-0)) ≤ |1 + (x0 - 1) * Real.exp (-0)| := neg_le_abs _
    have h3 : -1 + (1 + (x0 - 1) * Real.exp (-L) + 1) * Real.exp (2 * L - L) ≤
        |-1 + (1 + (x0 - 1) * Real.exp (-L) + 1) * Real.exp (2 * L - L)| := le_abs_self _
    have hm1 := le_max_left |1 + (x0 - 1) * Real.exp (-0)|
      |-1 + (1 + (x0 - 1) * Real.exp (-L) + 1) * Real.exp (2 * L - L)|
    have hm2 := le_max_right |1 + (x0 - 1) * Real.exp (-0)|
      |-1 + (1 + (x0 - 1) * Real.exp (-L) + 1) * Real.exp (2 * L - L)|
    linarith

end Navier.BlockPropagationTransformHypotheses
