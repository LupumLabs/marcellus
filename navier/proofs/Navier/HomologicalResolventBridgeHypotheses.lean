import Mathlib

/-!
# Derivative-Aware Homological Resolvent Bridge, Trace-Free 3D Identity, and One-Shrink Chart Hypotheses

Formalizes competing hypotheses and sharp counterexamples for eliminating the `O(d_z^{-2})`
homological resolvent conditioning cliff and bridging Hilbert Taylor charts to classical
periodic `A_2` Wiener majorants on the unit torus `T_1^3` (`q = 2 * pi`):

- **H1 (Exact 3D Trace-Free Matrix Polynomial Identity & Refutations)**:
  Proves for every real symmetric trace-free 3x3 matrix `S` and every real trace-free 3x3
  matrix `C = Q + [a]_x` (`r = ||C||_F^2`, `M = C^T C + C C^T`) the exact polynomial identity
    `||M - (2 * r / 3) * I||_F^2 = (2 / 3) * r^2 - 8 * ||Q a||_2^2 <= (2 / 3) * r^2`,
  and deduces the sharp division-free squared trace bound
    `(tr (S * (C^T C + C C^T)))^2 <= (2 / 3) * ||S||_F^2 * ||C||_F^4`
  (improving the naive `2 * ||S||_F * ||C||_F^2` Frobenius bound by `1 / sqrt 6`).
  Simultaneously refutes dropping `tr C = 0` via `S = diag(2, -1, -1), C = diag(1, 0, 0)` (`16 > 4`),
  and refutes complex background equilibria via the explicit mean-zero divergence-free 3D Fourier
  shear `U(x) = I * cos(2*pi*x_2) * e_1`, `w(x) = (exp(2*pi*I*x_1) + exp(2*pi*I*(x_1 + x_2))) * e_3`
  whose finite-mode convection pairing has real part `-2 * pi != 0`.
- **H2 (Single-Pole Energy Bridge `C_bridge`, Universal Dominance `C_bridge <= C_dir`,
  Exact 3-Branch Half-ABC Certificates, & Stokes-Neumann / Resonance Refutations)**:
  Proves the exact two-branch closed-form quadratic maximization bound `C_bridge(z)^2`
  for the scalar differentiated-energy plus lower-order inequality, proves universal dominance
  `C_bridge(z)^2 <= C_dir(z)^2` for the lower-order parameter `alpha = c_1(z) / kappa`
  whenever `gamma <= gamma_1` and `d_z^{(1)} > 0`, proves the exact 3-branch identity linking
  `halfAbcBridgeSq n` to `energyBridgeSq` for all `n >= 115` (`nu = 1 / (24 * pi)`, `kappa = 2 * pi`,
  `gamma = 49 * pi / 20`, `gamma_1 = 89 * pi / 20`, `z = n * pi / 50`), and certifies exact
  rational upper bounds at 9 sample points across all three branches including the negative-coefficient
  band `223 <= n <= 255`:
  `C_115 <= 433`, `C_130 <= 23`, `C_159 <= 10`, `C_200 <= 6`, `C_215 <= 5` (vs `C_dir(215) = 120`),
  `C_230 <= 9/2`, `C_255 <= 10/3`, `C_256 <= 3`, `C_300 <= 2`.
  Simultaneously refutes the right-preconditioned `H^1` Stokes-Neumann contraction factor for all
  `1 <= n <= 2153` and proves non-existence of a polynomial invariant graph `y = P(x)` for the
  resonant system `x' = lambda x, y' = 2 lambda y + x^2`.
- **H3 (Constructive 3D Cube-Shell `L_2 <= 181/1000` & One-Shrink Hilbert-Chart-to-Wiener Majorants)**:
  Proves the finite 3D cube-shell quartic sum bound `sum_{j=1}^M (24 j^2 + 2) / (2*pi*j)^4 < (181/1000)^2`
  with zero zeta machinery, proves the exact one-shrink derivative sum bound
  `sum_{n=0}^N n * sigma^n <= sigma / (1 - sigma)^2` (`0 < sigma < 1`), and proves the explicit
  one-shrink Hilbert-chart-to-Wiener majorant inequalities (`V_0, G_0, V_1, V_2`).
-/

namespace Navier.HomologicalResolventBridgeHypotheses

open scoped Real

/-! ## H1: Exact 3D Trace-Free Matrix Polynomial Identity & Counterexamples -/

/-- Exact Frobenius norm squared of a 3x3 real matrix. -/
def frobSq3 (A : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2

/-- Trace of the matrix product `A * B` (Frobenius inner product `sum_{i,j} A_{ij} B_{ji}`). -/
def trMul3 (A B : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, A i j * B j i

/-- Symmetric trace-free 3x3 matrix parameterized by `(q11, q22, q12, q13, q23)` with `q33 = -(q11 + q22)`. -/
def symTraceFree3 (q11 q22 q12 q13 q23 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => q11
  | 0, 1 => q12
  | 0, 2 => q13
  | 1, 0 => q12
  | 1, 1 => q22
  | 1, 2 => q23
  | 2, 0 => q13
  | 2, 1 => q23
  | 2, 2 => -(q11 + q22)

/-- Skew-symmetric 3x3 matrix `[a]_x` parameterized by `a = (a1, a2, a3)`. -/
def skew3 (a1 a2 a3 : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 0
  | 0, 1 => -a3
  | 0, 2 => a2
  | 1, 0 => a3
  | 1, 1 => 0
  | 1, 2 => -a1
  | 2, 0 => -a2
  | 2, 1 => a1
  | 2, 2 => 0

/-- General trace-free 3x3 matrix `C = Q + [a]_x`. -/
def traceFree3 (q11 q22 q12 q13 q23 a1 a2 a3 : ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j => symTraceFree3 q11 q22 q12 q13 q23 i j + skew3 a1 a2 a3 i j

/-- Symmetrized quadratic matrix `M(C) = C^T C + C C^T`. -/
def symQuad3 (C : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j => ∑ k : Fin 3, (C k i * C k j + C i k * C j k)

/-- Trace-free part `M(C) - (2 * r / 3) * I` where `r = ||C||_F^2`. -/
noncomputable def symQuadDev3 (C : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  let r := frobSq3 C
  fun i j => symQuad3 C i j - if i = j then 2 * r / 3 else 0

/-- Euclidean norm squared of `Q * a` in `ℝ^3`. -/
def symMatVecNormSq3 (q11 q22 q12 q13 q23 a1 a2 a3 : ℝ) : ℝ :=
  let v0 := q11 * a1 + q12 * a2 + q13 * a3
  let v1 := q12 * a1 + q22 * a2 + q23 * a3
  let v2 := q13 * a1 + q23 * a2 - (q11 + q22) * a3
  v0 ^ 2 + v1 ^ 2 + v2 ^ 2

/-- Positive Bridge H1a (Exact 3D Trace-Free Polynomial Identity):
For EVERY real trace-free 3x3 matrix `C = Q + [a]_x` with `r = ||C||_F^2`,
  `||C^T C + C C^T - (2 * r / 3) * I||_F^2 = (2 / 3) * r^2 - 8 * ||Q a||_2^2`.
Hence `||C^T C + C C^T - (2 * r / 3) * I||_F^2 <= (2 / 3) * r^2`. -/
theorem trace_free_sym_quad_poly_identity (q11 q22 q12 q13 q23 a1 a2 a3 : ℝ) :
    let C := traceFree3 q11 q22 q12 q13 q23 a1 a2 a3
    let r := frobSq3 C
    frobSq3 (symQuadDev3 C) =
      (2 / 3 : ℝ) * r ^ 2 - 8 * symMatVecNormSq3 q11 q22 q12 q13 q23 a1 a2 a3 ∧
    frobSq3 (symQuadDev3 C) ≤ (2 / 3 : ℝ) * r ^ 2 := by
  dsimp only
  have hid : frobSq3 (symQuadDev3 (traceFree3 q11 q22 q12 q13 q23 a1 a2 a3)) =
      (2 / 3 : ℝ) * (frobSq3 (traceFree3 q11 q22 q12 q13 q23 a1 a2 a3)) ^ 2 -
        8 * symMatVecNormSq3 q11 q22 q12 q13 q23 a1 a2 a3 := by
    unfold symQuadDev3 frobSq3 symQuad3 traceFree3 symTraceFree3 skew3 symMatVecNormSq3
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  refine ⟨hid, ?_⟩
  have hnn : 0 ≤ symMatVecNormSq3 q11 q22 q12 q13 q23 a1 a2 a3 := by
    unfold symMatVecNormSq3
    positivity
  linarith

/-- Positive Bridge H1b (Sharp 3D Trace-Free Symmetric Strain Contraction):
For EVERY real symmetric trace-free 3x3 matrix `S` and EVERY real trace-free 3x3 matrix `C`:
  `(tr (S * (C^T C + C C^T)))^2 <= (2 / 3) * ||S||_F^2 * ||C||_F^4`
(improving the naive `2 * ||S||_F * ||C||_F^2` Frobenius bound by a factor of `1 / sqrt 6`). -/
theorem trace_free_strain_contraction_sq_le
    (s11 s22 s12 s13 s23 q11 q22 q12 q13 q23 a1 a2 a3 : ℝ) :
    let S := symTraceFree3 s11 s22 s12 s13 s23
    let C := traceFree3 q11 q22 q12 q13 q23 a1 a2 a3
    (trMul3 S (symQuad3 C)) ^ 2 ≤ (2 / 3 : ℝ) * frobSq3 S * (frobSq3 C) ^ 2 := by
  intro S C
  -- Step 1: Because `tr S = 0`, subtracting `(2r/3) I` leaves `tr(S * M)` unchanged.
  have htr_eq : trMul3 S (symQuad3 C) = trMul3 S (symQuadDev3 C) := by
    unfold trMul3 symQuadDev3 symQuad3 S symTraceFree3
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  -- Step 2: Cauchy-Schwarz on `Fin 3 × Fin 3`:
  -- `(sum_{i,j} S_{ij} D_{ji})^2 <= (sum_{i,j} S_{ij}^2) * (sum_{i,j} D_{ij}^2)`.
  have hcs : (trMul3 S (symQuadDev3 C)) ^ 2 ≤ frobSq3 S * frobSq3 (symQuadDev3 C) := by
    have hprod := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
      (fun p => S p.1 p.2) (fun p => symQuadDev3 C p.2 p.1)
    have hlhs : (∑ p : Fin 3 × Fin 3, S p.1 p.2 * symQuadDev3 C p.2 p.1) =
        trMul3 S (symQuadDev3 C) := by
      rw [Fintype.sum_prod_type]
      rfl
    have hr1 : (∑ p : Fin 3 × Fin 3, (S p.1 p.2) ^ 2) = frobSq3 S := by
      rw [Fintype.sum_prod_type]
      rfl
    have hr2 : (∑ p : Fin 3 × Fin 3, (symQuadDev3 C p.2 p.1) ^ 2) = frobSq3 (symQuadDev3 C) := by
      rw [Fintype.sum_prod_type]
      unfold frobSq3
      rw [Finset.sum_comm]
    rw [hlhs, hr1, hr2] at hprod
    exact hprod
  have hdev := (trace_free_sym_quad_poly_identity q11 q22 q12 q13 q23 a1 a2 a3).2
  have hS_nn : 0 ≤ frobSq3 S := by
    unfold frobSq3
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [htr_eq]
  have hmul := mul_le_mul_of_nonneg_left hdev hS_nn
  linarith

/-- Refutation H1c (Dropping `tr C = 0` Breaks the `sqrt(2/3)` Bound):
For symmetric trace-free `S = diag(2, -1, -1)` (`||S||_F^2 = 6`) and non-trace-free
`C = diag(1, 0, 0)` (`||C||_F^2 = 1`, `tr C = 1 != 0`),
  `(tr (S * (C^T C + C C^T)))^2 = 16 > 4 = (2 / 3) * ||S||_F^2 * ||C||_F^4`. -/
theorem non_trace_free_matrix_bound_refutation :
    let S : Fin 3 → Fin 3 → ℝ := symTraceFree3 2 (-1) 0 0 0
    let C : Fin 3 → Fin 3 → ℝ := fun i j => if i = 0 ∧ j = 0 then 1 else 0
    frobSq3 S = 6 ∧ frobSq3 C = 1 ∧
      trMul3 S (symQuad3 C) = 4 ∧
      (2 / 3 : ℝ) * frobSq3 S * (frobSq3 C) ^ 2 < (trMul3 S (symQuad3 C)) ^ 2 := by
  dsimp only
  unfold frobSq3 trMul3 symQuad3 symTraceFree3
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
  norm_num

/-- Refutation H1d (Solenoidal Complex Background Equilibrium Breaks Advection Skew-Symmetry):
For the mean-zero 1-periodic 3D divergence-free complex shear
  `U(x) = I * cos(2 * pi * x_2) * e_1` (`Uhat(0, ±1, 0) = (I / 2, 0, 0)`, zero elsewhere)
and 3D divergence-free perturbation
  `w(x) = (exp(2 * pi * I * x_1) + exp(2 * pi * I * (x_1 + x_2))) * e_3`
(`what(1, 0, 0) = what(1, 1, 0) = (0, 0, 1)`):
both `U` and `w` are strictly solenoidal (`k . Uhat(k) = 0` and `k . what(k) = 0` for all `k`),
yet the Fourier convection pairing `<(U . nabla) w, w>` has real part `-2 * pi != 0`, proving
that dropping reality of `U` alone breaks advection skew-symmetry even when both fields are
solenoidal. -/
theorem complex_background_breaks_skew_symmetry_refutation :
    let q : ℝ := 2 * Real.pi
    let k1 : Fin 3 → ℤ := ![1, 0, 0]
    let k2 : Fin 3 → ℤ := ![1, 1, 0]
    let e2p : Fin 3 → ℤ := ![0, 1, 0]
    let e2m : Fin 3 → ℤ := ![0, -1, 0]
    let Uhat : (Fin 3 → ℤ) → Fin 3 → ℂ := fun k i =>
      if (k = e2p ∨ k = e2m) ∧ i = 0 then Complex.I / 2 else 0
    let what : (Fin 3 → ℤ) → Fin 3 → ℂ := fun k i =>
      if (k = k1 ∨ k = k2) ∧ i = 2 then 1 else 0
    let conv : (Fin 3 → ℤ) → Fin 3 → ℂ := fun k i =>
      ∑ l ∈ ({k1, k2} : Finset (Fin 3 → ℤ)),
        (∑ j : Fin 3, Uhat (k - l) j * (Complex.I * ((q * (l j : ℝ) : ℝ) : ℂ))) * what l i
    let pairing : ℂ :=
      ∑ k ∈ ({k1, k2} : Finset (Fin 3 → ℤ)), ∑ i : Fin 3, conv k i * star (what k i)
    (∀ k : Fin 3 → ℤ, (∑ j : Fin 3, ((k j : ℝ) : ℂ) * Uhat k j) = 0) ∧
    (∀ k : Fin 3 → ℤ, (∑ j : Fin 3, ((k j : ℝ) : ℂ) * what k j) = 0) ∧
    pairing.re = -2 * Real.pi ∧ pairing.re ≠ 0 := by
  dsimp only
  have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
  have hk12 : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![1, 1, 0] := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro k
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, and_true, and_false, ↓reduceIte,
      mul_zero, add_zero]
    split_ifs with h
    · rcases h with rfl | rfl <;> simp
    · simp
  · intro k
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, and_true, and_false, ↓reduceIte,
      mul_zero, zero_add]
    split_ifs with h
    · rcases h with rfl | rfl <;> simp
    · simp
  · have hval :
        (∑ k ∈ ({(![1, 0, 0] : Fin 3 → ℤ), ![1, 1, 0]} : Finset (Fin 3 → ℤ)),
          ∑ i : Fin 3,
            (∑ l ∈ ({(![1, 0, 0] : Fin 3 → ℤ), ![1, 1, 0]} : Finset (Fin 3 → ℤ)),
              (∑ j : Fin 3,
                (if (k - l = ![0, 1, 0] ∨ k - l = ![0, -1, 0]) ∧ j = 0 then Complex.I / 2 else (0 : ℂ)) *
                  (Complex.I * (((2 * Real.pi * (l j : ℝ) : ℝ) : ℂ)))) *
                (if (l = ![1, 0, 0] ∨ l = ![1, 1, 0]) ∧ i = 2 then (1 : ℂ) else 0)) *
            star (if (k = ![1, 0, 0] ∨ k = ![1, 1, 0]) ∧ i = 2 then (1 : ℂ) else 0)) =
        ((-2 * Real.pi : ℝ) : ℂ) := by
      rw [Finset.sum_pair hk12]
      have hsub11 : (![1, 0, 0] : Fin 3 → ℤ) - ![1, 0, 0] ≠ ![0, 1, 0] ∧
          (![1, 0, 0] : Fin 3 → ℤ) - ![1, 0, 0] ≠ ![0, -1, 0] := by decide
      have hsub12 : (![1, 0, 0] : Fin 3 → ℤ) - ![1, 1, 0] = ![0, -1, 0] := by decide
      have hsub21 : (![1, 1, 0] : Fin 3 → ℤ) - ![1, 0, 0] = ![0, 1, 0] := by decide
      have hsub22 : (![1, 1, 0] : Fin 3 → ℤ) - ![1, 1, 0] ≠ ![0, 1, 0] ∧
          (![1, 1, 0] : Fin 3 → ℤ) - ![1, 1, 0] ≠ ![0, -1, 0] := by decide
      simp only [Finset.sum_pair hk12, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq,
        hsub11.1, hsub11.2, hsub12, hsub21, hsub22.1, hsub22.2,
        or_self, or_true, true_or, and_true, and_false, ↓reduceIte,
        Matrix.cons_val_zero, Int.cast_one, mul_one, zero_mul, mul_zero,
        add_zero, zero_add, star_one, star_zero]
      push_cast
      linear_combination (2 * (Real.pi : ℂ)) * hI2
    rw [hval, Complex.ofReal_re]
    refine ⟨rfl, ?_⟩
    have hpi : 0 < Real.pi := Real.pi_pos
    linarith

/-! ## H2: Single-Pole Energy Bridge `C_bridge`, Dominance over `C_dir`, & Half-ABC Certificates -/

/-- Closed-form scalar single-pole energy bridge squared bound:
`C_bridge^2(nu, z, gamma1, alpha) = (1 / nu) * max_{0 <= t <= alpha} (t + (gamma1 - z) * t^2)`. -/
noncomputable def energyBridgeSq (nu z gamma1 alpha : ℝ) : ℝ :=
  if z ≤ gamma1 ∨ 2 * (z - gamma1) * alpha ≤ 1 then
    (alpha + (gamma1 - z) * alpha ^ 2) / nu
  else
    1 / (4 * nu * (z - gamma1))

/-- Standalone direct `H^1` coercivity squared bound (valid when `d1 = z - gamma1 + nu * kappa^2 > 0`). -/
noncomputable def directCoercivitySq (nu kappa z gamma1 : ℝ) : ℝ :=
  if z - gamma1 ≤ nu * kappa ^ 2 then
    kappa ^ 2 / (z - gamma1 + nu * kappa ^ 2) ^ 2
  else
    1 / (4 * nu * (z - gamma1))

/-- Lower-order resolvent parameter `alpha = c_1(z) / kappa` from the `L^2` coercivity bound
with coercivity threshold `gamma` (`d_z = z - gamma + nu * kappa^2 > 0`). -/
noncomputable def lowerOrderAlpha (nu kappa z gamma : ℝ) : ℝ :=
  if z - gamma ≤ nu * kappa ^ 2 then
    1 / (z - gamma + nu * kappa ^ 2)
  else
    1 / (2 * kappa * Real.sqrt (nu * (z - gamma)))

/-- Positive Bridge H2a (Single-Pole Energy Bridge Theorem):
If `nu > 0`, `a >= 0`, `F >= 0` satisfy the differentiated energy inequality
`nu * b^2 + (z - gamma1) * a^2 <= F * a` AND the lower-order bound `a <= alpha * F`,
then `b^2 <= energyBridgeSq nu z gamma1 alpha * F^2`. -/
theorem single_pole_energy_bridge_bound {nu z gamma1 alpha a b F : ℝ}
    (hnu : 0 < nu) (ha : 0 ≤ a) (hF : 0 ≤ F)
    (hdiff : nu * b ^ 2 + (z - gamma1) * a ^ 2 ≤ F * a)
    (hlow : a ≤ alpha * F) :
    b ^ 2 ≤ energyBridgeSq nu z gamma1 alpha * F ^ 2 := by
  by_cases hF0 : F = 0
  · subst hF0
    have ha0 : a = 0 := le_antisymm (by simpa using hlow) ha
    subst ha0
    have hb0 : nu * b ^ 2 ≤ 0 := by simpa using hdiff
    have hb_sq0 : b ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg b)
    rw [hb_sq0, sq, mul_zero, mul_zero]
  · have hF_pos : 0 < F := lt_of_le_of_ne hF (Ne.symm hF0)
    set t : ℝ := a / F
    have ht_nn : 0 ≤ t := div_nonneg ha (le_of_lt hF_pos)
    have ht_le : t ≤ alpha := (div_le_iff₀ hF_pos).mpr hlow
    have ha_eq : a = t * F := by
      dsimp only [t]
      field_simp [ne_of_gt hF_pos]
    have hstep : nu * b ^ 2 ≤ (t + (gamma1 - z) * t ^ 2) * F ^ 2 := by
      rw [ha_eq] at hdiff
      nlinarith
    have hquad : t + (gamma1 - z) * t ^ 2 ≤ nu * energyBridgeSq nu z gamma1 alpha := by
      unfold energyBridgeSq
      split_ifs with hbr
      · have hcancel : nu * ((alpha + (gamma1 - z) * alpha ^ 2) / nu) =
            alpha + (gamma1 - z) * alpha ^ 2 := by field_simp [ne_of_gt hnu]
        rw [hcancel]
        have hdiff_q : (alpha + (gamma1 - z) * alpha ^ 2) - (t + (gamma1 - z) * t ^ 2) =
            (alpha - t) * (1 + (gamma1 - z) * (alpha + t)) := by ring
        rcases hbr with hz_le | hslope
        · have h1 : 0 ≤ gamma1 - z := by linarith
          have h2 : 0 ≤ alpha + t := by linarith
          have h3 : 0 ≤ 1 + (gamma1 - z) * (alpha + t) := by nlinarith
          have h4 : 0 ≤ alpha - t := by linarith
          nlinarith
        · have h1 : 0 ≤ 1 - 2 * (z - gamma1) * alpha := by linarith
          have h2 : 0 < z - gamma1 ∨ z - gamma1 ≤ 0 := lt_or_ge 0 (z - gamma1)
          rcases h2 with hzg | hzl
          · have h3 : (z - gamma1) * (alpha + t) ≤ 2 * (z - gamma1) * alpha := by nlinarith
            have h4 : 0 ≤ 1 + (gamma1 - z) * (alpha + t) := by linarith
            have h5 : 0 ≤ alpha - t := by linarith
            nlinarith
          · have h3 : 0 ≤ (gamma1 - z) * (alpha + t) := by nlinarith
            have h4 : 0 ≤ alpha - t := by linarith
            nlinarith
      · push Not at hbr
        have hzg : 0 < z - gamma1 := by linarith [hbr.1]
        have hcancel : nu * (1 / (4 * nu * (z - gamma1))) = 1 / (4 * (z - gamma1)) := by
          field_simp [ne_of_gt hnu, ne_of_gt hzg]
        rw [hcancel]
        have hsq : 0 ≤ (2 * (z - gamma1) * t - 1) ^ 2 := sq_nonneg _
        have hmul : 4 * (z - gamma1) * (t + (gamma1 - z) * t ^ 2) ≤ 1 := by nlinarith
        exact (le_div_iff₀ (by positivity : 0 < 4 * (z - gamma1))).mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hquad (sq_nonneg F)
    have hcomb : nu * b ^ 2 ≤ nu * (energyBridgeSq nu z gamma1 alpha * F ^ 2) := by linarith
    exact le_of_mul_le_mul_left hcomb hnu

/-- Positive Bridge H2b (Universal Dominance `C_bridge <= C_dir`):
Whenever `nu > 0`, `d_z^{(1)} = z - gamma1 + nu * kappa^2 > 0`, `alpha >= 0`, and
`alpha <= 1 / d_z^{(1)}` whenever `z - gamma1 <= nu * kappa^2`, one has
`energyBridgeSq nu z gamma1 alpha <= directCoercivitySq nu kappa z gamma1`. -/
theorem energy_bridge_dominates_direct_coercivity {nu kappa z gamma1 alpha : ℝ}
    (hnu : 0 < nu)
    (hd1 : 0 < z - gamma1 + nu * kappa ^ 2)
    (halpha_nn : 0 ≤ alpha)
    (halpha_le_d1 : z - gamma1 ≤ nu * kappa ^ 2 → alpha ≤ 1 / (z - gamma1 + nu * kappa ^ 2)) :
    energyBridgeSq nu z gamma1 alpha ≤ directCoercivitySq nu kappa z gamma1 := by
  unfold energyBridgeSq directCoercivitySq
  split_ifs with hbr hdir hdir
  · -- Branch: `energyBridgeSq` takes endpoint `alpha`, `directCoercivitySq` takes `kappa^2 / d1^2`.
    have hle : alpha ≤ 1 / (z - gamma1 + nu * kappa ^ 2) := halpha_le_d1 hdir
    set d1 : ℝ := z - gamma1 + nu * kappa ^ 2
    have hval_at_end : (1 / d1 + (gamma1 - z) * (1 / d1) ^ 2) / nu = kappa ^ 2 / d1 ^ 2 := by
      have hne : d1 ≠ 0 := ne_of_gt hd1
      have hsub : d1 + (gamma1 - z) = nu * kappa ^ 2 := by dsimp only [d1]; ring
      field_simp [ne_of_gt hnu, hne]
      nlinarith [hsub]
    rw [← hval_at_end]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hnu)
    have hdiff : (1 / d1 + (gamma1 - z) * (1 / d1) ^ 2) - (alpha + (gamma1 - z) * alpha ^ 2) =
        (1 / d1 - alpha) * (1 + (gamma1 - z) * (1 / d1 + alpha)) := by ring
    have hpos_gap : 0 ≤ 1 / d1 - alpha := by linarith
    have hterm_nn : 0 ≤ 1 + (gamma1 - z) * (1 / d1 + alpha) := by
      by_cases hzg : z ≤ gamma1
      · have h1 : 0 ≤ gamma1 - z := by linarith
        have h2 : 0 ≤ 1 / d1 + alpha := by positivity
        nlinarith
      · push Not at hzg
        have hsum_le : 1 / d1 + alpha ≤ 2 / d1 := by
          have h2 : 1 / d1 + 1 / d1 = 2 / d1 := by ring
          linarith
        have hmul : (z - gamma1) * (1 / d1 + alpha) ≤ (z - gamma1) * (2 / d1) :=
          mul_le_mul_of_nonneg_left hsum_le (by linarith)
        have h2le : (z - gamma1) * (2 / d1) ≤ 1 := by
          have h1 : 2 * (z - gamma1) ≤ d1 := by dsimp only [d1]; linarith
          rw [mul_div_assoc', div_le_one hd1]
          linarith
        linarith
    nlinarith
  · -- Branch: `energyBridgeSq` takes endpoint `alpha`, `directCoercivitySq` takes `1 / (4*nu*(z - gamma1))`.
    push Not at hdir
    have hzg : 0 < z - gamma1 := by nlinarith [sq_nonneg kappa]
    have hsq : 0 ≤ (2 * (z - gamma1) * alpha - 1) ^ 2 := sq_nonneg _
    have hmul : 4 * (z - gamma1) * (alpha + (gamma1 - z) * alpha ^ 2) ≤ 1 := by nlinarith
    rw [div_le_div_iff₀ hnu (by positivity : 0 < 4 * nu * (z - gamma1))]
    nlinarith
  · -- Branch impossible: `z - gamma1 <= nu * kappa^2` and `alpha <= 1 / d1` imply `2*(z - gamma1)*alpha <= 1`.
    push Not at hbr
    have hle : alpha ≤ 1 / (z - gamma1 + nu * kappa ^ 2) := halpha_le_d1 hdir
    have hzg : 0 < z - gamma1 := by linarith [hbr.1]
    set d1 : ℝ := z - gamma1 + nu * kappa ^ 2
    have h2le : 2 * (z - gamma1) ≤ d1 := by dsimp only [d1]; linarith
    have hmul : 2 * (z - gamma1) * alpha ≤ 2 * (z - gamma1) * (1 / d1) :=
      mul_le_mul_of_nonneg_left hle (by linarith)
    have hdiv : 2 * (z - gamma1) * (1 / d1) ≤ 1 := by
      rw [mul_one_div, div_le_one hd1]
      exact h2le
    linarith [hbr.2]
  · -- Both take `1 / (4 * nu * (z - gamma1))`.
    exact le_refl _

/-- Corollary H2b' (Universal Dominance for `alpha = lowerOrderAlpha nu kappa z gamma`):
For EVERY `nu > 0`, `kappa > 0`, `gamma <= gamma1`, and `z` with `d_z^{(1)} = z - gamma1 + nu * kappa^2 > 0`,
`energyBridgeSq nu z gamma1 (lowerOrderAlpha nu kappa z gamma) <= directCoercivitySq nu kappa z gamma1`
holds unconditionally across all branches of `lowerOrderAlpha` and `directCoercivitySq`. -/
theorem energy_bridge_dominates_direct_coercivity_for_lower_order_alpha
    {nu kappa z gamma gamma1 : ℝ}
    (hnu : 0 < nu) (hkap : 0 < kappa) (hgam : gamma ≤ gamma1)
    (hd1 : 0 < z - gamma1 + nu * kappa ^ 2) :
    energyBridgeSq nu z gamma1 (lowerOrderAlpha nu kappa z gamma) ≤
      directCoercivitySq nu kappa z gamma1 := by
  have hd : 0 < z - gamma + nu * kappa ^ 2 := by linarith
  have halpha_nn : 0 ≤ lowerOrderAlpha nu kappa z gamma := by
    unfold lowerOrderAlpha
    split_ifs with hbr
    · positivity
    · push Not at hbr
      have hzg : 0 < z - gamma := by nlinarith [sq_nonneg kappa]
      positivity
  refine energy_bridge_dominates_direct_coercivity hnu hd1 halpha_nn (fun hdir => ?_)
  unfold lowerOrderAlpha
  split_ifs with hbr
  · exact one_div_le_one_div_of_le hd1 (by linarith)
  · push Not at hbr
    have hzg : 0 < z - gamma := by nlinarith [sq_nonneg kappa]
    have hsqrt_gt : nu * kappa < Real.sqrt (nu * (z - gamma)) := by
      rw [Real.lt_sqrt (by positivity)]
      nlinarith
    have hden_ge : z - gamma1 + nu * kappa ^ 2 ≤ 2 * kappa * Real.sqrt (nu * (z - gamma)) := by
      have h1 : 2 * nu * kappa ^ 2 < 2 * kappa * Real.sqrt (nu * (z - gamma)) := by nlinarith
      linarith
    exact one_div_le_one_div_of_le hd1 hden_ge

/-- Exact half-ABC bridge squared formula (after `pi` cancellation) for canonical parameters
`nu = 1/(24*pi)`, `kappa = 2*pi`, `gamma = 49*pi/20`, `gamma_1 = 89*pi/20`, `z = n * pi / 50`:
- Branch 1 (`115 <= n <= 130`): `52 / (n/50 - 137/60)^2`
- Branch 2 (`131 <= n <= 255`): `12 * h_n + 6 * (89/20 - n/50) * h_n^2` where `h_n = sqrt(6 / (n/50 - 49/20))`
- Branch 3 (`n >= 256`): `6 / (n/50 - 89/20)`. -/
noncomputable def halfAbcBridgeSq (n : ℕ) : ℝ :=
  let zbar : ℝ := (n : ℝ) / 50
  if n ≤ 130 then
    52 / (zbar - 137 / 60) ^ 2
  else if n ≤ 255 then
    let h := Real.sqrt (6 / (zbar - 49 / 20))
    12 * h + 6 * (89 / 20 - zbar) * h ^ 2
  else
    6 / (zbar - 89 / 20)

/-- Exact identification of `halfAbcBridgeSq n` with `energyBridgeSq` evaluated at canonical
half-ABC parameters (`nu = 1/(24*pi)`, `kappa = 2*pi`, `gamma = 49*pi/20`, `gamma_1 = 89*pi/20`,
`z = n * pi / 50`) for every integer `n >= 115`. -/
theorem halfAbcBridgeSq_eq_energyBridgeSq (n : ℕ) (hn : 115 ≤ n) :
    halfAbcBridgeSq n =
      energyBridgeSq (1 / (24 * Real.pi)) ((n : ℝ) * Real.pi / 50) (89 * Real.pi / 20)
        (lowerOrderAlpha (1 / (24 * Real.pi)) (2 * Real.pi) ((n : ℝ) * Real.pi / 50)
          (49 * Real.pi / 20)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
  have hn_r : (115 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold halfAbcBridgeSq energyBridgeSq lowerOrderAlpha
  by_cases h130 : n ≤ 130
  · have hn_le : (n : ℝ) ≤ 130 := by exact_mod_cast h130
    have hlow_cond : (n : ℝ) * Real.pi / 50 - 49 * Real.pi / 20 ≤
        1 / (24 * Real.pi) * (2 * Real.pi) ^ 2 := by
      have h1 : 1 / (24 * Real.pi) * (2 * Real.pi) ^ 2 = Real.pi / 6 := by
        field_simp [hpi_ne]; ring
      rw [h1]
      nlinarith
    have hz_le : (n : ℝ) * Real.pi / 50 ≤ 89 * Real.pi / 20 := by nlinarith
    rw [if_pos h130, if_pos hlow_cond, if_pos (Or.inl hz_le)]
    have hden_ne : (n : ℝ) / 50 - 137 / 60 ≠ 0 := by linarith
    have hden_eq : (n : ℝ) * Real.pi / 50 - 49 * Real.pi / 20 +
        1 / (24 * Real.pi) * (2 * Real.pi) ^ 2 = ((n : ℝ) / 50 - 137 / 60) * Real.pi := by
      field_simp [hpi_ne]; ring
    rw [hden_eq]
    field_simp [hpi_ne, hden_ne]
    ring
  · have hn_ge131 : (131 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 131 ≤ n by omega)
    have hlow_not : ¬ ((n : ℝ) * Real.pi / 50 - 49 * Real.pi / 20 ≤
        1 / (24 * Real.pi) * (2 * Real.pi) ^ 2) := by
      have h1 : 1 / (24 * Real.pi) * (2 * Real.pi) ^ 2 = Real.pi / 6 := by
        field_simp [hpi_ne]; ring
      rw [h1]
      nlinarith
    rw [if_neg h130, if_neg hlow_not]
    have hrad_pos : 0 < (n : ℝ) / 50 - 49 / 20 := by linarith
    have hrad_eq : 1 / (24 * Real.pi) * ((n : ℝ) * Real.pi / 50 - 49 * Real.pi / 20) =
        ((n : ℝ) / 50 - 49 / 20) / 24 := by
      field_simp [hpi_ne]
    have halpha_eq :
        1 / (2 * (2 * Real.pi) * Real.sqrt (1 / (24 * Real.pi) *
          ((n : ℝ) * Real.pi / 50 - 49 * Real.pi / 20))) =
        Real.sqrt (6 / ((n : ℝ) / 50 - 49 / 20)) / (2 * Real.pi) := by
      rw [hrad_eq]
      have hsqrt_pos : 0 < Real.sqrt (((n : ℝ) / 50 - 49 / 20) / 24) :=
        Real.sqrt_pos.mpr (by positivity)
      have hprod : Real.sqrt (6 / ((n : ℝ) / 50 - 49 / 20)) *
          Real.sqrt (((n : ℝ) / 50 - 49 / 20) / 24) = 1 / 2 := by
        rw [← Real.sqrt_mul (by positivity)]
        have h1 : 6 / ((n : ℝ) / 50 - 49 / 20) * (((n : ℝ) / 50 - 49 / 20) / 24) = 1 / 4 := by
          rw [div_mul_div_comm, mul_comm (6 : ℝ), mul_div_mul_left _ _ (ne_of_gt hrad_pos)]
          norm_num
        rw [h1, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hinv : 1 / (2 * Real.sqrt (((n : ℝ) / 50 - 49 / 20) / 24)) =
          Real.sqrt (6 / ((n : ℝ) / 50 - 49 / 20)) := by
        rw [div_eq_iff (by positivity)]
        linarith
      calc 1 / (2 * (2 * Real.pi) * Real.sqrt (((n : ℝ) / 50 - 49 / 20) / 24))
          = (1 / (2 * Real.sqrt (((n : ℝ) / 50 - 49 / 20) / 24))) / (2 * Real.pi) := by
              field_simp [hpi_ne, ne_of_gt hsqrt_pos]
        _ = Real.sqrt (6 / ((n : ℝ) / 50 - 49 / 20)) / (2 * Real.pi) := by rw [hinv]
    rw [halpha_eq]
    by_cases h255 : n ≤ 255
    · have hn_le255 : (n : ℝ) ≤ 255 := by exact_mod_cast h255
      have hbr_cond : (n : ℝ) * Real.pi / 50 ≤ 89 * Real.pi / 20 ∨
          2 * ((n : ℝ) * Real.pi / 50 - 89 * Real.pi / 20) *
            (Real.sqrt (6 / ((n : ℝ) / 50 - 49 / 20)) / (2 * Real.pi)) ≤ 1 := by
        by_cases h222 : (n : ℝ) / 50 ≤ 89 / 20
        · exact Or.inl (by nlinarith)
        · push Not at h222
          right
          have hsimp : 2 * ((n : ℝ) * Real.pi / 50 - 89 * Real.pi / 20) *
              (Real.sqrt (6 / ((n : ℝ) / 50 - 49 / 20)) / (2 * Real.pi)) =
              ((n : ℝ) / 50 - 89 / 20) * Real.sqrt (6 / ((n : ℝ) / 50 - 49 / 20)) := by
            field_simp [hpi_ne]
          rw [hsimp]
          have hpos_lhs : 0 ≤ ((n : ℝ) / 50 - 89 / 20) * Real.sqrt (6 / ((n : ℝ) / 50 - 49 / 20)) :=
            mul_nonneg (by linarith) (Real.sqrt_nonneg _)
          have hsq : (((n : ℝ) / 50 - 89 / 20) * Real.sqrt (6 / ((n : ℝ) / 50 - 49 / 20))) ^ 2 ≤ 1 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            have h1 : ((n : ℝ) / 50 - 89 / 20) ^ 2 * (6 / ((n : ℝ) / 50 - 49 / 20)) =
                6 * ((n : ℝ) / 50 - 89 / 20) ^ 2 / ((n : ℝ) / 50 - 49 / 20) := by ring
            rw [h1, div_le_one hrad_pos]
            -- Quadratic `6 * (n/50 - 89/20)^2 - (n/50 - 49/20) <= 0` on `[222.5, 255]`:
            nlinarith
          nlinarith
      rw [if_pos h255, if_pos hbr_cond]
      dsimp only
      field_simp [hpi_ne]
      ring
    · have hn_ge256 : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 256 ≤ n by omega)
      have hbr_not : ¬ ((n : ℝ) * Real.pi / 50 ≤ 89 * Real.pi / 20 ∨
          2 * ((n : ℝ) * Real.pi / 50 - 89 * Real.pi / 20) *
            (Real.sqrt (6 / ((n : ℝ) / 50 - 49 / 20)) / (2 * Real.pi)) ≤ 1) := by
        push Not
        refine ⟨by nlinarith, ?_⟩
        have hsimp : 2 * ((n : ℝ) * Real.pi / 50 - 89 * Real.pi / 20) *
            (Real.sqrt (6 / ((n : ℝ) / 50 - 49 / 20)) / (2 * Real.pi)) =
            ((n : ℝ) / 50 - 89 / 20) * Real.sqrt (6 / ((n : ℝ) / 50 - 49 / 20)) := by
          field_simp [hpi_ne]
        rw [hsimp]
        have hpos_lhs : 0 < ((n : ℝ) / 50 - 89 / 20) * Real.sqrt (6 / ((n : ℝ) / 50 - 49 / 20)) :=
          mul_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))
        have hsq : 1 < (((n : ℝ) / 50 - 89 / 20) * Real.sqrt (6 / ((n : ℝ) / 50 - 49 / 20))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have h1 : ((n : ℝ) / 50 - 89 / 20) ^ 2 * (6 / ((n : ℝ) / 50 - 49 / 20)) =
              6 * ((n : ℝ) / 50 - 89 / 20) ^ 2 / ((n : ℝ) / 50 - 49 / 20) := by ring
          rw [h1, one_lt_div hrad_pos]
          nlinarith
        nlinarith
      rw [if_neg h255, if_neg hbr_not]
      have hden_ne : (n : ℝ) / 50 - 89 / 20 ≠ 0 := by linarith
      field_simp [hpi_ne, hden_ne]
      ring

/-- Positive Bridge H2c (Exact Half-ABC 3-Branch Point Certificates Including `223 <= n <= 255`):
Certifies concrete rational upper bounds at 9 sample points spanning all three branches of
`halfAbcBridgeSq n` (linked to `energyBridgeSq` by `halfAbcBridgeSq_eq_energyBridgeSq`), together
with the exact standalone direct-coercivity comparison `directCoercivitySq = 120^2` at `n = 215`:
- `n = 115`: `C_115^2 = 187200 <= 433^2`
- `n = 130`: `C_130^2 = 187200 / 361 <= 23^2`
- `n = 159`: `C_159^2 <= 10^2`
- `n = 200`: `C_200^2 <= 6^2`
- `n = 215`: `C_215^2 <= 5^2` (vs `directCoercivitySq = 120^2`)
- `n = 230` (negative `(89/20 - zbar)` band `223..255`): `C_230^2 <= (9/2)^2`
- `n = 255` (negative `(89/20 - zbar)` band `223..255`): `C_255^2 <= (10/3)^2`
- `n = 256`: `C_256^2 = 600 / 67 <= 3^2`
- `n = 300`: `C_300^2 = 120 / 31 <= 2^2`. -/
theorem half_abc_energy_bridge_three_branch_certificates :
    halfAbcBridgeSq 115 ≤ 433 ^ 2 ∧
    halfAbcBridgeSq 130 ≤ 23 ^ 2 ∧
    halfAbcBridgeSq 159 ≤ 10 ^ 2 ∧
    halfAbcBridgeSq 200 ≤ 6 ^ 2 ∧
    halfAbcBridgeSq 215 ≤ 5 ^ 2 ∧
    directCoercivitySq (1 / (24 * Real.pi)) (2 * Real.pi) (215 * Real.pi / 50) (89 * Real.pi / 20) =
      120 ^ 2 ∧
    halfAbcBridgeSq 230 ≤ (9 / 2 : ℝ) ^ 2 ∧
    halfAbcBridgeSq 255 ≤ (10 / 3 : ℝ) ^ 2 ∧
    halfAbcBridgeSq 256 ≤ 3 ^ 2 ∧
    halfAbcBridgeSq 300 ≤ 2 ^ 2 := by
  have hbranch2 : ∀ (n : ℕ) (B h_hi : ℝ), 131 ≤ n → n ≤ 255 → 0 ≤ h_hi →
      6 / ((n : ℝ) / 50 - 49 / 20) ≤ h_hi ^ 2 →
      12 * h_hi + 6 * (89 / 20 - (n : ℝ) / 50) * (6 / ((n : ℝ) / 50 - 49 / 20)) ≤ B →
      halfAbcBridgeSq n ≤ B := by
    intro n B h_hi hn1 hn2 hh_nn hsq_le hbound
    unfold halfAbcBridgeSq
    have hnot1 : ¬ (n ≤ 130) := by omega
    rw [if_neg hnot1, if_pos hn2]
    dsimp only
    have hden_pos : 0 < (n : ℝ) / 50 - 49 / 20 := by
      have : (131 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hrad_nn : 0 ≤ 6 / ((n : ℝ) / 50 - 49 / 20) := by positivity
    have hsqrt_sq : (Real.sqrt (6 / ((n : ℝ) / 50 - 49 / 20))) ^ 2 = 6 / ((n : ℝ) / 50 - 49 / 20) :=
      Real.sq_sqrt hrad_nn
    have hsqrt_le : Real.sqrt (6 / ((n : ℝ) / 50 - 49 / 20)) ≤ h_hi := by
      rw [Real.sqrt_le_iff]
      exact ⟨hh_nn, hsq_le⟩
    rw [hsqrt_sq]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold halfAbcBridgeSq; norm_num
  · unfold halfAbcBridgeSq; norm_num
  · exact hbranch2 159 (10 ^ 2) (287 / 100) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
  · exact hbranch2 200 (6 ^ 2) (197 / 100) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
  · exact hbranch2 215 (5 ^ 2) (181 / 100) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
  · unfold directCoercivitySq
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
    have hcond : 215 * Real.pi / 50 - 89 * Real.pi / 20 ≤
        1 / (24 * Real.pi) * (2 * Real.pi) ^ 2 := by
      have h1 : 1 / (24 * Real.pi) * (2 * Real.pi) ^ 2 = Real.pi / 6 := by
        field_simp [hpi_ne]; ring
      rw [h1]
      nlinarith
    rw [if_pos hcond]
    field_simp [hpi_ne]
    ring
  · exact hbranch2 230 ((9 / 2 : ℝ) ^ 2) (168 / 100) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
  · exact hbranch2 255 ((10 / 3 : ℝ) ^ 2) (151 / 100) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
  · unfold halfAbcBridgeSq; norm_num
  · unfold halfAbcBridgeSq; norm_num

/-- Refutation H2d (Elementary Right-Preconditioned `H^1` Stokes-Neumann Fails on All `1 <= n <= 2153`):
For canonical half-ABC (`U_0 = 3/sqrt 2`, `G = 3*pi`, `H = 6*pi^2`, `q = 2*pi`, `nu = 1/(24*pi)`,
`z = n*pi/50`, `z + nu*q^2 = (n/50 + 1/6)*pi`), the right-preconditioned `H^1` Stokes-Neumann
contraction factor
  `theta_R(n) = (3 / sqrt 2) * sqrt(300 / n) + 450 / (n + 25 / 3)`
satisfies `theta_R(n) > 1` for EVERY `1 <= n <= 2153` (including all benchmark orders
`115, 130, 159, 200, 300`), and first drops below `1` at `n = 2154`. -/
theorem stokes_neumann_fails_below_2154_refutation :
    (∀ n : ℕ, 1 ≤ n → n ≤ 2153 →
      1 < (3 / Real.sqrt 2) * Real.sqrt (300 / (n : ℝ)) + 450 / ((n : ℝ) + 25 / 3)) ∧
    ((3 / Real.sqrt 2) * Real.sqrt (300 / (2154 : ℝ)) + 450 / ((2154 : ℝ) + 25 / 3) < 1) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · intro n hn1 hn2
    have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnle : (n : ℝ) ≤ 2153 := by exact_mod_cast hn2
    have hden_pos : 0 < (n : ℝ) + 25 / 3 := by linarith
    by_cases hsmall : n ≤ 450
    · have hle : (n : ℝ) ≤ 450 := by exact_mod_cast hsmall
      have hterm1 : (3 / Real.sqrt 2) * Real.sqrt (300 / (n : ℝ)) > 1 := by
        have hsq : (1 : ℝ) ^ 2 < ((3 / Real.sqrt 2) * Real.sqrt (300 / (n : ℝ))) ^ 2 := by
          rw [mul_pow, div_pow, hs2_sq, Real.sq_sqrt (by positivity)]
          have h1 : (1 : ℝ) < 1350 / (n : ℝ) := (one_lt_div hnp).mpr (by linarith)
          have h2 : (3 : ℝ) ^ 2 / 2 * (300 / (n : ℝ)) = 1350 / (n : ℝ) := by ring
          linarith
        nlinarith [(by positivity : 0 < (3 / Real.sqrt 2) * Real.sqrt (300 / (n : ℝ)))]
      have hterm2 : 0 < 450 / ((n : ℝ) + 25 / 3) := by positivity
      linarith
    · push Not at hsmall
      have h450 : (450 : ℝ) < (n : ℝ) := by exact_mod_cast hsmall
      have hrem_pos : 0 < 1 - 450 / ((n : ℝ) + 25 / 3) := by
        have : 450 / ((n : ℝ) + 25 / 3) < 1 := (div_lt_one hden_pos).mpr (by linarith)
        linarith
      -- Compare squares: `(1 - 450/(n + 25/3))^2 < 1350/n`.
      have hlhs : ((3 / Real.sqrt 2) * Real.sqrt (300 / (n : ℝ))) ^ 2 = 1350 / (n : ℝ) := by
        rw [mul_pow, div_pow, hs2_sq, Real.sq_sqrt (by positivity)]
        ring
      have hsq : (1 - 450 / ((n : ℝ) + 25 / 3)) ^ 2 <
          ((3 / Real.sqrt 2) * Real.sqrt (300 / (n : ℝ))) ^ 2 := by
        rw [hlhs]
        -- Monotonicity on `450 < n <= 2153`:
        -- `1350/n >= 1350/2153` and `1 - 450/(n + 25/3) <= 1 - 450/(2153 + 25/3)`.
        have hmono1 : 1350 / (2153 : ℝ) ≤ 1350 / (n : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hnp hnle
        have hmono2 : 450 / ((2153 : ℝ) + 25 / 3) ≤ 450 / ((n : ℝ) + 25 / 3) :=
          div_le_div_of_nonneg_left (by norm_num) hden_pos (by linarith)
        have hmono3 : 1 - 450 / ((n : ℝ) + 25 / 3) ≤ 1 - 450 / ((2153 : ℝ) + 25 / 3) := by linarith
        have hsq_le : (1 - 450 / ((n : ℝ) + 25 / 3)) ^ 2 ≤
            (1 - 450 / ((2153 : ℝ) + 25 / 3)) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hrem_pos) hmono3 2
        have hnum : (1 - 450 / ((2153 : ℝ) + 25 / 3)) ^ 2 < 1350 / (2153 : ℝ) := by norm_num
        linarith
      nlinarith [(by positivity : 0 < (3 / Real.sqrt 2) * Real.sqrt (300 / (n : ℝ)))]
  · -- At `n = 2154`, `(1 - 450 / (2154 + 25/3))^2 > 1350 / 2154`:
    have hrem_pos : 0 < 1 - 450 / ((2154 : ℝ) + 25 / 3) := by norm_num
    have hsq : ((3 / Real.sqrt 2) * Real.sqrt (300 / (2154 : ℝ))) ^ 2 <
        (1 - 450 / ((2154 : ℝ) + 25 / 3)) ^ 2 := by
      rw [mul_pow, div_pow, hs2_sq, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [(by positivity : 0 < (3 / Real.sqrt 2) * Real.sqrt (300 / (2154 : ℝ)))]

/-- Refutation H2e (Order-2 Homological Resonance Obstruction):
For the 2D autonomous system `x' = lam * x`, `y' = 2 * lam * y + x^2`, there exists NO real
polynomial invariant graph `y = P(x)` satisfying the invariance equation
`lam * x * P'(x) = 2 * lam * P(x) + x^2` (comparing degree-2 coefficients forces
`2 * lam * P.coeff 2 = 2 * lam * P.coeff 2 + 1`). -/
theorem order_two_homological_resonance_obstruction (lam : ℝ) :
    ¬ ∃ P : Polynomial ℝ,
      Polynomial.C lam * Polynomial.X * Polynomial.derivative P =
        Polynomial.C (2 * lam) * P + Polynomial.X ^ 2 := by
  rintro ⟨P, hP⟩
  have hc2 := congrArg (fun q : Polynomial ℝ => q.coeff 2) hP
  rw [mul_assoc] at hc2
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
    Polynomial.coeff_add, Polynomial.coeff_X_pow, ↓reduceIte, Nat.cast_one] at hc2
  linarith

/-! ## H3: Constructive 3D Cube-Shell `L_2 <= 181/1000` & One-Shrink Chart-to-Wiener Majorants -/

/-- Positive Bridge H3a (Constructive 3D Cube-Shell `L_2 < 181 / 1000` Bound):
For every finite integer cube cutoff `M >= 1`, the exact 3D cube-shell quartic sum
  `sum_{j=1}^M (24 * j^2 + 2) / (2 * pi * j)^4`
is bounded uniformly by `(152 / 3) / (2 * pi)^4 < (181 / 1000)^2` with zero zeta functions! -/
theorem cube_shell_quartic_l2_bound (M : ℕ) :
    (∑ j ∈ Finset.Icc 1 M, (24 * (j : ℝ) ^ 2 + 2) / (2 * Real.pi * (j : ℝ)) ^ 4) ≤
      (152 / 3 : ℝ) / (2 * Real.pi) ^ 4 ∧
    (152 / 3 : ℝ) / (2 * Real.pi) ^ 4 < (181 / 1000 : ℝ) ^ 2 := by
  have hpi_gt : (314159 : ℝ) / 100000 < Real.pi := by linarith [Real.pi_gt_d6]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  constructor
  · have hfactor : (∑ j ∈ Finset.Icc 1 M, (24 * (j : ℝ) ^ 2 + 2) / (2 * Real.pi * (j : ℝ)) ^ 4) =
        (∑ j ∈ Finset.Icc 1 M, (24 / (j : ℝ) ^ 2 + 2 / (j : ℝ) ^ 4)) / (2 * Real.pi) ^ 4 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjp : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      field_simp [ne_of_gt h2pi_pos, ne_of_gt hjp]
    rw [hfactor]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    -- Bound `sum_{j=1}^M 1/j^2 <= 2` and `sum_{j=1}^M 1/j^4 <= 4/3`:
    have hinv2 : (∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ^ 2) ≤ 2 := by
      cases M with
      | zero => simp
      | succ k =>
        have hstrong : ∀ K : ℕ, 1 ≤ K →
            (∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (j : ℝ) ^ 2) ≤ 2 - 1 / (K : ℝ) := by
          intro K hK
          induction K, hK using Nat.le_induction with
          | base => simp; norm_num
          | succ r hr ihr =>
            rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
            rw [Finset.sum_insert (by simp)]
            have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
            have hdiff : 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) ^ 2 =
                1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2) := by
              push_cast
              field_simp [ne_of_gt hrp, (by positivity : (r : ℝ) + 1 ≠ 0)]
              ring
            have hnn : 0 ≤ 1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2) := by positivity
            linarith
        have hs := hstrong (k + 1) (by omega)
        have hnn : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
        linarith
    have hinv4 : (∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ^ 4) ≤ 4 / 3 := by
      cases M with
      | zero => simp; norm_num
      | succ k =>
        have hstrong : ∀ K : ℕ, 1 ≤ K →
            (∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (j : ℝ) ^ 4) ≤ 4 / 3 - 1 / (3 * (K : ℝ) ^ 3) := by
          intro K hK
          induction K, hK using Nat.le_induction with
          | base => simp; norm_num
          | succ r hr ihr =>
            rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
            rw [Finset.sum_insert (by simp)]
            have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
            have hr1p : (0 : ℝ) < (r : ℝ) + 1 := by positivity
            have hdiff : 1 / (3 * (r : ℝ) ^ 3) - 1 / (3 * ((r + 1 : ℕ) : ℝ) ^ 3) -
                1 / ((r + 1 : ℕ) : ℝ) ^ 4 =
                (6 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 1) /
                  (3 * (r : ℝ) ^ 3 * ((r : ℝ) + 1) ^ 4) := by
              push_cast
              field_simp [ne_of_gt hrp, ne_of_gt hr1p]
              ring
            have hnn : 0 ≤ (6 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 1) /
                (3 * (r : ℝ) ^ 3 * ((r : ℝ) + 1) ^ 4) := by positivity
            linarith
        have hs := hstrong (k + 1) (by omega)
        have hnn : (0 : ℝ) ≤ 1 / (3 * ((k + 1 : ℕ) : ℝ) ^ 3) := by positivity
        linarith
    have hsplit : (∑ j ∈ Finset.Icc 1 M, (24 / (j : ℝ) ^ 2 + 2 / (j : ℝ) ^ 4)) =
        24 * (∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ^ 2) +
          2 * (∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ^ 4) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    linarith
  · rw [div_lt_iff₀ (by positivity : 0 < (2 * Real.pi) ^ 4)]
    have hpow : ((2 * ((314159 : ℝ) / 100000)) ^ 4) < (2 * Real.pi) ^ 4 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    nlinarith

/-- Positive Bridge H3b (Exact One-Shrink Derivative Sum & Hilbert-Chart-to-Wiener Majorants):
For every `0 < sigma < 1` and every finite truncation `N`, the Taylor derivative weight sum
satisfies the exact closed-form identity
  `(1 - sigma)^2 * sum_{n=0}^N n * sigma^n = sigma - (N + 1) * sigma^(N + 1) + N * sigma^(N + 2) <= sigma`,
hence `sum_{n=0}^N n * sigma^n <= sigma / (1 - sigma)^2`.
Applying this to a certified `ell^1_rho(H^2)` Taylor chart (`sum rho^n ||a_n||_{H^2} <= K`)
at shrunk radius `rho' = sigma * rho` yields explicit `A_2` Wiener majorants `(V_0, G_0, V_1, V_2)`
conditionally on the stationary/Stokes-balance inequalities formalized in
`one_shrink_hilbert_to_wiener_majorant_chain` below (without Stokes-balance premises, an `H^2`
coefficient such as `j^{-3}` on modes `±(j, 0, 0)` need not lie in `A_2` at any shrunk radius). -/
theorem one_shrink_taylor_derivative_sum_bound {sigma : ℝ}
    (hs_pos : 0 < sigma) (hs_lt : sigma < 1) (N : ℕ) :
    (1 - sigma) ^ 2 * (∑ n ∈ Finset.range (N + 1), (n : ℝ) * sigma ^ n) =
      sigma - ((N : ℝ) + 1) * sigma ^ (N + 1) + (N : ℝ) * sigma ^ (N + 2) ∧
    (∑ n ∈ Finset.range (N + 1), (n : ℝ) * sigma ^ n) ≤ sigma / (1 - sigma) ^ 2 := by
  have hid : (1 - sigma) ^ 2 * (∑ n ∈ Finset.range (N + 1), (n : ℝ) * sigma ^ n) =
      sigma - ((N : ℝ) + 1) * sigma ^ (N + 1) + (N : ℝ) * sigma ^ (N + 2) := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  refine ⟨hid, ?_⟩
  have h1s : 0 < (1 - sigma) ^ 2 := sq_pos_of_pos (by linarith)
  rw [le_div_iff₀ h1s, mul_comm]
  rw [hid]
  have htail_nn : 0 ≤ ((N : ℝ) + 1) * sigma ^ (N + 1) - (N : ℝ) * sigma ^ (N + 2) := by
    have hfactor : ((N : ℝ) + 1) * sigma ^ (N + 1) - (N : ℝ) * sigma ^ (N + 2) =
        sigma ^ (N + 1) * (1 + (N : ℝ) * (1 - sigma)) := by ring
    rw [hfactor]
    have h1 : 0 ≤ sigma ^ (N + 1) := pow_nonneg (le_of_lt hs_pos) _
    have h2 : 0 ≤ 1 + (N : ℝ) * (1 - sigma) := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
    exact mul_nonneg h1 h2
  linarith

/-- Positive Bridge H3c (Explicit One-Shrink Hilbert-to-Wiener Majorant Chain):
Given `nu > 0`, `q > 0`, nonnegative `L2, K, A0, A1`, and real parameters `F0, lam, sigma, A2, Dt0`
satisfying the scalar stationary/Stokes-balance inequalities
  `A0 <= L2 * K`, `Dt0 <= lam * L2 * K * (sigma / (1 - sigma)^2)`,
  `nu * A1 <= (F0 + Dt0) / q + A0^2`, `nu * A2 <= (F0 + Dt0) + A0 * A1`,
the explicit one-shrink majorants
  `V0 = L2 * K`, `G0 = F0 + lam * L2 * K * (sigma / (1 - sigma)^2)`,
  `V1 = (G0 / q + V0^2) / nu`, `V2 = (G0 + V0 * V1) / nu`
satisfy `A0 <= V0`, `A1 <= V1`, and `A2 <= V2`. -/
theorem one_shrink_hilbert_chart_to_wiener_majorant_chain
    {nu q L2 K F0 lam sigma A0 A1 A2 Dt0 : ℝ}
    (hnu : 0 < nu) (hq : 0 < q) (hL2 : 0 ≤ L2) (hK : 0 ≤ K)
    (hA0_nn : 0 ≤ A0) (hA1_nn : 0 ≤ A1)
    (hA0 : A0 ≤ L2 * K)
    (hDt : Dt0 ≤ lam * L2 * K * (sigma / (1 - sigma) ^ 2))
    (hA1 : nu * A1 ≤ (F0 + Dt0) / q + A0 ^ 2)
    (hA2 : nu * A2 ≤ (F0 + Dt0) + A0 * A1) :
    let V0 := L2 * K
    let G0 := F0 + lam * L2 * K * (sigma / (1 - sigma) ^ 2)
    let V1 := (G0 / q + V0 ^ 2) / nu
    let V2 := (G0 + V0 * V1) / nu
    A0 ≤ V0 ∧ A1 ≤ V1 ∧ A2 ≤ V2 := by
  intro V0 G0 V1 V2
  have hV0_nn : 0 ≤ V0 := mul_nonneg hL2 hK
  have hG0_ge : F0 + Dt0 ≤ G0 := by dsimp only [G0]; linarith
  have hA0_sq : A0 ^ 2 ≤ V0 ^ 2 := pow_le_pow_left₀ hA0_nn hA0 2
  have hdiv_le : (F0 + Dt0) / q ≤ G0 / q := div_le_div_of_nonneg_right hG0_ge (le_of_lt hq)
  have hA1_le : A1 ≤ V1 := by
    dsimp only [V1]
    rw [le_div_iff₀ hnu, mul_comm]
    linarith
  have hprod_le : A0 * A1 ≤ V0 * V1 :=
    mul_le_mul hA0 hA1_le hA1_nn hV0_nn
  have hA2_le : A2 ≤ V2 := by
    dsimp only [V2]
    rw [le_div_iff₀ hnu, mul_comm]
    linarith
  exact ⟨hA0, hA1_le, hA2_le⟩

end Navier.HomologicalResolventBridgeHypotheses
