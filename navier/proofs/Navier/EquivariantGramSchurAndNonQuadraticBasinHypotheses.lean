import Mathlib

/-!
# Equivariant Rational-Gram Schur Closure, Sharpened Equal-ABC `H^1` Tail, Exceptional Kolmogorov Chains, Non-Quadratic Trapping, and Split-Bilinear Return Maps

Formalizes competing mathematical hypotheses and sharp counterexamples for:

1. **H1 (General Symmetric Traceless-Strain `√(2/3)` Theorem via Orthogonal Conjugation +
   Equal-ABC Pointwise SOS & Conditional Scalar Tail-Reserve Estimates, Symmetric Rational Schur
   Closure, Kronecker `Q_E` Positivity, & Integer Gram-DD Soundness vs. Unsymmetric Refutations)**:
   - Proves the exact algebraic identity `2 * ‖S‖_F^2 * ‖M‖_F^4 - 3 * ⟨M, S M + M S⟩_F^2 ≥ 0`
     for diagonal traceless `S`, lifts it via orthogonal spectral conjugation (`IsHermitian.spectral_theorem`)
     to EVERY real symmetric traceless `3 x 3` matrix `S`, and instantiates it directly on the
     explicit equal-ABC symmetric strain matrix `equalAbcStrain x y z` (proving `‖S(x,y,z)‖_F^2 ≤ 3`
     and `|⟨M, S(x,y,z) M + M S(x,y,z)⟩_F| ≤ √2 * ‖M‖_F^2` pointwise everywhere);
   - Proves the conditional scalar reserve estimate connecting those scalar spectral and strain
     bounds (taken as hypotheses rather than integrated over a Fourier-tail operator) to the
     rational reserves at `R = 1, K = 2` (`1553 / 2800` at `δ = 1/16`, `473 / 1050` at `δ = 1/6`),
     `R = 12, K = 5` (`116 / 455`), and `R = 13, K = 5` (`27 / 140`);
   - Proves soundness of symmetric integer Gram-DD positivity, Kronecker `Q_E = [[2, 1], [1, 2]]`
     PSD and SPD preservation, and symmetric division-free rational Schur coupled positivity;
   - Refutes unsymmetric tail-Gram and irrep-Gram matrices via `[[1, 10], [-10, 1]]` (`-99 < 0` in
     Schur and `-198 < 0` in Kronecker tensoring).

2. **H2 (Arbitrary Finite-Truncation Exceptional Kolmogorov Identity, Passive Gram-DD, Oblique
   Squire Fingerprint, & Viscous-Split Scaling Check vs. Sign-Indefinite Cross-Term Integral)**:
   - Proves the exact finite-truncation (`N ≥ 2`) exceptional Kolmogorov dissipation identity for
     all `|rho| ≤ R`, the passive Gram-DD identity `R a^2 - 2 R a b + (R + 1) b^2 ≥ 0`, evaluation
     of the oblique Squire algebraic fingerprint at `(2, 1)` (`R^2/100 + R^3/125`) and `(1, 1)`
     (`R^2/4 + R^3/2`), and the viscous-split scaling arithmetic `165 / (2 - 2/3) = 495 / 4`;
   - Proves the integral `-R ∫_0^{2π} cos(y) φ(y) dy` changes sign on `φ_±(y) = (1 ± cos y)^2`
     (`-2πR < 0` vs. `+2πR > 0`), refuting sign-definiteness of the bare `cos(y)` cross-term.

3. **H3 (Sublevel-Trapping Exponential Decay & Odd-Degree Parity Obstruction vs. Omitted-Nonnegativity
   Trajectory Counterexample & Genuinely 3D High-Frequency Solenoidal Triad Refutation)**:
   - Proves monotone sublevel trapping (`E' t ≤ 0`, `E t ≤ E 0 ≤ level`) and exponential decay
     from nonnegative `normSq`, and gives a concrete trajectory counterexample
     `E(t) = normSq(t) = -exp(-t)` showing why omitting `0 ≤ normSq` permits `0 < E' t` and
     sublevel escape (`E 0 < E 1`);
   - Proves the odd-degree scalar parity obstruction (`∀ s, s^(2d + 1) c ≤ 0 → c = 0`);
   - Proves via `HasDerivAt` that `h_n(x, y, z) = (cos(n z), cos(n x), cos(n y) + sin(n (x + y)))`
     is pointwise divergence-free (`div h_n = 0`), evaluates the exact 3D iterated `intervalIntegral`
     identities `‖Δ h_n‖_2^2 = (7/2) n^4` and `⟨-Δ h_n, (h_n · ∇) h_n⟩ = -(1/4) n^3`, and proves
     the resulting Navier-Stokes `H^1` rate formula is strictly positive for all `a > 14 ν n`.

4. **H4 (Scalar Split-Bilinear `T`-Step Return-Map Contraction Inequalities vs. 2D Lossless
   Nonnormal `O(1/G)` Equilibrium + Linearized Semigroup ODE Ceiling & Scalar Envelope Loss)**.
-/

namespace Navier
namespace EquivariantGramSchurAndNonQuadraticBasin

open scoped BigOperators Matrix

/-! ## H1: Exact Traceless-Strain `√(2/3)` Bound, Equal-ABC `K = 5` Tail Coercivity, & Symmetric Schur/Kronecker/Factor-DD -/

/-- Quadratic form `x^T M x` on `Fin n → ℝ`. -/
def qform {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * M i j * x j

/-- **Positive Bridge H1a (Exact Traceless-Strain `√(2/3)` Frobenius Inequality):**
For ANY real `3 x 3` traceless matrix `M` (`M 0 0 + M 1 1 + M 2 2 = 0`) and ANY diagonal
traceless strain `S = diag(a, b, -(a + b))`:
`3 * (∑ i, ∑ j, M i j * (S i * M i j + M i j * S j))^2 ≤ 2 * (a^2 + b^2 + (a + b)^2) * (∑ i, ∑ j, (M i j)^2)^2`,
hence `|⟨M, S M + M S⟩_F| ≤ √(2 / 3) * ‖S‖_F * ‖M‖_F^2`.
The diagonal traceless block satisfies the exact single-square SOS identity
`2 * sSq * dSq^2 - 3 * D^2 = 4 * (2 a x^2 + 2 a x y - a y^2 + b x^2 - 2 b x y - 2 b y^2)^2 ≥ 0`. -/
theorem traceless_strain_frobenius_bound
    (M : Matrix (Fin 3) (Fin 3) ℝ) (htr : M 0 0 + M 1 1 + M 2 2 = 0) (a b : ℝ) :
    let S : Fin 3 → ℝ := ![a, b, -(a + b)]
    let sSq : ℝ := a ^ 2 + b ^ 2 + (a + b) ^ 2
    let mSq : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, (M i j) ^ 2
    let inner : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, M i j * (S i * M i j + M i j * S j)
    3 * inner ^ 2 ≤ 2 * sSq * mSq ^ 2 ∧
    |inner| ≤ Real.sqrt (2 / 3) * Real.sqrt sSq * mSq := by
  intro S sSq mSq inner
  set x := M 0 0
  set y := M 1 1
  have hz : M 2 2 = -(x + y) := by linarith
  set dSq : ℝ := x ^ 2 + y ^ 2 + (x + y) ^ 2
  set o01 : ℝ := (M 0 1) ^ 2 + (M 1 0) ^ 2
  set o02 : ℝ := (M 0 2) ^ 2 + (M 2 0) ^ 2
  set o12 : ℝ := (M 1 2) ^ 2 + (M 2 1) ^ 2
  set D : ℝ := 2 * (a * x ^ 2 + b * y ^ 2 - (a + b) * (x + y) ^ 2)
  have hmSq_eq : mSq = dSq + o01 + o02 + o12 := by
    dsimp only [mSq, dSq, o01, o02, o12]
    simp only [Fin.sum_univ_three]
    rw [hz]
    ring
  have hinner_eq : inner = D + (a + b) * o01 - b * o02 - a * o12 := by
    dsimp only [inner, S, D, o01, o02, o12]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hz]
    ring
  have hdiag_sos : 3 * D ^ 2 ≤ 2 * sSq * dSq ^ 2 := by
    have hident : 2 * sSq * dSq ^ 2 - 3 * D ^ 2 =
        4 * (2 * a * x ^ 2 + 2 * a * x * y - a * y ^ 2 + b * x ^ 2 - 2 * b * x * y - 2 * b * y ^ 2) ^ 2 := by
      dsimp only [sSq, dSq, D]
      ring
    nlinarith [sq_nonneg (2 * a * x ^ 2 + 2 * a * x * y - a * y ^ 2 + b * x ^ 2 - 2 * b * x * y - 2 * b * y ^ 2)]
  have hba_ab : 3 * (a + b) ^ 2 ≤ 2 * sSq := by
    have : 2 * sSq - 3 * (a + b) ^ 2 = (a - b) ^ 2 := by dsimp only [sSq]; ring
    nlinarith [sq_nonneg (a - b)]
  have hba_b : 3 * b ^ 2 ≤ 2 * sSq := by
    have : 2 * sSq - 3 * b ^ 2 = (2 * a + b) ^ 2 := by dsimp only [sSq]; ring
    nlinarith [sq_nonneg (2 * a + b)]
  have hba_a : 3 * a ^ 2 ≤ 2 * sSq := by
    have : 2 * sSq - 3 * a ^ 2 = (a + 2 * b) ^ 2 := by dsimp only [sSq]; ring
    nlinarith [sq_nonneg (a + 2 * b)]
  have hsSq_nn : 0 ≤ sSq := by dsimp only [sSq]; positivity
  have hdSq_nn : 0 ≤ dSq := by dsimp only [dSq]; positivity
  have ho01_nn : 0 ≤ o01 := by dsimp only [o01]; positivity
  have ho02_nn : 0 ≤ o02 := by dsimp only [o02]; positivity
  have ho12_nn : 0 ≤ o12 := by dsimp only [o12]; positivity
  have hmSq_nn : 0 ≤ mSq := by linarith
  set c : ℝ := Real.sqrt (2 / 3) * Real.sqrt sSq
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have hc_sq : c ^ 2 = (2 / 3) * sSq := by
    dsimp only [c]
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hsSq_nn]
  have hD_le : |D| ≤ c * dSq := by
    have hsq : D ^ 2 ≤ (c * dSq) ^ 2 := by
      rw [mul_pow c dSq, hc_sq]
      linarith
    exact abs_le_of_sq_le_sq hsq (mul_nonneg hc_nn hdSq_nn)
  have hab_le : |a + b| ≤ c := abs_le_of_sq_le_sq (by rw [hc_sq]; linarith) hc_nn
  have hb_le : |b| ≤ c := abs_le_of_sq_le_sq (by rw [hc_sq]; linarith) hc_nn
  have ha_le : |a| ≤ c := abs_le_of_sq_le_sq (by rw [hc_sq]; linarith) hc_nn
  have hinner_abs : |inner| ≤ c * mSq := by
    rw [hinner_eq, hmSq_eq]
    have htri : |D + (a + b) * o01 - b * o02 - a * o12| ≤
        |D| + |a + b| * o01 + |b| * o02 + |a| * o12 := by
      have h1 := abs_sub (D + (a + b) * o01 - b * o02) (a * o12)
      have h2 := abs_sub (D + (a + b) * o01) (b * o02)
      have h3 := abs_add_le D ((a + b) * o01)
      rw [abs_mul (a + b) o01, abs_of_nonneg ho01_nn] at h3
      rw [abs_mul b o02, abs_of_nonneg ho02_nn] at h2
      rw [abs_mul a o12, abs_of_nonneg ho12_nn] at h1
      linarith
    have hmul1 : |a + b| * o01 ≤ c * o01 := mul_le_mul_of_nonneg_right hab_le ho01_nn
    have hmul2 : |b| * o02 ≤ c * o02 := mul_le_mul_of_nonneg_right hb_le ho02_nn
    have hmul3 : |a| * o12 ≤ c * o12 := mul_le_mul_of_nonneg_right ha_le ho12_nn
    linarith
  have hsq_main : 3 * inner ^ 2 ≤ 2 * sSq * mSq ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg inner) hinner_abs 2
    rw [sq_abs, mul_pow, hc_sq] at hsq
    linarith
  exact ⟨hsq_main, hinner_abs⟩

/-- Frobenius inner product `⟨A, B⟩_F = tr(A^T B) = ∑_{i, j} A i j * B i j` on `3 x 3` real matrices. -/
def frobInner3 (A B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (Aᵀ * B).trace

lemma frobInner3_eq_sum (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner3 A B = ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j := by
  unfold frobInner3
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- **Positive Bridge H1a' (General Symmetric Traceless-Strain `√(2/3)` Theorem via Orthogonal Conjugation):**
Lifts `traceless_strain_frobenius_bound` via `Matrix.IsHermitian.spectral_theorem` from diagonal
strain to EVERY real symmetric traceless `3 x 3` matrix `S` (`S.IsHermitian`, `S.trace = 0`) and
every traceless real `3 x 3` matrix `M` (`M.trace = 0`):
`|⟨M, S M + M S⟩_F| ≤ √(2 / 3) * √(⟨S, S⟩_F) * ⟨M, M⟩_F`. -/
theorem symmetric_traceless_strain_frobenius_bound
    (S M : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : S.IsHermitian) (hStr : S.trace = 0) (hMtr : M.trace = 0) :
    3 * (frobInner3 M (S * M + M * S)) ^ 2 ≤
      2 * frobInner3 S S * (frobInner3 M M) ^ 2 ∧
    |frobInner3 M (S * M + M * S)| ≤
      Real.sqrt (2 / 3) * Real.sqrt (frobInner3 S S) * frobInner3 M M := by
  let U : Matrix (Fin 3) (Fin 3) ℝ := (hS.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hU_mul_T : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hS.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUT_mul : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hS.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let d : Fin 3 → ℝ := hS.eigenvalues
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d
  have hS_spec : S = U * D * Uᵀ := by
    have h := hS.spectral_theorem
    simpa [U, D, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h
  let M' : Matrix (Fin 3) (Fin 3) ℝ := Uᵀ * M * U
  have hM'_tr : M' 0 0 + M' 1 1 + M' 2 2 = 0 := by
    have ht : M'.trace = 0 := by
      dsimp only [M']
      rw [Matrix.trace_mul_comm (Uᵀ * M) U, ← Matrix.mul_assoc, hU_mul_T, Matrix.one_mul, hMtr]
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using ht
  have hd_tr : d 0 + d 1 + d 2 = 0 := by
    have ht : D.trace = 0 := by
      have h1 : S.trace = D.trace := by
        rw [hS_spec, Matrix.trace_mul_comm (U * D) Uᵀ, ← Matrix.mul_assoc, hUT_mul, Matrix.one_mul]
      linarith
    simpa [D, Matrix.trace, Matrix.diag, Fin.sum_univ_three] using ht
  have hd2 : d 2 = -(d 0 + d 1) := by linarith
  have hd_eq : d = ![d 0, d 1, -(d 0 + d 1)] := by
    ext i; fin_cases i <;> simp [hd2]
  have hM_norm : frobInner3 M M = ∑ i : Fin 3, ∑ j : Fin 3, (M' i j) ^ 2 := by
    have h1 : frobInner3 M' M' = frobInner3 M M := by
      unfold frobInner3
      dsimp only [M']
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc (Uᵀ * (Mᵀ * U) * (Uᵀ * M * U)).trace
          = (Uᵀ * (Mᵀ * (U * Uᵀ) * M) * U).trace := by simp only [Matrix.mul_assoc]
        _ = (Uᵀ * (Mᵀ * M) * U).trace := by rw [hU_mul_T, Matrix.mul_one]
        _ = (U * (Uᵀ * (Mᵀ * M))).trace := Matrix.trace_mul_comm _ U
        _ = ((U * Uᵀ) * (Mᵀ * M)).trace := by simp only [Matrix.mul_assoc]
        _ = (Mᵀ * M).trace := by rw [hU_mul_T, Matrix.one_mul]
    rw [← h1, frobInner3_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hS_norm : frobInner3 S S = d 0 ^ 2 + d 1 ^ 2 + (d 0 + d 1) ^ 2 := by
    have h1 : frobInner3 S S = (Dᵀ * D).trace := by
      unfold frobInner3
      rw [hS_spec, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc (U * (Dᵀ * Uᵀ) * (U * D * Uᵀ)).trace
          = (U * (Dᵀ * (Uᵀ * U) * D) * Uᵀ).trace := by simp only [Matrix.mul_assoc]
        _ = (U * (Dᵀ * D) * Uᵀ).trace := by rw [hUT_mul, Matrix.mul_one]
        _ = (Uᵀ * (U * (Dᵀ * D))).trace := Matrix.trace_mul_comm _ Uᵀ
        _ = ((Uᵀ * U) * (Dᵀ * D)).trace := by simp only [Matrix.mul_assoc]
        _ = (Dᵀ * D).trace := by rw [hUT_mul, Matrix.one_mul]
    rw [h1]
    simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag,
      Fin.sum_univ_three, Matrix.diagonal_apply_eq]
    rw [hd2]
    ring
  have hinner_eq : frobInner3 M (S * M + M * S) =
      ∑ i : Fin 3, ∑ j : Fin 3, M' i j * ((![d 0, d 1, -(d 0 + d 1)] i) * M' i j +
        M' i j * (![d 0, d 1, -(d 0 + d 1)] j)) := by
    have hconj : frobInner3 M (S * M + M * S) = frobInner3 M' (D * M' + M' * D) := by
      unfold frobInner3
      dsimp only [M']
      have hSM : Uᵀ * (S * M) * U = D * (Uᵀ * M * U) := by
        rw [hS_spec]
        calc Uᵀ * (U * D * Uᵀ * M) * U
            = (Uᵀ * U) * D * (Uᵀ * M * U) := by simp only [Matrix.mul_assoc]
          _ = D * (Uᵀ * M * U) := by rw [hUT_mul, Matrix.one_mul]
      have hMS : Uᵀ * (M * S) * U = (Uᵀ * M * U) * D := by
        rw [hS_spec]
        calc Uᵀ * (M * (U * D * Uᵀ)) * U
            = (Uᵀ * M * U) * D * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
          _ = (Uᵀ * M * U) * D := by rw [hUT_mul, Matrix.mul_one]
      have hsum : Uᵀ * (S * M + M * S) * U = D * (Uᵀ * M * U) + (Uᵀ * M * U) * D := by
        rw [Matrix.mul_add, Matrix.add_mul, hSM, hMS]
      rw [← hsum, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc (Mᵀ * (S * M + M * S)).trace
          = ((U * Uᵀ) * (Mᵀ * (S * M + M * S))).trace := by rw [hU_mul_T, Matrix.one_mul]
        _ = (U * (Uᵀ * (Mᵀ * (S * M + M * S)))).trace := by simp only [Matrix.mul_assoc]
        _ = ((Uᵀ * (Mᵀ * (S * M + M * S))) * U).trace := Matrix.trace_mul_comm U _
        _ = (Uᵀ * Mᵀ * (U * Uᵀ) * (S * M + M * S) * U).trace := by
            rw [hU_mul_T, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Uᵀ * (Mᵀ * U) * (Uᵀ * (S * M + M * S) * U)).trace := by simp only [Matrix.mul_assoc]
    rw [hconj, frobInner3_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.add_apply, D, Matrix.diagonal_mul, Matrix.mul_diagonal]
    conv_lhs => rw [hd_eq]
  have hdiag := traceless_strain_frobenius_bound M' hM'_tr (d 0) (d 1)
  rw [hinner_eq, hS_norm, hM_norm]
  exact hdiag

/-- Explicit pointwise symmetric strain matrix `S(x, y, z) = sym(∇F)` of the equal-ABC field
`F(x, y, z) = (sin z + cos y, sin x + cos z, sin y + cos x)`. -/
noncomputable def equalAbcStrain (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, (Real.cos x - Real.sin y) / 2, (Real.cos z - Real.sin x) / 2],
    ![(Real.cos x - Real.sin y) / 2, 0, (Real.cos y - Real.sin z) / 2],
    ![(Real.cos z - Real.sin x) / 2, (Real.cos y - Real.sin z) / 2, 0]]

/-- **Positive Bridge H1b (Equal-ABC Pointwise Strain Contraction & Conditional Scalar Reserve Estimate):**
For the explicit equal-ABC symmetric strain matrix `equalAbcStrain x y z`:
1. Exact pointwise SOS identity `3 - ‖equalAbcStrain x y z‖_F^2 = (1/2) ∑_cyc (cos x + sin y)^2 ≥ 0`,
   hence `‖equalAbcStrain x y z‖_F^2 ≤ 3`;
2. Applying `symmetric_traceless_strain_frobenius_bound` directly to `equalAbcStrain x y z` proves
   `|⟨M, equalAbcStrain x y z * M + M * equalAbcStrain x y z⟩_F| ≤ √2 * ‖M‖_F^2 ≤ (99/70) * ‖M‖_F^2`
   for EVERY real traceless `3 x 3` matrix `M` and EVERY `(x, y, z) ∈ ℝ^3`;
3. Conditional scalar reserve estimate (taking integrated `H^0, H^1, H^2` spectral and strain
   inequalities as scalar premises, without integrating over the Fourier-tail operator here):
   any nonnegative scalars `(H0Sq, H1Sq, H2Sq, strainTerm)` obeying `j * H1Sq ≤ H2Sq`,
   `kappa^2 * H0Sq ≤ H1Sq`, and `strainTerm ≤ √2 * H1Sq` satisfy the reserve lower bound
   `nu * (1 - R * (99/70 + 1/kappa) / j - delta) * H2Sq`, with exact rational reserves at
   `R = 1, K = 2` (`1553/2800`, `473/1050`), `R = 12, K = 5` (`116/455`), and `R = 13, K = 5`
   (`27/140 > 0`), plus a pointwise specialization for a single traceless matrix `M` satisfying
   the same scalar ratio premises. -/
theorem equal_abc_strain_sos_and_sharpened_k5_tail :
    (∀ x y z : ℝ,
      let S := equalAbcStrain x y z
      S.IsHermitian ∧ S.trace = 0 ∧
      frobInner3 S S =
        (1 / 2 : ℝ) * ((Real.cos x - Real.sin y) ^ 2 +
          (Real.cos y - Real.sin z) ^ 2 + (Real.cos z - Real.sin x) ^ 2) ∧
      3 - frobInner3 S S =
        (1 / 2 : ℝ) * ((Real.cos x + Real.sin y) ^ 2 +
          (Real.cos y + Real.sin z) ^ 2 + (Real.cos z + Real.sin x) ^ 2) ∧
      frobInner3 S S ≤ 3 ∧
      ∀ M : Matrix (Fin 3) (Fin 3) ℝ, M.trace = 0 →
        |frobInner3 M (S * M + M * S)| ≤ Real.sqrt 2 * frobInner3 M M) ∧
    (Real.sqrt 2 < (99 / 70 : ℝ)) ∧
    (∀ nu R j kappa delta H0Sq H1Sq H2Sq strainTerm : ℝ,
      0 < nu → 0 ≤ R → 0 < j → 0 < kappa → 0 ≤ delta →
      0 ≤ H0Sq → 0 ≤ H1Sq → 0 ≤ H2Sq →
      j * H1Sq ≤ H2Sq → kappa ^ 2 * H0Sq ≤ H1Sq →
      strainTerm ≤ Real.sqrt 2 * H1Sq →
      nu * (1 - R * (99 / 70 + 1 / kappa) / j - delta) * H2Sq ≤
        nu * H2Sq - R * nu * (strainTerm + Real.sqrt (H0Sq * H1Sq)) - delta * nu * H2Sq) ∧
    ((1 : ℝ) - 1 * (99 / 70 + 1 / 2) / 5 - 1 / 16 = 1553 / 2800) ∧
    ((1 : ℝ) - 1 * (99 / 70 + 1 / 2) / 5 - 1 / 6 = 473 / 1050) ∧
    ((1 : ℝ) - 12 * (99 / 70 + 1 / 5) / 26 = 116 / 455) ∧
    ((1 : ℝ) - 13 * (99 / 70 + 1 / 5) / 26 = 27 / 140) ∧
    (∀ nu x y z H0Sq H2Sq : ℝ, ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      0 < nu → M.trace = 0 → 0 ≤ H0Sq → 0 ≤ H2Sq →
      26 * frobInner3 M M ≤ H2Sq → 5 ^ 2 * H0Sq ≤ frobInner3 M M →
      nu * (27 / 140 : ℝ) * H2Sq ≤
        nu * H2Sq -
          13 * nu * (|frobInner3 M (equalAbcStrain x y z * M + M * equalAbcStrain x y z)| +
            Real.sqrt (H0Sq * frobInner3 M M))) := by
  have hsqrt2 : Real.sqrt 2 < (99 / 70 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have habc : ∀ x y z : ℝ,
      let S := equalAbcStrain x y z
      S.IsHermitian ∧ S.trace = 0 ∧
      frobInner3 S S =
        (1 / 2 : ℝ) * ((Real.cos x - Real.sin y) ^ 2 +
          (Real.cos y - Real.sin z) ^ 2 + (Real.cos z - Real.sin x) ^ 2) ∧
      3 - frobInner3 S S =
        (1 / 2 : ℝ) * ((Real.cos x + Real.sin y) ^ 2 +
          (Real.cos y + Real.sin z) ^ 2 + (Real.cos z + Real.sin x) ^ 2) ∧
      frobInner3 S S ≤ 3 ∧
      ∀ M : Matrix (Fin 3) (Fin 3) ℝ, M.trace = 0 →
        |frobInner3 M (S * M + M * S)| ≤ Real.sqrt 2 * frobInner3 M M := by
    intro x y z
    dsimp only
    have hSherm : (equalAbcStrain x y z).IsHermitian := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [equalAbcStrain]
    have hStr : (equalAbcStrain x y z).trace = 0 := by
      simp [equalAbcStrain, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    have hfrob : frobInner3 (equalAbcStrain x y z) (equalAbcStrain x y z) =
        (1 / 2 : ℝ) * ((Real.cos x - Real.sin y) ^ 2 +
          (Real.cos y - Real.sin z) ^ 2 + (Real.cos z - Real.sin x) ^ 2) := by
      rw [frobInner3_eq_sum]
      simp [equalAbcStrain, Fin.sum_univ_three]
      ring
    have hx := Real.sin_sq_add_cos_sq x
    have hy := Real.sin_sq_add_cos_sq y
    have hz := Real.sin_sq_add_cos_sq z
    have hident : 3 - frobInner3 (equalAbcStrain x y z) (equalAbcStrain x y z) =
        (1 / 2 : ℝ) * ((Real.cos x + Real.sin y) ^ 2 +
          (Real.cos y + Real.sin z) ^ 2 + (Real.cos z + Real.sin x) ^ 2) := by
      rw [hfrob]
      linarith [show (Real.cos x - Real.sin y) ^ 2 + (Real.cos x + Real.sin y) ^ 2 =
          2 * (Real.cos x) ^ 2 + 2 * (Real.sin y) ^ 2 by ring,
        show (Real.cos y - Real.sin z) ^ 2 + (Real.cos y + Real.sin z) ^ 2 =
          2 * (Real.cos y) ^ 2 + 2 * (Real.sin z) ^ 2 by ring,
        show (Real.cos z - Real.sin x) ^ 2 + (Real.cos z + Real.sin x) ^ 2 =
          2 * (Real.cos z) ^ 2 + 2 * (Real.sin x) ^ 2 by ring]
    have hle3 : frobInner3 (equalAbcStrain x y z) (equalAbcStrain x y z) ≤ 3 := by
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((Real.cos x + Real.sin y) ^ 2 +
          (Real.cos y + Real.sin z) ^ 2 + (Real.cos z + Real.sin x) ^ 2) := by positivity
      linarith
    refine ⟨hSherm, hStr, hfrob, hident, hle3, fun M hMtr => ?_⟩
    have hgen := (symmetric_traceless_strain_frobenius_bound (equalAbcStrain x y z) M hSherm hStr hMtr).2
    have hMnn : 0 ≤ frobInner3 M M := by
      rw [frobInner3_eq_sum]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hc_le : Real.sqrt (2 / 3) * Real.sqrt (frobInner3 (equalAbcStrain x y z) (equalAbcStrain x y z)) ≤
        Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc |frobInner3 M (equalAbcStrain x y z * M + M * equalAbcStrain x y z)|
        ≤ Real.sqrt (2 / 3) * Real.sqrt (frobInner3 (equalAbcStrain x y z) (equalAbcStrain x y z)) *
            frobInner3 M M := hgen
      _ ≤ Real.sqrt 2 * frobInner3 M M := mul_le_mul_of_nonneg_right hc_le hMnn
  have hcoerc : ∀ nu R j kappa delta H0Sq H1Sq H2Sq strainTerm : ℝ,
      0 < nu → 0 ≤ R → 0 < j → 0 < kappa → 0 ≤ delta →
      0 ≤ H0Sq → 0 ≤ H1Sq → 0 ≤ H2Sq →
      j * H1Sq ≤ H2Sq → kappa ^ 2 * H0Sq ≤ H1Sq →
      strainTerm ≤ Real.sqrt 2 * H1Sq →
      nu * (1 - R * (99 / 70 + 1 / kappa) / j - delta) * H2Sq ≤
        nu * H2Sq - R * nu * (strainTerm + Real.sqrt (H0Sq * H1Sq)) - delta * nu * H2Sq := by
    intro nu R j kappa delta H0Sq H1Sq H2Sq strainTerm
      hnu hR hj hkap _hdel hH0 hH1 _hH2 hj_le hkap_le hstrain
    have hstrain99 : strainTerm ≤ (99 / 70 : ℝ) * H1Sq :=
      le_trans hstrain (mul_le_mul_of_nonneg_right hsqrt2.le hH1)
    have h01 : Real.sqrt (H0Sq * H1Sq) ≤ (1 / kappa) * H1Sq := by
      have hsq : H0Sq * H1Sq ≤ ((1 / kappa) * H1Sq) ^ 2 := by
        have h1 : kappa ^ 2 * (H0Sq * H1Sq) ≤ H1Sq ^ 2 := by nlinarith
        have hkap2 : 0 < kappa ^ 2 := sq_pos_of_pos hkap
        have h2 := div_le_div_of_nonneg_right h1 hkap2.le
        have hlhs : kappa ^ 2 * (H0Sq * H1Sq) / kappa ^ 2 = H0Sq * H1Sq := by
          field_simp [hkap.ne']
        have hrhs : H1Sq ^ 2 / kappa ^ 2 = ((1 / kappa) * H1Sq) ^ 2 := by
          field_simp [hkap.ne']
        linarith
      calc Real.sqrt (H0Sq * H1Sq) ≤ Real.sqrt (((1 / kappa) * H1Sq) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (1 / kappa) * H1Sq := Real.sqrt_sq (by positivity)
    have hpert1 : strainTerm + Real.sqrt (H0Sq * H1Sq) ≤ (99 / 70 + 1 / kappa) * H1Sq := by linarith
    have hH1_le : H1Sq ≤ H2Sq / j := (le_div_iff₀ hj).mpr (by linarith)
    have hpert2 : (99 / 70 + 1 / kappa) * H1Sq ≤ ((99 / 70 + 1 / kappa) / j) * H2Sq := by
      have hpos_c : 0 ≤ 99 / 70 + 1 / kappa := by positivity
      have hmul := mul_le_mul_of_nonneg_left hH1_le hpos_c
      have hrhs : (99 / 70 + 1 / kappa) * (H2Sq / j) = ((99 / 70 + 1 / kappa) / j) * H2Sq := by ring
      linarith
    have hRnu : 0 ≤ R * nu := mul_nonneg hR hnu.le
    have hpert3 : R * nu * (strainTerm + Real.sqrt (H0Sq * H1Sq)) ≤
        R * nu * (((99 / 70 + 1 / kappa) / j) * H2Sq) :=
      mul_le_mul_of_nonneg_left (le_trans hpert1 hpert2) hRnu
    have hrew : nu * (1 - R * (99 / 70 + 1 / kappa) / j - delta) * H2Sq =
        nu * H2Sq - R * nu * (((99 / 70 + 1 / kappa) / j) * H2Sq) - delta * nu * H2Sq := by ring
    linarith
  refine ⟨habc, hsqrt2, hcoerc, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro nu x y z H0Sq H2Sq M hnu hMtr hH0 hH2 hj_le hkap_le
  have hMnn : 0 ≤ frobInner3 M M := by
    rw [frobInner3_eq_sum]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hstrain := (habc x y z).2.2.2.2.2 M hMtr
  have h := hcoerc nu 13 26 5 0 H0Sq (frobInner3 M M) H2Sq
    |frobInner3 M (equalAbcStrain x y z * M + M * equalAbcStrain x y z)|
    hnu (by norm_num) (by norm_num) (by norm_num) le_rfl hH0 hMnn hH2 hj_le hkap_le hstrain
  have hnum : (1 : ℝ) - 13 * (99 / 70 + 1 / 5) / 26 - 0 = 27 / 140 := by norm_num
  rw [hnum] at h
  linarith

/-- **Positive Bridge H1c (Sound Symmetric Integer Gram-DD Positivity):**
If `scale > 0`, `w k ≥ 0`, `M` is symmetric, and `R = scale * M - ∑_k w_k v_k v_k^T` is
weakly diagonally dominant (`∑_{j ≠ i} |R i j| ≤ R i i`), then `0 ≤ qform M x` for all `x`. -/
theorem integer_factor_dd_sound
    {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (w : Fin r → ℝ) (scale : ℝ)
    (hs : 0 < scale) (hw : ∀ k, 0 ≤ w k) (hMsym : ∀ i j, M i j = M j i)
    (hdd : ∀ i : Fin n,
      (∑ j ∈ Finset.univ.erase i, |scale * M i j - ∑ k : Fin r, w k * V i k * V j k|) ≤
        scale * M i i - ∑ k : Fin r, w k * V i k * V i k) :
    ∀ x : Fin n → ℝ, 0 ≤ qform M x := by
  intro x
  set R : Matrix (Fin n) (Fin n) ℝ := fun i j => scale * M i j - ∑ k : Fin r, w k * V i k * V j k
  have hRsym : ∀ i j, R i j = R j i := by
    intro i j
    dsimp only [R]
    rw [hMsym i j]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  have hR_psd : 0 ≤ qform R x := by
    have hdiag_split : qform R x =
        (∑ i : Fin n, R i i * (x i) ^ 2) +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * R i j * x j := by
      unfold qform
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := (Finset.add_sum_erase Finset.univ (fun j => x i * R i j * x j) (Finset.mem_univ i)).symm
      rw [h]
      ring
    have hoff_ge :
        -(∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |R i j|) * (x i) ^ 2) ≤
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * R i j * x j := by
      have hpair : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
          -((1 / 2 : ℝ) * |R i j| * ((x i) ^ 2 + (x j) ^ 2)) ≤ x i * R i j * x j := by
        intro i j _
        have h1 : -( |R i j| * |x i * x j| ) ≤ x i * R i j * x j := by
          have habs : |x i * R i j * x j| = |R i j| * |x i * x j| := by
            rw [show x i * R i j * x j = R i j * (x i * x j) by ring, abs_mul]
          linarith [neg_abs_le (x i * R i j * x j)]
        have hamgm : |x i * x j| ≤ (1 / 2 : ℝ) * ((x i) ^ 2 + (x j) ^ 2) := by
          rw [abs_mul]
          nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
        have hmul := mul_le_mul_of_nonneg_left hamgm (abs_nonneg (R i j))
        linarith
      have hsum1 :
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            -((1 / 2 : ℝ) * |R i j| * ((x i) ^ 2 + (x j) ^ 2))) ≤
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * R i j * x j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hpair i j hj
      have hsym_sum :
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| * (x j) ^ 2) =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| * (x i) ^ 2 := by
        have hrew : ∀ f : Fin n → Fin n → ℝ,
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j) =
            ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else f i j := by
          intro f
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [if_neg (Finset.ne_of_mem_erase hj)]
        rw [hrew, hrew, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp
        · rw [if_neg hji, if_neg (Ne.symm hji), hRsym j i]
      have hcomb :
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            -((1 / 2 : ℝ) * |R i j| * ((x i) ^ 2 + (x j) ^ 2))) =
          -(∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |R i j|) * (x i) ^ 2) := by
        have h1 : ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i,
              -((1 / 2 : ℝ) * |R i j| * ((x i) ^ 2 + (x j) ^ 2))) =
            -(1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i, |R i j| * (x i) ^ 2) -
            (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i, |R i j| * (x j) ^ 2) := by
          intro i
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hsym_sum]
        have h2 : ∀ i : Fin n,
            (∑ j ∈ Finset.univ.erase i, |R i j| * (x i) ^ 2) =
            (∑ j ∈ Finset.univ.erase i, |R i j|) * (x i) ^ 2 := fun i => (Finset.sum_mul ..).symm
        simp_rw [h2]
        ring
      linarith
    have hdiag_ge :
        (∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |R i j|) * (x i) ^ 2) ≤
        ∑ i : Fin n, R i i * (x i) ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdd i) (sq_nonneg (x i))
    linarith
  have hgram_psd : 0 ≤ ∑ k : Fin r, w k * (∑ i : Fin n, x i * V i k) ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)
  have hdecomp : scale * qform M x = qform R x + ∑ k : Fin r, w k * (∑ i : Fin n, x i * V i k) ^ 2 := by
    unfold qform
    have hfactor : (∑ k : Fin r, w k * (∑ i : Fin n, x i * V i k) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, x i * (∑ k : Fin r, w k * V i k * V j k) * x j := by
      have hsq : ∀ k : Fin r,
          w k * (∑ i : Fin n, x i * V i k) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, x i * (w k * V i k * V j k) * x j := by
        intro k
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hfactor, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [R]
    ring
  have hpos : 0 ≤ scale * qform M x := by linarith
  exact nonneg_of_mul_nonneg_right hpos hs

/-- **Positive Bridge H1d (Kronecker `Q_E = [[2, 1], [1, 2]]` PSD/SPD Preservation & Sound Symmetric
Division-Free Rational Schur Coupled Positivity):**
1. For the symmetric rational `E`-irrep Gram `Q_E = [[2, 1], [1, 2]]` and ANY `H : Matrix (Fin m) (Fin m) ℝ`:
   `2 * qform H z0 + z0^T H z1 + z1^T H z0 + 2 * qform H z1 = (3/2) * qform H (z0 + z1) + (1/2) * qform H (z0 - z1)`,
   so `H` PSD (resp. SPD) immediately implies `Q_E ⊗ H` is PSD (resp. SPD);
2. For any `L : Matrix (Fin p) (Fin p) ℝ`, symmetric `G : Matrix (Fin q) (Fin q) ℝ`,
   `A : Matrix (Fin q) (Fin q) ℝ` with `G * A = det * I` (`det > 0`), `t > 0`, and coupling
   `C : Matrix (Fin p) (Fin q) ℝ`: if `G` is PSD and `t * det * L - C * A * C^T` is PSD, then the
   full coupled quadratic form `x^T L x + 2 x^T C y + t * y^T G y` is nonnegative for EVERY `(x, y)`! -/
theorem symmetric_kronecker_qe_and_rational_schur_sound :
    (∀ {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ),
      (∀ z0 z1 : Fin m → ℝ,
        2 * qform H z0 + (∑ i : Fin m, ∑ j : Fin m, z0 i * H i j * z1 j) +
          (∑ i : Fin m, ∑ j : Fin m, z1 i * H i j * z0 j) + 2 * qform H z1 =
        (3 / 2 : ℝ) * qform H (fun i => z0 i + z1 i) +
          (1 / 2 : ℝ) * qform H (fun i => z0 i - z1 i)) ∧
      ((∀ y, 0 ≤ qform H y) → ∀ z0 z1 : Fin m → ℝ,
        0 ≤ 2 * qform H z0 + (∑ i : Fin m, ∑ j : Fin m, z0 i * H i j * z1 j) +
          (∑ i : Fin m, ∑ j : Fin m, z1 i * H i j * z0 j) + 2 * qform H z1) ∧
      ((∀ y, y ≠ 0 → 0 < qform H y) → ∀ z0 z1 : Fin m → ℝ, (z0 ≠ 0 ∨ z1 ≠ 0) →
        0 < 2 * qform H z0 + (∑ i : Fin m, ∑ j : Fin m, z0 i * H i j * z1 j) +
          (∑ i : Fin m, ∑ j : Fin m, z1 i * H i j * z0 j) + 2 * qform H z1)) ∧
    (∀ {p q : ℕ} (L : Matrix (Fin p) (Fin p) ℝ) (C : Matrix (Fin p) (Fin q) ℝ)
      (G A : Matrix (Fin q) (Fin q) ℝ) (t det : ℝ),
      0 < t → 0 < det →
      (∀ a b, G a b = G b a) →
      (∀ a b, (∑ k : Fin q, G a k * A k b) = if a = b then det else 0) →
      (∀ y : Fin q → ℝ, 0 ≤ qform G y) →
      (∀ x : Fin p → ℝ,
        0 ≤ qform (fun i j => t * det * L i j - ∑ a : Fin q, ∑ b : Fin q, C i a * A a b * C j b) x) →
      ∀ (x : Fin p → ℝ) (y : Fin q → ℝ),
        0 ≤ qform L x + 2 * (∑ i : Fin p, ∑ a : Fin q, x i * C i a * y a) + t * qform G y) := by
  refine ⟨?_, ?_⟩
  · intro m H
    have hident : ∀ z0 z1 : Fin m → ℝ,
        2 * qform H z0 + (∑ i : Fin m, ∑ j : Fin m, z0 i * H i j * z1 j) +
          (∑ i : Fin m, ∑ j : Fin m, z1 i * H i j * z0 j) + 2 * qform H z1 =
        (3 / 2 : ℝ) * qform H (fun i => z0 i + z1 i) +
          (1 / 2 : ℝ) * qform H (fun i => z0 i - z1 i) := by
      intro z0 z1
      unfold qform
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    refine ⟨hident, fun hpsd z0 z1 => ?_, fun hspd z0 z1 hne => ?_⟩
    · rw [hident z0 z1]
      exact add_nonneg (mul_nonneg (by norm_num) (hpsd _)) (mul_nonneg (by norm_num) (hpsd _))
    · rw [hident z0 z1]
      have hnn : ∀ y : Fin m → ℝ, 0 ≤ qform H y := fun y => by
        by_cases hy : y = 0
        · subst hy; unfold qform; simp
        · exact (hspd y hy).le
      have hne_pair : (fun i => z0 i + z1 i) ≠ 0 ∨ (fun i => z0 i - z1 i) ≠ 0 := by
        by_contra hall
        push Not at hall
        rcases hall with ⟨hadd, hsub⟩
        have hz0 : z0 = 0 := funext fun i => by
          have h1 := congrFun hadd i; have h2 := congrFun hsub i
          simp only [Pi.zero_apply] at h1 h2 ⊢; linarith
        have hz1 : z1 = 0 := funext fun i => by
          have h1 := congrFun hadd i; have h2 := congrFun hsub i
          simp only [Pi.zero_apply] at h1 h2 ⊢; linarith
        exact hne.elim (fun h => h hz0) (fun h => h hz1)
      rcases hne_pair with h1 | h2
      · linarith [mul_pos (by norm_num : (0 : ℝ) < 3 / 2) (hspd _ h1),
          mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hnn (fun i => z0 i - z1 i))]
      · linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (hnn (fun i => z0 i + z1 i)),
          mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (hspd _ h2)]
  · intro p q L C G A t det ht hdet hGsym hGA hGpsd hSchur x y
    set u : Fin q → ℝ := fun a => ∑ i : Fin p, x i * C i a
    set w : Fin q → ℝ := fun b => t * det * y b + ∑ c : Fin q, A b c * u c
    have hGA_apply : ∀ a : Fin q, (∑ b : Fin q, G a b * (∑ c : Fin q, A b c * u c)) = det * u a := by
      intro a
      calc (∑ b : Fin q, G a b * (∑ c : Fin q, A b c * u c))
          = ∑ c : Fin q, (∑ b : Fin q, G a b * A b c) * u c := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ c : Fin q, (if a = c then det else 0) * u c := by
            refine Finset.sum_congr rfl fun c _ => by rw [hGA a c]
        _ = det * u a := by
            simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hqG_w : qform G w =
        (t * det) ^ 2 * qform G y + 2 * t * det ^ 2 * (∑ a : Fin q, u a * y a) +
          det * (∑ a : Fin q, ∑ b : Fin q, u a * A a b * u b) := by
      unfold qform
      have hexp : ∀ a b : Fin q,
          w a * G a b * w b =
          (t * det) ^ 2 * (y a * G a b * y b) +
          (t * det) * (y a * G a b * (∑ c : Fin q, A b c * u c)) +
          (t * det) * ((∑ c : Fin q, A a c * u c) * G a b * y b) +
          (∑ c : Fin q, A a c * u c) * G a b * (∑ d : Fin q, A b d * u d) := by
        intro a b; dsimp only [w]; ring
      simp_rw [hexp, Finset.sum_add_distrib]
      have hterm1 : (∑ a : Fin q, ∑ b : Fin q, (t * det) ^ 2 * (y a * G a b * y b)) =
          (t * det) ^ 2 * ∑ a : Fin q, ∑ b : Fin q, y a * G a b * y b := by
        simp_rw [← Finset.mul_sum]
      have hterm2 : (∑ a : Fin q, ∑ b : Fin q, (t * det) * (y a * G a b * (∑ c : Fin q, A b c * u c))) =
          t * det ^ 2 * (∑ a : Fin q, u a * y a) := by
        calc (∑ a : Fin q, ∑ b : Fin q, (t * det) * (y a * G a b * (∑ c : Fin q, A b c * u c)))
            = (t * det) * ∑ a : Fin q, y a * (∑ b : Fin q, G a b * (∑ c : Fin q, A b c * u c)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
          _ = (t * det) * ∑ a : Fin q, y a * (det * u a) := by
              congr 1; refine Finset.sum_congr rfl fun a _ => by rw [hGA_apply a]
          _ = t * det ^ 2 * (∑ a : Fin q, u a * y a) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by ring
      have hterm3 : (∑ a : Fin q, ∑ b : Fin q, (t * det) * ((∑ c : Fin q, A a c * u c) * G a b * y b)) =
          t * det ^ 2 * (∑ a : Fin q, u a * y a) := by
        rw [Finset.sum_comm]
        have hswap : (∑ b : Fin q, ∑ a : Fin q, (t * det) * ((∑ c : Fin q, A a c * u c) * G a b * y b)) =
            ∑ b : Fin q, ∑ a : Fin q, (t * det) * (y b * G b a * (∑ c : Fin q, A a c * u c)) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          rw [hGsym a b]; ring
        rw [hswap]
        exact hterm2
      have hterm4 : (∑ a : Fin q, ∑ b : Fin q, (∑ c : Fin q, A a c * u c) * G a b * (∑ d : Fin q, A b d * u d)) =
          det * (∑ a : Fin q, ∑ b : Fin q, u a * A a b * u b) := by
        calc (∑ a : Fin q, ∑ b : Fin q, (∑ c : Fin q, A a c * u c) * G a b * (∑ d : Fin q, A b d * u d))
            = ∑ a : Fin q, (∑ c : Fin q, A a c * u c) * (∑ b : Fin q, G a b * (∑ d : Fin q, A b d * u d)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
          _ = ∑ a : Fin q, (∑ c : Fin q, A a c * u c) * (det * u a) := by
              refine Finset.sum_congr rfl fun a _ => by rw [hGA_apply a]
          _ = det * ∑ a : Fin q, ∑ c : Fin q, u a * A a c * u c := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul]
              conv_rhs => rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => by ring
      rw [hterm1, hterm2, hterm3, hterm4]
      ring
    have hAu_eq : (∑ a : Fin q, ∑ b : Fin q, u a * A a b * u b) =
        ∑ i : Fin p, ∑ j : Fin p, x i * (∑ a : Fin q, ∑ b : Fin q, C i a * A a b * C j b) * x j := by
      dsimp only [u]
      calc (∑ a : Fin q, ∑ b : Fin q, (∑ i : Fin p, x i * C i a) * A a b * (∑ j : Fin p, x j * C j b))
          = ∑ a : Fin q, ∑ b : Fin q, ∑ i : Fin p, ∑ j : Fin p, x i * (C i a * A a b * C j b) * x j := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin p, ∑ j : Fin p, ∑ a : Fin q, ∑ b : Fin q, x i * (C i a * A a b * C j b) * x j := by
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext b
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            conv_lhs =>
              arg 2; ext b
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
        _ = ∑ i : Fin p, ∑ j : Fin p, x i * (∑ a : Fin q, ∑ b : Fin q, C i a * A a b * C j b) * x j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
    have hSchur_expand :
        qform (fun i j => t * det * L i j - ∑ a : Fin q, ∑ b : Fin q, C i a * A a b * C j b) x =
        t * det * qform L x - ∑ a : Fin q, ∑ b : Fin q, u a * A a b * u b := by
      rw [hAu_eq]
      unfold qform
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have huy : (∑ a : Fin q, u a * y a) = ∑ i : Fin p, ∑ a : Fin q, x i * C i a * y a := by
      dsimp only [u]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    have hmaster :
        t * det ^ 2 * (qform L x + 2 * (∑ i : Fin p, ∑ a : Fin q, x i * C i a * y a) + t * qform G y) =
        det * qform (fun i j => t * det * L i j - ∑ a : Fin q, ∑ b : Fin q, C i a * A a b * C j b) x +
          qform G w := by
      rw [hqG_w, hSchur_expand, huy]
      ring
    have hnn : 0 ≤ t * det ^ 2 *
        (qform L x + 2 * (∑ i : Fin p, ∑ a : Fin q, x i * C i a * y a) + t * qform G y) := by
      rw [hmaster]
      exact add_nonneg (mul_nonneg hdet.le (hSchur x)) (hGpsd w)
    exact nonneg_of_mul_nonneg_right hnn (mul_pos ht (sq_pos_of_pos hdet))

/-- **Refutations H1-CE (Unsymmetric Tail-Gram Breaks Schur by `-99`, and Unsymmetric Irrep-Gram
Breaks Kronecker Positivity by `-198`):**
The unsymmetric matrix `G = [[1, 10], [-10, 1]]` satisfies `y^T G y = y_0^2 + y_1^2 > 0` for all
nonzero `y` (positive-definite quadratic form) and `G * adj = 101 * I` for `adj = [[1, -10], [10, 1]]`,
YET:
1. With `lowForm = [[1]]`, `coupling = [10, 0]`, `tailMargin = 1`, the Schur check gives
   `1 * 101 * 1 - [10, 0] * adj * [10, 0]^T = 101 - 100 = 1 ≥ 0`, while the coupled quadratic form
   `x^2 + 2 * (10 x y_0) + (y_0^2 + y_1^2)` evaluates to `-99 < 0` at `(x; y) = (1; -10, 0)`;
2. The Kronecker product `G ⊗ G` evaluated on `v = (0, 1, 1, 0)` (`v_{i1,i2} = 1` iff `i1 ≠ i2`)
   equals `-198 < 0` despite `G` having a strictly positive quadratic form! -/
theorem unsymmetric_schur_and_kronecker_refutations :
    let G : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 10], ![-10, 1]]
    let adj : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -10], ![10, 1]]
    (∀ y : Fin 2 → ℝ, qform G y = (y 0) ^ 2 + (y 1) ^ 2) ∧
    (∀ i j : Fin 2, (∑ k : Fin 2, G i k * adj k j) = if i = j then 101 else 0) ∧
    ((1 : ℝ) * 101 * 1 - (10 * adj 0 0 * 10) = 1) ∧
    ((1 : ℝ) ^ 2 + 2 * (1 * 10 * (-10)) + qform G ![-10, 0] = -99) ∧
    ((∑ i1 : Fin 2, ∑ j1 : Fin 2, ∑ i2 : Fin 2, ∑ j2 : Fin 2,
      (if i1 ≠ i2 then (1 : ℝ) else 0) * (G i1 j1 * G i2 j2) *
        (if j1 ≠ j2 then (1 : ℝ) else 0)) = -198) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y
    unfold qform
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  · simp [Matrix.cons_val_zero]; norm_num
  · unfold qform
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · simp [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-! ## H2: Exceptional Kolmogorov Infinite-Chain Identity, Oblique Squire Fingerprint, & Bare Cross-Term Refutation -/

/-- **Positive Bridge H2a (Arbitrary Finite-Truncation Exceptional Kolmogorov Identity, Passive
Gram-DD, Oblique Squire Fingerprint, & Viscous-Split Arithmetic Scaling Check):**
1. For ALL `|rho| ≤ R` (hence `R ≥ 0`), any finite truncation `N ≥ 2`, and any mode sequence `p : ℤ → ℝ`:
   `(p 0)^2 + (R^2 / 8) * ∑ n ∈ Icc (-N) N, n^2 * (p n)^2 + (rho / 2) * p 0 * (p (-1) - p 1)`
   equals the exact sum of squares
   `(p 0 - (rho / 4) * (p 1 - p (-1)))^2 + ((R^2 - rho^2) / 16) * (p 1 - p (-1))^2 + (R^2 / 16) * (p 1 + p (-1))^2 + (R^2 / 8) * ∑_{2 ≤ |n| ≤ N} n^2 * (p n)^2 ≥ 0`;
2. Passive Gram-DD identity: for `R ≥ 0`, `R * a^2 - 2 * R * a * b + (R + 1) * b^2 = R * (a - b)^2 + b^2 ≥ 0`;
3. Evaluation of the oblique Squire algebraic fingerprint
   `F(a, b, R) = b^2 R^2 / (k2^2 (k2 - 1)) + 4 b^2 R^3 / (k2^3 (k2 - 1))` (`k2 = a^2 + b^2`) gives
   `R^2 / 100 + R^3 / 125` at `(2, 1)` and `R^2 / 4 + R^3 / 2` at `(1, 1)`;
4. Viscous-split threshold rescaling arithmetic check: `165 / (2 - 2 / 3) = 495 / 4`. -/
theorem kolmogorov_exceptional_chain_and_oblique_squire_identities :
    (∀ (R rho : ℝ) (N : ℕ) (p : ℤ → ℝ), 2 ≤ N → |rho| ≤ R →
      let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
      let Stail := S.filter (fun n => 2 ≤ |n|)
      (p 0) ^ 2 + (R ^ 2 / 8) * (∑ n ∈ S, ((n : ℝ) ^ 2) * (p n) ^ 2) +
          (rho / 2) * p 0 * (p (-1) - p 1) =
        (p 0 - (rho / 4) * (p 1 - p (-1))) ^ 2 +
          ((R ^ 2 - rho ^ 2) / 16) * (p 1 - p (-1)) ^ 2 +
          (R ^ 2 / 16) * (p 1 + p (-1)) ^ 2 +
          (R ^ 2 / 8) * (∑ n ∈ Stail, ((n : ℝ) ^ 2) * (p n) ^ 2) ∧
      0 ≤ (p 0) ^ 2 + (R ^ 2 / 8) * (∑ n ∈ S, ((n : ℝ) ^ 2) * (p n) ^ 2) +
          (rho / 2) * p 0 * (p (-1) - p 1)) ∧
    (∀ R a b : ℝ, 0 ≤ R →
      R * a ^ 2 - 2 * R * a * b + (R + 1) * b ^ 2 = R * (a - b) ^ 2 + b ^ 2 ∧
      0 ≤ R * a ^ 2 - 2 * R * a * b + (R + 1) * b ^ 2) ∧
    (∀ R : ℝ,
      let F : ℝ → ℝ → ℝ → ℝ := fun al be r =>
        let k2 := al ^ 2 + be ^ 2
        be ^ 2 * r ^ 2 / (k2 ^ 2 * (k2 - 1)) + 4 * be ^ 2 * r ^ 3 / (k2 ^ 3 * (k2 - 1))
      F 2 1 R = R ^ 2 / 100 + R ^ 3 / 125 ∧
      F 1 1 R = R ^ 2 / 4 + R ^ 3 / 2 ∧
      (165 : ℝ) / (2 - 2 / 3) = 495 / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R rho N p hN hrho
    dsimp only
    set S := Finset.Icc (-(N : ℤ)) (N : ℤ)
    set Stail := S.filter (fun n => 2 ≤ |n|)
    have hsplit : (∑ n ∈ S, ((n : ℝ) ^ 2) * (p n) ^ 2) =
        (p (-1)) ^ 2 + (p 1) ^ 2 + ∑ n ∈ Stail, ((n : ℝ) ^ 2) * (p n) ^ 2 := by
      have hcore : S.filter (fun n => ¬ (2 ≤ |n|)) = ({-1, 0, 1} : Finset ℤ) := by
        ext n
        simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hlt⟩
          have h1 : |n| < 2 := not_le.mp hlt
          have h2 : -2 < n ∧ n < 2 := abs_lt.mp h1
          omega
        · rintro (rfl | rfl | rfl) <;> refine ⟨⟨by omega, by omega⟩, by decide⟩
      have hsum_split := (Finset.sum_filter_add_sum_filter_not S (fun n => 2 ≤ |n|)
        (fun n => ((n : ℝ) ^ 2) * (p n) ^ 2)).symm
      rw [hcore] at hsum_split
      have h3 : (∑ n ∈ ({-1, 0, 1} : Finset ℤ), ((n : ℝ) ^ 2) * (p n) ^ 2) =
          (p (-1)) ^ 2 + (p 1) ^ 2 := by
        simp [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton]
      linarith
    have hident :
        (p 0) ^ 2 + (R ^ 2 / 8) * (∑ n ∈ S, ((n : ℝ) ^ 2) * (p n) ^ 2) +
            (rho / 2) * p 0 * (p (-1) - p 1) =
          (p 0 - (rho / 4) * (p 1 - p (-1))) ^ 2 +
            ((R ^ 2 - rho ^ 2) / 16) * (p 1 - p (-1)) ^ 2 +
            (R ^ 2 / 16) * (p 1 + p (-1)) ^ 2 +
            (R ^ 2 / 8) * (∑ n ∈ Stail, ((n : ℝ) ^ 2) * (p n) ^ 2) := by
      rw [hsplit]
      ring
    refine ⟨hident, ?_⟩
    rw [hident]
    have hR2 : rho ^ 2 ≤ R ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg rho) hrho 2
      rwa [sq_abs] at this
    have htail_nn : 0 ≤ ∑ n ∈ Stail, ((n : ℝ) ^ 2) * (p n) ^ 2 :=
      Finset.sum_nonneg fun n _ => by positivity
    have h1 : 0 ≤ (p 0 - (rho / 4) * (p 1 - p (-1))) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ((R ^ 2 - rho ^ 2) / 16) * (p 1 - p (-1)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h3 : 0 ≤ (R ^ 2 / 16) * (p 1 + p (-1)) ^ 2 := by positivity
    have h4 : 0 ≤ (R ^ 2 / 8) * (∑ n ∈ Stail, ((n : ℝ) ^ 2) * (p n) ^ 2) :=
      mul_nonneg (by positivity) htail_nn
    linarith
  · intro R a b hR
    refine ⟨by ring, ?_⟩
    rw [show R * a ^ 2 - 2 * R * a * b + (R + 1) * b ^ 2 = R * (a - b) ^ 2 + b ^ 2 by ring]
    exact add_nonneg (mul_nonneg hR (sq_nonneg _)) (sq_nonneg _)
  · intro R
    dsimp only
    refine ⟨by ring, by ring, by norm_num⟩

/-- **Refutation H2-CE (Bare `cos(y)` Cross-Term Integral `-R ∫_0^{2π} cos(y) φ(y) dy` is Sign-Indefinite):**
Evaluating the exact `intervalIntegral` on `[0, 2π]` for smooth nonnegative profiles
`φ_+(y) = (1 + cos y)^2` (peaked at `y = 0`) and `φ_-(y) = (1 - cos y)^2` (peaked at `y = π`) yields
`-2 * pi * R < 0` vs. `+2 * pi * R > 0` for every `R > 0`, refuting sign-definiteness of the
bare `cos(y)`-weighted integral. -/
theorem bare_crossterm_sign_indefinite_refutation {R : ℝ} (hR : 0 < R) :
    (∫ y in (0 : ℝ)..(2 * Real.pi), (-R * Real.cos y) * (1 + Real.cos y) ^ 2) = -2 * Real.pi * R ∧
    (∫ y in (0 : ℝ)..(2 * Real.pi), (-R * Real.cos y) * (1 - Real.cos y) ^ 2) = 2 * Real.pi * R ∧
    (∫ y in (0 : ℝ)..(2 * Real.pi), (-R * Real.cos y) * (1 + Real.cos y) ^ 2) < 0 ∧
    0 < (∫ y in (0 : ℝ)..(2 * Real.pi), (-R * Real.cos y) * (1 - Real.cos y) ^ 2) := by
  have hint_cos : (∫ y in (0 : ℝ)..(2 * Real.pi), Real.cos y) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Real.sin) (f' := Real.cos) (a := 0) (b := 2 * Real.pi)
      (fun x _ => Real.hasDerivAt_sin x) (Real.continuous_cos.intervalIntegrable _ _)
    rw [h, Real.sin_two_pi, Real.sin_zero, sub_self]
  have hint_cos2 : (∫ y in (0 : ℝ)..(2 * Real.pi), (Real.cos y) ^ 2) = Real.pi := by
    have hF : ∀ x : ℝ, HasDerivAt (fun t => t / 2 + Real.sin (2 * t) / 4) ((Real.cos x) ^ 2) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
      have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (Real.cos (2 * x) * 2) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (2 * x)).comp x
          (by simpa using (hasDerivAt_id x).const_mul 2)
      have h3 := h1.add (h2.div_const 4)
      exact h3.congr_deriv (by rw [Real.cos_two_mul]; ring)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
      (fun x _ => hF x) ((Real.continuous_cos.pow 2).intervalIntegrable _ _)
    rw [h]
    have h4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
      rw [show 2 * (2 * Real.pi) = 0 + ((2 : ℕ) : ℝ) * (2 * Real.pi) by norm_num,
        Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    rw [h4pi, mul_zero, Real.sin_zero]
    ring
  have hint_cos3 : (∫ y in (0 : ℝ)..(2 * Real.pi), (Real.cos y) ^ 3) = 0 := by
    have hF : ∀ x : ℝ, HasDerivAt (fun t => Real.sin t - (Real.sin t) ^ 3 / 3) ((Real.cos x) ^ 3) x := by
      intro x
      have h1 := Real.hasDerivAt_sin x
      have h2 := h1.pow 3
      have h3 := h1.sub (h2.div_const 3)
      exact h3.congr_deriv (by
        have hpy := Real.sin_sq_add_cos_sq x
        simp only [Nat.cast_ofNat, Nat.reduceSub]
        linear_combination -Real.cos x * hpy)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
      (fun x _ => hF x) ((Real.continuous_cos.pow 3).intervalIntegrable _ _)
    rw [h, Real.sin_two_pi, Real.sin_zero]
    norm_num
  have hci1 : IntervalIntegrable (fun y => Real.cos y) MeasureTheory.volume 0 (2 * Real.pi) :=
    Real.continuous_cos.intervalIntegrable _ _
  have hci2 : IntervalIntegrable (fun y => (Real.cos y) ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.pow 2).intervalIntegrable _ _
  have hci3 : IntervalIntegrable (fun y => (Real.cos y) ^ 3) MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.pow 3).intervalIntegrable _ _
  have hplus : (∫ y in (0 : ℝ)..(2 * Real.pi), (-R * Real.cos y) * (1 + Real.cos y) ^ 2) =
      -2 * Real.pi * R := by
    have hrew : (fun y : ℝ => (-R * Real.cos y) * (1 + Real.cos y) ^ 2) =
        fun y => (-R) * Real.cos y + (-2 * R) * (Real.cos y) ^ 2 + (-R) * (Real.cos y) ^ 3 := by
      ext y; ring
    rw [hrew, intervalIntegral.integral_add ((hci1.const_mul (-R)).add (hci2.const_mul (-2 * R)))
        (hci3.const_mul (-R)),
      intervalIntegral.integral_add (hci1.const_mul (-R)) (hci2.const_mul (-2 * R)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hint_cos, hint_cos2, hint_cos3]
    ring
  have hminus : (∫ y in (0 : ℝ)..(2 * Real.pi), (-R * Real.cos y) * (1 - Real.cos y) ^ 2) =
      2 * Real.pi * R := by
    have hrew : (fun y : ℝ => (-R * Real.cos y) * (1 - Real.cos y) ^ 2) =
        fun y => (-R) * Real.cos y + (2 * R) * (Real.cos y) ^ 2 + (-R) * (Real.cos y) ^ 3 := by
      ext y; ring
    rw [hrew, intervalIntegral.integral_add ((hci1.const_mul (-R)).add (hci2.const_mul (2 * R)))
        (hci3.const_mul (-R)),
      intervalIntegral.integral_add (hci1.const_mul (-R)) (hci2.const_mul (2 * R)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hint_cos, hint_cos2, hint_cos3]
    ring
  refine ⟨hplus, hminus, ?_, ?_⟩
  · rw [hplus]; nlinarith [Real.pi_pos]
  · rw [hminus]; nlinarith [Real.pi_pos]

/-! ## H3: Bounded-Sublevel Trapping Decay, Odd-Degree Parity Obstruction, & 3D High-Frequency Triad Refutation -/

/-- **Positive Bridge H3a (Bounded-Sublevel Trapping & Exponential Decay, Scalar Odd-Degree Parity
Obstruction, & Omitted-Nonnegativity Trajectory Counterexample):**
1. Local sublevel trapping and exponential decay (first-exit bootstrap): assuming `upper * innerSq < level`,
   `E 0 ≤ upper * normSq 0`, `normSq 0 ≤ innerSq`, and ONLY ON THE SUBLEVEL `E t ≤ level` that
   `0 ≤ normSq t`, `lower * normSq t ≤ E t ≤ upper * normSq t`, and `E' t ≤ -decay * normSq t`,
   proves via a first-exit-time argument that `E t < level` throughout `[0, T]` (genuine forward
   trapping without interval-wide dissipation premises), `E' t ≤ 0`, `E t ≤ E 0`,
   `E T ≤ E 0 * exp(-(decay / upper) * T)`, and `normSq T ≤ (upper / lower) * normSq 0 * exp(-(decay / upper) * T)`;
2. Scalar odd-degree scaling obstruction: `(∀ s : ℝ, s^(2d + 1) * c ≤ 0) → c = 0` (the scalar
   parity step forcing `D V_{2d}(w)[N(w)] = 0` under all-amplitude monotonicity);
3. Trajectory counterexample when `0 ≤ normSq` is omitted: setting `E(t) = normSq(t) = -exp(-t)`
   and `lower = upper = decay = 1` satisfies `lower * normSq t ≤ E t ≤ upper * normSq t` and
   `E'(t) ≤ -decay * normSq t` on `[0, 1]`, YET `0 < E'(t)` everywhere and `E 0 < E 1` (escaping
   sublevels `{E ≤ E 0}`). -/
theorem repaired_trapping_sublevel_and_nonquadratic_identities :
    (∀ (T lower upper decay innerSq level : ℝ) (E E' normSq : ℝ → ℝ),
      0 ≤ T → 0 < lower → 0 < upper → 0 < decay → 0 < innerSq →
      upper * innerSq < level → normSq 0 ≤ innerSq → E 0 ≤ upper * normSq 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) T, E t ≤ level → 0 ≤ normSq t) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, E t ≤ level → lower * normSq t ≤ E t ∧ E t ≤ upper * normSq t) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt E (E' t) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, E t ≤ level → E' t ≤ -decay * normSq t) →
      0 < level ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, E' t ≤ 0 ∧ E t ≤ E 0 ∧ E t < level) ∧
      E T ≤ E 0 * Real.exp (-(decay / upper) * T) ∧
      normSq T ≤ (upper / lower) * normSq 0 * Real.exp (-(decay / upper) * T)) ∧
    (∀ (d : ℕ) (c : ℝ), (∀ s : ℝ, s ^ (2 * d + 1) * c ≤ 0) → c = 0) ∧
    (let E : ℝ → ℝ := fun t => -Real.exp (-t)
     let E' : ℝ → ℝ := fun t => Real.exp (-t)
     (∀ t : ℝ, HasDerivAt E (E' t) t ∧ E' t ≤ -(1 : ℝ) * E t ∧ 0 < E' t) ∧ E 0 < E 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T lower upper decay innerSq level E E' normSq hT hlo hup hdec hinn hlev hns0 hE0_up
      hns_loc hbd_loc hderiv hlie_loc
    have hlev_pos : 0 < level := lt_trans (mul_pos hup hinn) hlev
    have hE0_lt_lev : E 0 < level := by
      have hmul := mul_le_mul_of_nonneg_left hns0 hup.le
      linarith
    have hE_cont : ContinuousOn E (Set.Icc (0 : ℝ) T) := fun t ht =>
      (hderiv t ht).continuousAt.continuousWithinAt
    -- First-exit-time bootstrap: `E t < level` for every `t ∈ [0, T]`.
    have hstay_lt : ∀ t ∈ Set.Icc (0 : ℝ) T, E t < level := by
      intro t ht
      by_contra hge
      push Not at hge
      set S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) T | level ≤ E s}
      have hS_closed : IsClosed S :=
        hE_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hS_nonempty : S.Nonempty := ⟨t, ⟨ht, hge⟩⟩
      have hS_bdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
      set tStar : ℝ := sInf S
      have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_nonempty hS_bdd
      have htStar_icc : tStar ∈ Set.Icc (0 : ℝ) T := htStar_mem.1
      have htStar_pos : 0 < tStar := by
        by_contra hle0
        have heq0 : tStar = 0 := le_antisymm (not_lt.mp hle0) htStar_icc.1
        have hlev_le : level ≤ E 0 := heq0 ▸ htStar_mem.2
        linarith
      have hlt_left : ∀ u ∈ Set.Ico (0 : ℝ) tStar, E u < level := by
        intro u hu
        by_contra hgu
        push Not at hgu
        have huS : u ∈ S := ⟨⟨hu.1, le_trans hu.2.le htStar_icc.2⟩, hgu⟩
        exact not_lt.mpr (csInf_le hS_bdd huS) hu.2
      have hle_on : ∀ u ∈ Set.Icc (0 : ℝ) tStar, E u ≤ level := by
        intro u hu
        by_cases hlt : u < tStar
        · exact (hlt_left u ⟨hu.1, hlt⟩).le
        · have heq : u = tStar := le_antisymm hu.2 (not_lt.mp hlt)
          rw [heq]
          have hseq_tendsto : Filter.Tendsto (fun n : ℕ => tStar - tStar / ((n : ℝ) + 2))
              Filter.atTop (nhdsWithin tStar (Set.Icc (0 : ℝ) T)) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
            · have hdiv : Filter.Tendsto (fun n : ℕ => tStar / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
                simpa [Function.comp_def, Nat.cast_add] using
                  (tendsto_const_div_atTop_nhds_zero_nat tStar).comp (Filter.tendsto_add_atTop_nat 2)
              simpa using tendsto_const_nhds.sub hdiv
            · refine Filter.Eventually.of_forall fun n => ?_
              have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
              have hdiv_pos : 0 < tStar / ((n : ℝ) + 2) := div_pos htStar_pos (by linarith)
              have hdiv_le : tStar / ((n : ℝ) + 2) ≤ tStar := by
                rw [div_le_iff₀ (by linarith)]; nlinarith
              exact ⟨by linarith, by linarith [htStar_icc.2]⟩
          have hE_tendsto : Filter.Tendsto (fun n : ℕ => E (tStar - tStar / ((n : ℝ) + 2)))
              Filter.atTop (nhds (E tStar)) := (hE_cont tStar htStar_icc).tendsto.comp hseq_tendsto
          have hle_seq : ∀ n : ℕ, E (tStar - tStar / ((n : ℝ) + 2)) ≤ level := by
            intro n
            have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hdiv_pos : 0 < tStar / ((n : ℝ) + 2) := div_pos htStar_pos (by linarith)
            have hdiv_le : tStar / ((n : ℝ) + 2) ≤ tStar := by
              rw [div_le_iff₀ (by linarith)]; nlinarith
            exact (hlt_left _ ⟨by linarith, by linarith⟩).le
          exact le_of_tendsto hE_tendsto (Filter.Eventually.of_forall hle_seq)
      have hE_anti_star : AntitoneOn E (Set.Icc (0 : ℝ) tStar) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 tStar)
          (hE_cont.mono (Set.Icc_subset_Icc_right htStar_icc.2))
          (fun u hu => by
            have hu_icc : u ∈ Set.Icc (0 : ℝ) tStar := interior_subset hu
            exact (hderiv u ⟨hu_icc.1, le_trans hu_icc.2 htStar_icc.2⟩).hasDerivWithinAt)
          (fun u hu => by
            have hu_icc : u ∈ Set.Icc (0 : ℝ) tStar := interior_subset hu
            have huT : u ∈ Set.Icc (0 : ℝ) T := ⟨hu_icc.1, le_trans hu_icc.2 htStar_icc.2⟩
            have hulev : E u ≤ level := hle_on u hu_icc
            exact le_trans (hlie_loc u huT hulev) (by nlinarith [hns_loc u huT hulev]))
      have hE_star_le : E tStar ≤ E 0 :=
        hE_anti_star ⟨le_rfl, htStar_icc.1⟩ ⟨htStar_icc.1, le_rfl⟩ htStar_icc.1
      linarith [htStar_mem.2]
    have hns : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ normSq t :=
      fun t ht => hns_loc t ht (hstay_lt t ht).le
    have hbd : ∀ t ∈ Set.Icc (0 : ℝ) T, lower * normSq t ≤ E t ∧ E t ≤ upper * normSq t :=
      fun t ht => hbd_loc t ht (hstay_lt t ht).le
    have hlie : ∀ t ∈ Set.Icc (0 : ℝ) T, E' t ≤ -decay * normSq t :=
      fun t ht => hlie_loc t ht (hstay_lt t ht).le
    have hE'_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) T, E' t ≤ 0 := fun t ht =>
      le_trans (hlie t ht) (by nlinarith [hns t ht])
    have hE_anti : AntitoneOn E (Set.Icc (0 : ℝ) T) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hE_cont
        (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => hE'_nonpos t (interior_subset ht))
    have htrap : ∀ t ∈ Set.Icc (0 : ℝ) T, E' t ≤ 0 ∧ E t ≤ E 0 ∧ E t < level := by
      intro t ht
      have hEt0 : E t ≤ E 0 := hE_anti ⟨le_rfl, hT⟩ ht ht.1
      exact ⟨hE'_nonpos t ht, hEt0, hstay_lt t ht⟩
    set rate : ℝ := decay / upper
    have hrate_pos : 0 < rate := div_pos hdec hup
    set F : ℝ → ℝ := fun t => Real.exp (rate * t) * E t
    have hF_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt F (Real.exp (rate * t) * (rate * E t + E' t)) t := by
      intro t ht
      have hexp : HasDerivAt (fun s => Real.exp (rate * s)) (Real.exp (rate * t) * rate) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (rate * t)).comp t
          (by simpa using (hasDerivAt_id t).const_mul rate)
      have hmul := hexp.mul (hderiv t ht)
      exact hmul.congr_deriv (by ring)
    have hF_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) T, Real.exp (rate * t) * (rate * E t + E' t) ≤ 0 := by
      intro t ht
      have h1 : rate * E t ≤ decay * normSq t := by
        have hEu := (hbd t ht).2
        have hmul := mul_le_mul_of_nonneg_left hEu hrate_pos.le
        have hcancel : rate * (upper * normSq t) = decay * normSq t := by
          dsimp only [rate]; field_simp [hup.ne']
        linarith
      have h2 := hlie t ht
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) T) := fun t ht =>
      (hF_deriv t ht).continuousAt.continuousWithinAt
    have hF_anti : AntitoneOn F (Set.Icc (0 : ℝ) T) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hF_cont
        (fun t ht => (hF_deriv t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => hF_nonpos t (interior_subset ht))
    have hFT_le : F T ≤ F 0 := hF_anti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    dsimp only [F] at hFT_le
    rw [mul_zero, Real.exp_zero, one_mul] at hFT_le
    have hET : E T ≤ E 0 * Real.exp (-rate * T) := by
      have hmul := mul_le_mul_of_nonneg_left hFT_le (Real.exp_pos (-rate * T)).le
      have hcancel : Real.exp (-rate * T) * (Real.exp (rate * T) * E T) = E T := by
        rw [← mul_assoc, ← Real.exp_add, show -rate * T + rate * T = 0 by ring, Real.exp_zero, one_mul]
      linarith
    have hET' : E T ≤ E 0 * Real.exp (-(decay / upper) * T) := by simpa [rate] using hET
    refine ⟨hlev_pos, htrap, hET', ?_⟩
    have hloT := (hbd T ⟨hT, le_rfl⟩).1
    have hup0 := (hbd 0 ⟨le_rfl, hT⟩).2
    have hexp_pos : 0 < Real.exp (-(decay / upper) * T) := Real.exp_pos _
    have hstep : lower * normSq T ≤ upper * normSq 0 * Real.exp (-(decay / upper) * T) :=
      le_trans hloT (le_trans hET' (mul_le_mul_of_nonneg_right hup0 hexp_pos.le))
    have hdiv := div_le_div_of_nonneg_right hstep hlo.le
    rw [mul_div_cancel_left₀ _ hlo.ne'] at hdiv
    have hrhs : upper * normSq 0 * Real.exp (-(decay / upper) * T) / lower =
        upper / lower * normSq 0 * Real.exp (-(decay / upper) * T) := by ring
    linarith
  · intro d c hall
    have h1 := hall 1
    have h2 := hall (-1)
    rw [one_pow, one_mul] at h1
    have hpow : (-1 : ℝ) ^ (2 * d + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hpow] at h2
    linarith
  · dsimp only
    refine ⟨fun t => ?_, ?_⟩
    · have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
      have hneg := hexp.neg.congr_deriv (by ring)
      exact ⟨hneg, by linarith, Real.exp_pos (-t)⟩
    · have hlt : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
      rw [neg_zero]
      linarith

private lemma trig_integral_sin_shift (m : ℕ) (phi : ℝ) (hm : 1 ≤ m) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * t + phi)) = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hF : ∀ t : ℝ, HasDerivAt (fun s => -Real.cos ((m : ℝ) * s + phi) / (m : ℝ))
      (Real.sin ((m : ℝ) * t + phi)) t := by
    intro t
    have hlin : HasDerivAt (fun s => (m : ℝ) * s + phi) (m : ℝ) t := by
      simpa using ((hasDerivAt_id t).const_mul (m : ℝ)).add_const phi
    have hc := (Real.hasDerivAt_cos ((m : ℝ) * t + phi)).comp t hlin
    exact (hc.neg.div_const (m : ℝ)).congr_deriv (by field_simp [hm_ne])
  have hi : IntervalIntegrable (fun t : ℝ => Real.sin ((m : ℝ) * t + phi)) MeasureTheory.volume 0 (2 * Real.pi) :=
    (by continuity : Continuous (fun t : ℝ => Real.sin ((m : ℝ) * t + phi))).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) hi
  rw [h]
  have hper : Real.cos ((m : ℝ) * (2 * Real.pi) + phi) = Real.cos phi := by
    rw [add_comm, Real.cos_add_nat_mul_two_pi]
  rw [hper, mul_zero, zero_add, sub_self]

private lemma trig_integral_cos_shift (m : ℕ) (phi : ℝ) (hm : 1 ≤ m) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * t + phi)) = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hF : ∀ t : ℝ, HasDerivAt (fun s => Real.sin ((m : ℝ) * s + phi) / (m : ℝ))
      (Real.cos ((m : ℝ) * t + phi)) t := by
    intro t
    have hlin : HasDerivAt (fun s => (m : ℝ) * s + phi) (m : ℝ) t := by
      simpa using ((hasDerivAt_id t).const_mul (m : ℝ)).add_const phi
    have hs := (Real.hasDerivAt_sin ((m : ℝ) * t + phi)).comp t hlin
    exact (hs.div_const (m : ℝ)).congr_deriv (by field_simp [hm_ne])
  have hi : IntervalIntegrable (fun t : ℝ => Real.cos ((m : ℝ) * t + phi)) MeasureTheory.volume 0 (2 * Real.pi) :=
    (by continuity : Continuous (fun t : ℝ => Real.cos ((m : ℝ) * t + phi))).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) hi
  rw [h]
  have hper : Real.sin ((m : ℝ) * (2 * Real.pi) + phi) = Real.sin phi := by
    rw [add_comm, Real.sin_add_nat_mul_two_pi]
  rw [hper, mul_zero, zero_add, sub_self]

private lemma trig_integral_cos_sq_shift (m : ℕ) (phi : ℝ) (hm : 1 ≤ m) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), (Real.cos ((m : ℝ) * t + phi)) ^ 2) = Real.pi := by
  have hrew : (fun t : ℝ => (Real.cos ((m : ℝ) * t + phi)) ^ 2) =
      fun t => (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (((2 * m : ℕ) : ℝ) * t + 2 * phi) := by
    ext t
    have h1 : ((2 * m : ℕ) : ℝ) * t + 2 * phi = 2 * ((m : ℝ) * t + phi) := by push_cast; ring
    rw [h1, Real.cos_two_mul]
    ring
  have hi : IntervalIntegrable (fun t : ℝ => (1 / 2 : ℝ) * Real.cos (((2 * m : ℕ) : ℝ) * t + 2 * phi))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (by continuity : Continuous _).intervalIntegrable _ _
  rw [hrew, intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    trig_integral_cos_shift (2 * m) (2 * phi) (by omega)]
  simp [smul_eq_mul]
  ring

private lemma trig_integral_sin_sq_shift (m : ℕ) (phi : ℝ) (hm : 1 ≤ m) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), (Real.sin ((m : ℝ) * t + phi)) ^ 2) = Real.pi := by
  have hrew : (fun t : ℝ => (Real.sin ((m : ℝ) * t + phi)) ^ 2) =
      fun t => 1 - (Real.cos ((m : ℝ) * t + phi)) ^ 2 := by
    ext t; linarith [Real.sin_sq_add_cos_sq ((m : ℝ) * t + phi)]
  have hi : IntervalIntegrable (fun t : ℝ => (Real.cos ((m : ℝ) * t + phi)) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (by continuity : Continuous _).intervalIntegrable _ _
  rw [hrew, intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, trig_integral_cos_sq_shift m phi hm]
  simp [smul_eq_mul]
  ring

private lemma trig_integral_sin_cos_same (m : ℕ) (phi : ℝ) (hm : 1 ≤ m) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * t + phi) * Real.cos ((m : ℝ) * t + phi)) = 0 := by
  have hrew : (fun t : ℝ => Real.sin ((m : ℝ) * t + phi) * Real.cos ((m : ℝ) * t + phi)) =
      fun t => (1 / 2 : ℝ) * Real.sin (((2 * m : ℕ) : ℝ) * t + 2 * phi) := by
    ext t
    have h1 : ((2 * m : ℕ) : ℝ) * t + 2 * phi = 2 * ((m : ℝ) * t + phi) := by push_cast; ring
    rw [h1, Real.sin_two_mul]
    ring
  rw [hrew, intervalIntegral.integral_const_mul, trig_integral_sin_shift (2 * m) (2 * phi) (by omega), mul_zero]

private lemma triad_lapSq_integral (n : ℕ) (hn : 1 ≤ n) :
    let nf : ℝ := (n : ℝ)
    (1 / (2 * Real.pi) ^ 3) *
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..(2 * Real.pi),
        ((-nf ^ 2 * Real.cos (nf * z)) ^ 2 + (-nf ^ 2 * Real.cos (nf * x)) ^ 2 +
          (-nf ^ 2 * Real.cos (nf * y) - 2 * nf ^ 2 * Real.sin (nf * (x + y))) ^ 2)) =
      (7 / 2 : ℝ) * nf ^ 4 := by
  intro nf
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hint_sin_zero : (∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin (nf * t)) = 0 := by
    simpa [nf] using trig_integral_sin_shift n 0 hn
  have hint_cos_sq_zero : (∫ t in (0 : ℝ)..(2 * Real.pi), (Real.cos (nf * t)) ^ 2) = Real.pi := by
    simpa [nf] using trig_integral_cos_sq_shift n 0 hn
  have hz_eval : ∀ x y : ℝ,
      (∫ z in (0 : ℝ)..(2 * Real.pi),
        ((-nf ^ 2 * Real.cos (nf * z)) ^ 2 + (-nf ^ 2 * Real.cos (nf * x)) ^ 2 +
          (-nf ^ 2 * Real.cos (nf * y) - 2 * nf ^ 2 * Real.sin (nf * (x + y))) ^ 2)) =
      nf ^ 4 * Real.pi +
        (2 * Real.pi) * (nf ^ 4 * (Real.cos (nf * x)) ^ 2 +
          (-nf ^ 2 * Real.cos (nf * y) - 2 * nf ^ 2 * Real.sin (nf * (x + y))) ^ 2) := by
    intro x y
    set Cxy : ℝ := nf ^ 4 * (Real.cos (nf * x)) ^ 2 +
        (-nf ^ 2 * Real.cos (nf * y) - 2 * nf ^ 2 * Real.sin (nf * (x + y))) ^ 2
    have hrew : (fun z : ℝ => (-nf ^ 2 * Real.cos (nf * z)) ^ 2 + (-nf ^ 2 * Real.cos (nf * x)) ^ 2 +
          (-nf ^ 2 * Real.cos (nf * y) - 2 * nf ^ 2 * Real.sin (nf * (x + y))) ^ 2) =
        fun z => nf ^ 4 * (Real.cos (nf * z)) ^ 2 + Cxy := by
      ext z; dsimp only [Cxy]; ring
    have hiz : IntervalIntegrable (fun z : ℝ => nf ^ 4 * (Real.cos (nf * z)) ^ 2)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (by continuity : Continuous _).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_add hiz intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hint_cos_sq_zero, intervalIntegral.integral_const]
    simp [smul_eq_mul, Cxy]
  have hy_eval : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..(2 * Real.pi),
        (nf ^ 4 * Real.pi +
          (2 * Real.pi) * (nf ^ 4 * (Real.cos (nf * x)) ^ 2 +
            (-nf ^ 2 * Real.cos (nf * y) - 2 * nf ^ 2 * Real.sin (nf * (x + y))) ^ 2))) =
      (2 * Real.pi) * (nf ^ 4 * Real.pi + (2 * Real.pi) * (nf ^ 4 * (Real.cos (nf * x)) ^ 2)) +
        (2 * Real.pi) * (5 * nf ^ 4 * Real.pi + 4 * nf ^ 4 * Real.pi * Real.sin (nf * x)) := by
    intro x
    have hcs : (∫ y in (0 : ℝ)..(2 * Real.pi), Real.cos (nf * y) * Real.sin (nf * (x + y))) =
        Real.pi * Real.sin (nf * x) := by
      have hrew : (fun y : ℝ => Real.cos (nf * y) * Real.sin (nf * (x + y))) =
          fun y => (1 / 2 : ℝ) * Real.sin (nf * x) +
            (1 / 2 : ℝ) * Real.sin (((2 * n : ℕ) : ℝ) * y + nf * x) := by
        ext y
        have h1 : ((2 * n : ℕ) : ℝ) * y + nf * x = (nf * x + nf * y) + nf * y := by
          dsimp only [nf]; push_cast; ring
        have hpy := Real.sin_sq_add_cos_sq (nf * y)
        rw [h1, show nf * (x + y) = nf * x + nf * y by ring]
        simp only [Real.sin_add, Real.cos_add]
        linear_combination (1 / 2 : ℝ) * Real.sin (nf * x) * hpy
      have hi : IntervalIntegrable (fun y : ℝ => (1 / 2 : ℝ) * Real.sin (((2 * n : ℕ) : ℝ) * y + nf * x))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const)).const_mul _).intervalIntegrable _ _
      rw [hrew, intervalIntegral.integral_add intervalIntegrable_const hi,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        trig_integral_sin_shift (2 * n) (nf * x) (by omega)]
      simp [smul_eq_mul]
      ring
    have hcy : Continuous (fun y : ℝ => Real.cos (nf * y)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hsxy : Continuous (fun y : ℝ => Real.sin (nf * (x + y))) :=
      Real.continuous_sin.comp (continuous_const.mul (continuous_const.add continuous_id))
    have hsyx : Continuous (fun y : ℝ => Real.sin (nf * y + nf * x)) :=
      Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const)
    have hsq_int : (∫ y in (0 : ℝ)..(2 * Real.pi),
          (-nf ^ 2 * Real.cos (nf * y) - 2 * nf ^ 2 * Real.sin (nf * (x + y))) ^ 2) =
        5 * nf ^ 4 * Real.pi + 4 * nf ^ 4 * Real.pi * Real.sin (nf * x) := by
      have hrew : (fun y : ℝ => (-nf ^ 2 * Real.cos (nf * y) - 2 * nf ^ 2 * Real.sin (nf * (x + y))) ^ 2) =
          fun y => nf ^ 4 * (Real.cos (nf * y)) ^ 2 +
            4 * nf ^ 4 * (Real.sin (nf * y + nf * x)) ^ 2 +
            4 * nf ^ 4 * (Real.cos (nf * y) * Real.sin (nf * (x + y))) := by
        ext y
        rw [show nf * y + nf * x = nf * (x + y) by ring]
        ring
      have hi1 : IntervalIntegrable (fun y => nf ^ 4 * (Real.cos (nf * y)) ^ 2)
          MeasureTheory.volume 0 (2 * Real.pi) :=
        ((hcy.pow 2).const_mul _).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun y => 4 * nf ^ 4 * (Real.sin (nf * y + nf * x)) ^ 2)
          MeasureTheory.volume 0 (2 * Real.pi) :=
        ((hsyx.pow 2).const_mul _).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun y => 4 * nf ^ 4 * (Real.cos (nf * y) * Real.sin (nf * (x + y))))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        ((hcy.mul hsxy).const_mul _).intervalIntegrable _ _
      rw [hrew, intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hint_cos_sq_zero,
        trig_integral_sin_sq_shift n (nf * x) hn, hcs]
      ring
    have hrew_outer : (fun y : ℝ => nf ^ 4 * Real.pi +
          (2 * Real.pi) * (nf ^ 4 * (Real.cos (nf * x)) ^ 2 +
            (-nf ^ 2 * Real.cos (nf * y) - 2 * nf ^ 2 * Real.sin (nf * (x + y))) ^ 2)) =
        fun y => (nf ^ 4 * Real.pi + (2 * Real.pi) * (nf ^ 4 * (Real.cos (nf * x)) ^ 2)) +
          (2 * Real.pi) * (-nf ^ 2 * Real.cos (nf * y) - 2 * nf ^ 2 * Real.sin (nf * (x + y))) ^ 2 := by
      ext y; ring
    have hi_sq : IntervalIntegrable (fun y => (2 * Real.pi) *
          (-nf ^ 2 * Real.cos (nf * y) - 2 * nf ^ 2 * Real.sin (nf * (x + y))) ^ 2)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      ((((hcy.const_mul (-nf ^ 2)).sub (hsxy.const_mul (2 * nf ^ 2))).pow 2).const_mul _).intervalIntegrable _ _
    rw [hrew_outer, intervalIntegral.integral_add intervalIntegrable_const hi_sq,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hsq_int]
    simp [smul_eq_mul]
  have houter :
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..(2 * Real.pi),
        ((-nf ^ 2 * Real.cos (nf * z)) ^ 2 + (-nf ^ 2 * Real.cos (nf * x)) ^ 2 +
          (-nf ^ 2 * Real.cos (nf * y) - 2 * nf ^ 2 * Real.sin (nf * (x + y))) ^ 2)) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        ((2 * Real.pi) * (nf ^ 4 * Real.pi + (2 * Real.pi) * (nf ^ 4 * (Real.cos (nf * x)) ^ 2)) +
          (2 * Real.pi) * (5 * nf ^ 4 * Real.pi + 4 * nf ^ 4 * Real.pi * Real.sin (nf * x))) :=
    intervalIntegral.integral_congr fun x _ => by
      have hy_step : (∫ y in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..(2 * Real.pi),
          ((-nf ^ 2 * Real.cos (nf * z)) ^ 2 + (-nf ^ 2 * Real.cos (nf * x)) ^ 2 +
            (-nf ^ 2 * Real.cos (nf * y) - 2 * nf ^ 2 * Real.sin (nf * (x + y))) ^ 2)) =
          ∫ y in (0 : ℝ)..(2 * Real.pi),
            (nf ^ 4 * Real.pi +
              (2 * Real.pi) * (nf ^ 4 * (Real.cos (nf * x)) ^ 2 +
                (-nf ^ 2 * Real.cos (nf * y) - 2 * nf ^ 2 * Real.sin (nf * (x + y))) ^ 2)) :=
        intervalIntegral.integral_congr fun y _ => hz_eval x y
      exact hy_step.trans (hy_eval x)
  rw [houter]
  have hrew_x : (fun x : ℝ =>
      (2 * Real.pi) * (nf ^ 4 * Real.pi + (2 * Real.pi) * (nf ^ 4 * (Real.cos (nf * x)) ^ 2)) +
        (2 * Real.pi) * (5 * nf ^ 4 * Real.pi + 4 * nf ^ 4 * Real.pi * Real.sin (nf * x))) =
      fun x => (12 * Real.pi ^ 2 * nf ^ 4) +
        (4 * Real.pi ^ 2 * nf ^ 4) * (Real.cos (nf * x)) ^ 2 +
        (8 * Real.pi ^ 2 * nf ^ 4) * Real.sin (nf * x) := by
    ext x; ring
  have hixc : IntervalIntegrable (fun _ : ℝ => 12 * Real.pi ^ 2 * nf ^ 4)
      MeasureTheory.volume 0 (2 * Real.pi) := intervalIntegrable_const
  have hix2 : IntervalIntegrable (fun x => (4 * Real.pi ^ 2 * nf ^ 4) * (Real.cos (nf * x)) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (by continuity : Continuous _).intervalIntegrable _ _
  have hixs : IntervalIntegrable (fun x => (8 * Real.pi ^ 2 * nf ^ 4) * Real.sin (nf * x))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (by continuity : Continuous _).intervalIntegrable _ _
  rw [hrew_x, intervalIntegral.integral_add (hixc.add hix2) hixs,
    intervalIntegral.integral_add hixc hix2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hint_cos_sq_zero, hint_sin_zero]
  simp only [smul_eq_mul, sub_zero, mul_zero, add_zero]
  have hpi_ne : (2 * Real.pi) ^ 3 ≠ 0 := pow_ne_zero 3 h2pi_pos.ne'
  field_simp [hpi_ne]
  ring

private lemma triad_nonlinear_integral (n : ℕ) (hn : 1 ≤ n) :
    let nf : ℝ := (n : ℝ)
    let h1 : ℝ → ℝ → ℝ → ℝ := fun _ _ z => Real.cos (nf * z)
    let h2 : ℝ → ℝ → ℝ → ℝ := fun x _ _ => Real.cos (nf * x)
    let h3 : ℝ → ℝ → ℝ → ℝ := fun x y _ => Real.cos (nf * y) + Real.sin (nf * (x + y))
    (1 / (2 * Real.pi) ^ 3) *
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..(2 * Real.pi),
        ((nf ^ 2 * Real.cos (nf * z)) * (-(nf * Real.sin (nf * z)) * h3 x y z) +
         (nf ^ 2 * Real.cos (nf * x)) * (-(nf * Real.sin (nf * x)) * h1 x y z) +
         (nf ^ 2 * Real.cos (nf * y) + 2 * nf ^ 2 * Real.sin (nf * (x + y))) *
           (h1 x y z * (nf * Real.cos (nf * (x + y))) +
            h2 x y z * (-nf * Real.sin (nf * y) + nf * Real.cos (nf * (x + y)))))) =
      -(1 / 4 : ℝ) * nf ^ 3 := by
  intro nf h1 h2 h3
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hint_cos_zero : (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (nf * t)) = 0 := by
    simpa [nf] using trig_integral_cos_shift n 0 hn
  have hint_cos_sq_zero : (∫ t in (0 : ℝ)..(2 * Real.pi), (Real.cos (nf * t)) ^ 2) = Real.pi := by
    simpa [nf] using trig_integral_cos_sq_shift n 0 hn
  have hint_sincos_zero : (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos (nf * t) * Real.sin (nf * t)) = 0 := by
    have := trig_integral_sin_cos_same n 0 hn
    simpa [nf, mul_comm] using this
  have hz_eval : ∀ x y : ℝ,
      (∫ z in (0 : ℝ)..(2 * Real.pi),
        ((nf ^ 2 * Real.cos (nf * z)) * (-(nf * Real.sin (nf * z)) * h3 x y z) +
         (nf ^ 2 * Real.cos (nf * x)) * (-(nf * Real.sin (nf * x)) * h1 x y z) +
         (nf ^ 2 * Real.cos (nf * y) + 2 * nf ^ 2 * Real.sin (nf * (x + y))) *
           (h1 x y z * (nf * Real.cos (nf * (x + y))) +
            h2 x y z * (-nf * Real.sin (nf * y) + nf * Real.cos (nf * (x + y)))))) =
      (2 * Real.pi) * ((nf ^ 2 * Real.cos (nf * y) + 2 * nf ^ 2 * Real.sin (nf * (x + y))) *
        (Real.cos (nf * x) * (-nf * Real.sin (nf * y) + nf * Real.cos (nf * (x + y))))) := by
    intro x y
    set Axy : ℝ := -(nf ^ 3) * (Real.cos (nf * y) + Real.sin (nf * (x + y)))
    set Bxy : ℝ := -(nf ^ 3) * Real.cos (nf * x) * Real.sin (nf * x) +
        (nf ^ 2 * Real.cos (nf * y) + 2 * nf ^ 2 * Real.sin (nf * (x + y))) *
          (nf * Real.cos (nf * (x + y)))
    set Cxy : ℝ := (nf ^ 2 * Real.cos (nf * y) + 2 * nf ^ 2 * Real.sin (nf * (x + y))) *
        (Real.cos (nf * x) * (-nf * Real.sin (nf * y) + nf * Real.cos (nf * (x + y))))
    have hrew : (fun z : ℝ =>
          (nf ^ 2 * Real.cos (nf * z)) * (-(nf * Real.sin (nf * z)) * h3 x y z) +
          (nf ^ 2 * Real.cos (nf * x)) * (-(nf * Real.sin (nf * x)) * h1 x y z) +
          (nf ^ 2 * Real.cos (nf * y) + 2 * nf ^ 2 * Real.sin (nf * (x + y))) *
            (h1 x y z * (nf * Real.cos (nf * (x + y))) +
             h2 x y z * (-nf * Real.sin (nf * y) + nf * Real.cos (nf * (x + y))))) =
        fun z => Axy * (Real.cos (nf * z) * Real.sin (nf * z)) +
          Bxy * Real.cos (nf * z) + Cxy := by
      ext z; dsimp only [Axy, Bxy, Cxy, h1, h2, h3]; ring
    have hi1 : IntervalIntegrable (fun z => Axy * (Real.cos (nf * z) * Real.sin (nf * z)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (by continuity : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun z => Bxy * Real.cos (nf * z))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (by continuity : Continuous _).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_add (hi1.add hi2) intervalIntegrable_const,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hint_sincos_zero, hint_cos_zero, intervalIntegral.integral_const]
    simp [smul_eq_mul, Cxy]
  have hy_eval : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..(2 * Real.pi),
        (2 * Real.pi) * ((nf ^ 2 * Real.cos (nf * y) + 2 * nf ^ 2 * Real.sin (nf * (x + y))) *
          (Real.cos (nf * x) * (-nf * Real.sin (nf * y) + nf * Real.cos (nf * (x + y)))))) =
      (2 * Real.pi) * (-(nf ^ 3 * Real.pi) * (Real.cos (nf * x)) ^ 2) := by
    intro x
    have hy_cc : (∫ y in (0 : ℝ)..(2 * Real.pi), Real.cos (nf * y) * Real.cos (nf * (x + y))) =
        Real.pi * Real.cos (nf * x) := by
      have hrew : (fun y : ℝ => Real.cos (nf * y) * Real.cos (nf * (x + y))) =
          fun y => (1 / 2 : ℝ) * Real.cos (nf * x) +
            (1 / 2 : ℝ) * Real.cos (((2 * n : ℕ) : ℝ) * y + nf * x) := by
        ext y
        have h1 : ((2 * n : ℕ) : ℝ) * y + nf * x = (nf * x + nf * y) + nf * y := by
          dsimp only [nf]; push_cast; ring
        have hpy := Real.sin_sq_add_cos_sq (nf * y)
        rw [h1, show nf * (x + y) = nf * x + nf * y by ring]
        simp only [Real.cos_add, Real.sin_add]
        linear_combination (1 / 2 : ℝ) * Real.cos (nf * x) * hpy
      have hi : IntervalIntegrable (fun y : ℝ => (1 / 2 : ℝ) * Real.cos (((2 * n : ℕ) : ℝ) * y + nf * x))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).const_mul _).intervalIntegrable _ _
      rw [hrew, intervalIntegral.integral_add intervalIntegrable_const hi,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        trig_integral_cos_shift (2 * n) (nf * x) (by omega)]
      simp [smul_eq_mul]; ring
    have hy_ss : (∫ y in (0 : ℝ)..(2 * Real.pi), Real.sin (nf * y) * Real.sin (nf * (x + y))) =
        Real.pi * Real.cos (nf * x) := by
      have hrew : (fun y : ℝ => Real.sin (nf * y) * Real.sin (nf * (x + y))) =
          fun y => (1 / 2 : ℝ) * Real.cos (nf * x) -
            (1 / 2 : ℝ) * Real.cos (((2 * n : ℕ) : ℝ) * y + nf * x) := by
        ext y
        have h1 : ((2 * n : ℕ) : ℝ) * y + nf * x = (nf * x + nf * y) + nf * y := by
          dsimp only [nf]; push_cast; ring
        have hpy := Real.sin_sq_add_cos_sq (nf * y)
        rw [h1, show nf * (x + y) = nf * x + nf * y by ring]
        simp only [Real.cos_add, Real.sin_add]
        linear_combination (1 / 2 : ℝ) * Real.cos (nf * x) * hpy
      have hi : IntervalIntegrable (fun y : ℝ => (1 / 2 : ℝ) * Real.cos (((2 * n : ℕ) : ℝ) * y + nf * x))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).const_mul _).intervalIntegrable _ _
      rw [hrew, intervalIntegral.integral_sub intervalIntegrable_const hi,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        trig_integral_cos_shift (2 * n) (nf * x) (by omega)]
      simp [smul_eq_mul]; ring
    have hy_sc2 : (∫ y in (0 : ℝ)..(2 * Real.pi), Real.sin (nf * (x + y)) * Real.cos (nf * (x + y))) = 0 := by
      have hrew : (fun y : ℝ => Real.sin (nf * (x + y)) * Real.cos (nf * (x + y))) =
          fun y => Real.sin (nf * y + nf * x) * Real.cos (nf * y + nf * x) := by
        ext y; rw [show nf * y + nf * x = nf * (x + y) by ring]
      rw [hrew]
      exact trig_integral_sin_cos_same n (nf * x) hn
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hrew_y : (fun y : ℝ => (nf ^ 2 * Real.cos (nf * y) + 2 * nf ^ 2 * Real.sin (nf * (x + y))) *
          (Real.cos (nf * x) * (-nf * Real.sin (nf * y) + nf * Real.cos (nf * (x + y))))) =
        fun y =>
          (-(nf ^ 3 * Real.cos (nf * x))) * (Real.cos (nf * y) * Real.sin (nf * y)) +
          (nf ^ 3 * Real.cos (nf * x)) * (Real.cos (nf * y) * Real.cos (nf * (x + y))) +
          (-(2 * nf ^ 3 * Real.cos (nf * x))) * (Real.sin (nf * y) * Real.sin (nf * (x + y))) +
          (2 * nf ^ 3 * Real.cos (nf * x)) * (Real.sin (nf * (x + y)) * Real.cos (nf * (x + y))) := by
      ext y; ring
    have hcy : Continuous (fun y : ℝ => Real.cos (nf * y)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hsy : Continuous (fun y : ℝ => Real.sin (nf * y)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    have hcxy : Continuous (fun y : ℝ => Real.cos (nf * (x + y))) :=
      Real.continuous_cos.comp (continuous_const.mul (continuous_const.add continuous_id))
    have hsxy : Continuous (fun y : ℝ => Real.sin (nf * (x + y))) :=
      Real.continuous_sin.comp (continuous_const.mul (continuous_const.add continuous_id))
    have hj1 : IntervalIntegrable (fun y => (-(nf ^ 3 * Real.cos (nf * x))) *
          (Real.cos (nf * y) * Real.sin (nf * y))) MeasureTheory.volume 0 (2 * Real.pi) :=
      ((hcy.mul hsy).const_mul _).intervalIntegrable _ _
    have hj2 : IntervalIntegrable (fun y => (nf ^ 3 * Real.cos (nf * x)) *
          (Real.cos (nf * y) * Real.cos (nf * (x + y)))) MeasureTheory.volume 0 (2 * Real.pi) :=
      ((hcy.mul hcxy).const_mul _).intervalIntegrable _ _
    have hj3 : IntervalIntegrable (fun y => (-(2 * nf ^ 3 * Real.cos (nf * x))) *
          (Real.sin (nf * y) * Real.sin (nf * (x + y)))) MeasureTheory.volume 0 (2 * Real.pi) :=
      ((hsy.mul hsxy).const_mul _).intervalIntegrable _ _
    have hj4 : IntervalIntegrable (fun y => (2 * nf ^ 3 * Real.cos (nf * x)) *
          (Real.sin (nf * (x + y)) * Real.cos (nf * (x + y)))) MeasureTheory.volume 0 (2 * Real.pi) :=
      ((hsxy.mul hcxy).const_mul _).intervalIntegrable _ _
    rw [hrew_y, intervalIntegral.integral_add ((hj1.add hj2).add hj3) hj4,
      intervalIntegral.integral_add (hj1.add hj2) hj3,
      intervalIntegral.integral_add hj1 hj2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hint_sincos_zero, hy_cc, hy_ss, hy_sc2]
    ring
  have houter :
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..(2 * Real.pi),
        ((nf ^ 2 * Real.cos (nf * z)) * (-(nf * Real.sin (nf * z)) * h3 x y z) +
         (nf ^ 2 * Real.cos (nf * x)) * (-(nf * Real.sin (nf * x)) * h1 x y z) +
         (nf ^ 2 * Real.cos (nf * y) + 2 * nf ^ 2 * Real.sin (nf * (x + y))) *
           (h1 x y z * (nf * Real.cos (nf * (x + y))) +
            h2 x y z * (-nf * Real.sin (nf * y) + nf * Real.cos (nf * (x + y)))))) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        (2 * Real.pi) * (-(nf ^ 3 * Real.pi) * (Real.cos (nf * x)) ^ 2) :=
    intervalIntegral.integral_congr fun x _ => by
      have hy_step : (∫ y in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..(2 * Real.pi),
          ((nf ^ 2 * Real.cos (nf * z)) * (-(nf * Real.sin (nf * z)) * h3 x y z) +
           (nf ^ 2 * Real.cos (nf * x)) * (-(nf * Real.sin (nf * x)) * h1 x y z) +
           (nf ^ 2 * Real.cos (nf * y) + 2 * nf ^ 2 * Real.sin (nf * (x + y))) *
             (h1 x y z * (nf * Real.cos (nf * (x + y))) +
              h2 x y z * (-nf * Real.sin (nf * y) + nf * Real.cos (nf * (x + y)))))) =
          ∫ y in (0 : ℝ)..(2 * Real.pi),
            (2 * Real.pi) * ((nf ^ 2 * Real.cos (nf * y) + 2 * nf ^ 2 * Real.sin (nf * (x + y))) *
              (Real.cos (nf * x) * (-nf * Real.sin (nf * y) + nf * Real.cos (nf * (x + y))))) :=
        intervalIntegral.integral_congr fun y _ => hz_eval x y
      exact hy_step.trans (hy_eval x)
  rw [houter]
  have hrew_x : (fun x : ℝ => (2 * Real.pi) * (-(nf ^ 3 * Real.pi) * (Real.cos (nf * x)) ^ 2)) =
      fun x => (-(2 * Real.pi ^ 2 * nf ^ 3)) * (Real.cos (nf * x)) ^ 2 := by
    ext x; ring
  rw [hrew_x, intervalIntegral.integral_const_mul, hint_cos_sq_zero]
  have hpi_ne : (2 * Real.pi) ^ 3 ≠ 0 := pow_ne_zero 3 h2pi_pos.ne'
  field_simp [hpi_ne]
  ring

/-- **Refutation H3-CE (Genuinely 3D High-Frequency Solenoidal Triad Refutation):**
On `(ℝ / 2πℤ)^3` with normalized volume `(2π)^{-3} ∫_{[0,2π]^3}`, define for `n ≥ 1`:
`h_n(x, y, z) = (cos(n z), cos(n x), cos(n y) + sin(n (x + y)))`.
1. Pointwise incompressibility (`HasDerivAt`): `∂_x h_1 = ∂_y h_2 = ∂_z h_3 = 0` everywhere;
2. Exact 3D iterated `intervalIntegral` evaluations of the explicit `Δ h_n` and `(h_n · ∇) h_n`
   expressions:
   - `(2π)^{-3} ∫_{[0,2π]^3} ‖Δ h_n‖^2 = (7 / 2) * n^4`,
   - `(2π)^{-3} ∫_{[0,2π]^3} ⟨-Δ h_n, (h_n · ∇) h_n⟩ = -(1 / 4) * n^3`;
3. For `w = a * h_n` (`a > 0`, `ν > 0`), the resulting `H^1` rate formula
   `2 * (-ν * a^2 * (7/2) * n^4 - a^3 * (-(1/4) * n^3)) = (1/2) * a^2 * n^3 * (a - 14 * ν * n)`
   is strictly positive for every `a > 14 * ν * n`. -/
theorem high_freq_3d_solenoidal_triad_refutation (n : ℕ) (hn : 1 ≤ n) :
    let nf : ℝ := (n : ℝ)
    let h1 : ℝ → ℝ → ℝ → ℝ := fun _ _ z => Real.cos (nf * z)
    let h2 : ℝ → ℝ → ℝ → ℝ := fun x _ _ => Real.cos (nf * x)
    let h3 : ℝ → ℝ → ℝ → ℝ := fun x y _ => Real.cos (nf * y) + Real.sin (nf * (x + y))
    -- 1) Pointwise div(h_n) = 0 via HasDerivAt:
    (∀ x y z : ℝ,
      HasDerivAt (fun x' => h1 x' y z) 0 x ∧
      HasDerivAt (fun y' => h2 x y' z) 0 y ∧
      HasDerivAt (fun z' => h3 x y z') 0 z) ∧
    -- 2) Exact 3D volume-normalized ‖Δ h_n‖^2 = (7/2) n^4:
    ((1 / (2 * Real.pi) ^ 3) *
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..(2 * Real.pi),
        ((-nf ^ 2 * Real.cos (nf * z)) ^ 2 + (-nf ^ 2 * Real.cos (nf * x)) ^ 2 +
          (-nf ^ 2 * Real.cos (nf * y) - 2 * nf ^ 2 * Real.sin (nf * (x + y))) ^ 2)) =
      (7 / 2 : ℝ) * nf ^ 4) ∧
    -- 3) Exact 3D volume-normalized ⟨-Δ h_n, (h_n · ∇) h_n⟩ = -(1/4) n^3:
    ((1 / (2 * Real.pi) ^ 3) *
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..(2 * Real.pi),
        ((nf ^ 2 * Real.cos (nf * z)) * (-(nf * Real.sin (nf * z)) * h3 x y z) +
         (nf ^ 2 * Real.cos (nf * x)) * (-(nf * Real.sin (nf * x)) * h1 x y z) +
         (nf ^ 2 * Real.cos (nf * y) + 2 * nf ^ 2 * Real.sin (nf * (x + y))) *
           (h1 x y z * (nf * Real.cos (nf * (x + y))) +
            h2 x y z * (-nf * Real.sin (nf * y) + nf * Real.cos (nf * (x + y)))))) =
      -(1 / 4 : ℝ) * nf ^ 3) ∧
    -- 4) Strictly positive H^1 energy rate for all a > 14 * nu * n:
    (∀ nu a : ℝ, 0 < nu → 14 * nu * nf < a →
      0 < 2 * (-nu * a ^ 2 * ((7 / 2 : ℝ) * nf ^ 4) - a ^ 3 * (-(1 / 4 : ℝ) * nf ^ 3))) := by
  intro nf h1 h2 h3
  have hnf_pos : (0 : ℝ) < nf := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  refine ⟨fun x y z => ⟨hasDerivAt_const x _, hasDerivAt_const y _, hasDerivAt_const z _⟩,
    triad_lapSq_integral n hn, triad_nonlinear_integral n hn, ?_⟩
  intro nu a hnu ha
  have hfac : 2 * (-nu * a ^ 2 * ((7 / 2 : ℝ) * nf ^ 4) - a ^ 3 * (-(1 / 4 : ℝ) * nf ^ 3)) =
      (1 / 2 : ℝ) * a ^ 2 * nf ^ 3 * (a - 14 * nu * nf) := by ring
  rw [hfac]
  have ha_pos : 0 < a := lt_trans (by positivity) ha
  have hdiff : 0 < a - 14 * nu * nf := sub_pos.mpr ha
  positivity

/-! ## H4: Split-Bilinear `T`-Step Return Map Contraction vs. Nonnormal `O(1/G)` Ceiling & Envelope Loss -/

/-- **Positive Bridge H4a (Scalar Split-Bilinear `T`-Step Return-Map Contraction Inequalities,
Both Branches):**
Scalar algebraic contraction inequalities underlying the split-bilinear `T`-step return map
(Banach/Picard fixed-point operator setup sits upstream) for transient gain `G ≥ 1`, endpoint
decay `0 ≤ theta < mu < 1` (`d := mu - theta > 0`), and bilinear constants `beta_0 > 0, beta_T > 0`:
1. **Branch 1 (`beta_0 * d < G * beta_T`):** Setting `r = d * beta_T / (G * beta_T + beta_0 * d)^2`
   and `C = d / (G * beta_T + beta_0 * d)` gives `0 < r < C`, `G * r + beta_0 * C^2 = C`,
   `2 * beta_0 * C < 1`, and `0 < theta * r + beta_T * C^2 = mu * r < r`;
2. **Branch 2 (`G * beta_T ≤ beta_0 * d`):** For any `0 < r < 1 / (4 * beta_0 * G)`, setting
   `C = (1 - √(1 - 4 * beta_0 * G * r)) / (2 * beta_0)` gives `r < C`, `G * r + beta_0 * C^2 = C`,
   `2 * beta_0 * C < 1`, and `0 < theta * r + beta_T * C^2 ≤ mu * r < r`. -/
theorem split_bilinear_return_map_both_branches
    {G theta mu beta_0 beta_T : ℝ}
    (hG : 1 ≤ G) (hth : 0 ≤ theta) (hgap : theta < mu) (hmu : mu < 1)
    (hb0 : 0 < beta_0) (hbT : 0 < beta_T) :
    let d := mu - theta
    -- Branch 1:
    (beta_0 * d < G * beta_T →
      let denom := G * beta_T + beta_0 * d
      let r := d * beta_T / denom ^ 2
      let C := d / denom
      0 < r ∧ r < C ∧ G * r + beta_0 * C ^ 2 = C ∧ 2 * beta_0 * C < 1 ∧
      0 < theta * r + beta_T * C ^ 2 ∧ theta * r + beta_T * C ^ 2 = mu * r ∧ mu * r < r) ∧
    -- Branch 2:
    (G * beta_T ≤ beta_0 * d →
      ∀ r : ℝ, 0 < r → r < 1 / (4 * beta_0 * G) →
      let C := (1 - Real.sqrt (1 - 4 * beta_0 * G * r)) / (2 * beta_0)
      r < C ∧ G * r + beta_0 * C ^ 2 = C ∧ 2 * beta_0 * C < 1 ∧
      0 < theta * r + beta_T * C ^ 2 ∧ theta * r + beta_T * C ^ 2 ≤ mu * r ∧ mu * r < r) := by
  intro d
  have hd : 0 < d := sub_pos.mpr hgap
  have hG_pos : 0 < G := lt_of_lt_of_le zero_lt_one hG
  refine ⟨?_, ?_⟩
  · intro hbr1
    dsimp only
    set denom := G * beta_T + beta_0 * d
    have hden_pos : 0 < denom := by positivity
    set r := d * beta_T / denom ^ 2
    set C := d / denom
    have hr_pos : 0 < r := by dsimp only [r]; positivity
    have hC_pos : 0 < C := by dsimp only [C]; positivity
    have hquad : G * r + beta_0 * C ^ 2 = C := by
      dsimp only [r, C]
      field_simp [hden_pos.ne']
      dsimp only [denom]
      ring
    have hr_lt_C : r < C := by
      have h1 : r ≤ G * r := by nlinarith
      have h2 : 0 < beta_0 * C ^ 2 := by positivity
      linarith
    have hcontr : 2 * beta_0 * C < 1 := by
      dsimp only [C]
      rw [show 2 * beta_0 * (d / denom) = (2 * beta_0 * d) / denom by ring, div_lt_one hden_pos]
      dsimp only [denom]
      linarith
    have hend : theta * r + beta_T * C ^ 2 = mu * r := by
      dsimp only [r, C]
      field_simp [hden_pos.ne']
      dsimp only [d, denom]
      ring
    have hend_pos : 0 < theta * r + beta_T * C ^ 2 :=
      add_pos_of_nonneg_of_pos (mul_nonneg hth hr_pos.le) (by positivity)
    have hmu_lt : mu * r < r := by nlinarith
    exact ⟨hr_pos, hr_lt_C, hquad, hcontr, hend_pos, hend, hmu_lt⟩
  · intro hbr2 r hr_pos hr_lt
    dsimp only
    have h4bGr : 4 * beta_0 * G * r < 1 := by
      have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * beta_0 * G)).mp hr_lt
      linarith
    have hdisc_pos : 0 < 1 - 4 * beta_0 * G * r := sub_pos.mpr h4bGr
    have hsq_pos : 0 < Real.sqrt (1 - 4 * beta_0 * G * r) := Real.sqrt_pos.mpr hdisc_pos
    have hsq_lt1 : Real.sqrt (1 - 4 * beta_0 * G * r) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      have : 0 < 4 * beta_0 * G * r := by positivity
      linarith
    set C := (1 - Real.sqrt (1 - 4 * beta_0 * G * r)) / (2 * beta_0)
    have hC_pos : 0 < C := div_pos (sub_pos.mpr hsq_lt1) (by positivity)
    have hquad : G * r + beta_0 * C ^ 2 = C := by
      dsimp only [C]
      have hsq : (Real.sqrt (1 - 4 * beta_0 * G * r)) ^ 2 = 1 - 4 * beta_0 * G * r :=
        Real.sq_sqrt hdisc_pos.le
      field_simp [hb0.ne']
      have hcomm : 1 - G * r * beta_0 * 4 = 1 - 4 * beta_0 * G * r := by ring
      rw [hcomm]
      nlinarith [hsq]
    have hr_lt_C : r < C := by
      have h1 : r ≤ G * r := by nlinarith
      have h2 : 0 < beta_0 * C ^ 2 := by positivity
      linarith
    have hcontr : 2 * beta_0 * C < 1 := by
      dsimp only [C]
      rw [mul_div_cancel₀ _ (by positivity : 2 * beta_0 ≠ 0)]
      linarith
    have hC_le : beta_0 * C ^ 2 ≤ G * r := by
      have h1 : 2 * beta_0 * C ^ 2 < C := by
        have := mul_lt_mul_of_pos_right hcontr hC_pos
        linarith
      linarith
    have hend : theta * r + beta_T * C ^ 2 ≤ mu * r := by
      have h1 : beta_0 * (beta_T * C ^ 2) ≤ beta_0 * (d * r) := by
        calc beta_0 * (beta_T * C ^ 2)
            = beta_T * (beta_0 * C ^ 2) := by ring
          _ ≤ beta_T * (G * r) := mul_le_mul_of_nonneg_left hC_le hbT.le
          _ = (G * beta_T) * r := by ring
          _ ≤ (beta_0 * d) * r := mul_le_mul_of_nonneg_right hbr2 hr_pos.le
          _ = beta_0 * (d * r) := by ring
      have h2 : beta_T * C ^ 2 ≤ d * r := le_of_mul_le_mul_left h1 hb0
      dsimp only [d] at h2
      linarith
    have hend_pos : 0 < theta * r + beta_T * C ^ 2 :=
      add_pos_of_nonneg_of_pos (mul_nonneg hth hr_pos.le) (by positivity)
    have hmu_lt : mu * r < r := by nlinarith
    exact ⟨hr_lt_C, hquad, hcontr, hend_pos, hend, hmu_lt⟩

/-- **Refutations H4-CE (2D Lossless Nonnormal `O(1/G)` Equilibrium + Full Semigroup Gain
Upper/Lower Bounds & Scalar Constant-Tube Envelope Algebra):**
1. For the 2D lossless nonnormal ODE `dx/dt = -x + (m + 1/m) y - x y`, `dy/dt = -y + x^2` (`m ≥ 2`):
   - `(x_eq, y_eq) = (1/m, 1/m^2)` is an exact nonzero equilibrium (`0 < x_eq^2 + y_eq^2 ≤ 2 / m^2`);
   - The full linearized semigroup `S(t) (u0, v0) = (exp(-t) * (u0 + t * k * v0), exp(-t) * v0)`
     solves `u' = -u + k v`, `v' = -v` via `HasDerivAt` for ALL initial data `(u0, v0)`, and its
     full supremum gain `G = sup_{t ≥ 0, u0^2 + v0^2 ≤ 1} ‖S(t)(u0, v0)‖_2` satisfies BOTH
     `m / e < G` AND `G ≤ 1 + (m + 1/m) / e ≤ m`, yielding the exact full-semigroup-gain basin
     ceiling `Real.sqrt (x_eq^2 + y_eq^2) ≤ Real.sqrt 2 / G`;
2. Scalar algebraic envelope formula for Branch 1 at `G = 1, mu = 1, beta_0 = beta_T = 1 - theta`
   (`theta ∈ (0, 1/2]`): `((1 - theta)^2) / ((1 - theta) + (1 - theta)^2)^2 = 1 / (2 - theta)^2`,
   which lies strictly inside `(1 / 4, 4 / 9]`. -/
theorem nonnormal_equilibrium_ceiling_and_scalar_envelope_refutations :
    (∀ m : ℝ, 2 ≤ m →
      let k := m + 1 / m
      let x_eq := 1 / m
      let y_eq := 1 / m ^ 2
      let semigpNorm (t u0 v0 : ℝ) : ℝ :=
        Real.sqrt ((Real.exp (-t) * (u0 + t * k * v0)) ^ 2 + (Real.exp (-t) * v0) ^ 2)
      let G : ℝ := sSup { r : ℝ | ∃ t u0 v0 : ℝ, 0 ≤ t ∧ u0 ^ 2 + v0 ^ 2 ≤ 1 ∧ r = semigpNorm t u0 v0 }
      (-x_eq + k * y_eq - x_eq * y_eq = 0) ∧
      (-y_eq + x_eq ^ 2 = 0) ∧
      (0 < x_eq ^ 2 + y_eq ^ 2 ∧ x_eq ^ 2 + y_eq ^ 2 ≤ 2 / m ^ 2) ∧
      (∀ u0 v0 t : ℝ,
        HasDerivAt (fun s => Real.exp (-s) * (u0 + s * k * v0))
          (-(Real.exp (-t) * (u0 + t * k * v0)) + k * (Real.exp (-t) * v0)) t ∧
        HasDerivAt (fun s => Real.exp (-s) * v0) (-(Real.exp (-t) * v0)) t) ∧
      (m / Real.exp 1 < G ∧ G ≤ 1 + k / Real.exp 1 ∧ G ≤ m ∧
        Real.sqrt (x_eq ^ 2 + y_eq ^ 2) ≤ Real.sqrt 2 / G)) ∧
    (∀ theta : ℝ, 0 < theta → theta ≤ 1 / 2 →
      let r_tube := ((1 - theta) * (1 - theta)) / ((1 - theta) + (1 - theta) * (1 - theta)) ^ 2
      r_tube = 1 / (2 - theta) ^ 2 ∧
      (1 / 4 : ℝ) < r_tube ∧ r_tube ≤ 4 / 9) := by
  refine ⟨?_, ?_⟩
  · intro m hm
    have hm_pos : 0 < m := by linarith
    have hm_ne : m ≠ 0 := hm_pos.ne'
    dsimp only
    set k : ℝ := m + 1 / m
    have hk_pos : 0 < k := by dsimp [k]; positivity
    set semigpNorm : ℝ → ℝ → ℝ → ℝ := fun t u0 v0 =>
      Real.sqrt ((Real.exp (-t) * (u0 + t * k * v0)) ^ 2 + (Real.exp (-t) * v0) ^ 2)
    set gainSet : Set ℝ :=
      { r : ℝ | ∃ t u0 v0 : ℝ, 0 ≤ t ∧ u0 ^ 2 + v0 ^ 2 ≤ 1 ∧ r = semigpNorm t u0 v0 }
    set G : ℝ := sSup gainSet
    have hte_le : ∀ t : ℝ, 0 ≤ t → t * Real.exp (-t) ≤ 1 / Real.exp 1 := by
      intro t _
      have h1 : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-t)).le
      have h3 : Real.exp (t - 1) * Real.exp (-t) = 1 / Real.exp 1 := by
        rw [← Real.exp_add, show t - 1 + -t = -1 by ring, Real.exp_neg, one_div]
      linarith
    have hupper : ∀ r ∈ gainSet, r ≤ 1 + k / Real.exp 1 := by
      rintro r ⟨t, u0, v0, ht, huv, rfl⟩
      dsimp only [semigpNorm]
      have hexp_le1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hv_abs : |v0| ≤ 1 := by
        have hv2 : |v0| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg u0]
        nlinarith [abs_nonneg v0]
      have hu_abs : |u0| ≤ 1 := by
        have hu2 : |u0| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg v0]
        nlinarith [abs_nonneg u0]
      -- Bound `(e^{-t} u0 + t e^{-t} k v0)^2 + (e^{-t} v0)^2 <= (1 + k / e)^2`:
      have hA : (Real.exp (-t) * u0) ^ 2 + (Real.exp (-t) * v0) ^ 2 ≤ 1 := by
        have he2 : (Real.exp (-t)) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-t)]
        calc (Real.exp (-t) * u0) ^ 2 + (Real.exp (-t) * v0) ^ 2
            = (Real.exp (-t)) ^ 2 * (u0 ^ 2 + v0 ^ 2) := by ring
          _ ≤ 1 * 1 := mul_le_mul he2 huv (by positivity) (by norm_num)
          _ = 1 := one_mul 1
      have hB : |t * Real.exp (-t) * k * v0| ≤ k / Real.exp 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg ht (Real.exp_pos _).le), abs_of_pos hk_pos]
        calc t * Real.exp (-t) * k * |v0|
            ≤ t * Real.exp (-t) * k * 1 := mul_le_mul_of_nonneg_left hv_abs (by positivity)
          _ = (t * Real.exp (-t)) * k := by ring
          _ ≤ (1 / Real.exp 1) * k := mul_le_mul_of_nonneg_right (hte_le t ht) hk_pos.le
          _ = k / Real.exp 1 := by ring
      have hcross : 2 * (Real.exp (-t) * u0) * (t * Real.exp (-t) * k * v0) ≤ 2 * (k / Real.exp 1) := by
        have h1 : (Real.exp (-t) * u0) * (t * Real.exp (-t) * k * v0) ≤
            |(Real.exp (-t) * u0) * (t * Real.exp (-t) * k * v0)| := le_abs_self _
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-t))] at h1
        have heu : Real.exp (-t) * |u0| ≤ 1 := by
          calc Real.exp (-t) * |u0| ≤ 1 * 1 := mul_le_mul hexp_le1 hu_abs (abs_nonneg u0) (by norm_num)
            _ = 1 := one_mul 1
        have hprod : Real.exp (-t) * |u0| * |t * Real.exp (-t) * k * v0| ≤ 1 * (k / Real.exp 1) :=
          mul_le_mul heu hB (abs_nonneg _) (by norm_num)
        linarith
      have hsq_le : (Real.exp (-t) * (u0 + t * k * v0)) ^ 2 + (Real.exp (-t) * v0) ^ 2 ≤
          (1 + k / Real.exp 1) ^ 2 := by
        have hB2 : (t * Real.exp (-t) * k * v0) ^ 2 ≤ (k / Real.exp 1) ^ 2 := by
          rw [← sq_abs (t * Real.exp (-t) * k * v0)]
          exact pow_le_pow_left₀ (abs_nonneg _) hB 2
        have hexp_eq : (Real.exp (-t) * (u0 + t * k * v0)) ^ 2 + (Real.exp (-t) * v0) ^ 2 =
            ((Real.exp (-t) * u0) ^ 2 + (Real.exp (-t) * v0) ^ 2) +
              2 * (Real.exp (-t) * u0) * (t * Real.exp (-t) * k * v0) +
              (t * Real.exp (-t) * k * v0) ^ 2 := by ring
        linarith [show (1 + k / Real.exp 1) ^ 2 = 1 + 2 * (k / Real.exp 1) + (k / Real.exp 1) ^ 2 by ring]
      calc Real.sqrt ((Real.exp (-t) * (u0 + t * k * v0)) ^ 2 + (Real.exp (-t) * v0) ^ 2)
          ≤ Real.sqrt ((1 + k / Real.exp 1) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = 1 + k / Real.exp 1 := Real.sqrt_sq (by positivity)
    have hbdd : BddAbove gainSet := ⟨1 + k / Real.exp 1, hupper⟩
    have hmem1 : semigpNorm 1 0 1 ∈ gainSet := ⟨1, 0, 1, by norm_num, by norm_num, rfl⟩
    have hG_gt : m / Real.exp 1 < G := by
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hinv : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
      have hlt_sq : (m / Real.exp 1) ^ 2 <
          (Real.exp (-1) * (0 + 1 * k * 1)) ^ 2 + (Real.exp (-1) * 1) ^ 2 := by
        rw [hinv]
        have h1 : m / Real.exp 1 < (1 / Real.exp 1) * (0 + 1 * k * 1) := by
          dsimp [k]
          have h2 : (1 / Real.exp 1) * (0 + 1 * (m + 1 / m) * 1) = (m + 1 / m) / Real.exp 1 := by ring
          rw [h2]
          exact div_lt_div_of_pos_right (by linarith [one_div_pos.mpr hm_pos]) hexp_pos
        have hsq := sq_lt_sq' (by linarith [div_pos hm_pos hexp_pos]) h1
        have hpos2 : 0 < (1 / Real.exp 1 * 1) ^ 2 := by positivity
        linarith
      have hlt_val : m / Real.exp 1 < semigpNorm 1 0 1 := by
        dsimp only [semigpNorm]
        rw [← Real.sqrt_sq (by positivity : 0 ≤ m / Real.exp 1)]
        exact Real.sqrt_lt_sqrt (by positivity) hlt_sq
      exact lt_of_lt_of_le hlt_val (le_csSup hbdd hmem1)
    have hG_le : G ≤ 1 + k / Real.exp 1 := csSup_le ⟨_, hmem1⟩ hupper
    have hG_le_m : G ≤ m := by
      have he_gt : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hk_le : k ≤ (5 / 4 : ℝ) * m := by
        dsimp [k]
        have h1m : 1 / m ≤ m / 4 := by
          rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 4)]
          nlinarith
        linarith
      have hdiv_le : k / Real.exp 1 ≤ m / 2 := by
        calc k / Real.exp 1 ≤ ((5 / 4 : ℝ) * m) / Real.exp 1 :=
              div_le_div_of_nonneg_right hk_le (Real.exp_pos 1).le
          _ ≤ ((5 / 4 : ℝ) * m) / (5 / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) he_gt.le
          _ = m / 2 := by ring
      linarith
    have hG_pos : 0 < G := lt_trans (div_pos hm_pos (Real.exp_pos 1)) hG_gt
    have hxeq_bd : (1 / m) ^ 2 + (1 / m ^ 2) ^ 2 ≤ 2 / m ^ 2 := by
      have h1 : (1 / m ^ 2) ^ 2 ≤ 1 / m ^ 2 := by
        have hm2 : (1 : ℝ) ≤ m ^ 2 := by nlinarith
        have hpos : (0 : ℝ) < m ^ 2 := by positivity
        rw [div_pow, one_pow]
        exact one_div_le_one_div_of_le hpos (by nlinarith)
      have h2 : (1 / m) ^ 2 = 1 / m ^ 2 := by rw [div_pow, one_pow]
      have h3 : (2 : ℝ) / m ^ 2 = 1 / m ^ 2 + 1 / m ^ 2 := by ring
      linarith
    refine ⟨?_, ?_, ⟨by positivity, hxeq_bd⟩, ?_, hG_gt, hG_le, hG_le_m, ?_⟩
    · dsimp [k]; field_simp [hm_ne]; ring
    · field_simp [hm_ne]; ring
    · intro u0 v0 t
      have hv : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
      have hlin : HasDerivAt (fun s : ℝ => u0 + s * k * v0) (k * v0) t := by
        have h1 : HasDerivAt (fun s : ℝ => s * (k * v0)) (k * v0) t := by
          simpa using (hasDerivAt_id t).mul_const (k * v0)
        have h2 : HasDerivAt (fun s : ℝ => u0 + s * (k * v0)) (k * v0) t := h1.const_add u0
        have hfun : (fun s : ℝ => u0 + s * (k * v0)) = (fun s : ℝ => u0 + s * k * v0) := by
          ext s; ring
        rwa [hfun] at h2
      have hu : HasDerivAt (fun s : ℝ => Real.exp (-s) * (u0 + s * k * v0))
          (-(Real.exp (-t) * (u0 + t * k * v0)) + k * (Real.exp (-t) * v0)) t :=
        (hv.mul hlin).congr_deriv (by ring)
      have hv_mul : HasDerivAt (fun s : ℝ => Real.exp (-s) * v0) (-(Real.exp (-t) * v0)) t :=
        (hv.mul_const v0).congr_deriv (by ring)
      exact ⟨hu, hv_mul⟩
    · calc Real.sqrt ((1 / m) ^ 2 + (1 / m ^ 2) ^ 2)
          ≤ Real.sqrt (2 / m ^ 2) := Real.sqrt_le_sqrt hxeq_bd
        _ = Real.sqrt 2 / Real.sqrt (m ^ 2) := Real.sqrt_div (by norm_num) (m ^ 2)
        _ = Real.sqrt 2 / m := by rw [Real.sqrt_sq hm_pos.le]
        _ ≤ Real.sqrt 2 / G := div_le_div_of_nonneg_left (Real.sqrt_nonneg 2) hG_pos hG_le_m
  · intro theta hth0 hth_le
    dsimp only
    have h1mt : (0 : ℝ) < 1 - theta := by linarith
    have heq : ((1 - theta) * (1 - theta)) / ((1 - theta) + (1 - theta) * (1 - theta)) ^ 2 =
        1 / (2 - theta) ^ 2 := by
      have hfac : (1 - theta) + (1 - theta) * (1 - theta) = (1 - theta) * (2 - theta) := by ring
      rw [hfac, mul_pow]
      have h2ne : (2 - theta) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
      field_simp [h1mt.ne', h2ne]
    refine ⟨heq, ?_, ?_⟩
    · rw [heq, one_div_lt_one_div (by norm_num) (sq_pos_of_pos (by linarith))]
      nlinarith
    · rw [heq, show (4 / 9 : ℝ) = 1 / (3 / 2 : ℝ) ^ 2 by norm_num,
        one_div_le_one_div (sq_pos_of_pos (by linarith)) (by norm_num)]
      nlinarith

end EquivariantGramSchurAndNonQuadraticBasin
end Navier
