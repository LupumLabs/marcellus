import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Competing-Hypotheses Formalization for Exact CRT-NTT Residual Certification,
# Space-Group Symmetry Reduction, and Paired-Frequency Global Continuation (Lean 4)

Formalizes six sharp competing hypotheses and explicit counterexamples governing
fast exact periodic Navier-Stokes residual certification, flat-torus affine space-group
reductions, and real-data Wiener / enstrophy global continuation handoff on
`T_1^3 = (R / Z)^3`. All theorems use only Lean's standard three axioms (`propext`,
`Classical.choice`, `Quot.sound`).

1. **H1 (Full-Output NTT Padding `L > 4 N`, Hermitian Gaussian Embedding, & Centered CRT):**
   - Refutation 1a (`aliasing_at_L_eq_4N_every_prime`): at `L = 4 N` (`N >= 1`), the nonzero
     real solenoidal Hermitian witness supported at `(+- 2 N, 0, 0)` aliases identically to
     zero modulo `X^L - 1` over `ZMod p` for *every* prime `p`.
   - Refutation 1b (`aliasing_at_L_eq_3N_plus_1_every_prime`): at `L = 3 N + 1` (`N >= 2`),
     the explicit 4-mode real solenoidal witness supported at four pairwise-distinct
     frequencies `(+- 2 N, 0, 0)` and `(+- (N + 1), 0, 0)` aliases identically to zero modulo
     `X^L - 1` over `ZMod p` for *every* prime `p`, proving standard `L > 3 N` de-aliasing
     fails for full-output witnesses (at `N = 1`, Refutation 1a at `L = 4 N = 4` already
     covers `3 N + 1 = 4`).
   - Refutation 1c (`unchecked_gaussian_embedding_nontrivial_kernel`): for any prime `p`
     admitting `iota^2 = -1`, the nonzero integer pair `(-iota, 1)` maps to `0` in `ZMod p`
     without Hermitian extraction.
   - Refutation 1d (`non_solenoidal_divergence_form_factor_two_defect`): on the 1D scalar
     longitudinal witness `v(t) = sin t` over `R`, `d/dt (v^2) = 2 v v'` differs from `v v'`
     by 100% (`2 v v' - v v' = v v' != 0` at `t = pi / 4`), demonstrating the factor-2
     defect of divergence-form advection without `div v = 0`.
   - Positive bridges (`full_output_support_injective_mod_L`,
     `intra_prime_hermitian_extraction_exact`, `centered_crt_uniqueness`):
     for `L > 4 N`, distinct frequencies in `[-2 N, 2 N]` remain distinct modulo `L`;
     for odd prime `p` with `iota^2 = -1`, `S_k = a + iota b` and `S_{-k} = a - iota b`
     uniquely recover `(a, b)` modulo `p`; and for `P > 2 H`, two integers in `[-H, H]`
     agreeing modulo `P` are strictly equal in `Int`.

2. **H2 (Curl Projection Orthogonality vs. Zero-Mode Blindness & Pressure-Rounding Cliff):**
   - Refutation 2a (`curl_annihilates_zero_mode`): any spatially constant residual `A_0 != 0`
     has zero curl `0 x A_0 = 0` yet positive `L^2` norm `|A_0|^2 > 0`.
   - Refutation 2b (`pressure_rounding_b52_half_ulp_witness_exceeds_target_at_n64`): worst-case
     `H^3` modal rounding lower bound for independently specified modal pressure coefficients
     `p_k = 1 / 2^53` on the 3D cube `|k|_infty <= 128` at `B_q = 52`: for EVERY integer grid
     assignment `n(k)`, the exact weighted 3D modal sum
     `sum_{k in [-128, 128]^3} (2 pi)^6 |k|^6 |1 / 2^53 - n(k) / 2^52|^2`
     exceeds `(3 * 10^(-4))^2 >> (10^(-10))^2` (proving `sum_{[-128, 128]^3} |k|^6 = 141431007745472420736`
     directly via exact 1D power sums in Lean; note that realizable incompressible Navier-Stokes
     pressure from a cutoff-`64` velocity vanishes at extreme corners such as `(128, 128, 128)`).
   - Positive bridges (`complex_curl_norm_sq_eq_leray_projection`,
     `upward_reciprocal_inflation_bound`):
     exact complex identity `|k x A|^2 = |k|^2 |A|^2 - |k . A|^2 = |k|^2 |P_k A|^2`, and
     for integer `K >= 1`, `2^J <= K * b_K < 2^J + K` implies
     `1 / K <= b_K / 2^J < (1 + K / 2^J) / K`.

3. **H3 (Exact Scalar Aggregation & `U512 -> I256` Positive-Basis Shift-Order Trap):**
   - Refutation 3a (`modewise_sup_loses_factor_two`): `r_1(z) = z`, `r_2(z) = 1 - z` satisfy
     `r_1(z)^2 + r_2(z)^2 <= 1` on `[0, 1]`, while `sup r_1^2 + sup r_2^2 = 2`.
   - Refutation 3b (`u512_pre_shift_s0_overflow_of_large_numerator`): conditional on any
     unweighted `s = 0` numerator `N_num >= 2^460`, forming the joint unshifted product
     `(N_num * 2^40) * c_0` (with `J = 40` upward reciprocals and the 22-bit dyadic ceiling
     `c_0 = ceil((2 pi)^2 * 2^16) = 2587258`) exceeds `2^512`, proving shift compression is
     required before assembling that joint product (in particular, before multiplying by `c_0`
     whenever `2^40` scaling is applied first).
   - Positive bridge (`positive_basis_ceil_shift_sandwich`): for `q >= 0` and integer
     coefficients `beta_j` with `tilde_beta_j = ceil(beta_j / 2^q)`, on every `z in [0, 1]`
     we have `P(z) <= 2^q * sum_j tilde_beta_j * z^j (1 - z)^(d - j) <= P(z) + 2^q`.

4. **H4 (Space-Group Constructive Interference & Advection-Support Pruning Trap):**
   - Refutation 4a (`tg_constructive_interference_refutes_sqrt_group_scaling`): evaluates
     `u_TG(1/4, 0, 0)` directly (`|u_TG|^2 = 1`) and proves `1 / (6 pi^2) > 0.084094 / 8`
     (using `r_2(u_TG) = 6 pi^2`, derived from the 8-mode expansion in the Rust companion).
   - Refutation 4b (`kp_sharper_pointwise_witness_at_sixth`): evaluates `u_KP(0, 1/6, 1/6)`
     directly (`|u_KP|^2 = 27 / 8`) and proves `(27/8) / (1452 pi^4) > (4 / (99 pi^2))^2`
     (using `r_2(u_KP)^2 = 1452 pi^4`, derived from the 24-mode expansion in the Rust companion).
   - Refutation 4c (`tg_advection_exits_solenoidal_velocity_support`): on the canonical TG
     field, the exact raw advection `(u_TG . nabla) u_TG` has nonzero pure-gradient axis
     components at `(+- 2, 0, 0)` and `(0, +- 2, 0)` outside the TG solenoidal velocity support.
   - Positive bridge (`reynolds_average_full_space_equivalence`): for any finite group `G`
     acting by linear isometries on a real inner-product space, every `G`-invariant vector
     `u` satisfies exact Reynolds-average orthogonality (`<u, phi> = 0` for all `G`-invariant
     `phi` implies `<u, phi> = 0` for all `phi`).

5. **H5 (Derivative-Free Paired-Frequency Wiener Sharpness `2 / (3 sqrt 3)` & Non-Universal Basin Ordering):**
   - Refutation 5a (`unsymmetrized_wiener_refutes_sqrt_two_thirds`): on the orthogonal
     solenoidal pair `p = (1, 0, 0), q = (0, n, 0), a = e_2, b = e_3`, computes the exact
     unsymmetrized Lei-Lin `|p + q|^{-1}` Leray-projected ratio
     `|P_{p+q}((a . q) b)| / (|p + q| |a| |b|) = n / sqrt(n^2 + 1)` and proves it exceeds
     `sqrt(2 / 3)` for every `n >= 2` (distinct from the symmetrized `|p| |q| / |p + q|^3`
     quotient bounded in `paired_frequency_orthogonal_projected_bound`).
   - Refutation 5b (`cyclic_shear_scalar_threshold_refutation`): scalar threshold
     inequality proving `C_2 * 2 pi * sqrt(3/2) < 1 / (pi * sqrt(3))` comparing the `H^1`
     threshold against the orthogonal-pair Wiener threshold on the 3-component cyclic shear
     (any full-basin conclusion remains conditional on a general-angle Hermitian-paired estimate).
   - Positive bridges (`paired_frequency_sos_identities`, `paired_frequency_rho_peak_bound`,
     `paired_frequency_cubic_sos_bound`, `paired_frequency_orthogonal_projected_bound`,
     `paired_frequency_lattice_equality_witness`, `symmetrized_complex_multiplier_half`):
     exact derivative-free SOS polynomial identities, peak bound `27 r^2 <= 4 (1 + r^2)^3`,
     cubic bound `(1 - x)(1 + 2 x)^2 <= 2`, the general orthogonal-triad Leray-projected
     bound `27 |p|^2 |q|^2 |P_{p+q}((a . q) b + (b . p) a)|^2 <= 4 |p+q|^6 |a|^2 |b|^2`,
     exact attained equality on the integer triad `p = (1, 1, 0), q = (0, 0, 1),
     a = (1, -1, 0), b = (1, 1, 0)` with nonzero projected interaction `(2, -2, 0)`, and the
     scalar `1/2` symmetrized complex-multiplier AM-GM inequality.

6. **H6 (Collocation Endpoint Superconvergence vs. Continuous-Time Residual Floor):**
   - Refutation 6a (`gauss_legendre_collocation_continuous_residual_floor`): for any `m`
     nodes `c_1, ..., c_m` and `h > 0`, the degree-`< m` collocation derivative polynomial
     `p'(h z) = h^m (z^m - prod_{i=1}^m (z - c_i))` satisfies the exact arbitrary-node
     residual identity `p'(h z) - (h z)^m = -h^m * prod_{i=1}^m (z - c_i)`, which is strictly
     nonzero at every non-node `z` (scaling as `Theta(h^m)`).
   - Refutation 6b (`gauss_legendre_two_stage_endpoint_exact_with_nonzero_residual`): for the
     2-stage Gauss-Legendre nodes `c_{1,2} = 1/2 +- 1 / (2 sqrt 3)` with initial condition
     `p(0) = 0`, the unique degree-2 collocation trajectory `p(t) = h t^2 / 2 - h^2 t / 6`
     collocates `y'(t) = t^2` at `h c_1, h c_2` and attains exact endpoint error
     `p(h) - h^3 / 3 = 0`, yet its continuous residual is `-h^2 / 6 != 0` at `z = 0, 1` and
     `+h^2 / 12 != 0` at `z = 1/2`.
-/

namespace Navier.ResidualSymmetryHandoffHypotheses

-- ============================================================================
-- H1: Full-Output NTT Padding (L > 4 N), Gaussian Embedding, & Centered CRT
-- ============================================================================

/-- Cyclic bucket folding of an integer frequency `k` modulo `L`. -/
def cyclicBucket (L : ℕ) (k : ℤ) : ZMod L := (k : ZMod L)

/-- Folded coefficient sum in cyclic bucket `b : ZMod L` for a finite complex mode list. -/
def foldedBucketSum (L : ℕ) (modes : List (ℤ × ℂ)) (b : ZMod L) : ℂ :=
  (modes.map fun m => if cyclicBucket L m.1 = b then m.2 else 0).sum

/-- Folded coefficient sum in cyclic bucket `b : ZMod L` for a finite `ZMod p` mode list. -/
def foldedBucketSumModP (p L : ℕ) (modes : List (ℤ × ZMod p)) (b : ZMod L) : ZMod p :=
  (modes.map fun m => if cyclicBucket L m.1 = b then m.2 else 0).sum

/-- Refutation 1a: At `L = 4 * N` (`N >= 1`), the explicit 2-mode Hermitian witness
`[(+2 N, +i), (-2 N, -i)]` has distinct frequencies, nonzero complex amplitudes, and exact
Hermitian conjugacy `c(-k) = conj(c(k))` before folding, yet its folded bucket sum vanishes
identically in EVERY cyclic bucket `b : ZMod (4 * N)` (both over `Complex` and over `ZMod p`
for every prime/modulus `p`). -/
theorem aliasing_at_L_eq_4N_every_prime (N : ℕ) (hN : 1 ≤ N) (p : ℕ) :
    let modesC : List (ℤ × ℂ) := [(2 * (N : ℤ), Complex.I), (-(2 * (N : ℤ)), -Complex.I)]
    let modesP : List (ℤ × ZMod p) := [(2 * (N : ℤ), 1), (-(2 * (N : ℤ)), -1)]
    (2 * (N : ℤ) ≠ -(2 * (N : ℤ))) ∧
    (Complex.I ≠ 0) ∧
    (star (Complex.I) = -Complex.I) ∧
    (∀ b : ZMod (4 * N), foldedBucketSum (4 * N) modesC b = 0) ∧
    (∀ b : ZMod (4 * N), foldedBucketSumModP p (4 * N) modesP b = 0) := by
  intro modesC modesP
  have hcol : cyclicBucket (4 * N) (2 * (N : ℤ)) = cyclicBucket (4 * N) (-(2 * (N : ℤ))) := by
    unfold cyclicBucket
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    push_cast
    ring
  refine ⟨by omega, Complex.I_ne_zero, by simp, ?_, ?_⟩
  · intro b
    simp only [foldedBucketSum, modesC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, hcol]
    split_ifs <;> ring
  · intro b
    simp only [foldedBucketSumModP, modesP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, hcol]
    split_ifs <;> ring

/-- Refutation 1b: At standard de-aliasing length `L = 3 * N + 1` (`N >= 2`), the explicit
4-mode Hermitian witness `[(+2 N, +i), (-2 N, -i), (+(N + 1), +i), (-(N + 1), -i)]` has four
pairwise-distinct frequencies in `[-2 N, 2 N]`, nonzero complex amplitudes, and exact Hermitian
conjugacy `c(-k) = conj(c(k))` before folding, yet its folded bucket sum vanishes identically in
EVERY cyclic bucket `b : ZMod (3 * N + 1)` (both over `Complex` and over `ZMod p` for every `p`)
because `2 N == -(N + 1) (mod 3 N + 1)` and `-2 N == N + 1 (mod 3 N + 1)`.
(At `N = 1`, `3 N + 1 = 4 = 4 N`, which is already witnessed by `aliasing_at_L_eq_4N_every_prime`.) -/
theorem aliasing_at_L_eq_3N_plus_1_every_prime (N : ℕ) (hN : 2 ≤ N) (p : ℕ) :
    let modesC : List (ℤ × ℂ) :=
      [(2 * (N : ℤ), Complex.I), (-(2 * (N : ℤ)), -Complex.I),
       ((N : ℤ) + 1, Complex.I), (-((N : ℤ) + 1), -Complex.I)]
    let modesP : List (ℤ × ZMod p) :=
      [(2 * (N : ℤ), 1), (-(2 * (N : ℤ)), -1), ((N : ℤ) + 1, 1), (-((N : ℤ) + 1), -1)]
    (2 * (N : ℤ) ≠ -(2 * (N : ℤ))) ∧
    (2 * (N : ℤ) ≠ (N : ℤ) + 1) ∧
    (2 * (N : ℤ) ≠ -((N : ℤ) + 1)) ∧
    (-(2 * (N : ℤ)) ≠ (N : ℤ) + 1) ∧
    (-(2 * (N : ℤ)) ≠ -((N : ℤ) + 1)) ∧
    ((N : ℤ) + 1 ≠ -((N : ℤ) + 1)) ∧
    (Complex.I ≠ 0) ∧
    (star (Complex.I) = -Complex.I) ∧
    (∀ b : ZMod (3 * N + 1), foldedBucketSum (3 * N + 1) modesC b = 0) ∧
    (∀ b : ZMod (3 * N + 1), foldedBucketSumModP p (3 * N + 1) modesP b = 0) := by
  intro modesC modesP
  have hcol1 : cyclicBucket (3 * N + 1) (2 * (N : ℤ)) =
      cyclicBucket (3 * N + 1) (-((N : ℤ) + 1)) := by
    unfold cyclicBucket
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    push_cast
    ring
  have hcol2 : cyclicBucket (3 * N + 1) (-(2 * (N : ℤ))) =
      cyclicBucket (3 * N + 1) ((N : ℤ) + 1) := by
    unfold cyclicBucket
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    refine ⟨1, ?_⟩
    push_cast
    ring
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, Complex.I_ne_zero, by simp,
    ?_, ?_⟩
  · intro b
    simp only [foldedBucketSum, modesC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, hcol1, hcol2]
    split_ifs <;> ring
  · intro b
    simp only [foldedBucketSumModP, modesP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, hcol1, hcol2]
    split_ifs <;> ring

/-- Refutation 1c: Without Hermitian extraction, a single Gaussian embedding `(a, b) |-> a + iota * b`
into `ZMod p` (where `iota^2 = -1`) has a nontrivial kernel on `ZMod p x ZMod p`: the nonzero pair
`(-iota, 1)` maps identically to `0`. -/
theorem unchecked_gaussian_embedding_nontrivial_kernel (p : ℕ) [NeZero p] (hp : 1 < p)
    (iota : ZMod p) :
    (((-iota : ZMod p), (1 : ZMod p)) ≠ (0, 0)) ∧
    ((-iota : ZMod p) + iota * (1 : ZMod p) = 0) := by
  haveI : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
  refine ⟨?_, by ring⟩
  intro h
  have h1 : (1 : ZMod p) = 0 := congrArg Prod.snd h
  exact one_ne_zero h1

/-- Refutation 1d: 1D scalar longitudinal witness `v(t) = sin t` on `R`, where
`d/dt (v^2) = 2 v v'` differs from `v v'` by 100% (`2 v v' - v v' = v v' != 0` at `t = pi / 4`),
demonstrating the factor-2 defect of divergence-form advection when `div v != 0`. -/
theorem non_solenoidal_divergence_form_factor_two_defect (x : ℝ) :
    let v : ℝ → ℝ := fun t => Real.sin t
    let dv : ℝ → ℝ := fun t => Real.cos t
    let adv : ℝ := v x * dv x
    let div_stress : ℝ := 2 * v x * dv x
    (HasDerivAt (fun t => v t * v t) div_stress x) ∧
    (div_stress - adv = adv) ∧
    (x = Real.pi / 4 → div_stress ≠ adv) := by
  intro v dv adv div_stress
  refine ⟨?_, by dsimp [div_stress, adv]; ring, ?_⟩
  · have hsin : HasDerivAt v (dv x) x := Real.hasDerivAt_sin x
    have hmul := hsin.mul hsin
    have heq : dv x * v x + v x * dv x = div_stress := by
      dsimp [div_stress, v, dv]
      ring
    rw [← heq]
    exact hmul
  · intro hx hEq
    have hadv : adv = 0 := by linarith
    dsimp [adv, v, dv] at hadv
    rw [hx, Real.sin_pi_div_four, Real.cos_pi_div_four] at hadv
    have hpos : (0 : ℝ) < (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) := by positivity
    linarith

/-- Positive Bridge 1a: Full-output padding `L > 4 * N` makes cyclic folding strictly injective
on the entire quadratic output support `[-2 N, 2 N]`. -/
theorem full_output_support_injective_mod_L (N L : ℕ) (hL : 4 * N < L)
    (k₁ k₂ : ℤ) (hk₁ : -2 * (N : ℤ) ≤ k₁ ∧ k₁ ≤ 2 * (N : ℤ))
    (hk₂ : -2 * (N : ℤ) ≤ k₂ ∧ k₂ ≤ 2 * (N : ℤ))
    (hmod : cyclicBucket L k₁ = cyclicBucket L k₂) : k₁ = k₂ := by
  unfold cyclicBucket at hmod
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at hmod
  rcases hmod with ⟨q, hq⟩
  have hdiff_abs : -(4 * (N : ℤ)) ≤ k₂ - k₁ ∧ k₂ - k₁ ≤ 4 * (N : ℤ) := by omega
  have hL_gt : (4 * (N : ℤ)) < (L : ℤ) := by exact_mod_cast hL
  have hq0 : q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : (L : ℤ) * q ≤ -(L : ℤ) := by nlinarith
      linarith
    · have : (L : ℤ) ≤ (L : ℤ) * q := by nlinarith
      linarith
  rw [hq0] at hq
  omega

/-- Positive Bridge 1b: Intra-prime Hermitian extraction over `ZMod p` (`p` odd, `iota^2 = -1`).
Given `s_pos = a + iota * b` and `s_neg = a - iota * b` (the Gaussian embeddings of a
Hermitian Fourier pair `S_k` and `S_{-k} = conj(S_k)`), multiplying by `2^(-1)` and
`(2 * iota)^(-1)` recovers `(a, b)` uniquely modulo `p`. -/
theorem intra_prime_hermitian_extraction_exact (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2)
    (iota a b : ZMod p) (hiota : iota ^ 2 = -1) :
    haveI : Fact p.Prime := ⟨hp⟩
    let s_pos : ZMod p := a + iota * b
    let s_neg : ZMod p := a - iota * b
    (2 : ZMod p) ≠ 0 ∧ iota ≠ 0 ∧
    (2 : ZMod p)⁻¹ * (s_pos + s_neg) = a ∧
    ((2 : ZMod p) * iota)⁻¹ * (s_pos - s_neg) = b := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one
    exact hodd hp2
  have hi : iota ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at hiota
    have h10 : (1 : ZMod p) = 0 := by
      rw [← neg_neg (1 : ZMod p), ← hiota, neg_zero]
    exact one_ne_zero h10
  have h2i : (2 : ZMod p) * iota ≠ 0 := mul_ne_zero h2 hi
  refine ⟨h2, hi, ?_, ?_⟩
  · have hsum : (a + iota * b) + (a - iota * b) = (2 : ZMod p) * a := by ring
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  · have hsub : (a + iota * b) - (a - iota * b) = ((2 : ZMod p) * iota) * b := by ring
    rw [hsub, ← mul_assoc, inv_mul_cancel₀ h2i, one_mul]

/-- Positive Bridge 1c: Centered CRT uniqueness. If `P > 2 * H` and `x, y in [-H, H]` satisfy
`x == y (mod P)`, then `x = y` in `Int`. -/
theorem centered_crt_uniqueness (P H : ℕ) (hP : 2 * H < P) (x y : ℤ)
    (hx : -(H : ℤ) ≤ x ∧ x ≤ H) (hy : -(H : ℤ) ≤ y ∧ y ≤ H)
    (hmod : (x : ZMod P) = (y : ZMod P)) : x = y := by
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at hmod
  rcases hmod with ⟨q, hq⟩
  have hP_gt : 2 * (H : ℤ) < (P : ℤ) := by exact_mod_cast hP
  have hq0 : q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : (P : ℤ) * q ≤ -(P : ℤ) := by nlinarith
      omega
    · have : (P : ℤ) ≤ (P : ℤ) * q := by nlinarith
      omega
  rw [hq0] at hq
  omega

-- ============================================================================
-- H2: Curl Projection Identity vs. Zero-Mode Blindness & Pressure-Rounding Cliff
-- ============================================================================

/-- Complex 3-vector dot product `k . A` for real wavevector `k : Fin 3 -> R` and complex
Fourier amplitude `A : Fin 3 -> C`. -/
def cDot (k : Fin 3 → ℝ) (A : Fin 3 → ℂ) : ℂ :=
  (k 0 : ℂ) * A 0 + (k 1 : ℂ) * A 1 + (k 2 : ℂ) * A 2

/-- Complex 3-vector cross product `k x A` for real wavevector `k : Fin 3 -> R` and complex
Fourier amplitude `A : Fin 3 -> C`. -/
def cCross (k : Fin 3 → ℝ) (A : Fin 3 → ℂ) : Fin 3 → ℂ
  | 0 => (k 1 : ℂ) * A 2 - (k 2 : ℂ) * A 1
  | 1 => (k 2 : ℂ) * A 0 - (k 0 : ℂ) * A 2
  | 2 => (k 0 : ℂ) * A 1 - (k 1 : ℂ) * A 0

/-- Squared Euclidean norm of a real 3-vector. -/
def rNormSq (k : Fin 3 → ℝ) : ℝ :=
  (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2

/-- Squared Hermitian norm of a complex 3-vector. -/
def cNormSq (A : Fin 3 → ℂ) : ℝ :=
  Complex.normSq (A 0) + Complex.normSq (A 1) + Complex.normSq (A 2)

/-- Leray projection `P_k A = A - ((k . A) / |k|^2) k` for nonzero `k`. -/
noncomputable def lerayProj (k : Fin 3 → ℝ) (A : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => A i - (cDot k A / (rNormSq k : ℂ)) * (k i : ℂ)

/-- Refutation 2a: Curl is completely blind to the zero mode `k = 0`: any nonzero constant drift
`A_0` satisfies `cCross 0 A_0 = 0` while `cNormSq A_0 > 0`. Therefore the curl-based residual
checker MUST verify mean-zero separately. -/
theorem curl_annihilates_zero_mode (A : Fin 3 → ℂ) (hA : ∃ i, A i ≠ 0) :
    (∀ i, cCross (fun _ => 0) A i = 0) ∧ 0 < cNormSq A := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> simp [cCross]
  · rcases hA with ⟨i, hi⟩
    have h0 : 0 ≤ Complex.normSq (A 0) := Complex.normSq_nonneg _
    have h1 : 0 ≤ Complex.normSq (A 1) := Complex.normSq_nonneg _
    have h2 : 0 ≤ Complex.normSq (A 2) := Complex.normSq_nonneg _
    have hpos : 0 < Complex.normSq (A i) := Complex.normSq_pos.mpr hi
    unfold cNormSq
    fin_cases i
    · dsimp at hpos; linarith
    · dsimp at hpos; linarith
    · dsimp at hpos; linarith

/-- Helper: symmetric 1D integer power sums over `[-M, M]` for `p in {0, 2, 4, 6}` via Faulhaber
induction on `M : Nat`. -/
private lemma sym_Icc_power_sums (M : ℕ) :
    let I : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
    (∑ _ ∈ I, (1 : ℝ)) = 2 * (M : ℝ) + 1 ∧
    (∑ k ∈ I, (k : ℝ) ^ 2) = (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 3 ∧
    (∑ k ∈ I, (k : ℝ) ^ 4) =
      (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) * (3 * (M : ℝ) ^ 2 + 3 * (M : ℝ) - 1) / 15 ∧
    (∑ k ∈ I, (k : ℝ) ^ 6) =
      (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) *
        (3 * (M : ℝ) ^ 4 + 6 * (M : ℝ) ^ 3 - 3 * (M : ℝ) + 1) / 21 := by
  induction M with
  | zero => simp
  | succ m ih =>
    intro I
    set Im : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
    have hsplit : I = insert ((m + 1 : ℕ) : ℤ) (insert (-((m + 1 : ℕ) : ℤ)) Im) := by
      ext x
      simp only [I, Im, Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : ((m + 1 : ℕ) : ℤ) ∉ insert (-((m + 1 : ℕ) : ℤ)) Im := by
      simp only [Im, Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : -((m + 1 : ℕ) : ℤ) ∉ Im := by
      simp only [Im, Finset.mem_Icc]; omega
    have hstep : ∀ f : ℤ → ℝ,
        (∑ k ∈ I, f k) = f ((m + 1 : ℕ) : ℤ) + f (-((m + 1 : ℕ) : ℤ)) + ∑ k ∈ Im, f k := by
      intro f
      rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
      ring
    rcases ih with ⟨h0, h2, h4, h6⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstep, h0]; push_cast; ring
    · rw [hstep, h2]; push_cast; ring
    · rw [hstep, h4]; push_cast; ring
    · rw [hstep, h6]; push_cast; ring

/-- Refutation 2b: Worst-case `B_q = 52` dyadic-grid `H^3` modal rounding lower bound for
independently specified modal pressure coefficients `p_k = 1 / 2^53` on the 3D cube
`[-128, 128]^3` (note: realizable incompressible Navier-Stokes pressure from a cutoff-`64`
velocity vanishes at extreme corners such as `(128, 128, 128)`).
For EVERY integer grid assignment `n : Z x Z x Z -> Z` on the `2^(-52)` lattice:
1. Every individual mode incurs `|1 / 2^53 - n / 2^52|^2 >= 1 / 2^106`;
2. The exact 3D cube modal sum `sum_{k in [-128, 128]^3} |k|^6 = 141431007745472420736`;
3. The full weighted `H^3` squared rounding error over `[-128, 128]^3` strictly exceeds
   `(3 * 10^(-4))^2 >> (10^(-10))^2` regardless of the rounding rule chosen. -/
theorem pressure_rounding_b52_half_ulp_witness_exceeds_target_at_n64 :
    let I : Finset ℤ := Finset.Icc (-128 : ℤ) 128
    (∀ n : ℤ, (1 : ℝ) / (2 : ℝ) ^ 106 ≤ ((1 : ℝ) / (2 : ℝ) ^ 53 - (n : ℝ) / (2 : ℝ) ^ 52) ^ 2) ∧
    (∑ k1 ∈ I, ∑ k2 ∈ I, ∑ k3 ∈ I, ((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2 + (k3 : ℝ) ^ 2) ^ 3 =
      (141431007745472420736 : ℝ)) ∧
    (∀ n : ℤ × ℤ × ℤ → ℤ,
      ((3 : ℝ) / 10000) ^ 2 <
        ∑ k1 ∈ I, ∑ k2 ∈ I, ∑ k3 ∈ I,
          (2 * Real.pi) ^ 6 * ((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2 + (k3 : ℝ) ^ 2) ^ 3 *
            ((1 : ℝ) / (2 : ℝ) ^ 53 - (n (k1, k2, k3) : ℝ) / (2 : ℝ) ^ 52) ^ 2) := by
  intro I
  have hsingle : ∀ n : ℤ,
      (1 : ℝ) / (2 : ℝ) ^ 106 ≤ ((1 : ℝ) / (2 : ℝ) ^ 53 - (n : ℝ) / (2 : ℝ) ^ 52) ^ 2 := by
    intro n
    have hint : (1 : ℤ) ≤ (1 - 2 * n) ^ 2 := by
      have hne : 1 - 2 * n ≠ 0 := by omega
      have hpos : 0 < (1 - 2 * n) ^ 2 := sq_pos_of_ne_zero hne
      omega
    have hreal : (1 : ℝ) ≤ (1 - 2 * (n : ℝ)) ^ 2 := by exact_mod_cast hint
    have hrew : ((1 : ℝ) / (2 : ℝ) ^ 53 - (n : ℝ) / (2 : ℝ) ^ 52) ^ 2 =
        (1 - 2 * (n : ℝ)) ^ 2 / (2 : ℝ) ^ 106 := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hreal (by positivity)
  have hcube : ∑ k1 ∈ I, ∑ k2 ∈ I, ∑ k3 ∈ I,
      ((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2 + (k3 : ℝ) ^ 2) ^ 3 = (141431007745472420736 : ℝ) := by
    set S0 : ℝ := ∑ _ ∈ I, (1 : ℝ)
    set S2 : ℝ := ∑ k ∈ I, (k : ℝ) ^ 2
    set S4 : ℝ := ∑ k ∈ I, (k : ℝ) ^ 4
    set S6 : ℝ := ∑ k ∈ I, (k : ℝ) ^ 6
    have h1d := sym_Icc_power_sums 128
    have hS0 : S0 = 257 := by dsimp only [S0, I]; rw [show (-128 : ℤ) = -((128 : ℕ) : ℤ) by rfl, show (128 : ℤ) = ((128 : ℕ) : ℤ) by rfl, h1d.1]; norm_num
    have hS2 : S2 = 1414528 := by dsimp only [S2, I]; rw [show (-128 : ℤ) = -((128 : ℕ) : ℤ) by rfl, show (128 : ℤ) = ((128 : ℕ) : ℤ) by rfl, h1d.2.1]; norm_num
    have hS4 : S4 = 14013728896 := by dsimp only [S4, I]; rw [show (-128 : ℤ) = -((128 : ℕ) : ℤ) by rfl, show (128 : ℤ) = ((128 : ℕ) : ℤ) by rfl, h1d.2.2.1]; norm_num
    have hS6 : S6 = 165275249385088 := by dsimp only [S6, I]; rw [show (-128 : ℤ) = -((128 : ℕ) : ℤ) by rfl, show (128 : ℤ) = ((128 : ℕ) : ℤ) by rfl, h1d.2.2.2]; norm_num
    have hinner : ∀ k1 k2 : ℤ,
        (∑ k3 ∈ I, ((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2 + (k3 : ℝ) ^ 2) ^ 3) =
          (((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2) ^ 3) * S0 +
            3 * (((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2) ^ 2) * S2 +
            3 * ((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2) * S4 + S6 := by
      intro k1 k2
      have hexp : ∀ k3 : ℤ,
          ((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2 + (k3 : ℝ) ^ 2) ^ 3 =
            (((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2) ^ 3) * 1 +
              (3 * ((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2) ^ 2) * (k3 : ℝ) ^ 2 +
              (3 * ((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2)) * (k3 : ℝ) ^ 4 + (k3 : ℝ) ^ 6 := by
        intro k3; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    have hmid : ∀ k1 : ℤ,
        (∑ k2 ∈ I, ∑ k3 ∈ I, ((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2 + (k3 : ℝ) ^ 2) ^ 3) =
          ((k1 : ℝ) ^ 6 * S0 + 3 * (k1 : ℝ) ^ 4 * S2 + 3 * (k1 : ℝ) ^ 2 * S4 + S6) * S0 +
            3 * ((k1 : ℝ) ^ 4 * S0 + 2 * (k1 : ℝ) ^ 2 * S2 + S4) * S2 +
            3 * ((k1 : ℝ) ^ 2 * S0 + S2) * S4 + S6 * S0 := by
      intro k1
      simp_rw [hinner]
      have hexp2 : ∀ k2 : ℤ,
          (((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2) ^ 3) * S0 +
            3 * (((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2) ^ 2) * S2 +
            3 * ((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2) * S4 + S6 =
          (((k1 : ℝ) ^ 6 * S0 + 3 * (k1 : ℝ) ^ 4 * S2 + 3 * (k1 : ℝ) ^ 2 * S4 + S6) * 1 +
            (3 * (k1 : ℝ) ^ 4 * S0 + 6 * (k1 : ℝ) ^ 2 * S2 + 3 * S4) * (k2 : ℝ) ^ 2 +
            (3 * (k1 : ℝ) ^ 2 * S0 + 3 * S2) * (k2 : ℝ) ^ 4 + S0 * (k2 : ℝ) ^ 6) := by
        intro k2; ring
      simp_rw [hexp2, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only [S0, S2, S4, S6]
      ring
    simp_rw [hmid]
    have hexp3 : ∀ k1 : ℤ,
        ((k1 : ℝ) ^ 6 * S0 + 3 * (k1 : ℝ) ^ 4 * S2 + 3 * (k1 : ℝ) ^ 2 * S4 + S6) * S0 +
          3 * ((k1 : ℝ) ^ 4 * S0 + 2 * (k1 : ℝ) ^ 2 * S2 + S4) * S2 +
          3 * ((k1 : ℝ) ^ 2 * S0 + S2) * S4 + S6 * S0 =
        (2 * S6 * S0 + 6 * S4 * S2) * 1 +
          (6 * S4 * S0 + 6 * S2 ^ 2) * (k1 : ℝ) ^ 2 +
          (6 * S2 * S0) * (k1 : ℝ) ^ 4 + S0 ^ 2 * (k1 : ℝ) ^ 6 := by
      intro k1; ring
    simp_rw [hexp3, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hfac : (2 * S6 * S0 + 6 * S4 * S2) * S0 + (6 * S4 * S0 + 6 * S2 ^ 2) * S2 +
        (6 * S2 * S0) * S4 + S0 ^ 2 * S6 =
        3 * S6 * S0 ^ 2 + 18 * S4 * S2 * S0 + 6 * S2 ^ 3 := by ring
    change (2 * S6 * S0 + 6 * S4 * S2) * S0 + (6 * S4 * S0 + 6 * S2 ^ 2) * S2 +
      (6 * S2 * S0) * S4 + S0 ^ 2 * S6 = 141431007745472420736
    rw [hfac, hS0, hS2, hS4, hS6]
    norm_num
  refine ⟨hsingle, hcube, ?_⟩
  intro n
  have hsum_lb :
      (2 * Real.pi) ^ 6 * (141431007745472420736 : ℝ) / (2 : ℝ) ^ 106 ≤
        ∑ k1 ∈ I, ∑ k2 ∈ I, ∑ k3 ∈ I,
          (2 * Real.pi) ^ 6 * ((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2 + (k3 : ℝ) ^ 2) ^ 3 *
            ((1 : ℝ) / (2 : ℝ) ^ 53 - (n (k1, k2, k3) : ℝ) / (2 : ℝ) ^ 52) ^ 2 := by
    have hrew : (2 * Real.pi) ^ 6 * (141431007745472420736 : ℝ) / (2 : ℝ) ^ 106 =
        ∑ k1 ∈ I, ∑ k2 ∈ I, ∑ k3 ∈ I,
          (2 * Real.pi) ^ 6 * ((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2 + (k3 : ℝ) ^ 2) ^ 3 *
            ((1 : ℝ) / (2 : ℝ) ^ 106) := by
      rw [← hcube]
      have hdiv : (2 * Real.pi) ^ 6 *
          (∑ k1 ∈ I, ∑ k2 ∈ I, ∑ k3 ∈ I, ((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2 + (k3 : ℝ) ^ 2) ^ 3) /
          (2 : ℝ) ^ 106 =
          (2 * Real.pi) ^ 6 * ((1 : ℝ) / (2 : ℝ) ^ 106) *
            (∑ k1 ∈ I, ∑ k2 ∈ I, ∑ k3 ∈ I, ((k1 : ℝ) ^ 2 + (k2 : ℝ) ^ 2 + (k3 : ℝ) ^ 2) ^ 3) := by
        ring
      rw [hdiv]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
        Finset.sum_congr rfl fun k3 _ => by ring
    rw [hrew]
    refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => Finset.sum_le_sum fun k3 _ => ?_
    exact mul_le_mul_of_nonneg_left (hsingle (n (k1, k2, k3))) (by positivity)
  have hstrict : ((3 : ℝ) / 10000) ^ 2 <
      (2 * Real.pi) ^ 6 * (141431007745472420736 : ℝ) / (2 : ℝ) ^ 106 := by
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have h2pi6 : ((2 * (3.1415 : ℝ)) ^ 6) < (2 * Real.pi) ^ 6 := by gcongr
    have hnum : ((3 : ℝ) / 10000) ^ 2 * (2 : ℝ) ^ 106 <
        (2 * (3.1415 : ℝ)) ^ 6 * (141431007745472420736 : ℝ) := by norm_num
    have hden : (0 : ℝ) < (2 : ℝ) ^ 106 := by positivity
    rw [lt_div_iff₀ hden]
    nlinarith
  exact lt_of_lt_of_le hstrict hsum_lb

/-- Positive Bridge 2a (Lagrange's Complex Curl-Projection Identity):
For every real wavevector `k` and complex amplitude `A`,
`|k x A|^2 = |k|^2 |A|^2 - |k . A|^2`. When `|k|^2 > 0`, this equals `|k|^2 |P_k A|^2`,
eliminating ALL `1 / |k|^2` divisions and pressure rounding for `s = 1` and `s = 2`! -/
theorem complex_curl_norm_sq_eq_lagrange (k : Fin 3 → ℝ) (A : Fin 3 → ℂ) :
    cNormSq (cCross k A) = rNormSq k * cNormSq A - Complex.normSq (cDot k A) := by
  unfold cNormSq cCross rNormSq cDot
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem complex_curl_norm_sq_eq_leray_projection (k : Fin 3 → ℝ) (A : Fin 3 → ℂ)
    (hk : 0 < rNormSq k) :
    cNormSq (cCross k A) = rNormSq k * cNormSq (lerayProj k A) := by
  have hk0 : rNormSq k ≠ 0 := ne_of_gt hk
  have hlag := complex_curl_norm_sq_eq_lagrange k A
  have hleray : rNormSq k * cNormSq (lerayProj k A) =
      rNormSq k * cNormSq A - Complex.normSq (cDot k A) := by
    have hk0' : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 ≠ 0 := hk0
    unfold lerayProj cNormSq cDot rNormSq
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im]
    field_simp [hk0']
    ring
  linarith

/-- Positive Bridge 2b: Local upward dyadic reciprocal witness for `s = 0`.
If `K >= 1` and `2^J <= K * b_K < 2^J + K`, then `b_K / 2^J` is a certified upper bound on
`1 / K` with relative inflation strictly below `1 + K / 2^J`. -/
theorem upward_reciprocal_inflation_bound (K bK J : ℕ) (hK : 1 ≤ K)
    (hlo : 2 ^ J ≤ K * bK) (hhi : K * bK < 2 ^ J + K) :
    (1 : ℝ) / (K : ℝ) ≤ (bK : ℝ) / (2 : ℝ) ^ J ∧
    (bK : ℝ) / (2 : ℝ) ^ J < (1 + (K : ℝ) / (2 : ℝ) ^ J) / (K : ℝ) := by
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have h2J : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
  have hloR : (2 : ℝ) ^ J ≤ (K : ℝ) * (bK : ℝ) := by exact_mod_cast hlo
  have hhiR : (K : ℝ) * (bK : ℝ) < (2 : ℝ) ^ J + (K : ℝ) := by exact_mod_cast hhi
  constructor
  · rw [div_le_div_iff₀ hKr h2J]
    linarith
  · rw [div_lt_div_iff₀ h2J hKr]
    have hmul : (1 + (K : ℝ) / (2 : ℝ) ^ J) * (2 : ℝ) ^ J = (2 : ℝ) ^ J + (K : ℝ) := by
      field_simp [ne_of_gt h2J]
    linarith

-- ============================================================================
-- H3: Exact Scalar Aggregation & U512 -> I256 Positive-Basis Shift-Order Trap
-- ============================================================================

/-- Refutation 3a: Modewise supremum aggregation loses an exact factor of `2` on the 2-mode
residual `r_1(z) = z`, `r_2(z) = 1 - z` on `[0, 1]`: `r_1(z)^2 + r_2(z)^2 <= 1` everywhere
(strictly `1/2` at `z = 1/2`), whereas `sup r_1^2 + sup r_2^2 = 2`. -/
theorem modewise_sup_loses_factor_two :
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → z ^ 2 + (1 - z) ^ 2 ≤ 1) ∧
    (((1 : ℝ) ^ 2 + (1 - (0 : ℝ)) ^ 2) = 2) := by
  refine ⟨?_, by norm_num⟩
  intro z hz0 hz1
  nlinarith

private theorem u512_overflow_of_base (b c0 : ℕ) (hb : 1 < b) (hc0 : b ^ 21 < c0) :
    b ^ 512 < b ^ 460 * b ^ 40 * c0 := by
  have h521 : b ^ 512 < b ^ 521 := pow_lt_pow_right₀ hb (by decide : 512 < 521)
  have hsplit : b ^ 521 = b ^ 460 * b ^ 40 * b ^ 21 := by
    rw [show (521 : ℕ) = 460 + 40 + 21 by decide, pow_add, pow_add]
  have hb0 : 0 < b := lt_trans Nat.zero_lt_one hb
  have hpos : 0 < b ^ 460 * b ^ 40 :=
    mul_pos (pow_pos hb0 460) (pow_pos hb0 40)
  have hmul : b ^ 460 * b ^ 40 * b ^ 21 < b ^ 460 * b ^ 40 * c0 :=
    Nat.mul_lt_mul_of_pos_left hc0 hpos
  exact lt_trans (hsplit ▸ h521) hmul

/-- Refutation 3b (Conditional Pre-Shift `U512` Overflow):
For ANY unweighted `s = 0` numerator `N_num >= 2^460` (e.g., the 461-bit numerator regime
arising at wide fixed-point precision and high slab degree), multiplying by `2^40` (for
`J = 40` upward reciprocals) and the exact 22-bit dyadic ceiling
`c_0 = ceil((2 pi)^2 * 2^16) = 2587258 >= 2^21` BEFORE shift compression reaches
`>= 2^(460 + 40 + 21) = 2^521 > 2^512`, overflowing `U512`! -/
theorem u512_pre_shift_s0_overflow_of_large_numerator (N_num : ℕ) (hN : 2 ^ 460 ≤ N_num) :
    (2 : ℕ) ^ 512 < N_num * (2 ^ 40) * 2587258 := by
  have hbase : (2 : ℕ) ^ 512 < (2 ^ 460) * (2 ^ 40) * 2587258 :=
    u512_overflow_of_base 2 2587258 (by decide) (by norm_num)
  have hmono : (2 ^ 460) * (2 ^ 40) * 2587258 ≤ N_num * (2 ^ 40) * 2587258 := by
    exact Nat.mul_le_mul_right 2587258 (Nat.mul_le_mul_right (2 ^ 40) hN)
  exact lt_of_lt_of_le hbase hmono

/-- Exact unnormalized homogeneous Bernstein partition-of-unity upper bound:
for every `z in [0, 1]` and `d : Nat`, `sum_{j=0}^d z^j (1 - z)^(d - j) <= 1`
(since each unnormalized monomial `z^j (1 - z)^(d - j) <= C(d, j) z^j (1 - z)^(d - j)` and
the binomial sum equals `(z + (1 - z))^d = 1`). -/
theorem unnormalized_hom_basis_sum_le_one (d : ℕ) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ j ∈ Finset.range (d + 1), z ^ j * (1 - z) ^ (d - j)) ≤ 1 := by
  have h1z : 0 ≤ 1 - z := by linarith
  have hterm : ∀ j ∈ Finset.range (d + 1),
      z ^ j * (1 - z) ^ (d - j) ≤
        ((Nat.choose d j : ℕ) : ℝ) * (z ^ j * (1 - z) ^ (d - j)) := by
    intro j hj
    have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : 1 ≤ Nat.choose d j := Nat.choose_pos hjle
    have hchR : (1 : ℝ) ≤ (Nat.choose d j : ℝ) := by exact_mod_cast hch
    have hnn : 0 ≤ z ^ j * (1 - z) ^ (d - j) := mul_nonneg (pow_nonneg hz0 j) (pow_nonneg h1z _)
    nlinarith
  calc ∑ j ∈ Finset.range (d + 1), z ^ j * (1 - z) ^ (d - j)
      ≤ ∑ j ∈ Finset.range (d + 1),
          ((Nat.choose d j : ℕ) : ℝ) * (z ^ j * (1 - z) ^ (d - j)) :=
        Finset.sum_le_sum hterm
    _ = ∑ j ∈ Finset.range (d + 1),
          z ^ j * (1 - z) ^ (d - j) * ((Nat.choose d j : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl (fun j _ => by ring)
    _ = (z + (1 - z)) ^ d := (add_pow z (1 - z) d).symm
    _ = 1 := by ring

/-- Positive Bridge 3 (Positive-Basis Ceiling Shift Sandwich; Conditional `U512 -> I256` Bridge):
For any degree `d`, shift `q`, and integer coefficients `beta_j` with ceiling-shifted
`tilde_beta_j = ceil(beta_j / 2^q)` (i.e. `beta_j <= 2^q * tilde_beta_j < beta_j + 2^q`),
the shifted unnormalized homogeneous polynomial satisfies the exact sandwich on `[0, 1]`:
`P(z) <= 2^q * P_tilde(z) <= P(z) + 2^q`.
To embed `tilde_beta_j` into sign-magnitude `I256` (`|x| < 2^256`), callers must separately
verify the post-carry destination range `|tilde_beta_j| < 2^256` (e.g., `beta_j = 2^296 - 1`
at `q = 40` rounds up by carry to `2^256`, which exceeds `I256`). -/
theorem positive_basis_ceil_shift_sandwich (d q : ℕ) (beta tilde : ℕ → ℤ)
    (hceil : ∀ j ∈ Finset.range (d + 1),
      (beta j : ℝ) ≤ (2 : ℝ) ^ q * (tilde j : ℝ) ∧
      (2 : ℝ) ^ q * (tilde j : ℝ) ≤ (beta j : ℝ) + (2 : ℝ) ^ q)
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    let P : ℝ := ∑ j ∈ Finset.range (d + 1), (beta j : ℝ) * (z ^ j * (1 - z) ^ (d - j))
    let Ptilde : ℝ := ∑ j ∈ Finset.range (d + 1), (tilde j : ℝ) * (z ^ j * (1 - z) ^ (d - j))
    P ≤ (2 : ℝ) ^ q * Ptilde ∧ (2 : ℝ) ^ q * Ptilde ≤ P + (2 : ℝ) ^ q := by
  intro P Ptilde
  have h1z : 0 ≤ 1 - z := by linarith
  have h2q_mul : (2 : ℝ) ^ q * Ptilde =
      ∑ j ∈ Finset.range (d + 1),
        ((2 : ℝ) ^ q * (tilde j : ℝ)) * (z ^ j * (1 - z) ^ (d - j)) := by
    dsimp [Ptilde]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [h2q_mul]
  constructor
  · refine Finset.sum_le_sum (fun j hj => ?_)
    have hnn : 0 ≤ z ^ j * (1 - z) ^ (d - j) := mul_nonneg (pow_nonneg hz0 j) (pow_nonneg h1z _)
    exact mul_le_mul_of_nonneg_right (hceil j hj).1 hnn
  · have hsum_le : (∑ j ∈ Finset.range (d + 1),
        ((2 : ℝ) ^ q * (tilde j : ℝ)) * (z ^ j * (1 - z) ^ (d - j))) ≤
        ∑ j ∈ Finset.range (d + 1),
          ((beta j : ℝ) + (2 : ℝ) ^ q) * (z ^ j * (1 - z) ^ (d - j)) := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hnn : 0 ≤ z ^ j * (1 - z) ^ (d - j) := mul_nonneg (pow_nonneg hz0 j) (pow_nonneg h1z _)
      exact mul_le_mul_of_nonneg_right (hceil j hj).2 hnn
    have hsplit : (∑ j ∈ Finset.range (d + 1),
        ((beta j : ℝ) + (2 : ℝ) ^ q) * (z ^ j * (1 - z) ^ (d - j))) =
        P + (2 : ℝ) ^ q * (∑ j ∈ Finset.range (d + 1), z ^ j * (1 - z) ^ (d - j)) := by
      dsimp [P]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have hbasis := unnormalized_hom_basis_sum_le_one d z hz0 hz1
    have h2q_nn : (0 : ℝ) ≤ (2 : ℝ) ^ q := by positivity
    linarith [mul_le_mul_of_nonneg_left hbasis h2q_nn]

-- ============================================================================
-- H4: Space-Group Constructive Interference & Advection-Support Pruning Trap
-- ============================================================================

/-- Canonical unit-torus Taylor-Green velocity field:
`u_TG(x, y, z) = (sin(2 pi x) cos(2 pi y) cos(2 pi z), -cos(2 pi x) sin(2 pi y) cos(2 pi z), 0)`. -/
noncomputable def uTG (x y z : ℝ) : Fin 3 → ℝ
  | 0 => Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * y) * Real.cos (2 * Real.pi * z)
  | 1 => -(Real.cos (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * z))
  | 2 => 0

/-- Refutation 4a (TG 64-Element Symmetry Invariance & Constructive Interference vs. `1 / sqrt(|G|)`):
1. Proves `u_TG` is equivariant (`u(A x + b) = A u(x)`) under all six generating affine torus
   isometries of an explicit 64-element symmetry group `G_TG` (`|G_TG| = 2^6 = 64`, `sqrt(|G_TG|) = 8`):
   three coordinate reflections `g_x, g_y, g_z`, the glide swap `g_swap_z(x, y, z) = (y, x, z + 1/2)`
   (whose linear part swaps `u_0` and `u_1`), and the two half-period translations
   `t_xy = (1/2, 1/2, 0)` and `t_xz = (1/2, 0, 1/2)`;
2. Evaluates `u_TG(1/4, 0, 0) = (1, 0, 0)` directly (`|u_TG|^2 = 1`) and proves
   `0.084094 / 8 < 1 / (6 pi^2)` (where `r_2(u_TG) = 6 pi^2` is derived from the 8-mode TG
   expansion in the Rust companion test). -/
theorem tg_constructive_interference_refutes_sqrt_group_scaling :
    (∀ x y z : ℝ,
      uTG (-x) y z = ![-(uTG x y z 0), uTG x y z 1, uTG x y z 2] ∧
      uTG x (-y) z = ![uTG x y z 0, -(uTG x y z 1), uTG x y z 2] ∧
      uTG x y (-z) = ![uTG x y z 0, uTG x y z 1, -(uTG x y z 2)] ∧
      uTG y x (z + 1 / 2) = ![uTG x y z 1, uTG x y z 0, uTG x y z 2] ∧
      uTG (x + 1 / 2) (y + 1 / 2) z = uTG x y z ∧
      uTG (x + 1 / 2) y (z + 1 / 2) = uTG x y z) ∧
    rNormSq (uTG (1 / 4) 0 0) = 1 ∧
    (84094 : ℝ) / 1000000 / 8 < 1 / (6 * Real.pi ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    have hsin_pi : ∀ w : ℝ, Real.sin (2 * Real.pi * (w + 1 / 2)) = -Real.sin (2 * Real.pi * w) := by
      intro w
      rw [show 2 * Real.pi * (w + 1 / 2) = 2 * Real.pi * w + Real.pi by ring, Real.sin_add_pi]
    have hcos_pi : ∀ w : ℝ, Real.cos (2 * Real.pi * (w + 1 / 2)) = -Real.cos (2 * Real.pi * w) := by
      intro w
      rw [show 2 * Real.pi * (w + 1 / 2) = 2 * Real.pi * w + Real.pi by ring, Real.cos_add_pi]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext i; fin_cases i <;> simp [uTG, Real.sin_neg, Real.cos_neg]
    · funext i; fin_cases i <;> simp [uTG, Real.sin_neg, Real.cos_neg]
    · funext i; fin_cases i <;> simp [uTG, Real.cos_neg]
    · funext i; fin_cases i
      · dsimp [uTG]; rw [hcos_pi]; ring
      · dsimp [uTG]; rw [hcos_pi]; ring
      · simp [uTG]
    · funext i; fin_cases i
      · dsimp [uTG]; rw [hsin_pi, hcos_pi]; ring
      · dsimp [uTG]; rw [hcos_pi, hsin_pi]; ring
      · rfl
    · funext i; fin_cases i
      · dsimp [uTG]; rw [hsin_pi, hcos_pi]; ring
      · dsimp [uTG]; rw [hcos_pi, hcos_pi]; ring
      · rfl
  · unfold rNormSq uTG
    have h1 : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    rw [h1, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp
  · have hpi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    have hpi2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
    have hden : (0 : ℝ) < 6 * Real.pi ^ 2 := by positivity
    rw [lt_div_iff₀ hden]
    nlinarith

/-- Canonical unit-torus Kida-Pelz velocity field:
`u_KP(x, y, z) = (sin(2 pi x)(cos(6 pi y) cos(2 pi z) - cos(2 pi y) cos(6 pi z)), cyclic)`. -/
noncomputable def uKP (x y z : ℝ) : Fin 3 → ℝ
  | 0 => Real.sin (2 * Real.pi * x) *
      (Real.cos (6 * Real.pi * y) * Real.cos (2 * Real.pi * z) -
       Real.cos (2 * Real.pi * y) * Real.cos (6 * Real.pi * z))
  | 1 => Real.sin (2 * Real.pi * y) *
      (Real.cos (6 * Real.pi * z) * Real.cos (2 * Real.pi * x) -
       Real.cos (2 * Real.pi * z) * Real.cos (6 * Real.pi * x))
  | 2 => Real.sin (2 * Real.pi * z) *
      (Real.cos (6 * Real.pi * x) * Real.cos (2 * Real.pi * y) -
       Real.cos (2 * Real.pi * x) * Real.cos (6 * Real.pi * y))

/-- Refutation 4b (Sharper KP Pointwise Witness at `(0, 1/6, 1/6)`):
Evaluates `u_KP(0, 1/6, 1/6)` directly (`|u_KP|^2 = 27 / 8`) and proves
`(4 / (99 pi^2))^2 < (27 / 8) / (1452 pi^4)` (where `r_2(u_KP)^2 = 1452 pi^4` is derived
from the 24-mode KP expansion in the Rust companion test). -/
theorem kp_sharper_pointwise_witness_at_sixth :
    rNormSq (uKP 0 (1 / 6) (1 / 6)) = 27 / 8 ∧
    ((4 : ℝ) / (99 * Real.pi ^ 2)) ^ 2 < (27 / 8 : ℝ) / (1452 * Real.pi ^ 4) := by
  constructor
  · unfold rNormSq uKP
    have ha : 2 * Real.pi * (1 / 6 : ℝ) = Real.pi / 3 := by ring
    have hb : 6 * Real.pi * (1 / 6 : ℝ) = Real.pi := by ring
    have hsin : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
    have hcos : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, ha, hb, hsin, hcos, Real.cos_pi]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [hsq]
    norm_num
  · have hpi4 : (0 : ℝ) < Real.pi ^ 4 := by positivity
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hnum : (4 : ℝ) ^ 2 * 1452 < (27 / 8 : ℝ) * 99 ^ 2 := by norm_num
    have heq1 : (4 : ℝ) ^ 2 * (1452 * Real.pi ^ 4) = ((4 : ℝ) ^ 2 * 1452) * Real.pi ^ 4 := by ring
    have heq2 : (27 / 8 : ℝ) * (99 * Real.pi ^ 2) ^ 2 = ((27 / 8 : ℝ) * 99 ^ 2) * Real.pi ^ 4 := by
      ring
    rw [heq1, heq2]
    exact mul_lt_mul_of_pos_right hnum hpi4

/-- Refutation 4c (Advection Exits Solenoidal Velocity Support):
For the TG velocity field `u_TG`, the `x`-component of `(u_TG . nabla) u_TG` equals
`(pi / 2) sin(4 pi x) (1 + cos(4 pi z))` (which contains the nonzero pure-gradient axis mode
`k = (+-2, 0, 0)` with `y`- and `z`-indices equal to `0`), whereas EVERY solenoidal TG velocity
mode with `k = (k_1, 0, 0)` vanishes identically! Thus pruning raw advection by the velocity
support destroys the exact nonlinear residual and pressure identity. -/
theorem tg_advection_exits_solenoidal_velocity_support (x y z : ℝ) :
    let u0 := uTG x y z 0
    let u1 := uTG x y z 1
    let du0_dx := (2 * Real.pi) * Real.cos (2 * Real.pi * x) *
        Real.cos (2 * Real.pi * y) * Real.cos (2 * Real.pi * z)
    let du0_dy := -(2 * Real.pi) * Real.sin (2 * Real.pi * x) *
        Real.sin (2 * Real.pi * y) * Real.cos (2 * Real.pi * z)
    let adv_x := u0 * du0_dx + u1 * du0_dy
    adv_x = (Real.pi / 2) * Real.sin (4 * Real.pi * x) * (1 + Real.cos (4 * Real.pi * z)) ∧
    -- The `y`- and `z`-averaged `(+-2, 0, 0)` axis mode has amplitude `pi / 2 != 0`:
    ((Real.pi / 2) * Real.sin (4 * Real.pi * (1 / 8)) ≠ 0) ∧
    -- Meanwhile a solenoidal vector `v` at `k = (2, 0, 0)` with `k . v = 0` has `v_0 = 0`:
    (∀ v : Fin 3 → ℝ, (2 : ℝ) * v 0 + 0 * v 1 + 0 * v 2 = 0 → v 0 = 0) := by
  intro u0 u1 du0_dx du0_dy adv_x
  refine ⟨?_, ?_, ?_⟩
  · have hs2x : Real.sin (4 * Real.pi * x) =
        2 * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x) := by
      have : 4 * Real.pi * x = 2 * (2 * Real.pi * x) := by ring
      rw [this, Real.sin_two_mul]
    have hc2z : 1 + Real.cos (4 * Real.pi * z) = 2 * Real.cos (2 * Real.pi * z) ^ 2 := by
      have : 4 * Real.pi * z = 2 * (2 * Real.pi * z) := by ring
      rw [this, Real.cos_two_mul]
      ring
    have hpy : Real.cos (2 * Real.pi * y) ^ 2 + Real.sin (2 * Real.pi * y) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (2 * Real.pi * y)
    rw [hs2x, hc2z]
    dsimp [adv_x, u0, u1, du0_dx, du0_dy, uTG]
    linear_combination
      (2 * Real.pi * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x) *
        Real.cos (2 * Real.pi * z) ^ 2) * hpy
  · have harg : 4 * Real.pi * (1 / 8 : ℝ) = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two, mul_one]
    exact ne_of_gt (by positivity)
  · intro v hv
    linarith

/-- Positive Bridge 4 (Reynolds-Average Orthogonality for Mode S):
Let a finite group `G` act linearly on a real vector space `V` (`act (g * h) = act g ∘ act h`),
preserving a bilinear pairing `ip : V ->ₗ[ℝ] V ->ₗ[ℝ] ℝ`. Define the Reynolds average
`reynoldsAvg phi = (1 / |G|) • ∑_{g ∈ G} act g phi`. Then:
1. `reynoldsAvg phi` is `G`-invariant for every `phi : V`;
2. for every `G`-invariant `u : V` and every `phi : V`, `ip u phi = ip u (reynoldsAvg phi)`;
3. consequently, if `u` is `G`-invariant and `ip u psi = 0` for every `G`-invariant test
   function `psi : V`, then `ip u phi = 0` for EVERY full-space test function `phi : V`! -/
noncomputable def reynoldsAvg {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℝ V] (act : G → V →ₗ[ℝ] V) (phi : V) : V :=
  ((Fintype.card G : ℝ)⁻¹) • ∑ g : G, act g phi

theorem reynolds_average_full_space_equivalence {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℝ V]
    (act : G → V →ₗ[ℝ] V)
    (h_mul : ∀ g h v, act (g * h) v = act g (act h v))
    (ip : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h_inv_ip : ∀ g u v, ip (act g u) (act g v) = ip u v)
    (u : V) (hu : ∀ g, act g u = u)
    (h_orth_inv : ∀ psi : V, (∀ g, act g psi = psi) → ip u psi = 0) :
    (∀ phi : V, ∀ h : G, act h (reynoldsAvg act phi) = reynoldsAvg act phi) ∧
    (∀ phi : V, ip u phi = ip u (reynoldsAvg act phi)) ∧
    (∀ phi : V, ip u phi = 0) := by
  have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have havg_inv : ∀ phi : V, ∀ h : G, act h (reynoldsAvg act phi) = reynoldsAvg act phi := by
    intro phi h
    unfold reynoldsAvg
    rw [map_smul, map_sum]
    congr 1
    have hcomp : (∑ g : G, act h (act g phi)) = ∑ g : G, act (h * g) phi := by
      refine Finset.sum_congr rfl fun g _ => ?_
      exact (h_mul h g phi).symm
    rw [hcomp]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ => rfl
  have hip_eq : ∀ phi : V, ip u phi = ip u (reynoldsAvg act phi) := by
    intro phi
    unfold reynoldsAvg
    rw [map_smul, map_sum]
    have hconst : ∀ g : G, ip u (act g phi) = ip u phi := by
      intro g
      calc ip u (act g phi) = ip (act g u) (act g phi) := by rw [hu g]
        _ = ip u phi := h_inv_ip g u phi
    simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
    field_simp [hcard_ne]
  refine ⟨havg_inv, hip_eq, fun phi => ?_⟩
  rw [hip_eq phi]
  exact h_orth_inv (reynoldsAvg act phi) (havg_inv phi)

-- ============================================================================
-- H5: Derivative-Free Paired-Frequency Wiener Sharpness (2 / (3 sqrt 3))
--     & Non-Universal Basin Ordering
-- ============================================================================

/-- Refutation 5a (Unsymmetrized Lei-Lin `|p + q|^{-1}` Normalization Refutes `sqrt(2 / 3)`):
On the orthogonal solenoidal pair `p = (1, 0, 0), q = (0, n, 0), a = (0, 1, 0), b = (0, 0, 1)`,
computes the exact Leray-projected unsymmetrized interaction `P_{p+q}((a . q) b)` and proves
that under the unsymmetrized Lei-Lin `|p + q|^{-1}` normalization (distinct from the symmetrized
`|p| |q| / |p + q|^3` quotient in `paired_frequency_orthogonal_projected_bound`),
  `|P_{p+q}((a . q) b)| / (|p + q| |a| |b|) = n / sqrt(n^2 + 1) > sqrt(2 / 3)`
for every `n >= 2`. -/
theorem unsymmetrized_wiener_refutes_sqrt_two_thirds (n : ℕ) (hn : 2 ≤ n) :
    let p : Fin 3 → ℝ := ![1, 0, 0]
    let q : Fin 3 → ℝ := ![0, (n : ℝ), 0]
    let k : Fin 3 → ℝ := fun i => p i + q i
    let a : Fin 3 → ℂ := ![0, 1, 0]
    let b : Fin 3 → ℂ := ![0, 0, 1]
    let raw : Fin 3 → ℂ := fun i => cDot q a * b i
    cDot p a = 0 ∧ cDot q b = 0 ∧
    cNormSq (lerayProj k raw) / (rNormSq k * cNormSq a * cNormSq b) =
      (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + 1) ∧
    Real.sqrt (2 / 3 : ℝ) < (n : ℝ) / Real.sqrt ((n : ℝ) ^ 2 + 1) := by
  intro p q k a b raw
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨by simp [cDot, p, a], by simp [cDot, q, b], ?_, ?_⟩
  · have hk : rNormSq k = (n : ℝ) ^ 2 + 1 := by simp [rNormSq, k, p, q]; ring
    have ha : cNormSq a = 1 := by simp [cNormSq, a]
    have hb : cNormSq b = 1 := by simp [cNormSq, b]
    have hproj : lerayProj k raw = ![0, 0, (n : ℂ)] := by
      funext i; fin_cases i <;> simp [lerayProj, cDot, raw, k, p, q, a, b]
    have hp_sq : cNormSq (lerayProj k raw) = (n : ℝ) ^ 2 := by
      rw [hproj]; simp [cNormSq]; ring
    rw [hp_sq, hk, ha, hb]
    ring
  · have hden : (0 : ℝ) < Real.sqrt ((n : ℝ) ^ 2 + 1) := by positivity
    rw [lt_div_iff₀ hden, ← Real.sqrt_mul (by norm_num)]
    have hsq : (2 / 3 : ℝ) * ((n : ℝ) ^ 2 + 1) < (n : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt ((2 / 3 : ℝ) * ((n : ℝ) ^ 2 + 1))
        < Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
      _ = (n : ℝ) := Real.sqrt_sq (by linarith)

/-- Refutation 5b (Scalar Threshold Ordering via Cyclic Shear):
Scalar threshold inequality proving `C_2 * 2 pi * sqrt(3 / 2) < 1 / (pi * sqrt 3)` for
`C_2 = 20784 / 2^20`. This compares the `H^1` enstrophy threshold against the orthogonal-pair
Wiener threshold on the 3-component cyclic shear; any global continuation basin comparison
remains conditional on a general-angle Hermitian-paired Wiener bilinear estimate. -/
theorem cyclic_shear_scalar_threshold_refutation :
    let C2 : ℝ := 20784 / (2 : ℝ) ^ 20
    C2 * (2 * Real.pi) * Real.sqrt (3 / 2 : ℝ) < 1 / (Real.pi * Real.sqrt 3) := by
  intro C2
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hden : (0 : ℝ) < Real.pi * Real.sqrt 3 := by positivity
  rw [lt_div_iff₀ hden]
  have hsq3 : Real.sqrt (3 / 2 : ℝ) * Real.sqrt 3 = 3 / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num), div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num)]
  have hrew : C2 * (2 * Real.pi) * Real.sqrt (3 / 2 : ℝ) * (Real.pi * Real.sqrt 3) =
      C2 * (2 * Real.pi ^ 2) * (Real.sqrt (3 / 2 : ℝ) * Real.sqrt 3) := by ring
  rw [hrew, hsq3]
  have hsqrt2 : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.414)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdiv : (3 : ℝ) / Real.sqrt 2 < 3 / 1.414 := by
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hsqrt2
  have hpi2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  have hC2_pos : (0 : ℝ) < C2 := by norm_num [C2]
  have hstep1 : C2 * (2 * Real.pi ^ 2) * (3 / Real.sqrt 2) <
      C2 * (2 * (3.1416 : ℝ) ^ 2) * (3 / 1.414) := by
    have h1 : C2 * (2 * Real.pi ^ 2) < C2 * (2 * (3.1416 : ℝ) ^ 2) := by nlinarith
    have h2 : (0 : ℝ) < C2 * (2 * Real.pi ^ 2) := by positivity
    nlinarith
  have hnum : C2 * (2 * (3.1416 : ℝ) ^ 2) * (3 / 1.414) < 1 := by norm_num [C2]
  linarith

/-- Positive Bridge 5a (The Three Exact Polynomial SOS Identities for Paired-Frequency Wiener):
Completely derivative-free algebraic witnesses establishing the sharp bound `2 / (3 sqrt 3)`. -/
theorem paired_frequency_sos_identities (x : ℝ) :
    (4 * (1 + x) ^ 3 - 27 * x = (2 * x - 1) ^ 2 * (x + 4)) ∧
    ((1 - x) * (1 + 2 * x) ^ 2 = 1 + 3 * x - 4 * x ^ 3) ∧
    ((1 + 2 * x) ^ 2 - 8 * x = (1 - 2 * x) ^ 2) := by
  exact ⟨by ring, by ring, by ring⟩

/-- Positive Bridge 5b (Derivative-Free Peak SOS Inequality):
Proves the sharp squared rational peak bound `27 * r^2 <= 4 * (1 + r^2)^3` (equivalently
`r^2 / (1 + r^2)^3 <= 4 / 27`, attaining equality at `r = 1 / sqrt 2`) directly from the
first SOS identity in `paired_frequency_sos_identities`. -/
theorem paired_frequency_rho_peak_bound (r : ℝ) :
    27 * r ^ 2 ≤ 4 * (1 + r ^ 2) ^ 3 := by
  have h := (paired_frequency_sos_identities (r ^ 2)).1
  have hnn : 0 ≤ (2 * r ^ 2 - 1) ^ 2 * (r ^ 2 + 4) := by positivity
  linarith

/-- Positive Bridge 5c (Derivative-Free Cubic SOS Envelope Bound):
For every `x >= -1`, `(1 - x) * (1 + 2 * x)^2 <= 2` via the exact sum-of-squares factorization
`2 - (1 - x) * (1 + 2 * x)^2 = (2 * x - 1)^2 * (x + 1) >= 0`, attaining exact equality at
`x = 1 / 2`. -/
theorem paired_frequency_cubic_sos_bound (x : ℝ) (hx : -1 ≤ x) :
    (1 - x) * (1 + 2 * x) ^ 2 ≤ 2 := by
  have h : 2 - (1 - x) * (1 + 2 * x) ^ 2 = (2 * x - 1) ^ 2 * (x + 1) := by ring
  have hnn : 0 ≤ (2 * x - 1) ^ 2 * (x + 1) := by
    exact mul_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- Real 3-vector dot product. -/
def rDot (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Real 3-vector cross product. -/
def rCross (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- Real Leray projection `P_k v = v - ((k . v) / |k|^2) k`. -/
noncomputable def rLerayProj (k v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => v i - (rDot k v / rNormSq k) * k i

/-- Symmetrized paired-mode advection interaction `(a . q) b + (b . p) a`. -/
def pairedAdvection (p q a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => rDot a q * b i + rDot b p * a i

/-- Orthogonal Parseval identity in `R^3`: whenever `p . q = 0`,
`|p|^2 |q|^2 |v|^2 = |q|^2 (v . p)^2 + |p|^2 (v . q)^2 + (v . (p x q))^2`. -/
private theorem orthogonal_parseval_r3 (p q v : Fin 3 → ℝ) (hpq : rDot p q = 0) :
    rNormSq p * rNormSq q * rNormSq v =
      rNormSq q * (rDot v p) ^ 2 + rNormSq p * (rDot v q) ^ 2 + (rDot v (rCross p q)) ^ 2 := by
  unfold rNormSq rCross
  unfold rDot at hpq ⊢
  linear_combination
    ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) -
      2 * (p 0 * v 0 + p 1 * v 1 + p 2 * v 2) * (q 0 * v 0 + q 1 * v 1 + q 2 * v 2)) * hpq

/-- Real Lagrange cross-projection identity:
`|k|^2 |P_k v|^2 = |k x v|^2` whenever `|k|^2 > 0`. -/
private theorem real_leray_norm_sq_eq_cross (k v : Fin 3 → ℝ) (hk : 0 < rNormSq k) :
    rNormSq k * rNormSq (rLerayProj k v) = rNormSq (rCross k v) := by
  have hk0 : rNormSq k ≠ 0 := ne_of_gt hk
  have hk0' : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 ≠ 0 := hk0
  unfold rLerayProj rNormSq rDot rCross
  field_simp [hk0']
  ring

/-- Core orthogonal-triad projected-interaction bound: for any orthogonal wavevectors
`p, q : Fin 3 -> R` (`p . q = 0`) with `|q|^2 <= |p|^2` and solenoidal polarizations
`p . a = 0`, `q . b = 0`, the Leray-projected symmetrized interaction `N = (a . q) b + (b . p) a`
satisfies `|(p + q) x N|^2 <= |p|^2 * (|p|^2 + |q|^2) * |a|^2 * |b|^2` by an exact SOS identity. -/
private theorem orthogonal_projected_cross_bound_le (p q a b : Fin 3 → ℝ)
    (hpq : rDot p q = 0) (hpa : rDot p a = 0) (hqb : rDot q b = 0)
    (hqp : rNormSq q ≤ rNormSq p) :
    rNormSq (rCross (p + q) (pairedAdvection p q a b)) ≤
      rNormSq p * (rNormSq p + rNormSq q) * rNormSq a * rNormSq b := by
  by_cases hp0 : rNormSq p = 0
  · have hq0 : rNormSq q = 0 := le_antisymm (hqp.trans hp0.le) (by unfold rNormSq; positivity)
    have hpv : p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0 := by
      unfold rNormSq at hp0; refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
    have hqv : q 0 = 0 ∧ q 1 = 0 ∧ q 2 = 0 := by
      unfold rNormSq at hq0; refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2)]
    simp [rNormSq, rCross, pairedAdvection, rDot, hpv.1, hpv.2.1, hpv.2.2, hqv.1, hqv.2.1, hqv.2.2]
  · by_cases hq0 : rNormSq q = 0
    · have hqv : q 0 = 0 ∧ q 1 = 0 ∧ q 2 = 0 := by
        unfold rNormSq at hq0; refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2)]
      have hbp_sq : (rDot b p) ^ 2 ≤ rNormSq b * rNormSq p := by
        unfold rDot rNormSq
        nlinarith [sq_nonneg (b 0 * p 1 - b 1 * p 0),
          sq_nonneg (b 1 * p 2 - b 2 * p 1), sq_nonneg (b 2 * p 0 - b 0 * p 2)]
      have hcr : rNormSq (rCross (p + q) (pairedAdvection p q a b)) =
          (rDot b p) ^ 2 * rNormSq p * rNormSq a := by
        have hpa' : p 0 * a 0 + p 1 * a 1 + p 2 * a 2 = 0 := hpa
        set c := rDot b p
        have hN : pairedAdvection p q a b = fun i => c * a i := by
          funext i; unfold pairedAdvection rDot
          simp only [hqv.1, hqv.2.1, hqv.2.2, mul_zero, add_zero, zero_mul, zero_add, c, rDot]
        rw [hN]
        have hLag : rNormSq (rCross p a) = rNormSq p * rNormSq a - (rDot p a) ^ 2 := by
          unfold rNormSq rCross rDot; ring
        have hscale : rNormSq (rCross (p + q) (fun i => c * a i)) = c ^ 2 * rNormSq (rCross p a) := by
          unfold rNormSq rCross
          simp only [Pi.add_apply, hqv.1, hqv.2.1, hqv.2.2, add_zero]
          ring
        rw [hscale, hLag, hpa]
        ring
      rw [hcr, hq0, add_zero]
      have ha_nn : 0 ≤ rNormSq a := by unfold rNormSq; positivity
      have hp_nn : 0 ≤ rNormSq p := by unfold rNormSq; positivity
      nlinarith [mul_nonneg hp_nn ha_nn]
    · have hp_pos : 0 < rNormSq p := lt_of_le_of_ne (by unfold rNormSq; positivity) (Ne.symm hp0)
      have hq_pos : 0 < rNormSq q := lt_of_le_of_ne (by unfold rNormSq; positivity) (Ne.symm hq0)
      set P2 := rNormSq p
      set Q2 := rNormSq q
      set e3 := rCross p q
      set N := pairedAdvection p q a b
      have ha_par : P2 * Q2 * rNormSq a = P2 * (rDot a q) ^ 2 + (rDot a e3) ^ 2 := by
        have h := orthogonal_parseval_r3 p q a hpq
        have hap : rDot a p = 0 := by unfold rDot at hpa ⊢; linarith
        simpa [P2, Q2, e3, hap] using h
      have hb_par : P2 * Q2 * rNormSq b = Q2 * (rDot b p) ^ 2 + (rDot b e3) ^ 2 := by
        have h := orthogonal_parseval_r3 p q b hpq
        have hbq : rDot b q = 0 := by unfold rDot at hqb ⊢; linarith
        simpa [P2, Q2, e3, hbq] using h
      have hlin : rDot N e3 = rDot a q * rDot b e3 + rDot b p * rDot a e3 := by
        dsimp only [N]; unfold pairedAdvection; unfold rDot; ring
      have hcross_p : rDot (rCross (p + q) N) p = rDot a q * rDot b e3 + rDot b p * rDot a e3 := by
        have htriple : rDot (rCross (p + q) N) p = rDot N (rCross p q) := by
          unfold rDot rCross; simp only [Pi.add_apply]; ring
        rw [htriple]; exact hlin
      have hcross_q : rDot (rCross (p + q) N) q = -(rDot a q * rDot b e3 + rDot b p * rDot a e3) := by
        have htriple : rDot (rCross (p + q) N) q = -rDot N (rCross p q) := by
          unfold rDot rCross; simp only [Pi.add_apply]; ring
        rw [htriple]; exact congrArg Neg.neg hlin
      have hcross_e3 : rDot (rCross (p + q) N) e3 = (P2 - Q2) * rDot a q * rDot b p := by
        have hbinet : rDot (rCross (p + q) N) (rCross p q) =
            rDot (p + q) p * rDot N q - rDot (p + q) q * rDot N p := by
          unfold rDot rCross; ring
        have hdp : rDot (p + q) p = P2 := by
          dsimp only [P2]; unfold rNormSq; unfold rDot at hpq ⊢; simp only [Pi.add_apply]; linarith
        have hdq : rDot (p + q) q = Q2 := by
          dsimp only [Q2]; unfold rNormSq; unfold rDot at hpq ⊢; simp only [Pi.add_apply]; linarith
        have hNq : rDot N q = rDot b p * rDot a q := by
          dsimp only [N]; unfold pairedAdvection; unfold rDot at hqb ⊢
          linear_combination (a 0 * q 0 + a 1 * q 1 + a 2 * q 2) * hqb
        have hNp : rDot N p = rDot a q * rDot b p := by
          dsimp only [N]; unfold pairedAdvection; unfold rDot at hpa ⊢
          linear_combination (b 0 * p 0 + b 1 * p 1 + b 2 * p 2) * hpa
        dsimp only [e3]
        rw [hbinet, hdp, hdq, hNq, hNp]
        ring
      have hcross_par : P2 * Q2 * rNormSq (rCross (p + q) N) =
          (P2 + Q2) * (rDot a q * rDot b e3 + rDot b p * rDot a e3) ^ 2 +
            (P2 - Q2) ^ 2 * (rDot a q) ^ 2 * (rDot b p) ^ 2 := by
        have h := orthogonal_parseval_r3 p q (rCross (p + q) N) hpq
        rw [hcross_p, hcross_q, hcross_e3] at h
        calc P2 * Q2 * rNormSq (rCross (p + q) N)
            = Q2 * (rDot a q * rDot b e3 + rDot b p * rDot a e3) ^ 2 +
              P2 * (-(rDot a q * rDot b e3 + rDot b p * rDot a e3)) ^ 2 +
              ((P2 - Q2) * rDot a q * rDot b p) ^ 2 := h
          _ = _ := by ring
      have hsos :
          P2 ^ 2 * Q2 ^ 2 * (P2 + Q2) * rNormSq a * rNormSq b -
            P2 * Q2 ^ 2 * rNormSq (rCross (p + q) N) =
          (P2 + Q2) * (rDot a e3 * rDot b e3 - Q2 * rDot a q * rDot b p) ^ 2 +
            (P2 + Q2) * (P2 - Q2) * (rDot a q) ^ 2 * (rDot b e3) ^ 2 +
            2 * Q2 ^ 2 * (P2 - Q2) * (rDot a q) ^ 2 * (rDot b p) ^ 2 := by
        have hmul_ab : (P2 * Q2 * rNormSq a) * (P2 * Q2 * rNormSq b) =
            (P2 * (rDot a q) ^ 2 + (rDot a e3) ^ 2) * (Q2 * (rDot b p) ^ 2 + (rDot b e3) ^ 2) := by
          rw [ha_par, hb_par]
        linear_combination
          (P2 + Q2) * hmul_ab - Q2 * hcross_par
      have hdiff_nn : 0 ≤ P2 - Q2 := sub_nonneg.mpr hqp
      have hrhs_nn : 0 ≤
          (P2 + Q2) * (rDot a e3 * rDot b e3 - Q2 * rDot a q * rDot b p) ^ 2 +
            (P2 + Q2) * (P2 - Q2) * (rDot a q) ^ 2 * (rDot b e3) ^ 2 +
            2 * Q2 ^ 2 * (P2 - Q2) * (rDot a q) ^ 2 * (rDot b p) ^ 2 := by
        positivity
      have hscale_pos : 0 < P2 * Q2 ^ 2 := by positivity
      have hle_scaled :
          P2 * Q2 ^ 2 * rNormSq (rCross (p + q) N) ≤
            P2 * Q2 ^ 2 * (P2 * (P2 + Q2) * rNormSq a * rNormSq b) := by
        linarith
      exact le_of_mul_le_mul_left hle_scaled hscale_pos

/-- Positive Bridge 5d-general (Sharp Leray-Projected Bound for Orthogonal Solenoidal Pairs):
For ANY orthogonal real wavevectors `p, q : Fin 3 -> R` (`p . q = 0`, `|p + q|^2 > 0`) and ANY
real solenoidal polarizations `a, b : Fin 3 -> R` (`p . a = 0`, `q . b = 0`), the ACTUAL
Leray-projected symmetrized nonlinear interaction `P_{p+q}((a . q) b + (b . p) a)` satisfies:
  `27 * |p|^2 * |q|^2 * |P_{p+q}((a . q) b + (b . p) a)|^2 <= 4 * |p + q|^6 * |a|^2 * |b|^2`,
i.e. the paired-Wiener quotient is unconditionally bounded by `2 / (3 sqrt 3)`. -/
theorem paired_frequency_orthogonal_projected_bound (p q a b : Fin 3 → ℝ)
    (hpq : rDot p q = 0) (hpq_pos : 0 < rNormSq (p + q))
    (hpa : rDot p a = 0) (hqb : rDot q b = 0) :
    27 * rNormSq p * rNormSq q * rNormSq (rLerayProj (p + q) (pairedAdvection p q a b)) ≤
      4 * (rNormSq (p + q)) ^ 3 * rNormSq a * rNormSq b := by
  have hsum_sq : rNormSq (p + q) = rNormSq p + rNormSq q := by
    unfold rNormSq
    unfold rDot at hpq
    simp only [Pi.add_apply]
    linear_combination 2 * hpq
  have hproj := real_leray_norm_sq_eq_cross (p + q) (pairedAdvection p q a b) hpq_pos
  have hbound : rNormSq (rLerayProj (p + q) (pairedAdvection p q a b)) ≤
      max (rNormSq p) (rNormSq q) * rNormSq a * rNormSq b := by
    rcases le_total (rNormSq q) (rNormSq p) with hqp | hpq_le
    · rw [max_eq_left hqp]
      have hc := orthogonal_projected_cross_bound_le p q a b hpq hpa hqb hqp
      rw [← hsum_sq, ← hproj] at hc
      have hmul : rNormSq (p + q) * rNormSq (rLerayProj (p + q) (pairedAdvection p q a b)) ≤
          rNormSq (p + q) * (rNormSq p * rNormSq a * rNormSq b) := by linarith
      exact le_of_mul_le_mul_left hmul hpq_pos
    · rw [max_eq_right hpq_le]
      have hqp0 : rDot q p = 0 := by unfold rDot at hpq ⊢; linarith
      have hc := orthogonal_projected_cross_bound_le q p b a hqp0 hqb hpa hpq_le
      have hadd_comm : q + p = p + q := add_comm q p
      have hadv_comm : pairedAdvection q p b a = pairedAdvection p q a b := by
        funext i; unfold pairedAdvection; ring
      rw [hadd_comm, hadv_comm, add_comm (rNormSq q) (rNormSq p), ← hsum_sq, ← hproj] at hc
      have hmul : rNormSq (p + q) * rNormSq (rLerayProj (p + q) (pairedAdvection p q a b)) ≤
          rNormSq (p + q) * (rNormSq q * rNormSq a * rNormSq b) := by linarith
      exact le_of_mul_le_mul_left hmul hpq_pos
  have hpeak : 27 * rNormSq p * rNormSq q * max (rNormSq p) (rNormSq q) ≤
      4 * (rNormSq p + rNormSq q) ^ 3 := by
    have hp_nn : 0 ≤ rNormSq p := by unfold rNormSq; positivity
    have hq_nn : 0 ≤ rNormSq q := by unfold rNormSq; positivity
    rcases le_total (rNormSq q) (rNormSq p) with hqp | hpq_le
    · rw [max_eq_left hqp]
      have h1 : 4 * (rNormSq p + rNormSq q) ^ 3 - 27 * rNormSq p ^ 2 * rNormSq q =
          (rNormSq p - 2 * rNormSq q) ^ 2 * (4 * rNormSq p + rNormSq q) := by ring
      have hnn : 0 ≤ (rNormSq p - 2 * rNormSq q) ^ 2 * (4 * rNormSq p + rNormSq q) := by positivity
      linarith
    · rw [max_eq_right hpq_le]
      have h1 : 4 * (rNormSq p + rNormSq q) ^ 3 - 27 * rNormSq p * rNormSq q ^ 2 =
          (rNormSq q - 2 * rNormSq p) ^ 2 * (4 * rNormSq q + rNormSq p) := by ring
      have hnn : 0 ≤ (rNormSq q - 2 * rNormSq p) ^ 2 * (4 * rNormSq q + rNormSq p) := by positivity
      linarith
  have hp_nn : 0 ≤ rNormSq p := by unfold rNormSq; positivity
  have hq_nn : 0 ≤ rNormSq q := by unfold rNormSq; positivity
  have ha_nn : 0 ≤ rNormSq a := by unfold rNormSq; positivity
  have hb_nn : 0 ≤ rNormSq b := by unfold rNormSq; positivity
  have h1 : 27 * rNormSq p * rNormSq q * rNormSq (rLerayProj (p + q) (pairedAdvection p q a b)) ≤
      27 * rNormSq p * rNormSq q * (max (rNormSq p) (rNormSq q) * rNormSq a * rNormSq b) :=
    mul_le_mul_of_nonneg_left hbound (by positivity)
  have h2 : 27 * rNormSq p * rNormSq q * (max (rNormSq p) (rNormSq q) * rNormSq a * rNormSq b) =
      (27 * rNormSq p * rNormSq q * max (rNormSq p) (rNormSq q)) * (rNormSq a * rNormSq b) := by ring
  have h3 : (27 * rNormSq p * rNormSq q * max (rNormSq p) (rNormSq q)) * (rNormSq a * rNormSq b) ≤
      (4 * (rNormSq p + rNormSq q) ^ 3) * (rNormSq a * rNormSq b) :=
    mul_le_mul_of_nonneg_right hpeak (mul_nonneg ha_nn hb_nn)
  rw [hsum_sq]
  linarith

/-- Positive Bridge 5d (Exact Integer Lattice Sharpness Witness for `2 / (3 sqrt 3)`):
On the orthogonal integer wavevectors `p = (1, 1, 0)` (`|p|^2 = 2`) and `q = (0, 0, 1)`
(`|q|^2 = 1`), with solenoidal real polarizations `a = (1, -1, 0)` (`p . a = 0`, `|a|^2 = 2`)
and `b = (1, 1, 0)` (`q . b = 0`, `|b|^2 = 2`), the ACTUAL Leray-projected symmetrized
nonlinear interaction is `P_{p+q}((a . q) b + (b . p) a) = (2, -2, 0)` (strictly nonzero,
norm squared `8`), attaining exact equality in `paired_frequency_orthogonal_projected_bound`
with projected paired-Wiener quotient `2 / (3 sqrt 3)`. -/
theorem paired_frequency_lattice_equality_witness :
    let p : Fin 3 → ℝ := ![1, 1, 0]
    let q : Fin 3 → ℝ := ![0, 0, 1]
    let a : Fin 3 → ℝ := ![1, -1, 0]
    let b : Fin 3 → ℝ := ![1, 1, 0]
    let projN : Fin 3 → ℝ := rLerayProj (p + q) (pairedAdvection p q a b)
    (rDot p q = 0 ∧ rDot p a = 0 ∧ rDot q b = 0) ∧
    (rNormSq p = 2 ∧ rNormSq q = 1 ∧ rNormSq (p + q) = 3 ∧
      rNormSq a = 2 ∧ rNormSq b = 2 ∧ rNormSq projN = 8) ∧
    (27 * rNormSq p * rNormSq q * rNormSq projN =
      4 * (rNormSq (p + q)) ^ 3 * rNormSq a * rNormSq b) ∧
    ((Real.sqrt (rNormSq p) * Real.sqrt (rNormSq q) * Real.sqrt (rNormSq projN)) /
      ((rNormSq (p + q)) ^ (3 / 2 : ℝ) * Real.sqrt (rNormSq a) * Real.sqrt (rNormSq b)) =
      2 / (3 * Real.sqrt 3)) := by
  intro p q a b projN
  have hpq : rDot p q = 0 := by simp [rDot, p, q]
  have hpa : rDot p a = 0 := by simp [rDot, p, a]
  have hqb : rDot q b = 0 := by simp [rDot, q, b]
  have hp : rNormSq p = 2 := by simp [rNormSq, p]; norm_num
  have hq : rNormSq q = 1 := by simp [rNormSq, q]
  have hpqs : rNormSq (p + q) = 3 := by simp [rNormSq, p, q]; norm_num
  have ha : rNormSq a = 2 := by simp [rNormSq, a]; norm_num
  have hb : rNormSq b = 2 := by simp [rNormSq, b]; norm_num
  have hprojN : rNormSq projN = 8 := by
    have hdotN : rDot (p + q) (pairedAdvection p q a b) = 0 := by
      simp [rDot, pairedAdvection, p, q, a, b]
    have hNsq : rNormSq (pairedAdvection p q a b) = 8 := by
      simp [rNormSq, pairedAdvection, rDot, p, q, a, b]; norm_num
    have hpeq : projN = pairedAdvection p q a b := by
      funext i; simp [projN, rLerayProj, hdotN]
    rw [hpeq, hNsq]
  refine ⟨⟨hpq, hpa, hqb⟩, ⟨hp, hq, hpqs, ha, hb, hprojN⟩, ?_, ?_⟩
  · rw [hp, hq, hpqs, ha, hprojN]; norm_num
  · rw [hp, hq, hpqs, ha, hprojN, Real.sqrt_one]
    have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    have h3pow : (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 3 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [h8, h3pow]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hs2, hs3]

/-- Positive Bridge 5e (Scalar AM-GM Inequality):
Elementary scalar bound `2 x y <= x^2 + y^2` (equivalent to `x y / (x^2 + y^2) <= 1 / 2` for
`(x, y) != (0, 0)`). Any `W(u(T)) < 2 nu` global continuation threshold remains conditional on a
separate Leray-projected convolution estimate and Wiener trapping inequality. -/
theorem symmetrized_complex_multiplier_half (x y : ℝ) :
    2 * (x * y) ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

-- ============================================================================
-- H6: Collocation Endpoint Superconvergence vs. Continuous-Time Residual Floor
-- ============================================================================

/-- Refutation 6a (Explicit Collocation Interpolant Continuous-Time Residual Identity):
On the scalar test ODE `y'(t) = t^m` over `[0, h]`, let `c_1, ..., c_m` be any `m` nodes and
define the explicit degree-`< m` interpolant `q(z) = z^m - prod_{i=1}^m (z - c_i)` (which is the
unique degree-`< m` collocation derivative polynomial when the nodes `c_i` are distinct).
Then `p'(h z) = h^m q(z)` satisfies:
1. Exact collocation at every node `z = c_i`: `p'(h c_i) - (h c_i)^m = 0`;
2. Exact continuous residual identity `p'(h z) - (h z)^m = -h^m * prod_{i=1}^m (z - c_i)`;
3. Strictly nonzero continuous residual at every non-node `z`, scaling as `Theta(h^m)`.
(Gauss-Legendre nodes plus `p(0) = 0` suffice for exact endpoint cancellation in the 2-stage
example, proved below in `gauss_legendre_two_stage_endpoint_exact_with_nonzero_residual`.) -/
theorem gauss_legendre_collocation_continuous_residual_floor (m : ℕ) (c : Fin m → ℝ) (h : ℝ)
    (hh : 0 < h) :
    let q : ℝ → ℝ := fun z => z ^ m - ∏ i : Fin m, (z - c i)
    let res : ℝ → ℝ := fun z => h ^ m * q z - (h * z) ^ m
    (∀ j : Fin m, res (c j) = 0) ∧
    (∀ z : ℝ, res z = -(h ^ m * ∏ i : Fin m, (z - c i))) ∧
    (∀ z : ℝ, (∀ i : Fin m, z ≠ c i) → res z ≠ 0) := by
  intro q res
  have hres : ∀ z : ℝ, res z = -(h ^ m * ∏ i : Fin m, (z - c i)) := by
    intro z
    dsimp [res, q]
    rw [mul_pow]
    ring
  refine ⟨?_, hres, ?_⟩
  · intro j
    rw [hres]
    have hprod : (∏ i : Fin m, (c j - c i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (sub_self (c j))
    rw [hprod, mul_zero, neg_zero]
  · intro z hz
    rw [hres]
    have hhm : h ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hh)
    have hprod : (∏ i : Fin m, (z - c i)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      exact sub_ne_zero.mpr (hz i)
    exact neg_ne_zero.mpr (mul_ne_zero hhm hprod)

/-- Refutation 6b (Exact 2-Stage Gauss-Legendre Endpoint Cancellation vs. `Theta(h^2)` Residual):
For `m = 2`, `h > 0`, and the 2-stage Gauss-Legendre nodes `c_1 = 1/2 - 1 / (2 sqrt 3)`,
`c_2 = 1/2 + 1 / (2 sqrt 3)`, the degree-2 polynomial `p(t) = h t^2 / 2 - h^2 t / 6` satisfies:
1. Initial condition `p(0) = 0` and exact derivative `HasDerivAt p (h t - h^2 / 6) t`;
2. Exact collocation at both Gauss-Legendre nodes: `p'(h c_1) = (h c_1)^2` and
   `p'(h c_2) = (h c_2)^2`;
3. Exact endpoint superconvergence: `p(h) = h^3 / 3` (zero endpoint error vs. `y(h) = h^3 / 3`);
4. Strictly nonzero `Theta(h^2)` continuous residual away from the nodes:
   `p'(0) - 0^2 = -h^2 / 6 != 0` and `p'(h / 2) - (h / 2)^2 = h^2 / 12 != 0`. -/
theorem gauss_legendre_two_stage_endpoint_exact_with_nonzero_residual (h : ℝ) (hh : 0 < h) :
    let c1 : ℝ := 1 / 2 - 1 / (2 * Real.sqrt 3)
    let c2 : ℝ := 1 / 2 + 1 / (2 * Real.sqrt 3)
    let p : ℝ → ℝ := fun t => h * t ^ 2 / 2 - h ^ 2 * t / 6
    let p' : ℝ → ℝ := fun t => h * t - h ^ 2 / 6
    p 0 = 0 ∧
    (∀ t : ℝ, HasDerivAt p (p' t) t) ∧
    p' (h * c1) = (h * c1) ^ 2 ∧
    p' (h * c2) = (h * c2) ^ 2 ∧
    p h = h ^ 3 / 3 ∧
    (p' 0 - 0 ^ 2 = -(h ^ 2 / 6) ∧ p' 0 - 0 ^ 2 ≠ 0) ∧
    (p' (h / 2) - (h / 2) ^ 2 = h ^ 2 / 12 ∧ p' (h / 2) - (h / 2) ^ 2 ≠ 0) := by
  intro c1 c2 p p'
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hc1_root : c1 ^ 2 - c1 + 1 / 6 = 0 := by
    dsimp only [c1]
    field_simp [hs3_ne]
    nlinarith [hsq3]
  have hc2_root : c2 ^ 2 - c2 + 1 / 6 = 0 := by
    dsimp only [c2]
    field_simp [hs3_ne]
    nlinarith [hsq3]
  have hderiv : ∀ t : ℝ, HasDerivAt p (p' t) t := by
    intro t
    have h1 : HasDerivAt (fun x => h * x ^ 2 / 2) (h * t) t := by
      have hd := (((hasDerivAt_pow 2 t).const_mul h).div_const 2)
      refine hd.congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun x => h ^ 2 * x / 6) (h ^ 2 / 6) t := by
      have hd := (((hasDerivAt_id t).const_mul (h ^ 2)).div_const 6)
      refine hd.congr_deriv ?_
      ring
    exact h1.fun_sub h2
  have hh2_ne : h ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hh)
  refine ⟨by simp [p], hderiv, ?_, ?_, by dsimp [p]; ring,
    ⟨by dsimp [p']; ring, by dsimp [p']; linarith [sq_pos_of_pos hh]⟩,
    ⟨by dsimp [p']; ring, by dsimp [p']; linarith [sq_pos_of_pos hh]⟩⟩
  · dsimp only [p']
    linear_combination -(h ^ 2) * hc1_root
  · dsimp only [p']
    linear_combination -(h ^ 2) * hc2_root

end Navier.ResidualSymmetryHandoffHypotheses
