import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# Competing-Hypotheses Formalization for Multivariate Trigonometric Supremum,
# Trace-Free Strain Spectral Bounds, and Spatial-Patch Positivity (Lean 4)

Formalizes and refutes six sharp competing hypotheses for exact fixed-width
verification of multivariate periodic and spatial-patch positivity on `T^3`
and `[a, b]^d`, paired with the positive algebraic soundness bridges that
underpin zero-allocation Tier-1 verification:

1. **H1 (Multivariate Fejer-Riesz / Nondegenerate Same-Span Obstruction):**
   - Refutation (`motzkin_bidegree2_moment_psd`, `motzkin_nondegenerate_bidegree2_separator`,
     `fixtureTrig_pos`, `fixtureTrig_strictly_positive_yet_no_same_span_sos`):
     defines the exact integer bidegree-`(2, 2)` moment functional `M2`, proves
     `M2(q^2) >= 0` for every real bidegree-`(2, 2)` polynomial `q(t, u)` via an
     exact 7-square Cholesky identity (hence `M2(sum q_r^2) >= 0`), proves
     `0 < 1036 / 1024000 <= fixtureTrig theta phi` for all real angles `(theta, phi)`
     (including angles excluded by the Cayley chart), and proves
     `M2(1024000 * m + 1000 * perturb + 1036 * den) = -1810328 < 0`, ruling out
     every same-span Fourier SOS certificate even at `10^(-3)` relative slack.
   - Positive bridge (`motzkin_degree3_sos_identity`): proves the exact 3-square
     span-3 identity `(1 + t^2) * M(t, u) = (1 - t^2 u^2)^2 + (t - t u^2)^2 + (t u - t^3 u)^2`.

2. **H2 (Trace-Free 3x3 Strain Invariants & Double-Contact Collapse vs. Direct Matrix SOS):**
   - Refutation 1 (`naive_quadratic_invariant_false_refusal`): at `S = diag(1, 1, -2)`
     and `Lambda = 1`, `Lambda I - S >= 0` yet `Lambda^2 - c = -2 < 0`.
   - Refutation 2 (`neither_trace_free_invariant_redundant`): dropping `e_2` accepts
     `diag(1, 1, -2)` at `Lambda = 0`; dropping `e_3` accepts `diag(2, -1, -1)` at `Lambda = 1`.
   - Refutation 3 (`trace_free_double_contact_margin_collapse`): exact sharp lower
     bounds `6 Lambda delta - 3 delta^2 <= e_2 <= 3 Lambda^2` and
     `3 Lambda delta^2 - 2 delta^3 <= e_3 <= Lambda^3`, attained at `(delta, delta, 3 Lambda - 2 delta)`.
   - Positive bridges (`trace_free_eigenvalue_invariants_iff`,
     `rotating_strain_rank1_beats_frobenius_by_two`, `hermitian_dd_quadratic_form_nonneg`):
     exact corrected equivalence, exact 2x tightening over Frobenius on `S = I - 3 n n^T`,
     and exact Hermitian rowwise `l1`-DD nonnegativity.

3. **H3 (Interval-Box Midpoint-Splitting Excess vs. Phase-Aware Output Box):**
   - Refutation (`interval_box_midpoint_splitting_excess`): on
     `G_t(x) = 1 + cos(2 pi x) + t sin(2 pi x)` (`|t| <= rho`), exact robust supremum
     is `1 + sqrt(1 + rho^2) <= 2 + rho^2 / 2`, whereas midpoint + perturbation screen
     gives `2 + rho`, losing `>= rho - rho^2 / 2 > 488 / 10^6` at `rho = 1 / 2048`.
   - Positive bridge (`exact_output_box_norm_elimination`): proves exact tight
     pointwise elimination `sum (G0_j + Delta_j)^2 <= sum (|G0_j| + d_j)^2`.

4. **H4 (Linear Cap Putinar Corner-Contact Obstruction vs. Weierstrass Quadrant Chart):**
   - Refutation 1 (`linear_cap_putinar_corner_contact_obstruction`): proves
     `f(x, y) = p(x) p(y)` (`p(x) = cos(2 pi x) + sin(2 pi x) - 1 >= 0` on `[0, 1/4]`)
     admits no globally nonnegative decomposition `sigma_0 + p(x) sigma_1 + p(y) sigma_2`
     with `sigma_1, sigma_2` continuous on axes and differentiable along `(s, -s)` at `0`.
   - Refutation 2 (`diagonal_square_defeats_interior_bernstein_controls`): proves the
     degree-`(2, 2)` middle Bernstein control `(1, 1)` of `(t1 - t2)^2` on `[a, b]^2`
     equals `-(b - a)^2 / 2 < 0` for every `a < b`.
   - Positive bridge (`weierstrass_quadrant_pullback_exact`): proves exact pole-free
     rational pullback `cos(2 pi x) = (1 - t^2) / (1 + t^2)` and
     `sin(2 pi x) = 2 t / (1 + t^2)` for `t = tan(pi x)`.

5. **H5 (Real Analytic Factor Obstruction vs. Octagonal & Shortened Euclidean Modulus):**
   - Refutation (`real_analytic_factor_symmetric_refutes_sine`): proves every finite sum
     of real-coefficient analytic squares `|q_r(e^(i theta))|^2` is even in `theta`,
     refuting any representation of the strictly positive polynomial `2 + sin theta`.
   - Positive bridges (`octagonal_modulus_bound_sound`, `shortened_euclidean_modulus_sound`):
     proves division-free octagonal charge `256 max(|a|, |b|) + 107 min(|a|, |b|) >= 256 sqrt(a^2 + b^2)`
     and exact shortened Euclidean modulus check `b_ceil^2 <= u^2 - a_ceil^2`.

6. **H6 (Fixed-Width Arithmetic Traps vs. `I320` + `U512` + Outward Dyadic Ingress):**
   - Refutation (`coprime_120bit_lcm_exceeds_512_bits`,
     `fixed_width_overflow_vs_i320_u512_envelope`): proves 5 pairwise-coprime 120-bit
     denominators have `lcm > 2^595 > 2^512`, normalized `F = 128` P1/P2 sums overflow
     `I256` (`4 * 2^256 > 2^256 - 1`) while fitting `I320` (`7 * 2^256 < 2^259 < 2^320`),
     and `a^2 + b^2` overflows signed 512-bit words at `2^255` while `u^2 - a^2` fits `U512`.
   - Positive bridge (`outward_dyadic_ingress_sound`): exact multiplication-only outward
     dyadic rational enclosure soundness.
-/

namespace Navier.TrigPositivityHypotheses

/-! ## H1: Multivariate Fejer-Riesz / Nondegenerate Same-Span Obstruction -/

/-- Twice the separating linear moment functional `2 * ell` on monomials `t^i u^j`
with `0 <= i, j <= 4`. Zero whenever either exponent is odd. -/
def moment2 (i j : ℕ) : ℝ :=
  if i % 2 = 1 ∨ j % 2 = 1 then 0
  else
    match min i j, max i j with
    | 0, 0 => 2
    | 0, 2 => 4
    | 0, 4 => 32
    | 2, 2 => 2
    | 2, 4 => 1
    | 4, 4 => 8
    | _, _ => 0

/-- Exact evaluation of `moment2` on the square of an arbitrary real bidegree-`(2, 2)`
polynomial `q(t, u) = sum_{a,b in {0,1,2}} c_{a,b} t^a u^b`. -/
def moment2OfSq (c : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
    c a1 b1 * c a2 b2 * moment2 (a1.1 + a2.1) (b1.1 + b2.1)

/-- The separating moment functional `2 * ell` is positive semidefinite on every real
bidegree-`(2, 2)` square, proved by an exact 7-square Cholesky decomposition across
its four parity blocks (`det = 5400 * 0 * 0 * 2`, minors `[2, 48, 1080, 5400]`, `[4, 0]`, `[2]`). -/
theorem motzkin_bidegree2_moment_psd (c : Fin 3 → Fin 3 → ℝ) :
    0 ≤ moment2OfSq c := by
  have hid :
      moment2OfSq c =
        2 * (c 0 0 + 2 * c 2 0 + 2 * c 0 2 + c 2 2) ^ 2
          + 24 * (c 2 0 - c 0 2 / 4 - c 2 2 / 8) ^ 2
          + (45 / 2) * (c 0 2 - c 2 2 / 6) ^ 2
          + 5 * (c 2 2) ^ 2
          + (2 * c 1 0 + c 1 2) ^ 2
          + (2 * c 0 1 + c 2 1) ^ 2
          + 2 * (c 1 1) ^ 2 := by
    simp only [moment2OfSq, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, moment2]
    norm_num
    ring
  rw [hid]
  positivity

/-- Corollary: `2 * ell` is nonnegative on every finite weighted sum of real
bidegree-`(2, 2)` squares with nonnegative weights. -/
theorem motzkin_bidegree2_sos_nonneg {R : ℕ} (w : Fin R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (q : Fin R → Fin 3 → Fin 3 → ℝ) :
    0 ≤ ∑ r : Fin R, w r * moment2OfSq (q r) := by
  refine Finset.sum_nonneg ?_
  intro r _
  exact mul_nonneg (hw r) (motzkin_bidegree2_moment_psd (q r))

/-- On the strictly positive nondegenerate bandwidth-2 fixture `F(x, y, z)` restricted to
`z = 0`, the exact integer moments of the Motzkin numerator `m = t^4 u^2 + t^2 u^4 - 3 t^2 u^2 + 1`,
denominator `den = (1 + t^2)^2 (1 + u^2)^2`, and perturbation
`perturb = (1 - t^2)^2 (1 + u^2)^2 + (1 + t^2)^2 (1 - u^2)^2` satisfy
`2 * ell(m) = -2`, `2 * ell(den) = 102`, `2 * ell(perturb) = 132`, and the exact scaled
separation at `10^(-3)` relative slack is `-1810328 < 0`, strictly separating `F` from
the entire bidegree-`(2, 2)` SOS cone. -/
theorem motzkin_nondegenerate_bidegree2_separator :
    let mVal := moment2 4 2 + moment2 2 4 - 3 * moment2 2 2 + moment2 0 0
    let denVal :=
      moment2 0 0 + 2 * moment2 2 0 + moment2 4 0
        + 2 * moment2 0 2 + 4 * moment2 2 2 + 2 * moment2 4 2
        + moment2 0 4 + 2 * moment2 2 4 + moment2 4 4
    let pertVal :=
      2 * (moment2 0 0 + moment2 4 0 + moment2 0 4 + moment2 4 4 - 4 * moment2 2 2)
    mVal = -2 ∧
    denVal = 102 ∧
    pertVal = 132 ∧
    1024 * 1000 * mVal + 1000 * pertVal + 1036 * denVal = -1810328 ∧
    1024 * 1000 * mVal + 1000 * pertVal + 1036 * denVal < 0 := by
  simp only [moment2]
  norm_num

/-- Exact `(i, j)` monomial coefficient of the scaled nondegenerate bandwidth-2 fixture
numerator `P_fix(t, u) = 1024000 * m(t, u) + 1000 * perturb(t, u) + 1036 * den(t, u)`
for `i, j in Fin 5` (`0 <= i, j <= 4`). -/
def fixtureBidegree4Coeff (i j : ℕ) : ℝ :=
  match i, j with
  | 0, 0 => 1024000 + 2000 + 1036
  | 2, 0 => 2 * 1036
  | 4, 0 => 2000 + 1036
  | 0, 2 => 2 * 1036
  | 2, 2 => -3 * 1024000 - 8000 + 4 * 1036
  | 4, 2 => 1024000 + 2 * 1036
  | 0, 4 => 2000 + 1036
  | 2, 4 => 1024000 + 2 * 1036
  | 4, 4 => 2000 + 1036
  | _, _ => 0

/-- Exact `(i, j)` monomial coefficient of a finite weighted sum of squares of bidegree-`(2, 2)`
polynomials `sum_r w_r * (sum_{a, b in Fin 3} q_r(a, b) t^a u^b)^2`. -/
def sosBidegree4Coeff {R : ℕ} (w : Fin R → ℝ) (q : Fin R → Fin 3 → Fin 3 → ℝ) (i j : ℕ) : ℝ :=
  ∑ r : Fin R, w r *
    ∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
      if a1.1 + a2.1 = i ∧ b1.1 + b2.1 = j then q r a1 b1 * q r a2 b2 else 0

/-- Applying the linear moment functional `moment2` to the expanded bidegree-`(4, 4)`
coefficients of any weighted bidegree-`(2, 2)` SOS equals `sum_r w_r * moment2OfSq (q r)`. -/
theorem moment2_of_sosBidegree4Coeff {R : ℕ} (w : Fin R → ℝ)
    (q : Fin R → Fin 3 → Fin 3 → ℝ) :
    (∑ i : Fin 5, ∑ j : Fin 5, sosBidegree4Coeff w q i.1 j.1 * moment2 i.1 j.1) =
      ∑ r : Fin R, w r * moment2OfSq (q r) := by
  have hinner : ∀ (c : Fin 3 → Fin 3 → ℝ),
      (∑ i : Fin 5, ∑ j : Fin 5,
        (∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
          if a1.1 + a2.1 = i.1 ∧ b1.1 + b2.1 = j.1 then c a1 b1 * c a2 b2 else 0)
          * moment2 i.1 j.1) = moment2OfSq c := by
    intro c
    simp only [moment2OfSq, Fin.sum_univ_five, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
      Fin.val_two, moment2]
    norm_num
    ring
  calc
    (∑ i : Fin 5, ∑ j : Fin 5, sosBidegree4Coeff w q i.1 j.1 * moment2 i.1 j.1)
      = ∑ i : Fin 5, ∑ j : Fin 5, ∑ r : Fin R,
          w r * ((∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
            if a1.1 + a2.1 = i.1 ∧ b1.1 + b2.1 = j.1 then q r a1 b1 * q r a2 b2 else 0)
            * moment2 i.1 j.1) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        unfold sosBidegree4Coeff
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ i : Fin 5, ∑ r : Fin R, ∑ j : Fin 5,
          w r * ((∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
            if a1.1 + a2.1 = i.1 ∧ b1.1 + b2.1 = j.1 then q r a1 b1 * q r a2 b2 else 0)
            * moment2 i.1 j.1) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r : Fin R, w r *
          (∑ i : Fin 5, ∑ j : Fin 5,
            (∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
              if a1.1 + a2.1 = i.1 ∧ b1.1 + b2.1 = j.1 then q r a1 b1 * q r a2 b2 else 0)
              * moment2 i.1 j.1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ r : Fin R, w r * moment2OfSq (q r) := by
        refine Finset.sum_congr rfl fun r _ => by rw [hinner]

/-- **Coefficient-level bidegree-`(2, 2)` SOS nonexistence theorem:** NO finite weighted sum
of squares of bidegree-`(2, 2)` polynomials (with `w_r >= 0`) can match the monomial
coefficients of the nondegenerate bandwidth-2 fixture numerator `P_fix(t, u)`. -/
theorem no_bidegree2_sos_for_nondegenerate_fixture {R : ℕ}
    (w : Fin R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (q : Fin R → Fin 3 → Fin 3 → ℝ)
    (hmatch : ∀ i j : Fin 5, sosBidegree4Coeff w q i.1 j.1 = fixtureBidegree4Coeff i.1 j.1) :
    False := by
  have hnonneg : 0 ≤ ∑ i : Fin 5, ∑ j : Fin 5,
      sosBidegree4Coeff w q i.1 j.1 * moment2 i.1 j.1 := by
    rw [moment2_of_sosBidegree4Coeff]
    exact motzkin_bidegree2_sos_nonneg w hw q
  have heq : (∑ i : Fin 5, ∑ j : Fin 5, sosBidegree4Coeff w q i.1 j.1 * moment2 i.1 j.1) =
      ∑ i : Fin 5, ∑ j : Fin 5, fixtureBidegree4Coeff i.1 j.1 * moment2 i.1 j.1 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hmatch i j]
  have hneg : (∑ i : Fin 5, ∑ j : Fin 5, fixtureBidegree4Coeff i.1 j.1 * moment2 i.1 j.1) =
      -1810328 := by
    simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
      fixtureBidegree4Coeff, moment2]
    norm_num
  linarith

section SameSpanTrigPullback

/-- The Motzkin trigonometric polynomial on `T^2` in `(theta, phi)` whose Cayley pullback
at `t = tan(theta/2), u = tan(phi/2)` has numerator `t^4 u^2 + t^2 u^4 - 3 t^2 u^2 + 1`. -/
noncomputable def motzkinTrig (θ φ : ℝ) : ℝ :=
  ((1 - Real.cos θ) ^ 2 * (1 - Real.cos φ) * (1 + Real.cos φ)
    + (1 - Real.cos θ) * (1 + Real.cos θ) * (1 - Real.cos φ) ^ 2
    - 3 * (1 - Real.cos θ) * (1 + Real.cos θ) * (1 - Real.cos φ) * (1 + Real.cos φ)
    + (1 + Real.cos θ) ^ 2 * (1 + Real.cos φ) ^ 2) / 16

/-- The nondegenerate bandwidth-2 strictly positive trigonometric fixture restricted to `z = 0`
at relative slack `1036 / 1024000` (`> 10^{-3}`). -/
noncomputable def fixtureTrig (θ φ : ℝ) : ℝ :=
  motzkinTrig θ φ + ((Real.cos θ) ^ 2 + (Real.cos φ) ^ 2) / 1024 + 1036 / 1024000

/-- Pointwise nonnegativity of `motzkinTrig` on ALL real angles `(theta, phi) in R^2`
(including `theta = pi` and `phi = pi`, which lie outside the Cayley chart), proved via
the exact homogenized 3-square identity after multiplying by `2 = (1 - cos theta) + (1 + cos theta)`. -/
theorem motzkinTrig_nonneg (θ φ : ℝ) : 0 ≤ motzkinTrig θ φ := by
  set a : ℝ := 1 - Real.cos θ
  set b : ℝ := 1 + Real.cos θ
  set c : ℝ := 1 - Real.cos φ
  set d : ℝ := 1 + Real.cos φ
  have ha : 0 ≤ a := by linarith [Real.cos_le_one θ]
  have hb : 0 ≤ b := by linarith [Real.neg_one_le_cos θ]
  have hc : 0 ≤ c := by linarith [Real.cos_le_one φ]
  have hd : 0 ≤ d := by linarith [Real.neg_one_le_cos φ]
  have hid :
      32 * motzkinTrig θ φ =
        b * (b * d - a * c) ^ 2
          + a * (b * (d - c)) ^ 2
          + a * c * d * (b - a) ^ 2 := by
    unfold motzkinTrig
    dsimp only [a, b, c, d]
    ring
  have hrhs :
      0 ≤ b * (b * d - a * c) ^ 2
        + a * (b * (d - c)) ^ 2
        + a * c * d * (b - a) ^ 2 := by
    positivity
  linarith

/-- Global strict positivity of `fixtureTrig` on ALL real angles `(theta, phi) in R^2`
(including angles excluded by the Cayley chart): `fixtureTrig theta phi >= 1036 / 1024000 > 0`. -/
theorem fixtureTrig_pos (θ φ : ℝ) :
    (1036 : ℝ) / 1024000 ≤ fixtureTrig θ φ ∧ 0 < fixtureTrig θ φ := by
  have hm := motzkinTrig_nonneg θ φ
  have hpert : 0 ≤ ((Real.cos θ) ^ 2 + (Real.cos φ) ^ 2) / 1024 := by positivity
  unfold fixtureTrig
  constructor <;> linarith

/-- Complex same-span (`|k| <= 1`) 1D Fourier basis indexed by `Fin 3` (`0 -> e^{-i theta}`,
`1 -> 1`, `2 -> e^{+i theta}`). -/
noncomputable def fourierBasis1 (k : Fin 3) (θ : ℝ) : ℂ :=
  match k.1 with
  | 0 => Complex.ofReal (Real.cos θ) - Complex.I * Complex.ofReal (Real.sin θ)
  | 1 => 1
  | _ => Complex.ofReal (Real.cos θ) + Complex.I * Complex.ofReal (Real.sin θ)

/-- Arbitrary complex same-span (bandwidth-1 in each variable) trigonometric polynomial on `T^2`. -/
noncomputable def sameSpanFourierEval (g : Fin 3 → Fin 3 → ℂ) (θ φ : ℝ) : ℂ :=
  ∑ a : Fin 3, ∑ b : Fin 3, g a b * fourierBasis1 a θ * fourierBasis1 b φ

/-- Real and imaginary polynomial coefficients of `(1 + t^2) * fourierBasis1 k (2 * arctan t)`
in `1, t, t^2`. -/
def cayleyBasis1 (k deg : Fin 3) : ℂ :=
  match k.1, deg.1 with
  | 0, 0 => 1
  | 0, 1 => -2 * Complex.I
  | 0, 2 => -1
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 1
  | _, 0 => 1
  | _, 1 => 2 * Complex.I
  | _, _ => -1

/-- Real bidegree-`(2, 2)` coefficient table of the real part of `(1 + t^2)(1 + u^2) g(2 arctan t, 2 arctan u)`. -/
def cayleyPullbackRe (g : Fin 3 → Fin 3 → ℂ) (i j : Fin 3) : ℝ :=
  (∑ a : Fin 3, ∑ b : Fin 3, g a b * cayleyBasis1 a i * cayleyBasis1 b j).re

/-- Real bidegree-`(2, 2)` coefficient table of the imaginary part of `(1 + t^2)(1 + u^2) g(2 arctan t, 2 arctan u)`. -/
def cayleyPullbackIm (g : Fin 3 → Fin 3 → ℂ) (i j : Fin 3) : ℝ :=
  (∑ a : Fin 3, ∑ b : Fin 3, g a b * cayleyBasis1 a i * cayleyBasis1 b j).im

private theorem cos_two_arctan (t : ℝ) :
    Real.cos (2 * Real.arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
  rw [Real.cos_two_mul, Real.cos_arctan]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos)]
  field_simp
  ring

private theorem sin_two_arctan (t : ℝ) :
    Real.sin (2 * Real.arctan t) = 2 * t / (1 + t ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp
  rw [Real.sq_sqrt (le_of_lt hpos)]

/-- The scaled Cayley pullback of `1024000 * fixtureTrig` equals the exact bidegree-`(4, 4)`
polynomial with coefficients `fixtureBidegree4Coeff`. -/
theorem fixtureTrig_cayley_pullback (t u : ℝ) :
    (1 + t ^ 2) ^ 2 * (1 + u ^ 2) ^ 2 *
      (1024000 * fixtureTrig (2 * Real.arctan t) (2 * Real.arctan u)) =
    ∑ i : Fin 5, ∑ j : Fin 5, fixtureBidegree4Coeff i.1 j.1 * t ^ i.1 * u ^ j.1 := by
  unfold fixtureTrig motzkinTrig
  rw [cos_two_arctan t, cos_two_arctan u]
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two, fixtureBidegree4Coeff]
  have ht : 1 + t ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
  have hu : 1 + u ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < 1 + u ^ 2).ne'
  norm_num
  field_simp
  ring

private theorem cayley_basis1_pullback (k : Fin 3) (t : ℝ) :
    ((1 + t ^ 2 : ℝ) : ℂ) * fourierBasis1 k (2 * Real.arctan t) =
      ∑ i : Fin 3, cayleyBasis1 k i * ((t ^ i.1 : ℝ) : ℂ) := by
  have ht : (1 + t ^ 2 : ℂ) ≠ 0 := by
    have : (1 + t ^ 2 : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
    exact_mod_cast this
  fin_cases k
  · simp only [fourierBasis1, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      cayleyBasis1, cos_two_arctan, sin_two_arctan]
    push_cast
    field_simp
    ring
  · simp only [fourierBasis1, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      cayleyBasis1]
    push_cast
    ring
  · simp only [fourierBasis1, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      cayleyBasis1, cos_two_arctan, sin_two_arctan]
    push_cast
    field_simp
    ring

/-- The Cayley pullback of any complex same-span Fourier squared modulus `|g(theta, phi)|^2`
equals the sum of two real bidegree-`(2, 2)` polynomial squares. -/
theorem sameSpanFourier_normSq_cayley_pullback (g : Fin 3 → Fin 3 → ℂ) (t u : ℝ) :
    (1 + t ^ 2) ^ 2 * (1 + u ^ 2) ^ 2 *
      Complex.normSq (sameSpanFourierEval g (2 * Real.arctan t) (2 * Real.arctan u)) =
    (∑ i : Fin 3, ∑ j : Fin 3, cayleyPullbackRe g i j * t ^ i.1 * u ^ j.1) ^ 2 +
    (∑ i : Fin 3, ∑ j : Fin 3, cayleyPullbackIm g i j * t ^ i.1 * u ^ j.1) ^ 2 := by
  set z : ℂ :=
    ((1 + t ^ 2 : ℝ) : ℂ) * ((1 + u ^ 2 : ℝ) : ℂ) *
      sameSpanFourierEval g (2 * Real.arctan t) (2 * Real.arctan u)
  have hnorm : (1 + t ^ 2) ^ 2 * (1 + u ^ 2) ^ 2 *
      Complex.normSq (sameSpanFourierEval g (2 * Real.arctan t) (2 * Real.arctan u)) =
      z.re ^ 2 + z.im ^ 2 := by
    have hns : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
      simp [Complex.normSq_apply, sq]
    rw [← hns]
    dsimp [z]
    rw [map_mul, map_mul, Complex.normSq_ofReal, Complex.normSq_ofReal]
    ring
  have hz : z = ∑ i : Fin 3, ∑ j : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3, g a b * cayleyBasis1 a i * cayleyBasis1 b j) *
        ((t ^ i.1 : ℝ) : ℂ) * ((u ^ j.1 : ℝ) : ℂ) := by
    dsimp [z]
    unfold sameSpanFourierEval
    simp only [Fin.sum_univ_three]
    have h0t := cayley_basis1_pullback 0 t
    have h1t := cayley_basis1_pullback 1 t
    have h2t := cayley_basis1_pullback 2 t
    have h0u := cayley_basis1_pullback 0 u
    have h1u := cayley_basis1_pullback 1 u
    have h2u := cayley_basis1_pullback 2 u
    simp only [Fin.sum_univ_three] at h0t h1t h2t h0u h1u h2u
    have hmul : ∀ (c x y : ℂ),
        ((1 + t ^ 2 : ℝ) : ℂ) * ((1 + u ^ 2 : ℝ) : ℂ) * (c * x * y) =
          c * (((1 + t ^ 2 : ℝ) : ℂ) * x) * (((1 + u ^ 2 : ℝ) : ℂ) * y) := fun c x y => by ring
    simp only [mul_add, hmul, h0t, h1t, h2t, h0u, h1u, h2u]
    ring
  have hre : z.re = ∑ i : Fin 3, ∑ j : Fin 3, cayleyPullbackRe g i j * t ^ i.1 * u ^ j.1 := by
    rw [hz]
    simp only [Complex.re_sum, cayleyPullbackRe, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have him : z.im = ∑ i : Fin 3, ∑ j : Fin 3, cayleyPullbackIm g i j * t ^ i.1 * u ^ j.1 := by
    rw [hz]
    simp only [Complex.im_sum, cayleyPullbackIm, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, sub_zero]
  rw [hnorm, hre, him]

private theorem deg4_poly_zero_coeffs (c : Fin 5 → ℝ)
    (h : ∀ x : ℝ, (∑ i : Fin 5, c i * x ^ i.1) = 0) : ∀ i : Fin 5, c i = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  have hm2 := h (-2)
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 hm1 h2 hm2
  norm_num at h0 h1 hm1 h2 hm2
  intro i
  fin_cases i
  · change c 0 = 0; linarith
  · change c 1 = 0; linarith
  · change c 2 = 0; linarith
  · change c 3 = 0; linarith
  · change c 4 = 0; linarith

private theorem bidegree4_coeff_eq_of_eval_eq (A B : Fin 5 → Fin 5 → ℝ)
    (h : ∀ t u : ℝ,
      (∑ i : Fin 5, ∑ j : Fin 5, A i j * t ^ i.1 * u ^ j.1) =
      (∑ i : Fin 5, ∑ j : Fin 5, B i j * t ^ i.1 * u ^ j.1)) :
    ∀ i j : Fin 5, A i j = B i j := by
  have houter : ∀ u : ℝ, ∀ i : Fin 5,
      (∑ j : Fin 5, (A i j - B i j) * u ^ j.1) = 0 := by
    intro u
    refine deg4_poly_zero_coeffs (fun i => ∑ j : Fin 5, (A i j - B i j) * u ^ j.1) ?_
    intro t
    have htu := h t u
    have hdiff : (∑ i : Fin 5, (∑ j : Fin 5, (A i j - B i j) * u ^ j.1) * t ^ i.1) =
        (∑ i : Fin 5, ∑ j : Fin 5, A i j * t ^ i.1 * u ^ j.1) -
        (∑ i : Fin 5, ∑ j : Fin 5, B i j * t ^ i.1 * u ^ j.1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  intro i j
  have hij := deg4_poly_zero_coeffs (fun j => A i j - B i j) (fun u => houter u i) j
  linarith

private theorem sq_bidegree2_eval_eq (c : Fin 3 → Fin 3 → ℝ) (t u : ℝ) :
    (∑ a : Fin 3, ∑ b : Fin 3, c a b * t ^ a.1 * u ^ b.1) ^ 2 =
    ∑ i : Fin 5, ∑ j : Fin 5,
      (∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
        if a1.1 + a2.1 = i.1 ∧ b1.1 + b2.1 = j.1 then c a1 b1 * c a2 b2 else 0) *
      t ^ i.1 * u ^ j.1 := by
  simp only [Fin.sum_univ_five, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- **Pointwise trigonometric same-span SOS nonexistence theorem:** NO finite nonnegative-weight
sum of squared moduli of complex same-span (bandwidth-1) Fourier polynomials can represent
`1024000 * fixtureTrig theta phi` identically on `R^2`. -/
theorem no_same_span_fourier_sos_for_fixtureTrig {R : ℕ}
    (w : Fin R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (g : Fin R → Fin 3 → Fin 3 → ℂ)
    (hrep : ∀ θ φ : ℝ,
      1024000 * fixtureTrig θ φ =
        ∑ r : Fin R, w r * Complex.normSq (sameSpanFourierEval (g r) θ φ)) :
    False := by
  let w2 : Fin (R + R) → ℝ := fun k =>
    if h : k.1 < R then w ⟨k.1, h⟩ else w ⟨k.1 - R, by omega⟩
  let q2 : Fin (R + R) → Fin 3 → Fin 3 → ℝ := fun k =>
    if h : k.1 < R then cayleyPullbackRe (g ⟨k.1, h⟩) else cayleyPullbackIm (g ⟨k.1 - R, by omega⟩)
  have hw2 : ∀ k : Fin (R + R), 0 ≤ w2 k := by
    intro k
    dsimp only [w2]
    split_ifs with h
    · exact hw ⟨k.1, h⟩
    · exact hw ⟨k.1 - R, by omega⟩
  have heval : ∀ t u : ℝ,
      (∑ i : Fin 5, ∑ j : Fin 5, sosBidegree4Coeff w2 q2 i.1 j.1 * t ^ i.1 * u ^ j.1) =
      (∑ i : Fin 5, ∑ j : Fin 5, fixtureBidegree4Coeff i.1 j.1 * t ^ i.1 * u ^ j.1) := by
    intro t u
    rw [← fixtureTrig_cayley_pullback t u, hrep (2 * Real.arctan t) (2 * Real.arctan u),
      Finset.mul_sum]
    have hsplit :
        (∑ r : Fin R, (1 + t ^ 2) ^ 2 * (1 + u ^ 2) ^ 2 *
          (w r * Complex.normSq (sameSpanFourierEval (g r) (2 * Real.arctan t) (2 * Real.arctan u)))) =
        (∑ r : Fin R, w r * (∑ a : Fin 3, ∑ b : Fin 3, cayleyPullbackRe (g r) a b * t ^ a.1 * u ^ b.1) ^ 2) +
        (∑ r : Fin R, w r * (∑ a : Fin 3, ∑ b : Fin 3, cayleyPullbackIm (g r) a b * t ^ a.1 * u ^ b.1) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hmul : (1 + t ^ 2) ^ 2 * (1 + u ^ 2) ^ 2 *
          (w r * Complex.normSq (sameSpanFourierEval (g r) (2 * Real.arctan t) (2 * Real.arctan u))) =
          w r * ((1 + t ^ 2) ^ 2 * (1 + u ^ 2) ^ 2 *
            Complex.normSq (sameSpanFourierEval (g r) (2 * Real.arctan t) (2 * Real.arctan u))) := by
        ring
      rw [hmul, sameSpanFourier_normSq_cayley_pullback (g r) t u, mul_add]
    rw [hsplit]
    have hcombine :
        (∑ r : Fin R, w r * (∑ a : Fin 3, ∑ b : Fin 3, cayleyPullbackRe (g r) a b * t ^ a.1 * u ^ b.1) ^ 2) +
        (∑ r : Fin R, w r * (∑ a : Fin 3, ∑ b : Fin 3, cayleyPullbackIm (g r) a b * t ^ a.1 * u ^ b.1) ^ 2) =
        ∑ k : Fin (R + R), w2 k * (∑ a : Fin 3, ∑ b : Fin 3, q2 k a b * t ^ a.1 * u ^ b.1) ^ 2 := by
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        simp [w2, q2]
      · refine Finset.sum_congr rfl fun r _ => ?_
        simp [w2, q2]
    rw [hcombine]
    have hexpand :
        (∑ k : Fin (R + R), w2 k * (∑ a : Fin 3, ∑ b : Fin 3, q2 k a b * t ^ a.1 * u ^ b.1) ^ 2) =
        ∑ i : Fin 5, ∑ j : Fin 5, sosBidegree4Coeff w2 q2 i.1 j.1 * t ^ i.1 * u ^ j.1 := by
      calc
        (∑ k : Fin (R + R), w2 k * (∑ a : Fin 3, ∑ b : Fin 3, q2 k a b * t ^ a.1 * u ^ b.1) ^ 2)
          = ∑ k : Fin (R + R), ∑ i : Fin 5, ∑ j : Fin 5,
              w2 k * ((∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
                if a1.1 + a2.1 = i.1 ∧ b1.1 + b2.1 = j.1 then q2 k a1 b1 * q2 k a2 b2 else 0) *
                t ^ i.1 * u ^ j.1) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq_bidegree2_eval_eq (q2 k) t u, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
        _ = ∑ i : Fin 5, ∑ k : Fin (R + R), ∑ j : Fin 5,
              w2 k * ((∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
                if a1.1 + a2.1 = i.1 ∧ b1.1 + b2.1 = j.1 then q2 k a1 b1 * q2 k a2 b2 else 0) *
                t ^ i.1 * u ^ j.1) := Finset.sum_comm
        _ = ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin (R + R),
              w2 k * ((∑ a1 : Fin 3, ∑ b1 : Fin 3, ∑ a2 : Fin 3, ∑ b2 : Fin 3,
                if a1.1 + a2.1 = i.1 ∧ b1.1 + b2.1 = j.1 then q2 k a1 b1 * q2 k a2 b2 else 0) *
                t ^ i.1 * u ^ j.1) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin 5, ∑ j : Fin 5, sosBidegree4Coeff w2 q2 i.1 j.1 * t ^ i.1 * u ^ j.1 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            unfold sosBidegree4Coeff
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
    exact hexpand.symm
  have hmatch : ∀ i j : Fin 5, sosBidegree4Coeff w2 q2 i.1 j.1 = fixtureBidegree4Coeff i.1 j.1 :=
    bidegree4_coeff_eq_of_eval_eq
      (fun i j => sosBidegree4Coeff w2 q2 i.1 j.1)
      (fun i j => fixtureBidegree4Coeff i.1 j.1)
      heval
  exact no_bidegree2_sos_for_nondegenerate_fixture w2 hw2 q2 hmatch

/-- **Paired strictly positive counterexample theorem:** `fixtureTrig` is strictly positive
everywhere on `R^2` (bounded below by `1036 / 1024000 > 0`, including all angles excluded by
the Cayley chart), yet `1024000 * fixtureTrig` admits NO finite nonnegative-weight same-span
(bandwidth-1) complex Fourier SOS representation on `R^2`. -/
theorem fixtureTrig_strictly_positive_yet_no_same_span_sos :
    (∀ θ φ : ℝ, 0 < fixtureTrig θ φ) ∧
    (∀ {R : ℕ} (w : Fin R → ℝ), (∀ r, 0 ≤ w r) →
      ∀ (g : Fin R → Fin 3 → Fin 3 → ℂ),
        (∀ θ φ : ℝ,
          1024000 * fixtureTrig θ φ =
            ∑ r : Fin R, w r * Complex.normSq (sameSpanFourierEval (g r) θ φ)) →
        False) :=
  ⟨fun θ φ => (fixtureTrig_pos θ φ).2,
   fun w hw g hrep => no_same_span_fourier_sos_for_fixtureTrig w hw g hrep⟩

end SameSpanTrigPullback

/-- Positive bridge for H1: multiplying the Motzkin polynomial by `(1 + t^2)` yields an
exact 3-square span-3 SOS identity on `ℝ^2`. -/
theorem motzkin_degree3_sos_identity (t u : ℝ) :
    (1 + t ^ 2) * (t ^ 4 * u ^ 2 + t ^ 2 * u ^ 4 - 3 * t ^ 2 * u ^ 2 + 1) =
      (1 - t ^ 2 * u ^ 2) ^ 2 + (t - t * u ^ 2) ^ 2 + (t * u - t ^ 3 * u) ^ 2 := by
  ring

/-! ## H2: Trace-Free 3x3 Strain Invariants & Double-Contact Collapse vs. Matrix SOS -/

/-- Refutation 1 of H2a: for trace-free `S = diag(1, 1, -2)` and `Lambda = 1`,
`Lambda I - S = diag(0, 0, 3) >= 0`, yet the naive quadratic test
`Lambda^2 - (1/2) ||S||_F^2 = 1 - 3 = -2 < 0` falsely refuses. -/
theorem naive_quadratic_invariant_false_refusal :
    let s1 : ℝ := 1
    let s2 : ℝ := 1
    let s3 : ℝ := -2
    let Λ : ℝ := 1
    let c := (s1 ^ 2 + s2 ^ 2 + s3 ^ 2) / 2
    s1 + s2 + s3 = 0 ∧ s1 ≤ Λ ∧ s2 ≤ Λ ∧ s3 ≤ Λ ∧ Λ ^ 2 - c = -2 ∧ Λ ^ 2 - c < 0 := by
  norm_num

/-- Refutation 2 of H2a: neither corrected invariant `e_2 = 3 Lambda^2 - c` nor
`e_3 = Lambda^3 - c Lambda - b` is redundant.
- Dropping `e_2` accepts `diag(1, 1, -2)` at `Lambda = 0` (`e_3 = 2 > 0`, indefinite).
- Dropping `e_3` accepts `diag(2, -1, -1)` at `Lambda = 1` (`e_2 = 0 >= 0`, indefinite). -/
theorem neither_trace_free_invariant_redundant :
    (let s1 : ℝ := 1; let s2 : ℝ := 1; let s3 : ℝ := -2; let Λ : ℝ := 0
     let c := (s1 ^ 2 + s2 ^ 2 + s3 ^ 2) / 2; let b := s1 * s2 * s3
     s1 + s2 + s3 = 0 ∧ 0 ≤ Λ ∧ 0 ≤ Λ ^ 3 - c * Λ - b ∧ ¬ (s1 ≤ Λ)) ∧
    (let s1 : ℝ := 2; let s2 : ℝ := -1; let s3 : ℝ := -1; let Λ : ℝ := 1
     let c := (s1 ^ 2 + s2 ^ 2 + s3 ^ 2) / 2
     s1 + s2 + s3 = 0 ∧ 0 ≤ Λ ∧ 0 ≤ 3 * Λ ^ 2 - c ∧ ¬ (s1 ≤ Λ)) := by
  norm_num

/-- Corrected necessary and sufficient scalar invariant characterization for a trace-free
3x3 symmetric matrix with real eigenvalues `s1 + s2 + s3 = 0`:
`max(s1, s2, s3) <= Lambda` iff `Lambda >= 0`, `3 Lambda^2 - c >= 0`, and
`Lambda^3 - c Lambda - b >= 0`, where `c = (s1^2 + s2^2 + s3^2) / 2` and `b = s1 s2 s3`. -/
theorem trace_free_eigenvalue_invariants_iff {s1 s2 s3 Λ : ℝ} (htr : s1 + s2 + s3 = 0) :
    let c := (s1 ^ 2 + s2 ^ 2 + s3 ^ 2) / 2
    let b := s1 * s2 * s3
    (s1 ≤ Λ ∧ s2 ≤ Λ ∧ s3 ≤ Λ) ↔
      (0 ≤ Λ ∧ 0 ≤ 3 * Λ ^ 2 - c ∧ 0 ≤ Λ ^ 3 - c * Λ - b) := by
  intro c b
  have hc : c = -(s1 * s2 + s2 * s3 + s3 * s1) := by
    dsimp only [c]
    nlinarith [htr]
  have he2 : 3 * Λ ^ 2 - c = (Λ - s1) * (Λ - s2) + (Λ - s2) * (Λ - s3) + (Λ - s3) * (Λ - s1) := by
    rw [hc]
    have h0 : Λ * (s1 + s2 + s3) = 0 := by rw [htr]; ring
    linarith
  have he3 : Λ ^ 3 - c * Λ - b = (Λ - s1) * (Λ - s2) * (Λ - s3) := by
    rw [hc]
    dsimp only [b]
    have h0 : Λ ^ 2 * (s1 + s2 + s3) = 0 := by rw [htr]; ring
    linarith
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hm1 : 0 ≤ Λ - s1 := by linarith
    have hm2 : 0 ≤ Λ - s2 := by linarith
    have hm3 : 0 ≤ Λ - s3 := by linarith
    refine ⟨by linarith, ?_, ?_⟩
    · rw [he2]; positivity
    · rw [he3]; positivity
  · rintro ⟨hΛ, h2, h3⟩
    rw [he2] at h2
    rw [he3] at h3
    set m1 := Λ - s1
    set m2 := Λ - s2
    set m3 := Λ - s3
    have hsum : m1 + m2 + m3 = 3 * Λ := by linarith
    have hsum_nn : 0 ≤ m1 + m2 + m3 := by linarith
    have hge : ∀ a b' c' : ℝ,
        0 ≤ a + b' + c' →
        0 ≤ a * b' + b' * c' + c' * a →
        0 ≤ a * b' * c' →
        0 ≤ a := by
      intro a b' c' hs hs2 hp
      by_contra ha
      push Not at ha
      have hbc_pos : 0 < b' + c' := by linarith
      have hbc_nonpos : b' * c' ≤ 0 := by nlinarith
      have hquad : a * b' + b' * c' + c' * a = a * (b' + c') + b' * c' := by ring
      have hneg : a * (b' + c') < 0 := mul_neg_of_neg_of_pos ha hbc_pos
      linarith
    have hm1 : 0 ≤ m1 := hge m1 m2 m3 hsum_nn h2 h3
    have hm2 : 0 ≤ m2 := hge m2 m3 m1 (by linarith) (by linarith) (by linarith)
    have hm3 : 0 ≤ m3 := hge m3 m1 m2 (by linarith) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Refutation 3 of H2a (double-contact margin collapse): for trace-free `S` with spectral
gap `delta <= mu_i = Lambda - s_i` and `mu1 + mu2 + mu3 = 3 Lambda`, the scalar invariants
satisfy the exact sharp bounds `6 Lambda delta - 3 delta^2 <= e_2 <= 3 Lambda^2` and
`3 Lambda delta^2 - 2 delta^3 <= e_3 <= Lambda^3`, with both lower bounds attained at the
double-contact spectrum `(delta, delta, 3 Lambda - 2 delta)`. -/
theorem trace_free_double_contact_margin_collapse {Λ δ μ1 μ2 μ3 : ℝ}
    (hδ : 0 ≤ δ) (hδΛ : δ ≤ Λ) (h1 : δ ≤ μ1) (h2 : δ ≤ μ2) (h3 : δ ≤ μ3)
    (htr : μ1 + μ2 + μ3 = 3 * Λ) :
    (6 * Λ * δ - 3 * δ ^ 2 ≤ μ1 * μ2 + μ2 * μ3 + μ3 * μ1 ∧
      μ1 * μ2 + μ2 * μ3 + μ3 * μ1 ≤ 3 * Λ ^ 2) ∧
    (3 * Λ * δ ^ 2 - 2 * δ ^ 3 ≤ μ1 * μ2 * μ3 ∧
      μ1 * μ2 * μ3 ≤ Λ ^ 3) ∧
    (let a := δ; let b := δ; let c := 3 * Λ - 2 * δ
     a * b + b * c + c * a = 6 * Λ * δ - 3 * δ ^ 2 ∧
     a * b * c = 3 * Λ * δ ^ 2 - 2 * δ ^ 3) := by
  set u1 := μ1 - δ
  set u2 := μ2 - δ
  set u3 := μ3 - δ
  have hu1 : 0 ≤ u1 := by linarith
  have hu2 : 0 ≤ u2 := by linarith
  have hu3 : 0 ≤ u3 := by linarith
  have husum : u1 + u2 + u3 = 3 * (Λ - δ) := by linarith
  have he2_id :
      μ1 * μ2 + μ2 * μ3 + μ3 * μ1 =
        (6 * Λ * δ - 3 * δ ^ 2) + (u1 * u2 + u2 * u3 + u3 * u1) := by
    have : μ1 = δ + u1 := by ring
    have : μ2 = δ + u2 := by ring
    have : μ3 = δ + u3 := by ring
    nlinarith [husum]
  have he3_id :
      μ1 * μ2 * μ3 =
        (3 * Λ * δ ^ 2 - 2 * δ ^ 3)
          + δ * (u1 * u2 + u2 * u3 + u3 * u1) + u1 * u2 * u3 := by
    nlinarith [husum]
  have he2_upper :
      3 * Λ ^ 2 - (μ1 * μ2 + μ2 * μ3 + μ3 * μ1) =
        ((μ1 - μ2) ^ 2 + (μ2 - μ3) ^ 2 + (μ3 - μ1) ^ 2) / 6 := by
    nlinarith [htr]
  have he3_upper : μ1 * μ2 * μ3 ≤ Λ ^ 3 := by
    have hμ1 : 0 ≤ μ1 := by linarith
    have hμ2 : 0 ≤ μ2 := by linarith
    have hμ3 : 0 ≤ μ3 := by linarith
    have ham :
        27 * (μ1 * μ2 * μ3) ≤ (μ1 + μ2 + μ3) ^ 3 := by
      have hid :
          2 * ((μ1 + μ2 + μ3) ^ 3 - 27 * (μ1 * μ2 * μ3)) =
            (μ1 + μ2 + μ3) * ((μ1 - μ2) ^ 2 + (μ2 - μ3) ^ 2 + (μ3 - μ1) ^ 2)
              + 6 * (μ1 * (μ2 - μ3) ^ 2 + μ2 * (μ3 - μ1) ^ 2 + μ3 * (μ1 - μ2) ^ 2) := by
        ring
      have hnn : 0 ≤ 2 * ((μ1 + μ2 + μ3) ^ 3 - 27 * (μ1 * μ2 * μ3)) := by
        rw [hid]
        have : 0 ≤ μ1 + μ2 + μ3 := by linarith
        positivity
      linarith
    rw [htr] at ham
    nlinarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, he3_upper⟩, ⟨by ring, by ring⟩⟩
  · rw [he2_id]; nlinarith [mul_nonneg hu1 hu2, mul_nonneg hu2 hu3, mul_nonneg hu3 hu1]
  · have : 0 ≤ ((μ1 - μ2) ^ 2 + (μ2 - μ3) ^ 2 + (μ3 - μ1) ^ 2) / 6 := by positivity
    linarith [he2_upper]
  · rw [he3_id]
    have h12 : 0 ≤ u1 * u2 + u2 * u3 + u3 * u1 := by
      nlinarith [mul_nonneg hu1 hu2, mul_nonneg hu2 hu3, mul_nonneg hu3 hu1]
    have h123 : 0 ≤ u1 * u2 * u3 := by positivity
    nlinarith [mul_nonneg hδ h12]

/-- Positive bridge for H2: on the 3D rotating-eigenframe strain `S = I - 3 n n^T`
(`||n||_2 = 1`), `tr(S) = 0`, `||S||_F^2 = 6` (so the Frobenius screen is `2`),
while the single rank-1 factor `I - S = 3 n n^T` certifies `Lambda = 1` (exact 2x gain). -/
theorem rotating_strain_rank1_beats_frobenius_by_two (n1 n2 n3 v1 v2 v3 : ℝ)
    (hunit : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1) :
    let s11 := 1 - 3 * n1 ^ 2
    let s22 := 1 - 3 * n2 ^ 2
    let s33 := 1 - 3 * n3 ^ 2
    let s12 := -3 * n1 * n2
    let s13 := -3 * n1 * n3
    let s23 := -3 * n2 * n3
    s11 + s22 + s33 = 0 ∧
    s11 ^ 2 + s22 ^ 2 + s33 ^ 2 + 2 * (s12 ^ 2 + s13 ^ 2 + s23 ^ 2) = 6 ∧
    (1 - s11) * v1 ^ 2 + (1 - s22) * v2 ^ 2 + (1 - s33) * v3 ^ 2
      - 2 * s12 * v1 * v2 - 2 * s13 * v1 * v3 - 2 * s23 * v2 * v3 =
      3 * (n1 * v1 + n2 * v2 + n3 * v3) ^ 2 := by
  refine ⟨by nlinarith [hunit], ?_, by ring⟩
  have hsq : (n1 ^ 2 + n2 ^ 2 + n3 ^ 2) ^ 2 = 1 := by rw [hunit]; norm_num
  nlinarith [hunit, hsq]

/-- Positive bridge for H2: exact soundness of Hermitian rowwise diagonal dominance.
If `R : Fin n -> Fin n -> ℂ` is Hermitian (`R j i = conj (R i j)`), has real nonnegative
diagonal `R i i = (d i : ℂ)` dominating `sum_{j != i} ‖R i j‖`, then `v^* R v >= 0`
for every complex vector `v : Fin n -> ℂ`. -/
theorem hermitian_dd_quadratic_form_nonneg {n : ℕ} (R : Fin n → Fin n → ℂ)
    (hherm : ∀ i j, R j i = starRingEnd ℂ (R i j))
    (hdiag_im : ∀ i, (R i i).im = 0)
    (hdd : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖R i j‖ ≤ (R i i).re)
    (v : Fin n → ℂ) :
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (v i) * R i j * v j).re := by
  have hpair :
      ∀ i j : Fin n,
        (starRingEnd ℂ (v i) * R i j * v j).re ≥
          - (‖R i j‖ / 2) * (‖v i‖ ^ 2 + ‖v j‖ ^ 2) := by
    intro i j
    have hre : -(‖starRingEnd ℂ (v i) * R i j * v j‖) ≤ (starRingEnd ℂ (v i) * R i j * v j).re := by
      have h1 := Complex.abs_re_le_norm (starRingEnd ℂ (v i) * R i j * v j)
      linarith [neg_abs_le (starRingEnd ℂ (v i) * R i j * v j).re]
    have hnorm :
        ‖starRingEnd ℂ (v i) * R i j * v j‖ = ‖R i j‖ * (‖v i‖ * ‖v j‖) := by
      rw [norm_mul, norm_mul, Complex.norm_conj]
      ring
    have ham : ‖v i‖ * ‖v j‖ ≤ (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]
    have hmul : ‖R i j‖ * (‖v i‖ * ‖v j‖) ≤ ‖R i j‖ * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left ham (norm_nonneg _)
    linarith
  have hdiag_term :
      ∀ i : Fin n, (starRingEnd ℂ (v i) * R i i * v i).re = (R i i).re * ‖v i‖ ^ 2 := by
    intro i
    have hR : R i i = ((R i i).re : ℂ) := Complex.ext rfl (by simp [hdiag_im i])
    rw [hR]
    have hvv : starRingEnd ℂ (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      (starRingEnd ℂ (v i) * ((R i i).re : ℂ) * v i).re
          = (((R i i).re : ℂ) * (starRingEnd ℂ (v i) * v i)).re := by ring_nf
      _ = (((R i i).re : ℂ) * ((‖v i‖ ^ 2 : ℝ) : ℂ)).re := by rw [hvv]
      _ = (R i i).re * ‖v i‖ ^ 2 := by rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hsym_norm : ∀ i j : Fin n, ‖R j i‖ = ‖R i j‖ := by
    intro i j
    rw [hherm i j, Complex.norm_conj]
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (v i) * R i j * v j).re =
        ∑ i : Fin n,
          ((R i i).re * ‖v i‖ ^ 2
            + ∑ j ∈ Finset.univ.erase i, (starRingEnd ℂ (v i) * R i j * v j).re) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag_term i]
  rw [hsplit]
  have hlb :
      ∑ i : Fin n,
          ((R i i).re * ‖v i‖ ^ 2
            + ∑ j ∈ Finset.univ.erase i, (-(‖R i j‖ / 2) * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)))
        ≤ ∑ i : Fin n,
          ((R i i).re * ‖v i‖ ^ 2
            + ∑ j ∈ Finset.univ.erase i, (starRingEnd ℂ (v i) * R i j * v j).re) := by
    refine Finset.sum_le_sum ?_
    intro i _
    refine add_le_add le_rfl ?_
    refine Finset.sum_le_sum ?_
    intro j _
    exact hpair i j
  have hswap :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖R i j‖ * ‖v j‖ ^ 2 =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖R i j‖ * ‖v i‖ ^ 2 := by
    have hrewrite :
        ∀ f : Fin n → Fin n → ℝ,
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j =
            ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else f i j := by
      intro f
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [ite_true, add_zero]
      refine Finset.sum_congr rfl ?_
      intro j hj
      simp [(Finset.mem_erase.mp hj).1]
    rw [hrewrite, hrewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases hji : i = j
    · subst hji; simp
    · simp [hji, Ne.symm hji, hsym_norm j i]
  have hrearrange :
      ∑ i : Fin n,
          ((R i i).re * ‖v i‖ ^ 2
            + ∑ j ∈ Finset.univ.erase i, (-(‖R i j‖ / 2) * (‖v i‖ ^ 2 + ‖v j‖ ^ 2))) =
        ∑ i : Fin n, ((R i i).re - ∑ j ∈ Finset.univ.erase i, ‖R i j‖) * ‖v i‖ ^ 2 := by
    have hsplit_inner :
        ∀ i : Fin n,
          ∑ j ∈ Finset.univ.erase i, (-(‖R i j‖ / 2) * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) =
            -(1 / 2) * (∑ j ∈ Finset.univ.erase i, ‖R i j‖ * ‖v i‖ ^ 2)
              - (1 / 2) * (∑ j ∈ Finset.univ.erase i, ‖R i j‖ * ‖v j‖ ^ 2) := by
      intro i
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    simp_rw [hsplit_inner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hswap]
    have hcombine :
        ∀ i : Fin n,
          ((R i i).re - ∑ j ∈ Finset.univ.erase i, ‖R i j‖) * ‖v i‖ ^ 2 =
            (R i i).re * ‖v i‖ ^ 2 - ∑ j ∈ Finset.univ.erase i, ‖R i j‖ * ‖v i‖ ^ 2 := by
      intro i
      rw [sub_mul, Finset.sum_mul]
    simp_rw [hcombine, Finset.sum_sub_distrib]
    ring
  have hnn :
      0 ≤ ∑ i : Fin n, ((R i i).re - ∑ j ∈ Finset.univ.erase i, ‖R i j‖) * ‖v i‖ ^ 2 := by
    refine Finset.sum_nonneg ?_
    intro i _
    exact mul_nonneg (sub_nonneg.mpr (hdd i)) (sq_nonneg _)
  linarith

/-! ## H3: Interval-Box Midpoint-Splitting Excess vs. Phase-Aware Output Box -/

/-- Refutation of H3a: on `G_t(x) = 1 + cos(2 pi x) + t sin(2 pi x)` with `|t| <= rho` (`rho > 0`),
the exact robust supremum over `(x, t)` is `1 + sqrt(1 + rho^2) <= 2 + rho^2 / 2`, whereas
midpoint supremum (`2`) plus sharp perturbation supremum (`rho`) equals `2 + rho`, incurring
strict excess `>= rho - rho^2 / 2`. At `rho = 1 / 2048`, this excess exceeds `488 / 10^6 > 10^(-6)`. -/
theorem interval_box_midpoint_splitting_excess {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ x t : ℝ, |t| ≤ ρ →
      |1 + Real.cos (2 * Real.pi * x) + t * Real.sin (2 * Real.pi * x)|
        ≤ 1 + Real.sqrt (1 + ρ ^ 2)) ∧
    (∃ x t : ℝ, |t| ≤ ρ ∧
      1 + Real.cos (2 * Real.pi * x) + t * Real.sin (2 * Real.pi * x)
        = 1 + Real.sqrt (1 + ρ ^ 2)) ∧
    (1 + Real.sqrt (1 + ρ ^ 2) ≤ 2 + ρ ^ 2 / 2) ∧
    (ρ - ρ ^ 2 / 2 ≤ (2 + ρ) - (1 + Real.sqrt (1 + ρ ^ 2))) := by
  have hsqrt_le : Real.sqrt (1 + ρ ^ 2) ≤ 1 + ρ ^ 2 / 2 := by
    have hnn : 0 ≤ 1 + ρ ^ 2 / 2 := by positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hnn, ?_⟩
    nlinarith [sq_nonneg (ρ ^ 2)]
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · intro x t ht
    set c := Real.cos (2 * Real.pi * x)
    set s := Real.sin (2 * Real.pi * x)
    have hcs_id : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * Real.pi * x)
    have hcs : (c + t * s) ^ 2 ≤ 1 + ρ ^ 2 := by
      have h1 : (c + t * s) ^ 2 ≤ (c ^ 2 + s ^ 2) * (1 + t ^ 2) := by
        nlinarith [sq_nonneg (c * t - s)]
      have ht2 : t ^ 2 ≤ ρ ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hρ] using ht)
      rw [hcs_id, one_mul] at h1
      linarith
    have habs_cs : |c + t * s| ≤ Real.sqrt (1 + ρ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs
    have htri : |1 + c + t * s| ≤ |1| + |c + t * s| := by
      simpa [add_assoc] using abs_add_le (1 : ℝ) (c + t * s)
    simp only [abs_one] at htri
    linarith
  · refine ⟨Real.arctan ρ / (2 * Real.pi), ρ, by rw [abs_of_pos hρ], ?_⟩
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have harg : 2 * Real.pi * (Real.arctan ρ / (2 * Real.pi)) = Real.arctan ρ := by
      field_simp [hpi]
    rw [harg, Real.cos_arctan, Real.sin_arctan]
    have hpos : 0 < 1 + ρ ^ 2 := by positivity
    have hne : Real.sqrt (1 + ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]
    nlinarith [Real.sq_sqrt (le_of_lt hpos)]

/-- Quantitative instantiation at `rho = 1 / 2048`: midpoint splitting incurs excess
at least `488 / 10^6 > 10^(-6)`. -/
theorem interval_box_excess_at_rho_inv_2048 :
    (488 : ℝ) / 1000000 < (1 / 2048 : ℝ) - (1 / 2048 : ℝ) ^ 2 / 2 := by
  norm_num

/-- Positive bridge for H3: exact elimination of independent coordinate box perturbations
`|Delta_j| <= d_j` yields `sum (G0_j + Delta_j)^2 <= sum (|G0_j| + d_j)^2` with equality
attained when each `Delta_j` matches the sign of `G0_j`. -/
theorem exact_output_box_norm_elimination {m : ℕ} (G0 d : Fin m → ℝ) (hd : ∀ j, 0 ≤ d j) :
    (∀ Δ : Fin m → ℝ, (∀ j, |Δ j| ≤ d j) →
      ∑ j : Fin m, (G0 j + Δ j) ^ 2 ≤ ∑ j : Fin m, (|G0 j| + d j) ^ 2) ∧
    (∃ Δ : Fin m → ℝ, (∀ j, |Δ j| ≤ d j) ∧
      ∑ j : Fin m, (G0 j + Δ j) ^ 2 = ∑ j : Fin m, (|G0 j| + d j) ^ 2) := by
  constructor
  · intro Δ hΔ
    refine Finset.sum_le_sum ?_
    intro j _
    have h1 : |G0 j + Δ j| ≤ |G0 j| + d j :=
      (abs_add_le (G0 j) (Δ j)).trans (add_le_add le_rfl (hΔ j))
    have hnn : 0 ≤ |G0 j| + d j := add_nonneg (abs_nonneg _) (hd j)
    have hsq : |G0 j + Δ j| ^ 2 ≤ (|G0 j| + d j) ^ 2 := by nlinarith [abs_nonneg (G0 j + Δ j)]
    simpa [sq_abs] using hsq
  · refine ⟨fun j => if 0 ≤ G0 j then d j else -d j, ?_, ?_⟩
    · intro j
      dsimp only
      split_ifs <;> simp [abs_of_nonneg (hd j)]
    · refine Finset.sum_congr rfl ?_
      intro j _
      dsimp only
      split_ifs with h
      · rw [abs_of_nonneg h]
      · push Not at h
        rw [abs_of_neg h]
        ring

/-! ## H4: Linear Cap Putinar Corner-Contact Obstruction vs. Weierstrass Quadrant Chart -/

/-- The single-axis quadrant cap `p(x) = cos(2 pi x) + sin(2 pi x) - 1` vanishes at `0`,
has positive slope `2 pi` at `0`, and is nonnegative on `[0, 1/4]`. -/
noncomputable def quadCap (x : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * x) + Real.sin (2 * Real.pi * x) - 1

theorem quadCap_nonneg_on_quadrant {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    0 ≤ quadCap x := by
  dsimp only [quadCap]
  have h0 : 0 ≤ 2 * Real.pi * x := by positivity
  have h1 : 2 * Real.pi * x ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hc : 0 ≤ Real.cos (2 * Real.pi * x) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  have hs : 0 ≤ Real.sin (2 * Real.pi * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hsq : Real.cos (2 * Real.pi * x) ^ 2 + Real.sin (2 * Real.pi * x) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hge1 : 1 ≤ (Real.cos (2 * Real.pi * x) + Real.sin (2 * Real.pi * x)) ^ 2 := by
    nlinarith [mul_nonneg hc hs]
  nlinarith

/-- Refutation 1 of H4a: the corner-contact product `f(x, y) = quadCap(x) * quadCap(y)` is
nonnegative on `[0, 1/4]^2`, yet admits NO globally nonnegative representation
`f(x, y) = sigma_0(x, y) + quadCap(x) * sigma_1(x, y) + quadCap(y) * sigma_2(x, y)`
for any nonnegative functions `sigma_0, sigma_1, sigma_2` whose diagonal restrictions
`s -> sigma_i(s, -s)` are differentiable at `0` and whose axis restrictions are continuous at `0`. -/
theorem linear_cap_putinar_corner_contact_obstruction
    (σ0 σ1 σ2 : ℝ → ℝ → ℝ)
    (hσ0 : ∀ x y, 0 ≤ σ0 x y)
    (hσ1 : ∀ x y, 0 ≤ σ1 x y)
    (hσ2 : ∀ x y, 0 ≤ σ2 x y)
    (hcont1 : Filter.Tendsto (fun x => σ1 x 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ1 0 0)))
    (hcont2 : Filter.Tendsto (fun y => σ2 0 y) (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ2 0 0)))
    (hdiff1 : DifferentiableAt ℝ (fun s => σ1 s (-s)) 0)
    (hdiff2 : DifferentiableAt ℝ (fun s => σ2 s (-s)) 0)
    (heq : ∀ x y, quadCap x * quadCap y = σ0 x y + quadCap x * σ1 x y + quadCap y * σ2 x y) :
    False := by
  have hp0 : quadCap 0 = 0 := by simp [quadCap]
  have hp_pos : ∀ s : ℝ, 0 < s → s < 1 / 4 → 0 < quadCap s := by
    intro s hs0 hs1
    dsimp only [quadCap]
    have h0 : 0 < 2 * Real.pi * s := by positivity
    have h1 : 2 * Real.pi * s < Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hc : 0 < Real.cos (2 * Real.pi * s) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
    have hs : 0 < Real.sin (2 * Real.pi * s) :=
      Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
    have hsq : Real.cos (2 * Real.pi * s) ^ 2 + Real.sin (2 * Real.pi * s) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hgt1 : 1 < (Real.cos (2 * Real.pi * s) + Real.sin (2 * Real.pi * s)) ^ 2 := by
      nlinarith [mul_pos hc hs]
    nlinarith
  have hσ1_zero : σ1 0 0 = 0 := by
    have hev : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), σ1 x 0 = 0 := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with x hx
      have h := heq x 0
      rw [hp0, mul_zero, zero_mul, add_zero] at h
      have hpx := hp_pos x hx.1 hx.2
      have hle : quadCap x * σ1 x 0 ≤ 0 := by linarith [hσ0 x 0]
      have hge : 0 ≤ quadCap x * σ1 x 0 := mul_nonneg (le_of_lt hpx) (hσ1 x 0)
      have hprod : quadCap x * σ1 x 0 = 0 := le_antisymm hle hge
      exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hpx)
    exact tendsto_nhds_unique hcont1 (tendsto_const_nhds.congr' (hev.mono fun _ hx => hx.symm))
  have hσ2_zero : σ2 0 0 = 0 := by
    have hev : ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ioi 0), σ2 0 y = 0 := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with y hy
      have h := heq 0 y
      simp only [hp0, zero_mul, add_zero] at h
      have hpy := hp_pos y hy.1 hy.2
      have hle : quadCap y * σ2 0 y ≤ 0 := by linarith [hσ0 0 y]
      have hge : 0 ≤ quadCap y * σ2 0 y := mul_nonneg (le_of_lt hpy) (hσ2 0 y)
      have hprod : quadCap y * σ2 0 y = 0 := le_antisymm hle hge
      exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hpy)
    exact tendsto_nhds_unique hcont2 (tendsto_const_nhds.congr' (hev.mono fun _ hy => hy.symm))
  have hd1 : HasDerivAt (fun s => σ1 s (-s)) 0 0 := by
    have hloc : IsLocalMin (fun s => σ1 s (-s)) 0 :=
      Filter.Eventually.of_forall fun s => by simpa [hσ1_zero] using hσ1 s (-s)
    have hderiv0 : deriv (fun s => σ1 s (-s)) 0 = 0 := IsLocalMin.deriv_eq_zero hloc
    have h0 := hdiff1.hasDerivAt
    rwa [hderiv0] at h0
  have hd2 : HasDerivAt (fun s => σ2 s (-s)) 0 0 := by
    have hloc : IsLocalMin (fun s => σ2 s (-s)) 0 :=
      Filter.Eventually.of_forall fun s => by simpa [hσ2_zero] using hσ2 s (-s)
    have hderiv0 : deriv (fun s => σ2 s (-s)) 0 = 0 := IsLocalMin.deriv_eq_zero hloc
    have h0 := hdiff2.hasDerivAt
    rwa [hderiv0] at h0
  have hdp : HasDerivAt quadCap (2 * Real.pi) 0 := by
    have hlin : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
    have hcos : HasDerivAt (fun x => Real.cos (2 * Real.pi * x)) (-Real.sin (2 * Real.pi * 0) * (2 * Real.pi)) 0 :=
      (Real.hasDerivAt_cos _).comp 0 hlin
    have hsin : HasDerivAt (fun x => Real.sin (2 * Real.pi * x)) (Real.cos (2 * Real.pi * 0) * (2 * Real.pi)) 0 :=
      (Real.hasDerivAt_sin _).comp 0 hlin
    have hall := (hcos.fun_add hsin).sub_const (1 : ℝ)
    have hval : -Real.sin (2 * Real.pi * 0) * (2 * Real.pi) + Real.cos (2 * Real.pi * 0) * (2 * Real.pi) = 2 * Real.pi := by
      simp
    rw [hval] at hall
    exact hall
  have hdp_neg : HasDerivAt (fun s => quadCap (-s)) (-(2 * Real.pi)) 0 := by
    have hdp0 : HasDerivAt quadCap (2 * Real.pi) (-0 : ℝ) := by simpa using hdp
    have h := hdp0.comp 0 (hasDerivAt_neg (0 : ℝ))
    have hval : 2 * Real.pi * (-1) = -(2 * Real.pi) := by ring
    rw [hval] at h
    exact h
  have hq_pos : Filter.Tendsto (fun s : ℝ => quadCap s / s) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.pi)) := by
    have h := hdp.tendsto_slope_zero_right
    simpa [hp0, smul_eq_mul, div_eq_inv_mul] using h
  have hq_neg : Filter.Tendsto (fun s : ℝ => quadCap (-s) / s) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(2 * Real.pi))) := by
    have h := hdp_neg.tendsto_slope_zero_right
    simpa [hp0, smul_eq_mul, div_eq_inv_mul] using h
  have hq_s1 : Filter.Tendsto (fun s : ℝ => σ1 s (-s) / s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := hd1.tendsto_slope_zero_right
    simpa [hσ1_zero, smul_eq_mul, div_eq_inv_mul] using h
  have hq_s2 : Filter.Tendsto (fun s : ℝ => σ2 s (-s) / s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := hd2.tendsto_slope_zero_right
    simpa [hσ2_zero, smul_eq_mul, div_eq_inv_mul] using h
  have hlhs : Filter.Tendsto (fun s : ℝ => (quadCap s / s) * (quadCap (-s) / s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(4 * Real.pi ^ 2))) := by
    have h := hq_pos.mul hq_neg
    convert h using 2
    ring
  have hrhs : Filter.Tendsto
      (fun s : ℝ => (quadCap s / s) * (σ1 s (-s) / s) + (quadCap (-s) / s) * (σ2 s (-s) / s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := (hq_pos.mul hq_s1).add (hq_neg.mul hq_s2)
    simpa using h
  have hge :
      ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (quadCap s / s) * (σ1 s (-s) / s) + (quadCap (-s) / s) * (σ2 s (-s) / s)
          ≤ (quadCap s / s) * (quadCap (-s) / s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_pos : 0 < s := hs
    have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
    have hbase : quadCap s * σ1 s (-s) + quadCap (-s) * σ2 s (-s) ≤ quadCap s * quadCap (-s) := by
      linarith [heq s (-s), hσ0 s (-s)]
    have hdiv := div_le_div_of_nonneg_right hbase (le_of_lt hs2_pos)
    have h1 : (quadCap s * σ1 s (-s) + quadCap (-s) * σ2 s (-s)) / s ^ 2 =
        (quadCap s / s) * (σ1 s (-s) / s) + (quadCap (-s) / s) * (σ2 s (-s) / s) := by
      field_simp [ne_of_gt hs_pos]
    have h2 : (quadCap s * quadCap (-s)) / s ^ 2 = (quadCap s / s) * (quadCap (-s) / s) := by
      field_simp [ne_of_gt hs_pos]
    linarith
  have hlim : (0 : ℝ) ≤ -(4 * Real.pi ^ 2) := le_of_tendsto_of_tendsto hrhs hlhs hge
  have hpi2 : 0 < 4 * Real.pi ^ 2 := by positivity
  linarith

/-- Refutation 2 of H4a: on any square subbox `[a, b]^2` (`a < b`), the degree-`(2, 2)`
tensor-Bernstein middle control `(1, 1)` of `(t1 - t2)^2` equals `-(b - a)^2 / 2 < 0`,
defeating interior Bernstein control-sign tests at every refinement depth. -/
theorem diagonal_square_defeats_interior_bernstein_controls (a b : ℝ) (hab : a < b) :
    (∀ u v : ℝ,
      let t1 := a + (b - a) * u
      let t2 := a + (b - a) * v
      (t1 - t2) ^ 2 =
        (b - a) ^ 2 * (
          (1 - u) ^ 2 * v ^ 2
          + u ^ 2 * (1 - v) ^ 2
          + 4 * u * (1 - u) * v * (1 - v) * (-(1 / 2)))) ∧
    (-(b - a) ^ 2 / 2 < 0) := by
  refine ⟨?_, ?_⟩
  · intro u v
    dsimp only
    ring
  · have hpos : 0 < (b - a) ^ 2 := sq_pos_of_pos (by linarith)
    linarith

/-- Algebraic Weierstrass rational pullback identity for `t = tan(pi x)` whenever `cos(pi x) != 0`. -/
theorem weierstrass_quadrant_pullback_exact {x : ℝ} (hcos : Real.cos (Real.pi * x) ≠ 0) :
    let t := Real.tan (Real.pi * x)
    0 < 1 + t ^ 2 ∧
    Real.cos (2 * Real.pi * x) = (1 - t ^ 2) / (1 + t ^ 2) ∧
    Real.sin (2 * Real.pi * x) = 2 * t / (1 + t ^ 2) := by
  intro t
  have hden : 0 < 1 + t ^ 2 := by positivity
  have htan : t = Real.sin (Real.pi * x) / Real.cos (Real.pi * x) := Real.tan_eq_sin_div_cos _
  have hcs : Real.cos (Real.pi * x) ^ 2 + Real.sin (Real.pi * x) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have h2x : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
  refine ⟨hden, ?_, ?_⟩
  · rw [h2x, Real.cos_two_mul, htan]
    field_simp [hcos]
    nlinarith [hcs]
  · rw [h2x, Real.sin_two_mul, htan]
    field_simp [hcos]
    rw [hcs]
    ring

/-- Positive bridge for H4: pole-free Weierstrass quadrant pullback on `[0, 1/4]`.
Derives `cos(pi x) > 0`, `t = tan(pi x) in [0, 1]`, and the exact rational identities for
`cos(2 pi x)` and `sin(2 pi x)` directly from `0 <= x <= 1/4`. -/
theorem weierstrass_quadrant_pullback_on_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    let t := Real.tan (Real.pi * x)
    0 < Real.cos (Real.pi * x) ∧
    0 ≤ t ∧ t ≤ 1 ∧
    0 < 1 + t ^ 2 ∧
    Real.cos (2 * Real.pi * x) = (1 - t ^ 2) / (1 + t ^ 2) ∧
    Real.sin (2 * Real.pi * x) = 2 * t / (1 + t ^ 2) := by
  intro t
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlo : 0 ≤ Real.pi * x := mul_nonneg (le_of_lt hpi) hx0
  have hhi : Real.pi * x ≤ Real.pi / 4 := by nlinarith
  have hmem_cos : Real.pi * x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hcos_pos : 0 < Real.cos (Real.pi * x) := Real.cos_pos_of_mem_Ioo hmem_cos
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hq_mem : Real.pi / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have htan_nonneg : 0 ≤ t := by
    have h := Real.strictMonoOn_tan.monotoneOn h0_mem hmem_cos hlo
    simpa [t, Real.tan_zero] using h
  have htan_le_one : t ≤ 1 := by
    have h := Real.strictMonoOn_tan.monotoneOn hmem_cos hq_mem hhi
    simpa [t, Real.tan_pi_div_four] using h
  have hpull := weierstrass_quadrant_pullback_exact (ne_of_gt hcos_pos)
  exact ⟨hcos_pos, htan_nonneg, htan_le_one, hpull.1, hpull.2.1, hpull.2.2⟩

/-! ## H5: Real Analytic Factor Obstruction vs. Octagonal & Shortened Euclidean Modulus -/

/-- Refutation of H5a: every real-coefficient analytic polynomial `q(z) = sum_k c_k z^k`
satisfies `‖q(e^(-i theta))‖^2 = ‖q(e^(i theta))‖^2`, so no finite sum of real-coefficient
analytic squares can equal the strictly positive trigonometric polynomial `2 + sin theta`. -/
theorem real_analytic_factor_symmetric_refutes_sine :
    (∀ (d : ℕ) (c : Fin (d + 1) → ℝ) (θ : ℝ),
      ‖∑ k : Fin (d + 1), (c k : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) ^ (k : ℕ)‖ ^ 2 =
        ‖∑ k : Fin (d + 1), (c k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ^ (k : ℕ)‖ ^ 2) ∧
    (¬ ∃ (R d : ℕ) (c : Fin R → Fin (d + 1) → ℝ),
      ∀ θ : ℝ,
        2 + Real.sin θ =
          ∑ r : Fin R,
            ‖∑ k : Fin (d + 1), (c r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ^ (k : ℕ)‖ ^ 2) := by
  have heven :
      ∀ (d : ℕ) (c : Fin (d + 1) → ℝ) (θ : ℝ),
        ‖∑ k : Fin (d + 1), (c k : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) ^ (k : ℕ)‖ ^ 2 =
          ‖∑ k : Fin (d + 1), (c k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ^ (k : ℕ)‖ ^ 2 := by
    intro d c θ
    have hconj :
        starRingEnd ℂ
            (∑ k : Fin (d + 1), (c k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ^ (k : ℕ)) =
          ∑ k : Fin (d + 1), (c k : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) ^ (k : ℕ) := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [map_mul, Complex.conj_ofReal, map_pow, ← Complex.exp_conj]
      simp [mul_neg, neg_mul]
    rw [← hconj, Complex.norm_conj]
  refine ⟨heven, ?_⟩
  rintro ⟨R, d, c, hrep⟩
  have hpos := hrep (Real.pi / 2)
  have hneg := hrep (-(Real.pi / 2))
  have hsum_eq :
      ∑ r : Fin R,
          ‖∑ k : Fin (d + 1),
              (c r k : ℂ) * Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) ^ (k : ℕ)‖ ^ 2 =
        ∑ r : Fin R,
          ‖∑ k : Fin (d + 1),
              (c r k : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) ^ (k : ℕ)‖ ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro r _
    simpa [Complex.ofReal_neg] using heven d (c r) (Real.pi / 2)
  have hsin_eq : 2 + Real.sin (-(Real.pi / 2)) = 2 + Real.sin (Real.pi / 2) := by
    rw [hneg, hpos, hsum_eq]
  rw [Real.sin_neg, Real.sin_pi_div_two] at hsin_eq
  linarith

/-- Positive bridge 1 for H5: division-free octagonal modulus upper bound
`256 * sqrt(a^2 + b^2) <= 256 * max(|a|, |b|) + 107 * min(|a|, |b|)` from
`363^2 = 131769 >= 131072 = 2 * 256^2`. -/
theorem octagonal_modulus_bound_sound (a b : ℝ) :
    256 * Real.sqrt (a ^ 2 + b ^ 2) ≤ 256 * max |a| |b| + 107 * min |a| |b| := by
  set M := max |a| |b|
  set m := min |a| |b|
  have hm0 : 0 ≤ m := le_min (abs_nonneg a) (abs_nonneg b)
  have hmM : m ≤ M := min_le_max
  have hsum_sq : a ^ 2 + b ^ 2 = M ^ 2 + m ^ 2 := by
    rcases le_total |a| |b| with h | h
    · simp only [M, m, max_eq_right h, min_eq_left h, sq_abs]
      ring
    · simp only [M, m, max_eq_left h, min_eq_right h, sq_abs]
  rw [hsum_sq]
  have hrhs_nn : 0 ≤ 256 * M + 107 * m := by linarith
  have hsq_le : 256 ^ 2 * (M ^ 2 + m ^ 2) ≤ (256 * M + 107 * m) ^ 2 := by
    have hdiff :
        (256 * M + 107 * m) ^ 2 - 256 ^ 2 * (M ^ 2 + m ^ 2) =
          54784 * m * (M - m) + 697 * m ^ 2 := by
      ring
    have hnn : 0 ≤ 54784 * m * (M - m) + 697 * m ^ 2 := by
      have : 0 ≤ M - m := sub_nonneg.mpr hmM
      positivity
    linarith
  have hsqrt_le : Real.sqrt (M ^ 2 + m ^ 2) ≤ (256 * M + 107 * m) / 256 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith
  linarith

/-- Positive bridge 2 for H5: shortened Euclidean modulus verification without `a^2 + b^2`
overflow: if `|a| <= a_ceil * 2^s`, `|b| <= b_ceil * 2^s`, `a_ceil <= u`, `b_ceil <= u`, and
`b_ceil^2 <= u^2 - a_ceil^2`, then `sqrt(a^2 + b^2) <= u * 2^s`. -/
theorem shortened_euclidean_modulus_sound (s a_ceil b_ceil u : ℕ) (a b : ℤ)
    (ha : |(a : ℝ)| ≤ (a_ceil : ℝ) * (2 : ℝ) ^ s)
    (hb : |(b : ℝ)| ≤ (b_ceil : ℝ) * (2 : ℝ) ^ s)
    (hau : a_ceil ≤ u)
    (hsq : b_ceil ^ 2 ≤ u ^ 2 - a_ceil ^ 2) :
    Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) ≤ (u : ℝ) * (2 : ℝ) ^ s := by
  have ha2_le_u2 : a_ceil ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hau 2
  have hsum_nat : a_ceil ^ 2 + b_ceil ^ 2 ≤ u ^ 2 := by omega
  have hsum_real : (a_ceil : ℝ) ^ 2 + (b_ceil : ℝ) ^ 2 ≤ (u : ℝ) ^ 2 := by
    exact_mod_cast hsum_nat
  have ha_sq : (a : ℝ) ^ 2 ≤ ((a_ceil : ℝ) * (2 : ℝ) ^ s) ^ 2 := by
    have h0 : 0 ≤ (a_ceil : ℝ) * (2 : ℝ) ^ s := by positivity
    nlinarith [abs_nonneg (a : ℝ), sq_abs (a : ℝ), ha]
  have hb_sq : (b : ℝ) ^ 2 ≤ ((b_ceil : ℝ) * (2 : ℝ) ^ s) ^ 2 := by
    have h0 : 0 ≤ (b_ceil : ℝ) * (2 : ℝ) ^ s := by positivity
    nlinarith [abs_nonneg (b : ℝ), sq_abs (b : ℝ), hb]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hpow : (0 : ℝ) ≤ ((2 : ℝ) ^ s) ^ 2 := by positivity
  calc
    (a : ℝ) ^ 2 + (b : ℝ) ^ 2
        ≤ ((a_ceil : ℝ) * (2 : ℝ) ^ s) ^ 2 + ((b_ceil : ℝ) * (2 : ℝ) ^ s) ^ 2 := add_le_add ha_sq hb_sq
    _ = ((a_ceil : ℝ) ^ 2 + (b_ceil : ℝ) ^ 2) * ((2 : ℝ) ^ s) ^ 2 := by ring
    _ ≤ (u : ℝ) ^ 2 * ((2 : ℝ) ^ s) ^ 2 := mul_le_mul_of_nonneg_right hsum_real hpow
    _ = ((u : ℝ) * (2 : ℝ) ^ s) ^ 2 := by ring

/-! ## H6: Fixed-Width Arithmetic Traps vs. `I320` + `U512` + Outward Dyadic Ingress -/

/-- Refutation 1 of H6a: five pairwise-coprime 120-bit denominators `2^120 - k`
(`k in {1, 3, 5, 9, 17}`) have exact `lcm = prod > 2^595 > 2^512`, proving literal
common-denominator clearing overflows 512-bit integers. -/
theorem coprime_120bit_lcm_exceeds_512_bits :
    let d1 : ℕ := 2 ^ 120 - 1
    let d2 : ℕ := 2 ^ 120 - 3
    let d3 : ℕ := 2 ^ 120 - 5
    let d4 : ℕ := 2 ^ 120 - 9
    let d5 : ℕ := 2 ^ 120 - 17
    Nat.Coprime d1 d2 ∧ Nat.Coprime d1 d3 ∧ Nat.Coprime d1 d4 ∧ Nat.Coprime d1 d5 ∧
    Nat.Coprime d2 d3 ∧ Nat.Coprime d2 d4 ∧ Nat.Coprime d2 d5 ∧
    Nat.Coprime d3 d4 ∧ Nat.Coprime d3 d5 ∧ Nat.Coprime d4 d5 ∧
    2 ^ 595 < Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm d1 d2) d3) d4) d5 := by
  intro d1 d2 d3 d4 d5
  have h12 : Nat.Coprime d1 d2 := by
    dsimp only [d1, d2]
    norm_num [Nat.Coprime]
  have h13 : Nat.Coprime d1 d3 := by
    dsimp only [d1, d3]
    norm_num [Nat.Coprime]
  have h14 : Nat.Coprime d1 d4 := by
    dsimp only [d1, d4]
    norm_num [Nat.Coprime]
  have h15 : Nat.Coprime d1 d5 := by
    dsimp only [d1, d5]
    norm_num [Nat.Coprime]
  have h23 : Nat.Coprime d2 d3 := by
    dsimp only [d2, d3]
    norm_num [Nat.Coprime]
  have h24 : Nat.Coprime d2 d4 := by
    dsimp only [d2, d4]
    norm_num [Nat.Coprime]
  have h25 : Nat.Coprime d2 d5 := by
    dsimp only [d2, d5]
    norm_num [Nat.Coprime]
  have h34 : Nat.Coprime d3 d4 := by
    dsimp only [d3, d4]
    norm_num [Nat.Coprime]
  have h35 : Nat.Coprime d3 d5 := by
    dsimp only [d3, d5]
    norm_num [Nat.Coprime]
  have h45 : Nat.Coprime d4 d5 := by
    dsimp only [d4, d5]
    norm_num [Nat.Coprime]
  have hlcm1 : Nat.lcm d1 d2 = d1 * d2 := h12.lcm_eq_mul
  have hlcm2 : Nat.lcm (d1 * d2) d3 = d1 * d2 * d3 := (h13.mul_left h23).lcm_eq_mul
  have hlcm3 : Nat.lcm (d1 * d2 * d3) d4 = d1 * d2 * d3 * d4 :=
    ((h14.mul_left h24).mul_left h34).lcm_eq_mul
  have hlcm4 : Nat.lcm (d1 * d2 * d3 * d4) d5 = d1 * d2 * d3 * d4 * d5 :=
    (((h15.mul_left h25).mul_left h35).mul_left h45).lcm_eq_mul
  refine ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45, ?_⟩
  rw [hlcm1, hlcm2, hlcm3, hlcm4]
  have hb1 : 2 ^ 119 < d1 := by dsimp only [d1]; norm_num
  have hb2 : 2 ^ 119 < d2 := by dsimp only [d2]; norm_num
  have hb3 : 2 ^ 119 < d3 := by dsimp only [d3]; norm_num
  have hb4 : 2 ^ 119 < d4 := by dsimp only [d4]; norm_num
  have hb5 : 2 ^ 119 < d5 := by dsimp only [d5]; norm_num
  have hpow : 2 ^ 595 = 2 ^ 119 * 2 ^ 119 * 2 ^ 119 * 2 ^ 119 * 2 ^ 119 := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  rw [hpow]
  gcongr

/-- Refutation 2 of H6a: normalized `F = 128` Fourier accumulation (`4 * 2^256` for P1,
`7 * 2^256` for P2) overflows `I256` (`2^256 - 1`) while fitting comfortably in `I320`
(`2^320 - 1`), and naive `a^2 + b^2` at `a = b = u = 2^255` equals `2^511` (overflowing
signed 512-bit `2^511 - 1`), whereas `u^2 - a^2 <= 2^510` fits unsigned `U512`. -/
theorem fixed_width_overflow_vs_i320_u512_envelope :
    (2 ^ 256 - 1 < 4 * 2 ^ 256) ∧
    (2 ^ 256 - 1 < 7 * 2 ^ 256) ∧
    (7 * 2 ^ 256 ≤ 2 ^ 259 - 1) ∧
    (2 ^ 259 - 1 < 2 ^ 320 - 1) ∧
    (2 ^ 511 - 1 < (2 ^ 255) ^ 2 + (2 ^ 255) ^ 2) ∧
    ((2 ^ 255 : ℕ) ^ 2 < 2 ^ 511) ∧
    ((2 ^ 255 : ℕ) ^ 2 < 2 ^ 512) := by
  have h256 : 0 < (2 : ℕ) ^ 256 := by positivity
  have h259 : (2 : ℕ) ^ 259 = 8 * 2 ^ 256 := by
    rw [show (259 : ℕ) = 3 + 256 by rfl, pow_add, show (2 : ℕ) ^ 3 = 8 by rfl]
  have h320 : 8 * (2 : ℕ) ^ 256 < 2 ^ 320 := by
    rw [show (320 : ℕ) = 64 + 256 by rfl, pow_add]
    have h64 : 8 < (2 : ℕ) ^ 64 := by decide
    exact Nat.mul_lt_mul_of_pos_right h64 h256
  have h510 : ((2 : ℕ) ^ 255) ^ 2 = 2 ^ 510 := by rw [← pow_mul]
  have h511 : (2 : ℕ) ^ 511 = 2 * 2 ^ 510 := by
    rw [show (511 : ℕ) = 1 + 510 by rfl, pow_add, pow_one]
  have h512 : (2 : ℕ) ^ 512 = 4 * 2 ^ 510 := by
    rw [show (512 : ℕ) = 2 + 510 by rfl, pow_add, show (2 : ℕ) ^ 2 = 4 by rfl]
  have h510_pos : 0 < (2 : ℕ) ^ 510 := by positivity
  rw [h259, h510, h511, h512]
  clear h259 h510 h511 h512
  generalize (2 : ℕ) ^ 256 = a at h256 h320 ⊢
  generalize (2 : ℕ) ^ 320 = b at h320 ⊢
  generalize (2 : ℕ) ^ 510 = c at h510_pos ⊢
  omega

/-- Positive bridge for H6: exact multiplication-only outward dyadic ingress
`l * q <= p * 2^F <= u * q` (`q > 0`) certifies `l / 2^F <= p / q <= u / 2^F`. -/
theorem outward_dyadic_ingress_sound (F : ℕ) (p l u : ℤ) (q : ℕ) (hq : 0 < q)
    (hlo : l * (q : ℤ) ≤ p * (2 : ℤ) ^ F)
    (hhi : p * (2 : ℤ) ^ F ≤ u * (q : ℤ)) :
    (l : ℝ) / (2 : ℝ) ^ F ≤ (p : ℝ) / (q : ℝ) ∧
    (p : ℝ) / (q : ℝ) ≤ (u : ℝ) / (2 : ℝ) ^ F := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ F := by positivity
  have hloR : (l : ℝ) * (q : ℝ) ≤ (p : ℝ) * (2 : ℝ) ^ F := by exact_mod_cast hlo
  have hhiR : (p : ℝ) * (2 : ℝ) ^ F ≤ (u : ℝ) * (q : ℝ) := by exact_mod_cast hhi
  constructor
  · rw [div_le_div_iff₀ h2_pos hq_pos]
    exact hloR
  · rw [div_le_div_iff₀ hq_pos h2_pos]
    exact hhiR

end Navier.TrigPositivityHypotheses
