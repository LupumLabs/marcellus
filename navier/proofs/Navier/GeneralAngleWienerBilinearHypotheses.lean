import Mathlib

/-!
# General-Angle 3D Periodic Wiener Bilinear Constants: Competing Hypotheses & Sharp Proof

Resolves the sharp general-angle Hermitian-paired 3D periodic Navier-Stokes triad constant
`2 / (3 sqrt 3)` across ALL wavevector angles `(p, q)` and ALL complex solenoidal polarizations
`a ⊥ p, b ⊥ q`, and deduces the corresponding global field-level upper bound `c_W = 2 / (3 sqrt 3)`
by formalizing and testing four competing hypotheses with sharp counterexamples and exact
algebraic SOS proofs:

- **H1 (Unsymmetrized Lei-Lin Triad Constant = 1; Refutation of `1 / 2` and `2 / (3 sqrt 3)`)**:
  Proves `|P_{p+q}((a . q) b)| <= |p + q| * |a| * |b|` universally, and constructs an explicit
  integer-lattice family `p = (1, 0, 0), q = (0, n, 0), a = e_2, b = e_3` attaining exact ratio
  `n / sqrt(n^2 + 1) > 1 / 2 > 2 / (3 sqrt 3)` for every `n >= 1` (and arbitrarily close to `1`).
- **H2 (Universal General-Angle Symmetrized Single-Triad Constant = `1 / 2`;
  Refutation of `2 / (3 sqrt 3)` and of `|p + q|^3` Scaling on Single Non-Orthogonal Triads)**:
  Proves for ALL `p, q in R^3` (`p + q != 0`) and ALL complex solenoidal `a ⊥ p, b ⊥ q` in `C^3`:
    `|(1 / (2 |p + q|)) * P_{p+q}((a . q) b + (b . p) a)| <= (1 / 2) * |a| * |b|`
  via exact Leray-Pythagorean Cauchy-Schwarz (the dynamical corollary doubles the Lei-Lin Wiener
  basin threshold from `nu` to `2 nu` without pairing).
  Simultaneously refutes `2 / (3 sqrt 3)` on unpaired non-orthogonal triads via the explicit
  equal-length family `p = (n, 1, 0), q = (-n, 1, 0)`, which reaches exact weighted single-triad ratio
  `n / (2 sqrt(n^2 + 1)) > 2 / (3 sqrt 3)` (for all `n >= 2`, arbitrarily close to `1 / 2`) while
  its `|p + q|^3` naive ratio equals `n * sqrt(n^2 + 1) / 4` (unbounded as `n -> infinity`).
- **H3 (Sharp General-Angle 3D Hermitian-Paired Wiener Constant = `2 / (3 sqrt 3)` Across ALL Angles)**:
  Proves that once every non-orthogonal triad `p + q` is paired with its real-field Hermitian
  partner `p - q` (carrying `b* = conj(b)`), the `r cos theta` interference cancels identically
  in both in-plane Leray projections, and the general-angle RMS bound
    `((|P_{p+q}(w_+)| / |p + q|)^2 + (|P_{p-q}(w_-)| / |p - q|)^2) / 2
      <= (4 / 27) * (|p| / |q| + |q| / |p|)^2 * |a|^2 * |b|^2`
  holds UNCONDITIONALLY for ALL nonzero `p, q in R^3` (`p != +- q`), ALL angles `theta`,
  and ALL complex solenoidal `a ⊥ p, b ⊥ q` in `C^3` via four exact polynomial SOS identities.
  Deduces the sharp arithmetic-mean constant `2 / (3 sqrt 3)` and exact attainment at
  `p = (1, 0, 0), q = (0, sqrt 2, 0), a = (0, 1, 0), b = (0, 0, 1)`.
- **H4 (Reduced Real-Field Hermitian-Paired Bilinear Double-Sum Inequality `c_W = 2 / (3 sqrt 3)` & Basin Hierarchy)**:
  Proves diagonal vanishing `symTriad p p a a = 0` (`a ⊥ p`) and conjugate norm invariance
  `|symTriad (-p) (-q) (cConj a) (cConj b)| = |symTriad p q a b|`, and lifts H3 to the reduced
  ordered off-diagonal Hermitian-paired double sum over ANY finite positive half-lattice `S_+`:
    `sum_{p in S_+} sum_{q in S_+ \ {p}} (|symTriad p q (u p) (u q)| / |p + q| + |symTriad p (-q) (u p) (cConj (u q))| / |p - q|)
      <= (2 / (3 sqrt 3)) * A_{-1}(u) * A_1(u)`,
  together with the strict six-level numerical threshold hierarchy
    `1 < sqrt(3 / 2) < 3 sqrt(3) / 4 < sqrt(3) < 2 < 3 sqrt(3) / 2`.
-/

namespace Navier.GeneralAngleWienerBilinearHypotheses

open scoped BigOperators

/-- Real Euclidean dot product on `Fin 3 -> R`. -/
def rDot (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Real Euclidean squared norm on `Fin 3 -> R`. -/
def rNormSq (u : Fin 3 → ℝ) : ℝ :=
  rDot u u

/-- Real Euclidean norm on `Fin 3 -> R`. -/
noncomputable def rNorm (u : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (rNormSq u)

/-- Real 3D cross product on `Fin 3 -> R`. -/
def rCross (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- Bilinear dot product `a . k` of a complex 3-vector `a : Fin 3 -> C` with a real 3-vector `k : Fin 3 -> R`. -/
def crDot (a : Fin 3 → ℂ) (k : Fin 3 → ℝ) : ℂ :=
  a 0 * (k 0 : ℂ) + a 1 * (k 1 : ℂ) + a 2 * (k 2 : ℂ)

/-- Squared Euclidean norm `sum_j |a_j|^2` on `Fin 3 -> C`. -/
def cNormSq (a : Fin 3 → ℂ) : ℝ :=
  Complex.normSq (a 0) + Complex.normSq (a 1) + Complex.normSq (a 2)

/-- Euclidean norm `sqrt(sum_j |a_j|^2)` on `Fin 3 -> C`. -/
noncomputable def cNorm (a : Fin 3 → ℂ) : ℝ :=
  Real.sqrt (cNormSq a)

/-- Entrywise complex conjugate of `a : Fin 3 -> C`. -/
def cConj (a : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun j => star (a j)

/-- Exact 3D Leray projection `P_k(v) = v - ((v . k) / |k|^2) k` for complex `v : Fin 3 -> C` and real `k : Fin 3 -> R`. -/
noncomputable def lerayProj (k : Fin 3 → ℝ) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun j => v j - (crDot v k / (rNormSq k : ℂ)) * (k j : ℂ)

/-- Symmetrized Navier-Stokes triad vector `(a . q) b + (b . p) a` projected by `P_{p+q}`. -/
noncomputable def symTriad (p q : Fin 3 → ℝ) (a b : Fin 3 → ℂ) : Fin 3 → ℂ :=
  lerayProj (fun j => p j + q j) (fun j => crDot a q * b j + crDot b p * a j)

lemma rNormSq_nonneg (u : Fin 3 → ℝ) : 0 ≤ rNormSq u := by
  dsimp only [rNormSq, rDot]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

lemma rNorm_sq (u : Fin 3 → ℝ) : (rNorm u) ^ 2 = rNormSq u :=
  Real.sq_sqrt (rNormSq_nonneg u)

lemma cNormSq_nonneg (a : Fin 3 → ℂ) : 0 ≤ cNormSq a := by
  dsimp only [cNormSq]
  exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    (Complex.normSq_nonneg _)

lemma cNorm_sq (a : Fin 3 → ℂ) : (cNorm a) ^ 2 = cNormSq a :=
  Real.sq_sqrt (cNormSq_nonneg a)

lemma cNormSq_conj (a : Fin 3 → ℂ) : cNormSq (cConj a) = cNormSq a := by
  simp [cNormSq, cConj]

lemma cNorm_conj (a : Fin 3 → ℂ) : cNorm (cConj a) = cNorm a := by
  simp [cNorm, cNormSq_conj]

lemma crDot_conj (a : Fin 3 → ℂ) (k : Fin 3 → ℝ) : crDot (cConj a) k = star (crDot a k) := by
  simp [crDot, cConj]

lemma lerayProj_normSq_identity {k : Fin 3 → ℝ} (hk : 0 < rNormSq k) (v : Fin 3 → ℂ) :
    cNormSq (lerayProj k v) + Complex.normSq (crDot v k) / rNormSq k = cNormSq v := by
  set d : ℝ := rNormSq k
  have hd_ne : d ≠ 0 := ne_of_gt hk
  have hrew : ∀ j : Fin 3, lerayProj k v j = v j - (crDot v k / (d : ℂ)) * (k j : ℂ) := fun _ => rfl
  dsimp only [cNormSq]
  rw [hrew 0, hrew 1, hrew 2]
  dsimp only [crDot]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.ofReal_re, Complex.ofReal_im]
  field_simp [hd_ne]
  have hd_eq : d = k 0 * k 0 + k 1 * k 1 + k 2 * k 2 := rfl
  rw [hd_eq]
  ring

lemma lerayProj_linear {k : Fin 3 → ℝ} (α β : ℂ) (a b : Fin 3 → ℂ) :
    lerayProj k (fun j => α * a j + β * b j) =
      fun j => α * lerayProj k a j + β * lerayProj k b j := by
  funext j
  dsimp only [lerayProj, crDot]
  ring

lemma cNormSq_add_le_sq_sum (u v : Fin 3 → ℂ) :
    cNorm (fun j => u j + v j) ≤ cNorm u + cNorm v := by
  have hcs :
      ((u 0).re * (v 0).re + (u 0).im * (v 0).im +
       (u 1).re * (v 1).re + (u 1).im * (v 1).im +
       (u 2).re * (v 2).re + (u 2).im * (v 2).im) ^ 2 ≤
      cNormSq u * cNormSq v := by
    let x : Fin 6 → ℝ := ![(u 0).re, (u 0).im, (u 1).re, (u 1).im, (u 2).re, (u 2).im]
    let y : Fin 6 → ℝ := ![(v 0).re, (v 0).im, (v 1).re, (v 1).im, (v 2).re, (v 2).im]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, x, y,
      Matrix.cons_val_zero, Matrix.cons_val_succ] at h
    have hu : cNormSq u = (u 0).re ^ 2 + (u 0).im ^ 2 + (u 1).re ^ 2 + (u 1).im ^ 2 +
        (u 2).re ^ 2 + (u 2).im ^ 2 := by
      simp only [cNormSq, Complex.normSq_apply]; ring
    have hv : cNormSq v = (v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2 +
        (v 2).re ^ 2 + (v 2).im ^ 2 := by
      simp only [cNormSq, Complex.normSq_apply]; ring
    rw [hu, hv]
    linarith
  have hdot_le :
      (u 0).re * (v 0).re + (u 0).im * (v 0).im +
      (u 1).re * (v 1).re + (u 1).im * (v 1).im +
      (u 2).re * (v 2).re + (u 2).im * (v 2).im ≤ cNorm u * cNorm v := by
    have hr_nn : 0 ≤ cNorm u * cNorm v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hr_sq : (cNorm u * cNorm v) ^ 2 = cNormSq u * cNormSq v := by
      rw [mul_pow, cNorm_sq, cNorm_sq]
    nlinarith
  have hsq : cNormSq (fun j => u j + v j) ≤ (cNorm u + cNorm v) ^ 2 := by
    have hexp : cNormSq (fun j => u j + v j) = cNormSq u + cNormSq v +
        2 * ((u 0).re * (v 0).re + (u 0).im * (v 0).im +
             (u 1).re * (v 1).re + (u 1).im * (v 1).im +
             (u 2).re * (v 2).re + (u 2).im * (v 2).im) := by
      simp only [cNormSq, Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
    rw [hexp, add_sq, cNorm_sq, cNorm_sq]
    linarith
  have hnn : 0 ≤ cNorm u + cNorm v := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

lemma cNorm_smul (α : ℂ) (v : Fin 3 → ℂ) :
    cNorm (fun j => α * v j) = Real.sqrt (Complex.normSq α) * cNorm v := by
  dsimp only [cNorm, cNormSq]
  rw [← Real.sqrt_mul (Complex.normSq_nonneg α)]
  congr 1
  simp only [map_mul]
  ring

-- ============================================================================
-- H1: Unsymmetrized Lei-Lin Constant = 1 & Sharp Counterexamples
-- ============================================================================

/-- Hypothesis H1 (Unsymmetrized Triad Bound = 1 & Refutation of `1 / 2` and `2 / (3 sqrt 3)`):
1. For every `p, q in R^3` with `k = p + q != 0` and every `a ⊥ p`, `b` in `C^3`,
   `|P_{p+q}((a . q) b)| <= |p + q| * |a| * |b|`;
2. On the explicit integer-lattice family `p = (1, 0, 0), q = (0, n, 0), a = (0, 1, 0), b = (0, 0, 1)`
   (`|a| = |b| = 1`), `|P_{p+q}((a . q) b)| / (|p + q| |a| |b|) = n / sqrt(n^2 + 1) > 1 / 2 > 2 / (3 sqrt 3)`
   for every `n >= 1`, approaching `1` arbitrarily closely (`∀ eps > 0, ∃ n >= 1, 1 - eps < n / sqrt(n^2 + 1)`). -/
theorem unsymmetrized_triad_sharp_constant_one :
    (∀ (p q : Fin 3 → ℝ) (a b : Fin 3 → ℂ),
      0 < rNormSq (fun j => p j + q j) →
      crDot a p = 0 →
      cNorm (lerayProj (fun j => p j + q j) (fun j => crDot a q * b j)) ≤
        rNorm (fun j => p j + q j) * cNorm a * cNorm b) ∧
    (∀ n : ℕ, 1 ≤ n →
      let p : Fin 3 → ℝ := ![1, 0, 0]
      let q : Fin 3 → ℝ := ![0, (n : ℝ), 0]
      let a : Fin 3 → ℂ := ![0, 1, 0]
      let b : Fin 3 → ℂ := ![0, 0, 1]
      crDot a p = 0 ∧ crDot b q = 0 ∧
      cNorm a = 1 ∧ cNorm b = 1 ∧
      cNorm (lerayProj (fun j => p j + q j) (fun j => crDot a q * b j)) = (n : ℝ) ∧
      rNorm (fun j => p j + q j) = Real.sqrt ((n : ℝ) ^ 2 + 1) ∧
      (2 / (3 * Real.sqrt 3) : ℝ) < 1 / 2 ∧
      (1 / 2 : ℝ) < (n : ℝ) / Real.sqrt ((n : ℝ) ^ 2 + 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 1 ≤ n ∧ 1 - ε < (n : ℝ) / Real.sqrt ((n : ℝ) ^ 2 + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q a b hk hap
    let k : Fin 3 → ℝ := fun j => p j + q j
    have haq : crDot a q = crDot a k := by
      have : crDot a k = crDot a p + crDot a q := by dsimp only [k, crDot]; push_cast; ring
      rw [this, hap, zero_add]
    have hpyth_a := lerayProj_normSq_identity hk a
    have hpyth_b := lerayProj_normSq_identity hk b
    have hdot_le : Complex.normSq (crDot a k) ≤ rNormSq k * cNormSq a := by
      have h1 : Complex.normSq (crDot a k) / rNormSq k ≤ cNormSq a := by
        linarith [cNormSq_nonneg (lerayProj k a)]
      have h2 := (div_le_iff₀ hk).mp h1
      linarith
    have hpb_le : cNormSq (lerayProj k b) ≤ cNormSq b := by
      have hnn : 0 ≤ Complex.normSq (crDot b k) / rNormSq k :=
        div_nonneg (Complex.normSq_nonneg _) (le_of_lt hk)
      linarith
    have hproj_smul : lerayProj k (fun j => crDot a q * b j) =
        fun j => crDot a k * lerayProj k b j := by
      funext j
      rw [haq]
      dsimp only [lerayProj, crDot]
      ring
    rw [show (fun j => p j + q j) = k from rfl, hproj_smul, cNorm_smul]
    have h1 : Real.sqrt (Complex.normSq (crDot a k)) ≤ rNorm k * cNorm a := by
      have hnn : 0 ≤ rNorm k * cNorm a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [← Real.sqrt_sq hnn, mul_pow, rNorm_sq, cNorm_sq]
      exact Real.sqrt_le_sqrt hdot_le
    have h2 : cNorm (lerayProj k b) ≤ cNorm b := Real.sqrt_le_sqrt hpb_le
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · intro n hn p q a b
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hkn : rNormSq (fun j => p j + q j) = (n : ℝ) ^ 2 + 1 := by
      simp [rNormSq, rDot, p, q]; ring
    refine ⟨by simp [crDot, p, a], by simp [crDot, q, b],
      by simp [cNorm, cNormSq, a], by simp [cNorm, cNormSq, b], ?_, ?_, ?_, ?_⟩
    · have hproj : lerayProj (fun j => p j + q j) (fun j => crDot a q * b j) =
          ![0, 0, (n : ℂ)] := by
        funext j; fin_cases j <;> simp [lerayProj, crDot, p, q, a, b]
      rw [hproj]
      simp [cNorm, cNormSq]
    · dsimp only [rNorm]; rw [hkn]
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hsq : (4 : ℝ) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    · have hden : 0 < Real.sqrt ((n : ℝ) ^ 2 + 1) := by positivity
      rw [lt_div_iff₀ hden]
      have hsq : ((1 / 2 : ℝ) * Real.sqrt ((n : ℝ) ^ 2 + 1)) ^ 2 < (n : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith
      have hl_nn : 0 ≤ (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) ^ 2 + 1) := by positivity
      nlinarith
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / ε) 1)
    have hn1_r : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
    have hn_ge1 : 1 ≤ n := by
      have : (0 : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast (by exact_mod_cast this : 0 < n)
    refine ⟨n, hn_ge1, ?_⟩
    have hn_inv : 1 / ε < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
    have h1 : 1 < ε * (n : ℝ) := by
      have := mul_lt_mul_of_pos_left hn_inv hε
      rwa [mul_one_div_cancel (ne_of_gt hε)] at this
    have hden : 0 < Real.sqrt ((n : ℝ) ^ 2 + 1) := by positivity
    rw [lt_div_iff₀ hden]
    by_cases h1e : 1 - ε ≤ 0
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h1e (le_of_lt hden)) (by linarith)
    · have h1e' : 0 < 1 - ε := lt_of_not_ge h1e
      have hsq : ((1 - ε) * Real.sqrt ((n : ℝ) ^ 2 + 1)) ^ 2 < (n : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h2 : (1 - ε) ^ 2 * ((n : ℝ) ^ 2 + 1) - (n : ℝ) ^ 2 =
            -(2 * ε * (n : ℝ) ^ 2) + ε ^ 2 * (n : ℝ) ^ 2 + (1 - ε) ^ 2 := by ring
        have hlt1 : ε < 1 := by linarith
        have hn2_ge : (1 : ℝ) < (n : ℝ) ^ 2 := by nlinarith
        have hterm1 : ε ^ 2 * (n : ℝ) ^ 2 < ε * (n : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
        have hterm2 : (1 - ε) ^ 2 < 1 := by nlinarith
        have hterm3 : (1 : ℝ) < ε * (n : ℝ) ^ 2 := by nlinarith
        linarith
      nlinarith [mul_nonneg (le_of_lt h1e') (le_of_lt hden)]

-- ============================================================================
-- H2: Universal General-Angle Symmetrized Triad Theorem (Constant = 1 / 2)
--     & Single Non-Orthogonal Triad Refutation of 2 / (3 sqrt 3)
-- ============================================================================

/-- Positive Bridge H2a (Universal General-Angle Symmetrized Triad Bound = `1 / 2`):
For EVERY `p, q in R^3` with `k = p + q != 0` and EVERY complex solenoidal `a ⊥ p`, `b ⊥ q`
in `C^3`,
  `|P_{p+q}((a . q) b + (b . p) a)| <= |p + q| * |a| * |b|`
with NO factor of 2! Consequently, dividing by `2 |p + q|` for the symmetrized Navier-Stokes
bilinear kernel `(1/2) P_{p+q}((a . q) b + (b . p) a)` gives the universal constant `1 / 2`,
doubling the classical Lei-Lin smallness threshold from `nu` to `2 nu` across all angles. -/
theorem universal_symmetrized_triad_bound_half
    (p q : Fin 3 → ℝ) (a b : Fin 3 → ℂ)
    (hk : 0 < rNormSq (fun j => p j + q j))
    (hap : crDot a p = 0) (hbq : crDot b q = 0) :
    cNorm (symTriad p q a b) ≤ rNorm (fun j => p j + q j) * cNorm a * cNorm b := by
  let k : Fin 3 → ℝ := fun j => p j + q j
  have haq : crDot a q = crDot a k := by
    have : crDot a k = crDot a p + crDot a q := by dsimp only [k, crDot]; push_cast; ring
    rw [this, hap, zero_add]
  have hbp : crDot b p = crDot b k := by
    have : crDot b k = crDot b p + crDot b q := by dsimp only [k, crDot]; push_cast; ring
    rw [this, hbq, add_zero]
  have hsym_eq : symTriad p q a b =
      fun j => crDot a k * lerayProj k b j + crDot b k * lerayProj k a j := by
    dsimp only [symTriad]
    rw [show (fun j => p j + q j) = k from rfl, haq, hbp]
    exact lerayProj_linear (crDot a k) (crDot b k) b a
  rw [hsym_eq, show (fun j => p j + q j) = k from rfl]
  have htri := cNormSq_add_le_sq_sum
    (fun j => crDot a k * lerayProj k b j) (fun j => crDot b k * lerayProj k a j)
  rw [cNorm_smul, cNorm_smul] at htri
  -- Set `α = |a . k| / |k|`, `a⊥ = |P_k a|`, `β = |b . k| / |k|`, `b⊥ = |P_k b|`.
  -- By Leray-Pythagoras, `α^2 + a⊥^2 = |a|^2` and `β^2 + b⊥^2 = |b|^2`.
  have hpyth_a := lerayProj_normSq_identity hk a
  have hpyth_b := lerayProj_normSq_identity hk b
  set u1 : ℝ := Real.sqrt (Complex.normSq (crDot a k))
  set u2 : ℝ := rNorm k * cNorm (lerayProj k a)
  set v1 : ℝ := rNorm k * cNorm (lerayProj k b)
  set v2 : ℝ := Real.sqrt (Complex.normSq (crDot b k))
  have hsum_u : u1 ^ 2 + u2 ^ 2 = rNormSq k * cNormSq a := by
    dsimp only [u1, u2]
    rw [Real.sq_sqrt (Complex.normSq_nonneg _), mul_pow, rNorm_sq, cNorm_sq]
    have h1 := congrArg (rNormSq k * ·) hpyth_a
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hk)] at h1
    linarith
  have hsum_v : v1 ^ 2 + v2 ^ 2 = rNormSq k * cNormSq b := by
    dsimp only [v1, v2]
    rw [Real.sq_sqrt (Complex.normSq_nonneg _), mul_pow, rNorm_sq, cNorm_sq]
    have h1 := congrArg (rNormSq k * ·) hpyth_b
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hk)] at h1
    linarith
  -- Cauchy-Schwarz: `(u1 * v1 + u2 * v2)^2 <= (u1^2 + u2^2) * (v1^2 + v2^2)`.
  have hcs_sq : (u1 * v1 + u2 * v2) ^ 2 ≤ (rNormSq k * cNormSq a) * (rNormSq k * cNormSq b) := by
    rw [← hsum_u, ← hsum_v]
    nlinarith [sq_nonneg (u1 * v2 - u2 * v1)]
  have hcs : u1 * v1 + u2 * v2 ≤ rNormSq k * (cNorm a * cNorm b) := by
    have hr_nn : 0 ≤ rNormSq k * (cNorm a * cNorm b) :=
      mul_nonneg (le_of_lt hk) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hr_sq : (rNormSq k * (cNorm a * cNorm b)) ^ 2 =
        (rNormSq k * cNormSq a) * (rNormSq k * cNormSq b) := by
      rw [mul_pow, mul_pow, cNorm_sq, cNorm_sq]; ring
    nlinarith [mul_nonneg (Real.sqrt_nonneg (Complex.normSq (crDot a k)))
        (mul_nonneg (Real.sqrt_nonneg (rNormSq k)) (Real.sqrt_nonneg (cNormSq (lerayProj k b))))]
  have hmul : rNorm k * (u1 * cNorm (lerayProj k b) + v2 * cNorm (lerayProj k a)) =
      u1 * v1 + u2 * v2 := by
    dsimp only [v1, u2]; ring
  have hrk_pos : 0 < rNorm k := Real.sqrt_pos.mpr hk
  have hrk_sq : rNorm k * rNorm k = rNormSq k := by rw [← sq, rNorm_sq]
  have hdiv : u1 * cNorm (lerayProj k b) + v2 * cNorm (lerayProj k a) ≤
      rNorm k * cNorm a * cNorm b := by
    have hprod : rNorm k * (u1 * cNorm (lerayProj k b) + v2 * cNorm (lerayProj k a)) ≤
        rNorm k * (rNorm k * cNorm a * cNorm b) := by
      calc rNorm k * (u1 * cNorm (lerayProj k b) + v2 * cNorm (lerayProj k a))
          = u1 * v1 + u2 * v2 := hmul
        _ ≤ rNormSq k * (cNorm a * cNorm b) := hcs
        _ = rNorm k * (rNorm k * cNorm a * cNorm b) := by rw [← hrk_sq]; ring
    exact le_of_mul_le_mul_left hprod hrk_pos
  exact le_trans htri hdiv

/-- Refutation H2b (Single Non-Orthogonal Triad Refutes `2 / (3 sqrt 3)` & Blows Up `|p + q|^3`):
On the explicit equal-length non-orthogonal family `p = (n, 1, 0), q = (-n, 1, 0)` (`|p| = |q| = sqrt(n^2 + 1)`,
`|p + q| = 2`) with solenoidal `a = (1, -n, 0)` (`|a| = sqrt(n^2 + 1)`) and `b = (0, 0, 1)` (`|b| = 1`):
1. The weighted single-triad ratio `|symTriad p q a b| / (|p + q| * (|p| / |q| + |q| / |p|) * |a| * |b|)`
   equals `n / (2 sqrt(n^2 + 1))`, which strictly exceeds `2 / (3 sqrt 3)` for EVERY `n >= 2`
   and approaches `1 / 2` arbitrarily closely as `n -> infinity` (sharpness of `1 / 2` for single triads);
2. Dividing instead by `|p + q|^3` yields
   `|p| |q| * |symTriad p q a b| / (|p + q|^3 * |a| * |b|) = n * sqrt(n^2 + 1) / 4`,
   which grows without bound (`>= n^2 / 4`), refuting any finite `|p + q|^3` single-triad bound. -/
theorem single_nonorthogonal_triad_refutes_two_over_three_sqrt_three (n : ℕ) (hn : 2 ≤ n) :
    let nR : ℝ := (n : ℝ)
    let p : Fin 3 → ℝ := ![nR, 1, 0]
    let q : Fin 3 → ℝ := ![-nR, 1, 0]
    let a : Fin 3 → ℂ := ![1, -(nR : ℂ), 0]
    let b : Fin 3 → ℂ := ![0, 0, 1]
    crDot a p = 0 ∧ crDot b q = 0 ∧
    cNorm (symTriad p q a b) = 2 * nR ∧
    rNorm (fun j => p j + q j) = 2 ∧
    cNorm a = Real.sqrt (nR ^ 2 + 1) ∧ cNorm b = 1 ∧
    cNorm (symTriad p q a b) /
      (rNorm (fun j => p j + q j) * (rNorm p / rNorm q + rNorm q / rNorm p) * cNorm a * cNorm b) =
      nR / (2 * Real.sqrt (nR ^ 2 + 1)) ∧
    (2 / (3 * Real.sqrt 3) : ℝ) <
      cNorm (symTriad p q a b) /
        (rNorm (fun j => p j + q j) * (rNorm p / rNorm q + rNorm q / rNorm p) * cNorm a * cNorm b) ∧
    (rNorm p * rNorm q * cNorm (symTriad p q a b)) /
      (rNorm (fun j => p j + q j) ^ 3 * cNorm a * cNorm b) =
      nR * Real.sqrt (nR ^ 2 + 1) / 4 ∧
    nR ^ 2 / 4 <
      (rNorm p * rNorm q * cNorm (symTriad p q a b)) /
        (rNorm (fun j => p j + q j) ^ 3 * cNorm a * cNorm b) := by
  intro nR p q a b
  have hn2 : (2 : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast hn
  have hsym : symTriad p q a b = ![0, 0, -(2 * (nR : ℂ))] := by
    funext j
    fin_cases j <;> simp [symTriad, lerayProj, crDot, rNormSq, rDot, p, q, a, b]
    ring
  have hsym_norm : cNorm (symTriad p q a b) = 2 * nR := by
    have hsq : cNormSq (symTriad p q a b) = (2 * nR) ^ 2 := by
      rw [hsym]; simp [cNormSq]; ring
    dsimp only [cNorm]; rw [hsq, Real.sqrt_sq (by linarith)]
  have hk_norm : rNorm (fun j => p j + q j) = 2 := by
    have hsq : rNormSq (fun j => p j + q j) = 2 ^ 2 := by simp [rNormSq, rDot, p, q]; ring
    dsimp only [rNorm]; rw [hsq, Real.sqrt_sq (by norm_num)]
  have ha_norm : cNorm a = Real.sqrt (nR ^ 2 + 1) := by
    have hsq : cNormSq a = nR ^ 2 + 1 := by simp [cNormSq, a]; ring
    dsimp only [cNorm]; rw [hsq]
  have hb_norm : cNorm b = 1 := by
    have hsq : cNormSq b = 1 := by simp [cNormSq, b]
    dsimp only [cNorm]; rw [hsq, Real.sqrt_one]
  have hp_norm : rNorm p = Real.sqrt (nR ^ 2 + 1) := by
    have hsq : rNormSq p = nR ^ 2 + 1 := by simp [rNormSq, rDot, p]; ring
    dsimp only [rNorm]; rw [hsq]
  have hq_norm : rNorm q = Real.sqrt (nR ^ 2 + 1) := by
    have hsq : rNormSq q = nR ^ 2 + 1 := by simp [rNormSq, rDot, q]; ring
    dsimp only [rNorm]; rw [hsq]
  have hden_pos : 0 < Real.sqrt (nR ^ 2 + 1) := by positivity
  have hratio_eq :
      cNorm (symTriad p q a b) /
        (rNorm (fun j => p j + q j) * (rNorm p / rNorm q + rNorm q / rNorm p) * cNorm a * cNorm b) =
      nR / (2 * Real.sqrt (nR ^ 2 + 1)) := by
    rw [hsym_norm, hk_norm, ha_norm, hb_norm, hp_norm, hq_norm, div_self (ne_of_gt hden_pos)]
    field_simp [ne_of_gt hden_pos]; ring
  have hcube_eq :
      (rNorm p * rNorm q * cNorm (symTriad p q a b)) /
        (rNorm (fun j => p j + q j) ^ 3 * cNorm a * cNorm b) =
      nR * Real.sqrt (nR ^ 2 + 1) / 4 := by
    rw [hp_norm, hq_norm, hsym_norm, hk_norm, ha_norm, hb_norm]
    field_simp [ne_of_gt hden_pos]; ring
  refine ⟨by simp [crDot, p, a], by simp [crDot, q, b], hsym_norm, hk_norm, ha_norm, hb_norm,
    hratio_eq, ?_, hcube_eq, ?_⟩
  · rw [hratio_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hsq : (2 * (2 * Real.sqrt (nR ^ 2 + 1))) ^ 2 < (nR * (3 * Real.sqrt 3)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
      nlinarith
    have hl_nn : 0 ≤ 2 * (2 * Real.sqrt (nR ^ 2 + 1)) := by positivity
    have hr_nn : 0 ≤ nR * (3 * Real.sqrt 3) := by positivity
    nlinarith
  · rw [hcube_eq]
    have hgt : nR < Real.sqrt (nR ^ 2 + 1) := by
      have hsq : nR ^ 2 < (Real.sqrt (nR ^ 2 + 1)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; linarith
      nlinarith [Real.sqrt_nonneg (nR ^ 2 + 1)]
    nlinarith

-- ============================================================================
-- H3: Sharp General-Angle 3D Hermitian-Paired Wiener Constant = 2 / (3 sqrt 3)
-- ============================================================================

set_option maxHeartbeats 600000 in
/-- Core Algebraic SOS Lemma H3a (Exact 4-Identity General-Angle Bound):
For every `r > 0`, `c` with `c^2 <= 1`, and real `a, a', b, b'` with `a^2 + a'^2 = 1`, `b^2 + b'^2 = 1`,
setting `A = 1 + r^2`, `dp = A + 2 r c > 0`, `dm = A - 2 r c > 0`, `X = a^2 b^2`,
`Q_out = (r a b' + a' b)^2`:
  `(1 / 2) * (1 - c^2) * [ (r^2 - 1)^2 * X * (1 / dp^2 + 1 / dm^2) + Q_out * (1 / dp + 1 / dm) ]
    <= (4 / 27) * (r + 1 / r)^2`. -/
theorem general_angle_paired_algebraic_sos
    {r c a a' b b' : ℝ}
    (hr : 0 < r) (hc : c ^ 2 ≤ 1)
    (hdp : 0 < 1 + r ^ 2 + 2 * r * c) (hdm : 0 < 1 + r ^ 2 - 2 * r * c)
    (hna : a ^ 2 + a' ^ 2 = 1) (hnb : b ^ 2 + b' ^ 2 = 1) :
    let A : ℝ := 1 + r ^ 2
    let dp : ℝ := A + 2 * r * c
    let dm : ℝ := A - 2 * r * c
    let X : ℝ := a ^ 2 * b ^ 2
    let Qout : ℝ := (r * a * b' + a' * b) ^ 2
    (1 / 2 : ℝ) * (1 - c ^ 2) *
      ((r ^ 2 - 1) ^ 2 * X * (1 / dp ^ 2 + 1 / dm ^ 2) + Qout * (1 / dp + 1 / dm)) ≤
      (4 / 27 : ℝ) * (r + 1 / r) ^ 2 := by
  -- First prove the `1 <= r` case; then deduce `0 < r < 1` by the exact symmetry `(r, a, a', b, b') <-> (1/r, b, b', a, a')`.
  suffices hge1 : ∀ (r c a a' b b' : ℝ),
      1 ≤ r → c ^ 2 ≤ 1 →
      0 < 1 + r ^ 2 + 2 * r * c → 0 < 1 + r ^ 2 - 2 * r * c →
      a ^ 2 + a' ^ 2 = 1 → b ^ 2 + b' ^ 2 = 1 →
      (1 / 2 : ℝ) * (1 - c ^ 2) *
        ((r ^ 2 - 1) ^ 2 * (a ^ 2 * b ^ 2) *
            (1 / (1 + r ^ 2 + 2 * r * c) ^ 2 + 1 / (1 + r ^ 2 - 2 * r * c) ^ 2) +
          (r * a * b' + a' * b) ^ 2 *
            (1 / (1 + r ^ 2 + 2 * r * c) + 1 / (1 + r ^ 2 - 2 * r * c))) ≤
        (4 / 27 : ℝ) * (r + 1 / r) ^ 2 by
    rcases le_or_gt 1 r with hr1 | hr1
    · exact hge1 r c a a' b b' hr1 hc hdp hdm hna hnb
    · have hrinv_ge1 : 1 ≤ 1 / r := (one_le_div hr).mpr (le_of_lt hr1)
      have hdp_inv : 0 < 1 + (1 / r) ^ 2 + 2 * (1 / r) * c := by
        have h1 : 1 + (1 / r) ^ 2 + 2 * (1 / r) * c = (1 + r ^ 2 + 2 * r * c) / r ^ 2 := by
          field_simp [ne_of_gt hr]; ring
        rw [h1]; exact div_pos hdp (sq_pos_of_pos hr)
      have hdm_inv : 0 < 1 + (1 / r) ^ 2 - 2 * (1 / r) * c := by
        have h1 : 1 + (1 / r) ^ 2 - 2 * (1 / r) * c = (1 + r ^ 2 - 2 * r * c) / r ^ 2 := by
          field_simp [ne_of_gt hr]; ring
        rw [h1]; exact div_pos hdm (sq_pos_of_pos hr)
      have hsym := hge1 (1 / r) c b b' a a' hrinv_ge1 hc hdp_inv hdm_inv hnb hna
      have hne_r : r ≠ 0 := ne_of_gt hr
      have hne_dp : 1 + r ^ 2 + 2 * r * c ≠ 0 := ne_of_gt hdp
      have hne_dm : 1 + r ^ 2 - 2 * r * c ≠ 0 := ne_of_gt hdm
      have hlhs_eq :
          (1 / 2 : ℝ) * (1 - c ^ 2) *
            (((1 / r) ^ 2 - 1) ^ 2 * (b ^ 2 * a ^ 2) *
                (1 / (1 + (1 / r) ^ 2 + 2 * (1 / r) * c) ^ 2 +
                  1 / (1 + (1 / r) ^ 2 - 2 * (1 / r) * c) ^ 2) +
              (1 / r * b * a' + b' * a) ^ 2 *
                (1 / (1 + (1 / r) ^ 2 + 2 * (1 / r) * c) +
                  1 / (1 + (1 / r) ^ 2 - 2 * (1 / r) * c))) =
          (1 / 2 : ℝ) * (1 - c ^ 2) *
            ((r ^ 2 - 1) ^ 2 * (a ^ 2 * b ^ 2) *
                (1 / (1 + r ^ 2 + 2 * r * c) ^ 2 + 1 / (1 + r ^ 2 - 2 * r * c) ^ 2) +
              (r * a * b' + a' * b) ^ 2 *
                (1 / (1 + r ^ 2 + 2 * r * c) + 1 / (1 + r ^ 2 - 2 * r * c))) := by
        have h1 : 1 + (1 / r) ^ 2 + 2 * (1 / r) * c = (1 + r ^ 2 + 2 * r * c) / r ^ 2 := by
          field_simp [hne_r]; ring
        have h2 : 1 + (1 / r) ^ 2 - 2 * (1 / r) * c = (1 + r ^ 2 - 2 * r * c) / r ^ 2 := by
          field_simp [hne_r]; ring
        rw [h1, h2]
        field_simp [hne_r, hne_dp, hne_dm]
        ring
      have hrhs_eq : (4 / 27 : ℝ) * (1 / r + 1 / (1 / r)) ^ 2 = (4 / 27 : ℝ) * (r + 1 / r) ^ 2 := by
        field_simp [hne_r]; ring
      dsimp only
      linarith
  -- Main proof for `1 <= r`:
  intro r c a a' b b' hr1 hc hdp hdm hna hnb
  have hr_pos : 0 < r := by linarith
  have hu_ge1 : 1 ≤ r ^ 2 := by nlinarith
  set A : ℝ := 1 + r ^ 2
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  set t : ℝ := 4 * r ^ 2 / A ^ 2
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have ht_le1 : t ≤ 1 := by
    dsimp only [t, A]
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (r ^ 2 - 1)]
  have h1mt : 1 - t = (r ^ 2 - 1) ^ 2 / A ^ 2 := by
    dsimp only [t, A]; field_simp [ne_of_gt hA_pos]; ring
  set u : ℝ := c ^ 2
  have hu_nn : 0 ≤ u := sq_nonneg c
  have hden_pos : 0 < 1 - t * u := by
    have hmul : A ^ 2 * (1 - t * u) = (A + 2 * r * c) * (A - 2 * r * c) := by
      dsimp only [t, u]; field_simp [ne_of_gt hA_pos]; ring
    have hprod_pos : 0 < (A + 2 * r * c) * (A - 2 * r * c) := mul_pos hdp hdm
    nlinarith [sq_pos_of_pos hA_pos]
  set w : ℝ := (1 - t) / (1 - t * u)
  have hw_lo : 1 - t ≤ w := by
    dsimp only [w]
    rw [le_div_iff₀ hden_pos]
    have : 0 ≤ (1 - t) * (t * u) := mul_nonneg (by linarith) (mul_nonneg (le_of_lt ht_pos) hu_nn)
    nlinarith
  set X : ℝ := a ^ 2 * b ^ 2
  have hX_nn : 0 ≤ X := by positivity
  have hX_le1 : X ≤ 1 := by
    have ha_le1 : a ^ 2 ≤ 1 := by linarith [hna, sq_nonneg a']
    have hb_le1 : b ^ 2 ≤ 1 := by linarith [hnb, sq_nonneg b']
    exact mul_le_one₀ ha_le1 (sq_nonneg b) hb_le1
  set P : ℝ := (r * a * b' + a' * b) ^ 2 / A
  have hP_nn : 0 ≤ P := by positivity
  set cap : ℝ := r ^ 2 / A
  -- Exact rewrite of LHS into `(1 / t) * (1 - w) * (2 X w + P - (1 - t) X)`!
  have h_tU_eq :
      t * ((1 / 2 : ℝ) * (1 - c ^ 2) *
        ((r ^ 2 - 1) ^ 2 * X * (1 / (A + 2 * r * c) ^ 2 + 1 / (A - 2 * r * c) ^ 2) +
          (r * a * b' + a' * b) ^ 2 * (1 / (A + 2 * r * c) + 1 / (A - 2 * r * c)))) =
      (1 - w) * (2 * X * w + P - (1 - t) * X) := by
    have hne_dp : A + 2 * r * c ≠ 0 := ne_of_gt hdp
    have hne_dm : A - 2 * r * c ≠ 0 := ne_of_gt hdm
    have hne_A : A ≠ 0 := ne_of_gt hA_pos
    have hne_den : 1 - t * u ≠ 0 := ne_of_gt hden_pos
    have h1mw : 1 - w = t * (1 - u) / (1 - t * u) := by
      dsimp only [w]; field_simp [hne_den]; ring
    have h2w : 2 * w - (1 - t) = (1 - t) * (1 + t * u) / (1 - t * u) := by
      dsimp only [w]; field_simp [hne_den]; ring
    have hsum1 : 1 / (A + 2 * r * c) + 1 / (A - 2 * r * c) = 2 / (A * (1 - t * u)) := by
      have hmul : A ^ 2 * (1 - t * u) = (A + 2 * r * c) * (A - 2 * r * c) := by
        dsimp only [t, u]; field_simp [hne_A]; ring
      field_simp [hne_dp, hne_dm, hne_A, hne_den]
      linear_combination 2 * hmul
    have hsum2 : 1 / (A + 2 * r * c) ^ 2 + 1 / (A - 2 * r * c) ^ 2 =
        2 * (1 + t * u) / (A ^ 2 * (1 - t * u) ^ 2) := by
      have hmul : A ^ 2 * (1 - t * u) = (A + 2 * r * c) * (A - 2 * r * c) := by
        dsimp only [t, u]; field_simp [hne_A]; ring
      have hadd : A ^ 2 * (1 + t * u) = A ^ 2 + (2 * r * c) ^ 2 := by
        dsimp only [t, u]; field_simp [hne_A]; ring
      have hpow2 : (A + 2 * r * c) ^ 2 * (A - 2 * r * c) ^ 2 = A ^ 4 * (1 - t * u) ^ 2 := by
        calc (A + 2 * r * c) ^ 2 * (A - 2 * r * c) ^ 2
            = ((A + 2 * r * c) * (A - 2 * r * c)) ^ 2 := by ring
          _ = (A ^ 2 * (1 - t * u)) ^ 2 := by rw [← hmul]
          _ = A ^ 4 * (1 - t * u) ^ 2 := by ring
      have hsum_num : (A - 2 * r * c) ^ 2 + (A + 2 * r * c) ^ 2 = 2 * A ^ 2 * (1 + t * u) := by
        linear_combination -2 * hadd
      calc 1 / (A + 2 * r * c) ^ 2 + 1 / (A - 2 * r * c) ^ 2
          = ((A - 2 * r * c) ^ 2 + (A + 2 * r * c) ^ 2) /
              ((A + 2 * r * c) ^ 2 * (A - 2 * r * c) ^ 2) := by
            field_simp [hne_dp, hne_dm]
        _ = (2 * A ^ 2 * (1 + t * u)) / (A ^ 4 * (1 - t * u) ^ 2) := by rw [hsum_num, hpow2]
        _ = 2 * (1 + t * u) / (A ^ 2 * (1 - t * u) ^ 2) := by
            field_simp [hne_A, hne_den]
    rw [hsum1, hsum2, h1mw]
    have hcoeff : 2 * X * w + P - (1 - t) * X = (2 * w - (1 - t)) * X + P := by ring
    rw [hcoeff, h2w]
    dsimp only [P]
    rw [h1mt]
    dsimp only [u]
    have hne_den' : 1 - t * c ^ 2 ≠ 0 := hne_den
    have hmul_ne : A ^ 2 * (1 - t * c ^ 2) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hne_A) (pow_ne_zero 2 hne_den')
    apply mul_right_cancel₀ hmul_ne
    have hL :
        t * ((1 / 2 : ℝ) * (1 - c ^ 2) *
          ((r ^ 2 - 1) ^ 2 * X * (2 * (1 + t * c ^ 2) / (A ^ 2 * (1 - t * c ^ 2) ^ 2)) +
            (r * a * b' + a' * b) ^ 2 * (2 / (A * (1 - t * c ^ 2))))) *
          (A ^ 2 * (1 - t * c ^ 2) ^ 2) =
        t * (1 - c ^ 2) *
          ((r ^ 2 - 1) ^ 2 * X * (1 + t * c ^ 2) +
            (r * a * b' + a' * b) ^ 2 * A * (1 - t * c ^ 2)) := by
      field_simp [hne_A, hne_den']
    have hR :
        t * (1 - c ^ 2) / (1 - t * c ^ 2) *
          ((r ^ 2 - 1) ^ 2 / A ^ 2 * (1 + t * c ^ 2) / (1 - t * c ^ 2) * X +
            (r * a * b' + a' * b) ^ 2 / A) *
          (A ^ 2 * (1 - t * c ^ 2) ^ 2) =
        t * (1 - c ^ 2) *
          ((r ^ 2 - 1) ^ 2 * X * (1 + t * c ^ 2) +
            (r * a * b' + a' * b) ^ 2 * A * (1 - t * c ^ 2)) := by
      field_simp [hne_A, hne_den']
    rw [hL, hR]
  -- Goal reduces to `t * LHS <= 16 / 27` since `t * ((4 / 27) * (r + 1 / r)^2) = 16 / 27`.
  have hrhs_t : t * ((4 / 27 : ℝ) * (r + 1 / r) ^ 2) = 16 / 27 := by
    dsimp only [t, A]; field_simp [ne_of_gt hr_pos, ne_of_gt hA_pos]; ring
  suffices hmain : (1 - w) * (2 * X * w + P - (1 - t) * X) ≤ 16 / 27 by
    have h1 : t * ((1 / 2 : ℝ) * (1 - c ^ 2) *
        ((r ^ 2 - 1) ^ 2 * X * (1 / (A + 2 * r * c) ^ 2 + 1 / (A - 2 * r * c) ^ 2) +
          (r * a * b' + a' * b) ^ 2 * (1 / (A + 2 * r * c) + 1 / (A - 2 * r * c)))) ≤
        t * ((4 / 27 : ℝ) * (r + 1 / r) ^ 2) := by
      rw [h_tU_eq, hrhs_t]; exact hmain
    exact le_of_mul_le_mul_left h1 ht_pos
  -- SOS Lemma 1: `(1 - t) * X + P <= cap` (exact 3-term sum of squares!).
  have hcap_le : (1 - t) * X + P ≤ cap := by
    dsimp only [P, cap, X]
    rw [h1mt]
    have hdiff : A ^ 2 * (r ^ 2 / A - ((r ^ 2 - 1) ^ 2 / A ^ 2 * (a ^ 2 * b ^ 2) +
        (r * a * b' + a' * b) ^ 2 / A)) =
        A * (r * a' * b' - a * b) ^ 2 + (r ^ 2 - 1) * A * (a' * b) ^ 2 +
          2 * (r ^ 2 - 1) * (a * b) ^ 2 := by
      have h1 : (a ^ 2 + a' ^ 2) * (b ^ 2 + b' ^ 2) = 1 := by rw [hna, hnb, mul_one]
      have hne_A : A ≠ 0 := ne_of_gt hA_pos
      field_simp [hne_A]
      dsimp only [A]
      linear_combination r ^ 2 * (1 + r ^ 2) * (-h1)
    have hnn : 0 ≤ A * (r * a' * b' - a * b) ^ 2 + (r ^ 2 - 1) * A * (a' * b) ^ 2 +
        2 * (r ^ 2 - 1) * (a * b) ^ 2 := by
      have hrm1 : 0 ≤ r ^ 2 - 1 := by linarith
      exact add_nonneg
        (add_nonneg (mul_nonneg (le_of_lt hA_pos) (sq_nonneg _))
          (mul_nonneg (mul_nonneg hrm1 (le_of_lt hA_pos)) (sq_nonneg _)))
        (mul_nonneg (mul_nonneg (by norm_num) hrm1) (sq_nonneg _))
    have hscaled : 0 ≤ A ^ 2 * (r ^ 2 / A - ((r ^ 2 - 1) ^ 2 / A ^ 2 * (a ^ 2 * b ^ 2) +
        (r * a * b' + a' * b) ^ 2 / A)) := by linarith
    have hpos2 : 0 < A ^ 2 := sq_pos_of_pos hA_pos
    have hsub := nonneg_of_mul_nonneg_right hscaled hpos2
    linarith
  -- SOS Lemma 2: `P <= 1 - X` (Cauchy-Schwarz).
  have hP_le_1mX : P ≤ 1 - X := by
    dsimp only [P, X]
    rw [div_le_iff₀ hA_pos]
    have hcs_diff : A * (a ^ 2 * b' ^ 2 + a' ^ 2 * b ^ 2) - (r * a * b' + a' * b) ^ 2 =
        (a * b' - r * a' * b) ^ 2 := by dsimp only [A]; ring
    have hcs : (r * a * b' + a' * b) ^ 2 ≤ A * (a ^ 2 * b' ^ 2 + a' ^ 2 * b ^ 2) := by
      have hsq : 0 ≤ (a * b' - r * a' * b) ^ 2 := sq_nonneg _
      linarith
    have hprod : (a ^ 2 + a' ^ 2) * (b ^ 2 + b' ^ 2) = 1 := by rw [hna, hnb, mul_one]
    have h1_diff : (1 - a ^ 2 * b ^ 2) - (a ^ 2 * b' ^ 2 + a' ^ 2 * b ^ 2) = (a' * b') ^ 2 := by
      linear_combination -hprod
    have h1 : a ^ 2 * b' ^ 2 + a' ^ 2 * b ^ 2 ≤ 1 - a ^ 2 * b ^ 2 := by
      have hsq : 0 ≤ (a' * b') ^ 2 := sq_nonneg _
      linarith
    rw [mul_comm (1 - a ^ 2 * b ^ 2) A]
    exact le_trans hcs (mul_le_mul_of_nonneg_left h1 (le_of_lt hA_pos))
  -- SOS Lemma 3: `t * cap <= 16 / 27` via `4 (1 + r^2)^3 - 27 r^4 = (r^2 - 2)^2 (4 r^2 + 1) >= 0`.
  have htcap : t * cap ≤ 16 / 27 := by
    dsimp only [t, cap, A]
    have hnum : 4 * (1 + r ^ 2) ^ 3 - 27 * r ^ 4 = (r ^ 2 - 2) ^ 2 * (4 * r ^ 2 + 1) := by ring
    have hnn : 0 ≤ (r ^ 2 - 2) ^ 2 * (4 * r ^ 2 + 1) := by positivity
    have hden : 0 < (1 + r ^ 2) ^ 3 := by positivity
    rw [div_mul_div_comm,
      show 4 * r ^ 2 * r ^ 2 = 4 * r ^ 4 by ring,
      show (1 + r ^ 2) ^ 2 * (1 + r ^ 2) = (1 + r ^ 2) ^ 3 by ring,
      div_le_div_iff₀ hden (by norm_num)]
    linarith
  -- Now split on Case 1 (`P >= (3 t - 1) X`, boundary maximum at `w = 1 - t`)
  -- vs. Case 2 (`P <= (3 t - 1) X`, interior quadratic vertex).
  by_cases hcase : (3 * t - 1) * X ≤ P
  · -- Case 1: `(1 - w) (2 X w + P - (1 - t) X) <= t * ((1 - t) X + P) <= t * cap <= 16 / 27`.
    have hmono : (1 - w) * (2 * X * w + P - (1 - t) * X) ≤ t * ((1 - t) * X + P) := by
      have hdiff : t * ((1 - t) * X + P) - (1 - w) * (2 * X * w + P - (1 - t) * X) =
          (w - (1 - t)) * (2 * X * (w - (1 - t)) + (P - (3 * t - 1) * X)) := by ring
      have hnn : 0 ≤ (w - (1 - t)) * (2 * X * (w - (1 - t)) + (P - (3 * t - 1) * X)) :=
        mul_nonneg (sub_nonneg.mpr hw_lo)
          (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hX_nn) (sub_nonneg.mpr hw_lo))
            (sub_nonneg.mpr hcase))
      linarith
    have hstep := mul_le_mul_of_nonneg_left hcap_le (le_of_lt ht_pos)
    linarith
  · -- Case 2: `P < (3 t - 1) X` (forces `X > 0` since `P >= 0`).
    have hP_lt : P < (3 * t - 1) * X := not_le.mp hcase
    have hX_pos : 0 < X := by
      rcases eq_or_lt_of_le hX_nn with hX0 | hXp
      · rw [← hX0, mul_zero] at hP_lt; linarith
      · exact hXp
    -- Concave quadratic vertex bound: `8 X * (1 - w)(2 X w + P - (1 - t) X) <= ((1 + t) X + P)^2`.
    have hquad : 8 * X * ((1 - w) * (2 * X * w + P - (1 - t) * X)) ≤ ((1 + t) * X + P) ^ 2 := by
      have hid : ((1 + t) * X + P) ^ 2 - 8 * X * ((1 - w) * (2 * X * w + P - (1 - t) * X)) =
          (4 * X * w - (3 - t) * X + P) ^ 2 := by ring
      linarith [sq_nonneg (4 * X * w - (3 - t) * X + P)]
    -- Suffices to show `27 * ((1 + t) X + P)^2 <= 128 * X`.
    suffices h27 : 27 * ((1 + t) * X + P) ^ 2 ≤ 128 * X by
      have h1 : 8 * X * ((1 - w) * (2 * X * w + P - (1 - t) * X)) ≤ 8 * X * (16 / 27) := by
        linarith
      exact le_of_mul_le_mul_left h1 (by positivity)
    set X1 : ℝ := cap / (2 * t)
    set X0 : ℝ := (1 - cap) / t
    have hX0_val : X0 = A / (4 * r ^ 2) := by
      dsimp only [X0, cap, t, A]; field_simp [ne_of_gt hr_pos]; ring
    have h_sum_nn : 0 ≤ (1 + t) * X + P := by positivity
    -- Subcase 2a: `X <= X1` -> use `P <= (3 t - 1) X`.
    by_cases hX_le1' : X ≤ X1
    · have hsum_le : (1 + t) * X + P ≤ 4 * t * X := by linarith
      have hsq_le : ((1 + t) * X + P) ^ 2 ≤ (4 * t * X) ^ 2 :=
        pow_le_pow_left₀ h_sum_nn hsum_le 2
      have h432 : 27 * (4 * t * X) ^ 2 ≤ 128 * X := by
        have hstep1 : 27 * (4 * t * X) ^ 2 = 432 * t ^ 2 * X * X := by ring
        have hstep2 : 432 * t ^ 2 * X * X ≤ 432 * t ^ 2 * X1 * X := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hX_le1' (by positivity)) (le_of_lt hX_pos)
        have hstep3 : 432 * t ^ 2 * X1 * X = 216 * (t * cap) * X := by
          dsimp only [X1]; field_simp [ne_of_gt ht_pos]; ring
        have hstep4 : 216 * (t * cap) * X ≤ 216 * (16 / 27) * X :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htcap (by norm_num)) (le_of_lt hX_pos)
        linarith
      linarith
    -- At `X = X0`, prove the exact SOS identity `27 * (2 - cap)^2 <= 128 * X0`!
    have hAtX0 : 27 * (2 - cap) ^ 2 ≤ 128 * X0 := by
      rw [hX0_val]
      dsimp only [cap, A]
      have hne_r : r ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hr_pos)
      have hne_A : 1 + r ^ 2 ≠ 0 := by positivity
      have h2m : 2 - r ^ 2 / (1 + r ^ 2) = (2 + r ^ 2) / (1 + r ^ 2) := by
        field_simp [hne_A]; ring
      rw [h2m, div_pow]
      have hsos3 : 32 * (1 + r ^ 2) ^ 3 - 27 * r ^ 2 * (2 + r ^ 2) ^ 2 =
          (r ^ 2 - 2) ^ 2 * (5 * r ^ 2 + 8) := by ring
      have hsos3_nn : 0 ≤ (r ^ 2 - 2) ^ 2 * (5 * r ^ 2 + 8) := by positivity
      rw [show 27 * ((2 + r ^ 2) ^ 2 / (1 + r ^ 2) ^ 2) =
          (27 * (2 + r ^ 2) ^ 2) / (1 + r ^ 2) ^ 2 by ring,
        show 128 * ((1 + r ^ 2) / (4 * r ^ 2)) = 32 * (1 + r ^ 2) / r ^ 2 by
          field_simp [hne_r]; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    -- Subcase 2b: `X1 < X <= X0` -> use `P <= cap - (1 - t) X`, so `(1 + t) X + P <= cap + 2 t X`.
    by_cases hX_leX0 : X ≤ X0
    · have hsum_le : (1 + t) * X + P ≤ cap + 2 * t * X := by linarith [hcap_le]
      have hsq_le : ((1 + t) * X + P) ^ 2 ≤ (cap + 2 * t * X) ^ 2 :=
        pow_le_pow_left₀ h_sum_nn hsum_le 2
      -- `f(z) = 27 (cap + 2 t z)^2 - 128 z` is convex in `z`, so `<= 0` at `X1` and `X0` implies `<= 0` on `[X1, X0]`.
      have hAtX1 : 27 * (cap + 2 * t * X1) ^ 2 ≤ 128 * X1 := by
        have h1 : cap + 2 * t * X1 = 2 * cap := by
          dsimp only [X1]; field_simp [ne_of_gt ht_pos]; ring
        rw [h1]
        have h2 : 128 * X1 = 64 * cap / t := by
          dsimp only [X1]; field_simp [ne_of_gt ht_pos]; ring
        rw [h2, le_div_iff₀ ht_pos]
        have hcap_nn : 0 ≤ cap := by dsimp only [cap]; positivity
        have hmul := mul_le_mul_of_nonneg_right htcap hcap_nn
        linarith
      have hAtX0' : 27 * (cap + 2 * t * X0) ^ 2 ≤ 128 * X0 := by
        have h1 : cap + 2 * t * X0 = 2 - cap := by
          dsimp only [X0]; field_simp [ne_of_gt ht_pos]; ring
        rw [h1]; exact hAtX0
      have hX1_lt : X1 < X := not_le.mp hX_le1'
      have hlen_pos : 0 < X0 - X1 := by linarith
      have hconv : (X0 - X1) * (27 * (cap + 2 * t * X) ^ 2 - 128 * X) ≤
          (X0 - X) * (27 * (cap + 2 * t * X1) ^ 2 - 128 * X1) +
          (X - X1) * (27 * (cap + 2 * t * X0) ^ 2 - 128 * X0) := by
        have hid :
            (X0 - X) * (27 * (cap + 2 * t * X1) ^ 2 - 128 * X1) +
            (X - X1) * (27 * (cap + 2 * t * X0) ^ 2 - 128 * X0) -
            (X0 - X1) * (27 * (cap + 2 * t * X) ^ 2 - 128 * X) =
            108 * t ^ 2 * (X0 - X1) * (X - X1) * (X0 - X) := by ring
        have hnn : 0 ≤ 108 * t ^ 2 * (X0 - X1) * (X - X1) * (X0 - X) := by
          have h1 : 0 ≤ X - X1 := by linarith
          have h2 : 0 ≤ X0 - X := by linarith
          positivity
        linarith
      have hrhs_np :
          (X0 - X) * (27 * (cap + 2 * t * X1) ^ 2 - 128 * X1) +
          (X - X1) * (27 * (cap + 2 * t * X0) ^ 2 - 128 * X0) ≤ 0 :=
        add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      have hscaled_np : (X0 - X1) * (27 * (cap + 2 * t * X) ^ 2 - 128 * X) ≤ 0 :=
        le_trans hconv hrhs_np
      have hf_np := nonpos_of_mul_nonpos_right hscaled_np hlen_pos
      linarith
    -- Subcase 2c: `X0 < X <= 1` -> use `P <= 1 - X`, so `(1 + t) X + P <= 1 + t X`.
    · have hsum_le : (1 + t) * X + P ≤ 1 + t * X := by linarith [hP_le_1mX]
      have hsq_le : ((1 + t) * X + P) ^ 2 ≤ (1 + t * X) ^ 2 :=
        pow_le_pow_left₀ h_sum_nn hsum_le 2
      have hAtX0' : 27 * (1 + t * X0) ^ 2 ≤ 128 * X0 := by
        have h1 : 1 + t * X0 = 2 - cap := by
          dsimp only [X0]; field_simp [ne_of_gt ht_pos]; ring
        rw [h1]; exact hAtX0
      have hAt1 : 27 * (1 + t * 1) ^ 2 ≤ 128 * 1 := by
        have h1t : (1 + t * 1) ^ 2 ≤ 2 ^ 2 :=
          pow_le_pow_left₀ (by linarith [ht_pos]) (by linarith [ht_le1]) 2
        linarith
      have hX0_lt : X0 < X := not_le.mp hX_leX0
      have hlen_pos : 0 < 1 - X0 := by linarith
      have hconv : (1 - X0) * (27 * (1 + t * X) ^ 2 - 128 * X) ≤
          (1 - X) * (27 * (1 + t * X0) ^ 2 - 128 * X0) +
          (X - X0) * (27 * (1 + t * 1) ^ 2 - 128 * 1) := by
        have hid :
            (1 - X) * (27 * (1 + t * X0) ^ 2 - 128 * X0) +
            (X - X0) * (27 * (1 + t * 1) ^ 2 - 128 * 1) -
            (1 - X0) * (27 * (1 + t * X) ^ 2 - 128 * X) =
            27 * t ^ 2 * (1 - X0) * (X - X0) * (1 - X) := by ring
        have hnn : 0 ≤ 27 * t ^ 2 * (1 - X0) * (X - X0) * (1 - X) := by
          have h1 : 0 ≤ X - X0 := by linarith
          have h2 : 0 ≤ 1 - X := by linarith
          positivity
        linarith
      have hrhs_np :
          (1 - X) * (27 * (1 + t * X0) ^ 2 - 128 * X0) +
          (X - X0) * (27 * (1 + t * 1) ^ 2 - 128 * 1) ≤ 0 :=
        add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      have hscaled_np : (1 - X0) * (27 * (1 + t * X) ^ 2 - 128 * X) ≤ 0 :=
        le_trans hconv hrhs_np
      have hf_np := nonpos_of_mul_nonpos_right hscaled_np hlen_pos
      linarith

/-- Helper: exact coordinate-free Lagrange identity `|p x q|^2 + (p . q)^2 = |p|^2 |q|^2`. -/
lemma rCross_normSq_add_dot_sq (p q : Fin 3 → ℝ) :
    rNormSq (rCross p q) + (rDot p q) ^ 2 = rNormSq p * rNormSq q := by
  dsimp only [rNormSq, rDot, rCross]; ring

set_option maxHeartbeats 400000 in
/-- Positive Bridge H3a-3D (Full General-Angle 3D Hermitian-Paired RMS Bound):
For ALL nonzero `p, q in R^3` (collinear or non-collinear) with `p + q != 0`, `p - q != 0`, and
ALL complex solenoidal `a ⊥ p`, `b ⊥ q` in `C^3`, projecting into the canonical orthonormal frame
`{e_1 = p/|p|, e_3 = (p x q)/|p x q|, e_2 = e_3 x e_1}` cancels `r cos theta` identically in both
in-plane Leray projections and yields the universal RMS bound `(4 / 27) * (|p|/|q| + |q|/|p|)^2 * |a|^2 * |b|^2`. -/
theorem general_angle_paired_rms_bound_3d
    (p q : Fin 3 → ℝ) (a b : Fin 3 → ℂ)
    (hp : 0 < rNormSq p) (hq : 0 < rNormSq q)
    (hkp : 0 < rNormSq (fun j => p j + q j))
    (hkm : 0 < rNormSq (fun j => p j - q j))
    (hap : crDot a p = 0) (hbq : crDot b q = 0) :
    (1 / 2 : ℝ) *
      (cNormSq (symTriad p q a b) / rNormSq (fun j => p j + q j) +
       cNormSq (symTriad p (fun j => -q j) a (cConj b)) / rNormSq (fun j => p j - q j)) ≤
      (4 / 27 : ℝ) * (rNorm p / rNorm q + rNorm q / rNorm p) ^ 2 * cNormSq a * cNormSq b := by
  -- Handle collinear `rNormSq (rCross p q) = 0` separately: then `a . q = 0` and `b . p = 0`, so LHS = 0!
  by_cases hcol : rNormSq (rCross p q) = 0
  · have hcx0 : rCross p q 0 = 0 ∧ rCross p q 1 = 0 ∧ rCross p q 2 = 0 := by
      dsimp only [rNormSq, rDot] at hcol
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (rCross p q 0), sq_nonneg (rCross p q 1), sq_nonneg (rCross p q 2)]
    -- Since `p != 0` and `p x q = 0`, `q = ((p . q) / |p|^2) * p`.
    have hq_par : ∀ j : Fin 3, q j = (rDot p q / rNormSq p) * p j := by
      intro j
      have hne : rNormSq p ≠ 0 := ne_of_gt hp
      rcases hcx0 with ⟨h0, h1, h2⟩
      dsimp only [rCross] at h0 h1 h2
      dsimp only [rDot, rNormSq] at hne ⊢
      fin_cases j
      · change q 0 = (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) / (p 0 * p 0 + p 1 * p 1 + p 2 * p 2) * p 0
        rw [div_mul_eq_mul_div, eq_div_iff hne]; linear_combination -(p 1 * h2) + p 2 * h1
      · change q 1 = (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) / (p 0 * p 0 + p 1 * p 1 + p 2 * p 2) * p 1
        rw [div_mul_eq_mul_div, eq_div_iff hne]; linear_combination -(p 2 * h0) + p 0 * h2
      · change q 2 = (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) / (p 0 * p 0 + p 1 * p 1 + p 2 * p 2) * p 2
        rw [div_mul_eq_mul_div, eq_div_iff hne]; linear_combination -(p 0 * h1) + p 1 * h0
    have haq : crDot a q = 0 := by
      have h1 : crDot a q = ((rDot p q / rNormSq p : ℝ) : ℂ) * crDot a p := by
        dsimp only [crDot]; rw [hq_par 0, hq_par 1, hq_par 2]; push_cast; ring
      rw [h1, hap, mul_zero]
    have hp_par : ∀ j : Fin 3, p j = (rDot p q / rNormSq q) * q j := by
      intro j
      have hne : rNormSq q ≠ 0 := ne_of_gt hq
      rcases hcx0 with ⟨h0, h1, h2⟩
      dsimp only [rCross] at h0 h1 h2
      dsimp only [rDot, rNormSq] at hne ⊢
      fin_cases j
      · change p 0 = (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) / (q 0 * q 0 + q 1 * q 1 + q 2 * q 2) * q 0
        rw [div_mul_eq_mul_div, eq_div_iff hne]; linear_combination q 1 * h2 - q 2 * h1
      · change p 1 = (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) / (q 0 * q 0 + q 1 * q 1 + q 2 * q 2) * q 1
        rw [div_mul_eq_mul_div, eq_div_iff hne]; linear_combination q 2 * h0 - q 0 * h2
      · change p 2 = (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) / (q 0 * q 0 + q 1 * q 1 + q 2 * q 2) * q 2
        rw [div_mul_eq_mul_div, eq_div_iff hne]; linear_combination q 0 * h1 - q 1 * h0
    have hbp : crDot b p = 0 := by
      have h1 : crDot b p = ((rDot p q / rNormSq q : ℝ) : ℂ) * crDot b q := by
        dsimp only [crDot]; rw [hp_par 0, hp_par 1, hp_par 2]; push_cast; ring
      rw [h1, hbq, mul_zero]
    have ha_mq : crDot a (fun j => -q j) = 0 := by
      have : crDot a (fun j => -q j) = -crDot a q := by dsimp only [crDot]; push_cast; ring
      rw [this, haq, neg_zero]
    have hbc_p : crDot (cConj b) p = 0 := by
      rw [crDot_conj, hbp, star_zero]
    have hsp0 : symTriad p q a b = fun _ => 0 := by
      funext j; dsimp only [symTriad]; rw [haq, hbp]; simp [lerayProj, crDot]
    have hsm0 : symTriad p (fun j => -q j) a (cConj b) = fun _ => 0 := by
      funext j; dsimp only [symTriad]; rw [ha_mq, hbc_p]; simp [lerayProj, crDot]
    rw [hsp0, hsm0]
    have h0 : cNormSq (fun _ => (0 : ℂ)) = 0 := by simp [cNormSq]
    rw [h0, zero_div, zero_div, add_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (cNormSq_nonneg a))
      (cNormSq_nonneg b)
  -- Non-collinear case: `0 < rNormSq (rCross p q)`.
  have hcross_pos : 0 < rNormSq (rCross p q) :=
    lt_of_le_of_ne (rNormSq_nonneg _) (Ne.symm hcol)
  -- Handle `cNormSq a = 0` or `cNormSq b = 0`:
  by_cases ha0 : cNormSq a = 0
  · have ha_eq0 : a = fun _ => 0 := by
      funext j
      dsimp only [cNormSq] at ha0
      have h0 : Complex.normSq (a 0) = 0 := by linarith [Complex.normSq_nonneg (a 0), Complex.normSq_nonneg (a 1), Complex.normSq_nonneg (a 2)]
      have h1 : Complex.normSq (a 1) = 0 := by linarith [Complex.normSq_nonneg (a 0), Complex.normSq_nonneg (a 1), Complex.normSq_nonneg (a 2)]
      have h2 : Complex.normSq (a 2) = 0 := by linarith [Complex.normSq_nonneg (a 0), Complex.normSq_nonneg (a 1), Complex.normSq_nonneg (a 2)]
      fin_cases j
      · exact Complex.normSq_eq_zero.mp h0
      · exact Complex.normSq_eq_zero.mp h1
      · exact Complex.normSq_eq_zero.mp h2
    subst ha_eq0
    have hsp0 : symTriad p q (fun _ => 0) b = fun _ => 0 := by
      funext j; simp [symTriad, lerayProj, crDot]
    have hsm0 : symTriad p (fun j => -q j) (fun _ => 0) (cConj b) = fun _ => 0 := by
      funext j; simp [symTriad, lerayProj, crDot]
    rw [hsp0, hsm0]
    simp [cNormSq]
  by_cases hb0 : cNormSq b = 0
  · have hb_eq0 : b = fun _ => 0 := by
      funext j
      dsimp only [cNormSq] at hb0
      have h0 : Complex.normSq (b 0) = 0 := by linarith [Complex.normSq_nonneg (b 0), Complex.normSq_nonneg (b 1), Complex.normSq_nonneg (b 2)]
      have h1 : Complex.normSq (b 1) = 0 := by linarith [Complex.normSq_nonneg (b 0), Complex.normSq_nonneg (b 1), Complex.normSq_nonneg (b 2)]
      have h2 : Complex.normSq (b 2) = 0 := by linarith [Complex.normSq_nonneg (b 0), Complex.normSq_nonneg (b 1), Complex.normSq_nonneg (b 2)]
      fin_cases j
      · exact Complex.normSq_eq_zero.mp h0
      · exact Complex.normSq_eq_zero.mp h1
      · exact Complex.normSq_eq_zero.mp h2
    subst hb_eq0
    have hsp0 : symTriad p q a (fun _ => 0) = fun _ => 0 := by
      funext j; simp [symTriad, lerayProj, crDot]
    have hsm0 : symTriad p (fun j => -q j) a (cConj (fun _ => 0)) = fun _ => 0 := by
      funext j; simp [symTriad, lerayProj, crDot, cConj]
    rw [hsp0, hsm0]
    simp [cNormSq]
  have ha_pos : 0 < cNormSq a := lt_of_le_of_ne (cNormSq_nonneg a) (Ne.symm ha0)
  have hb_pos : 0 < cNormSq b := lt_of_le_of_ne (cNormSq_nonneg b) (Ne.symm hb0)
  -- Build the explicit orthonormal basis `{e1, e2, e3}` of `R^3`:
  --   `e1 = p / |p|`, `e3 = (p x q) / |p x q|`, `e2 = e3 x e1`.
  set np : ℝ := rNorm p
  set nq : ℝ := rNorm q
  set nx : ℝ := rNorm (rCross p q)
  have hnp_pos : 0 < np := Real.sqrt_pos.mpr hp
  have hnq_pos : 0 < nq := Real.sqrt_pos.mpr hq
  have hnx_pos : 0 < nx := Real.sqrt_pos.mpr hcross_pos
  set r : ℝ := nq / np
  have hr_pos : 0 < r := div_pos hnq_pos hnp_pos
  set c : ℝ := rDot p q / (np * nq)
  set s1 : ℝ := nx / (np * nq)
  have hcs_id : c ^ 2 + s1 ^ 2 = 1 := by
    dsimp only [c, s1]
    have hlag := rCross_normSq_add_dot_sq p q
    have h1 : np ^ 2 = rNormSq p := rNorm_sq p
    have h2 : nq ^ 2 = rNormSq q := rNorm_sq q
    have h3 : nx ^ 2 = rNormSq (rCross p q) := rNorm_sq (rCross p q)
    field_simp [ne_of_gt hnp_pos, ne_of_gt hnq_pos]
    linear_combination hlag + h3 - rNormSq q * h1 - np ^ 2 * h2
  have hc_le1 : c ^ 2 ≤ 1 := by linarith [sq_nonneg s1]
  have hs1_sq : s1 ^ 2 = 1 - c ^ 2 := by linarith
  -- Orthonormal frame vectors:
  let e1 : Fin 3 → ℝ := fun j => p j / np
  let e3 : Fin 3 → ℝ := fun j => rCross p q j / nx
  let e2 : Fin 3 → ℝ := rCross e3 e1
  let f2 : Fin 3 → ℝ := fun j => -s1 * e1 j + c * e2 j
  -- Coordinates of `a` in `{e2, e3}` and `b` in `{f2, e3}`:
  let a2 : ℂ := crDot a e2
  let a3 : ℂ := crDot a e3
  let b2 : ℂ := crDot b f2
  let b3 : ℂ := crDot b e3
  -- Algebraic identities in the frame (all pure rational identities via Lagrange):
  have he1_norm : rNormSq e1 = 1 := by
    dsimp only [e1, rNormSq, rDot]
    have h1 : np ^ 2 = rNormSq p := rNorm_sq p
    dsimp only [rNormSq, rDot] at h1
    field_simp [ne_of_gt hnp_pos]; linarith
  have he3_norm : rNormSq e3 = 1 := by
    dsimp only [e3, rNormSq, rDot]
    have h3 : nx ^ 2 = rNormSq (rCross p q) := rNorm_sq (rCross p q)
    dsimp only [rNormSq, rDot] at h3
    field_simp [ne_of_gt hnx_pos]; linarith
  have he13 : rDot e1 e3 = 0 := by
    dsimp only [e1, e3, rDot, rCross]
    field_simp [ne_of_gt hnp_pos, ne_of_gt hnx_pos]; ring
  have he2_norm : rNormSq e2 = 1 := by
    have h := rCross_normSq_add_dot_sq e3 e1
    have hd : rDot e3 e1 = 0 := by dsimp only [rDot] at he13 ⊢; linarith
    dsimp only [e2]; rw [hd, zero_pow two_ne_zero, add_zero, he3_norm, he1_norm, mul_one] at h
    exact h
  have he12 : rDot e1 e2 = 0 := by dsimp only [e2, rDot, rCross]; ring
  have he23 : rDot e2 e3 = 0 := by dsimp only [e2, rDot, rCross]; ring
  -- Orthonormal Parseval identity on `C^3`: `cNormSq v = |v . e1|^2 + |v . e2|^2 + |v . e3|^2`.
  -- Proved directly from orthogonality of the 3x3 matrix `Q = [e1; e2; e3]` (`Q Q^T = I => Q^T Q = I`)!
  have hQ_orth : ∀ i j : Fin 3, e1 i * e1 j + e2 i * e2 j + e3 i * e3 j = if i = j then 1 else 0 := by
    -- `Q * Q^T = 1` in `Matrix (Fin 3) (Fin 3) R`, hence `Q^T * Q = 1` via `Matrix.mul_eq_one_comm`!
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![e1, e2, e3]
    have hQQT : Q * Q.transpose = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Q, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      · simpa [rNormSq, rDot] using he1_norm
      · simpa [rDot] using he12
      · simpa [rDot] using he13
      · dsimp only [rDot] at he12; linarith
      · simpa [rNormSq, rDot] using he2_norm
      · simpa [rDot] using he23
      · dsimp only [rDot] at he13; linarith
      · dsimp only [rDot] at he23; linarith
      · simpa [rNormSq, rDot] using he3_norm
    have hQTQ : Q.transpose * Q = 1 := mul_eq_one_comm.mp hQQT
    intro i j
    have h := congrFun (congrFun hQTQ i) j
    simpa [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three] using h
  have hparseval : ∀ v : Fin 3 → ℂ,
      cNormSq v = Complex.normSq (crDot v e1) + Complex.normSq (crDot v e2) + Complex.normSq (crDot v e3) := by
    intro v
    have h00 : e1 0 * e1 0 + e2 0 * e2 0 + e3 0 * e3 0 = 1 := by simpa using hQ_orth 0 0
    have h11 : e1 1 * e1 1 + e2 1 * e2 1 + e3 1 * e3 1 = 1 := by simpa using hQ_orth 1 1
    have h22 : e1 2 * e1 2 + e2 2 * e2 2 + e3 2 * e3 2 = 1 := by simpa using hQ_orth 2 2
    have h01 : e1 0 * e1 1 + e2 0 * e2 1 + e3 0 * e3 1 = 0 := by simpa using hQ_orth 0 1
    have h02 : e1 0 * e1 2 + e2 0 * e2 2 + e3 0 * e3 2 = 0 := by simpa using hQ_orth 0 2
    have h12 : e1 1 * e1 2 + e2 1 * e2 2 + e3 1 * e3 2 = 0 := by simpa using hQ_orth 1 2
    dsimp only [cNormSq, crDot]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linear_combination
      ((v 0).re ^ 2 + (v 0).im ^ 2) * (-h00) +
      ((v 1).re ^ 2 + (v 1).im ^ 2) * (-h11) +
      ((v 2).re ^ 2 + (v 2).im ^ 2) * (-h22) +
      (2 * ((v 0).re * (v 1).re + (v 0).im * (v 1).im)) * (-h01) +
      (2 * ((v 0).re * (v 2).re + (v 0).im * (v 2).im)) * (-h02) +
      (2 * ((v 1).re * (v 2).re + (v 1).im * (v 2).im)) * (-h12)
  -- Express `p` and `q` in `{e1, e2, e3}`!
  have hp_frame : ∀ j : Fin 3, p j = np * e1 j := fun j => by
    dsimp only [e1]; field_simp [ne_of_gt hnp_pos]
  have hq_e1 : rDot q e1 = nq * c := by
    dsimp only [e1, c, rDot]; field_simp [ne_of_gt hnp_pos, ne_of_gt hnq_pos]
  have hq_e3 : rDot q e3 = 0 := by
    dsimp only [e3, rDot, rCross]; field_simp [ne_of_gt hnx_pos]; ring
  have hq_e2 : rDot q e2 = nq * s1 := by
    -- `q . (e3 x e1) = e3 . (e1 x q) = (1 / (nx * np)) * |p x q|^2 = nx / np = nq * s1`!
    dsimp only [e2, e1, e3, s1, rDot, rCross]
    have h3 : nx ^ 2 = rNormSq (rCross p q) := rNorm_sq (rCross p q)
    dsimp only [rNormSq, rDot, rCross] at h3
    field_simp [ne_of_gt hnp_pos, ne_of_gt hnq_pos, ne_of_gt hnx_pos]
    linear_combination -h3
  have hq_frame : ∀ j : Fin 3, q j = (nq * c) * e1 j + (nq * s1) * e2 j := by
    intro j
    have hrec : q j = rDot q e1 * e1 j + rDot q e2 * e2 j + rDot q e3 * e3 j := by
      fin_cases j
      · have h00 : e1 0 * e1 0 + e2 0 * e2 0 + e3 0 * e3 0 = 1 := by simpa using hQ_orth 0 0
        have h10 : e1 1 * e1 0 + e2 1 * e2 0 + e3 1 * e3 0 = 0 := by simpa using hQ_orth 1 0
        have h20 : e1 2 * e1 0 + e2 2 * e2 0 + e3 2 * e3 0 = 0 := by simpa using hQ_orth 2 0
        change q 0 = rDot q e1 * e1 0 + rDot q e2 * e2 0 + rDot q e3 * e3 0
        dsimp only [rDot]
        linear_combination -(q 0) * h00 - (q 1) * h10 - (q 2) * h20
      · have h01 : e1 0 * e1 1 + e2 0 * e2 1 + e3 0 * e3 1 = 0 := by simpa using hQ_orth 0 1
        have h11 : e1 1 * e1 1 + e2 1 * e2 1 + e3 1 * e3 1 = 1 := by simpa using hQ_orth 1 1
        have h21 : e1 2 * e1 1 + e2 2 * e2 1 + e3 2 * e3 1 = 0 := by simpa using hQ_orth 2 1
        change q 1 = rDot q e1 * e1 1 + rDot q e2 * e2 1 + rDot q e3 * e3 1
        dsimp only [rDot]
        linear_combination -(q 0) * h01 - (q 1) * h11 - (q 2) * h21
      · have h02 : e1 0 * e1 2 + e2 0 * e2 2 + e3 0 * e3 2 = 0 := by simpa using hQ_orth 0 2
        have h12 : e1 1 * e1 2 + e2 1 * e2 2 + e3 1 * e3 2 = 0 := by simpa using hQ_orth 1 2
        have h22 : e1 2 * e1 2 + e2 2 * e2 2 + e3 2 * e3 2 = 1 := by simpa using hQ_orth 2 2
        change q 2 = rDot q e1 * e1 2 + rDot q e2 * e2 2 + rDot q e3 * e3 2
        dsimp only [rDot]
        linear_combination -(q 0) * h02 - (q 1) * h12 - (q 2) * h22
    rw [hrec, hq_e1, hq_e2, hq_e3, zero_mul, add_zero]
  -- Solenoidality gives `a . e1 = 0`, `b . e1 = -s1 * b2`, `b . e2 = c * b2`!
  have ha_e1 : crDot a e1 = 0 := by
    have h1 : crDot a e1 = crDot a p / (np : ℂ) := by dsimp only [e1, crDot]; push_cast; ring
    rw [h1, hap, zero_div]
  have hb_e1_e2 : crDot b e1 = -(s1 : ℂ) * b2 ∧ crDot b e2 = (c : ℂ) * b2 := by
    have hbq_f : (c : ℂ) * crDot b e1 + (s1 : ℂ) * crDot b e2 = 0 := by
      have h1 : crDot b q = (nq : ℂ) * ((c : ℂ) * crDot b e1 + (s1 : ℂ) * crDot b e2) := by
        dsimp only [crDot]; rw [hq_frame 0, hq_frame 1, hq_frame 2]; push_cast; ring
      rw [h1] at hbq
      have hne : (nq : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hnq_pos
      exact (mul_eq_zero.mp hbq).resolve_left hne
    have hb2_def : b2 = -(s1 : ℂ) * crDot b e1 + (c : ℂ) * crDot b e2 := by
      dsimp only [b2, f2, crDot]; push_cast; ring
    have hcs_c : (c : ℂ) ^ 2 + (s1 : ℂ) ^ 2 = 1 := by exact_mod_cast hcs_id
    constructor
    · linear_combination (c : ℂ) * hbq_f + (s1 : ℂ) * hb2_def - crDot b e1 * hcs_c
    · linear_combination (s1 : ℂ) * hbq_f - (c : ℂ) * hb2_def - crDot b e2 * hcs_c
  have hna_frame : Complex.normSq a2 + Complex.normSq a3 = cNormSq a := by
    have h := hparseval a
    rw [ha_e1, Complex.normSq_zero, zero_add] at h
    exact h.symm
  have hnb_frame : Complex.normSq b2 + Complex.normSq b3 = cNormSq b := by
    have h := hparseval b
    rw [hb_e1_e2.1, hb_e1_e2.2, map_mul, map_mul, Complex.normSq_neg, Complex.normSq_ofReal,
      Complex.normSq_ofReal] at h
    have h1 : s1 * s1 * Complex.normSq b2 + c * c * Complex.normSq b2 =
        (c ^ 2 + s1 ^ 2) * Complex.normSq b2 := by ring
    rw [h1, hcs_id, one_mul] at h
    exact h.symm
  -- Compute exact `cNormSq (symTriad p q a b)` and `cNormSq (symTriad p (-q) a (cConj b))`!
  have hkp_val : rNormSq (fun j => p j + q j) = np ^ 2 * (1 + r ^ 2 + 2 * r * c) := by
    have h1 : rNormSq (fun j => p j + q j) = rNormSq p + rNormSq q + 2 * rDot p q := by
      dsimp only [rNormSq, rDot]; ring
    rw [h1, ← rNorm_sq p, ← rNorm_sq q]
    have hdot : rDot p q = np * nq * c := by dsimp only [c]; field_simp [ne_of_gt hnp_pos, ne_of_gt hnq_pos]
    rw [hdot]; dsimp only [r]; field_simp [ne_of_gt hnp_pos]; ring
  have hkm_val : rNormSq (fun j => p j - q j) = np ^ 2 * (1 + r ^ 2 - 2 * r * c) := by
    have h1 : rNormSq (fun j => p j - q j) = rNormSq p + rNormSq q - 2 * rDot p q := by
      dsimp only [rNormSq, rDot]; ring
    rw [h1, ← rNorm_sq p, ← rNorm_sq q]
    have hdot : rDot p q = np * nq * c := by dsimp only [c]; field_simp [ne_of_gt hnp_pos, ne_of_gt hnq_pos]
    rw [hdot]; dsimp only [r]; field_simp [ne_of_gt hnp_pos]; ring
  have hdp_pos : 0 < 1 + r ^ 2 + 2 * r * c := by
    rw [hkp_val] at hkp; exact pos_of_mul_pos_right hkp (by positivity)
  have hdm_pos : 0 < 1 + r ^ 2 - 2 * r * c := by
    rw [hkm_val] at hkm; exact pos_of_mul_pos_right hkm (by positivity)
  -- Key in-plane + out-of-plane exact norms for `p + q` and `p - q`:
  have hsym_p_norm :
      cNormSq (symTriad p q a b) / rNormSq (fun j => p j + q j) =
        s1 ^ 2 / (1 + r ^ 2 + 2 * r * c) *
          ((r ^ 2 - 1) ^ 2 / (1 + r ^ 2 + 2 * r * c) * (Complex.normSq a2 * Complex.normSq b2) +
            Complex.normSq ((r : ℂ) * a2 * b3 - b2 * a3)) := by
    let kp : Fin 3 → ℝ := fun j => p j + q j
    let wp : Fin 3 → ℂ := fun j => crDot a q * b j + crDot b p * a j
    -- Compute `crDot a q`, `crDot b p`, and coordinates of `lerayProj kp wp` in `{e1, e2, e3}`!
    have haq_val : crDot a q = ((nq * s1 : ℝ) : ℂ) * a2 := by
      have h1 : crDot a q = ((nq * c : ℝ) : ℂ) * crDot a e1 + ((nq * s1 : ℝ) : ℂ) * crDot a e2 := by
        dsimp only [crDot]; rw [hq_frame 0, hq_frame 1, hq_frame 2]; push_cast; ring
      rw [h1, ha_e1, mul_zero, zero_add]
    have hbp_val : crDot b p = -((np * s1 : ℝ) : ℂ) * b2 := by
      have h1 : crDot b p = (np : ℂ) * crDot b e1 := by
        dsimp only [crDot]; rw [hp_frame 0, hp_frame 1, hp_frame 2]; push_cast; ring
      rw [h1, hb_e1_e2.1]; push_cast; ring
    -- Orthogonal basis of `span(e1, e2)` aligned with `kp`:
    --   `m_perp = (-r s1) e1 + (1 + r c) e2` satisfies `kp . m_perp = 0`, `|m_perp|^2 = 1 + r^2 + 2 r c`!
    --   So `|P_kp(wp)|^2 = |wp . m_perp|^2 / (1 + r^2 + 2 r c) + |wp . e3|^2`!
    have hproj_norm :
        cNormSq (lerayProj kp wp) =
          Complex.normSq (-(r * s1 : ℂ) * crDot wp e1 + ((1 + r * c : ℝ) : ℂ) * crDot wp e2) /
            (1 + r ^ 2 + 2 * r * c) +
          Complex.normSq (crDot wp e3) := by
      have hpyth := lerayProj_normSq_identity hkp wp
      have hpar := hparseval wp
      have hkp_w : crDot wp kp = ((np * (1 + r * c) : ℝ) : ℂ) * crDot wp e1 +
          ((np * (r * s1) : ℝ) : ℂ) * crDot wp e2 := by
        have hrec : ∀ j : Fin 3, kp j = (np * (1 + r * c)) * e1 j + (np * (r * s1)) * e2 j := fun j => by
          dsimp only [kp]; rw [hp_frame j, hq_frame j]; dsimp only [r]
          field_simp [ne_of_gt hnp_pos]; ring
        dsimp only [crDot]; rw [hrec 0, hrec 1, hrec 2]; push_cast; ring
      have hne_dp : 1 + r ^ 2 + 2 * r * c ≠ 0 := ne_of_gt hdp_pos
      have hne_np : np ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hnp_pos)
      have hkp_eq : rNormSq kp = np ^ 2 * (1 + r ^ 2 + 2 * r * c) := hkp_val
      have h2d_id :
          (1 + r ^ 2 + 2 * r * c) * (Complex.normSq (crDot wp e1) + Complex.normSq (crDot wp e2)) =
            Complex.normSq (((1 + r * c : ℝ) : ℂ) * crDot wp e1 + ((r * s1 : ℝ) : ℂ) * crDot wp e2) +
            Complex.normSq (-(r * s1 : ℂ) * crDot wp e1 + ((1 + r * c : ℝ) : ℂ) * crDot wp e2) := by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
        linear_combination
          (r ^ 2 * ((crDot wp e1).re ^ 2 + (crDot wp e1).im ^ 2 +
            (crDot wp e2).re ^ 2 + (crDot wp e2).im ^ 2)) * (-hcs_id)
      have hkp_nsq : Complex.normSq (crDot wp kp) / rNormSq kp =
          Complex.normSq (((1 + r * c : ℝ) : ℂ) * crDot wp e1 + ((r * s1 : ℝ) : ℂ) * crDot wp e2) /
            (1 + r ^ 2 + 2 * r * c) := by
        rw [hkp_w, hkp_eq]
        have hfac : ((np * (1 + r * c) : ℝ) : ℂ) * crDot wp e1 + ((np * (r * s1) : ℝ) : ℂ) * crDot wp e2 =
            (np : ℂ) * (((1 + r * c : ℝ) : ℂ) * crDot wp e1 + ((r * s1 : ℝ) : ℂ) * crDot wp e2) := by
          push_cast; ring
        rw [hfac, map_mul, Complex.normSq_ofReal]
        field_simp [hne_dp, hne_np]
      have hstep : Complex.normSq (crDot wp e1) + Complex.normSq (crDot wp e2) -
          Complex.normSq (((1 + r * c : ℝ) : ℂ) * crDot wp e1 + ((r * s1 : ℝ) : ℂ) * crDot wp e2) /
            (1 + r ^ 2 + 2 * r * c) =
          Complex.normSq (-(r * s1 : ℂ) * crDot wp e1 + ((1 + r * c : ℝ) : ℂ) * crDot wp e2) /
            (1 + r ^ 2 + 2 * r * c) := by
        rw [eq_div_iff hne_dp, sub_mul, div_mul_cancel₀ _ hne_dp]
        linarith [h2d_id]
      linarith
    -- Now evaluate `wp . e1`, `wp . e2`, `wp . e3`, and watch `r c` CANCEL IDENTICALLY!
    have hwp_e1 : crDot wp e1 = crDot a q * crDot b e1 := by
      have : crDot wp e1 = crDot a q * crDot b e1 + crDot b p * crDot a e1 := by
        dsimp only [wp, crDot]; ring
      rw [this, ha_e1, mul_zero, add_zero]
    have hwp_e2 : crDot wp e2 = crDot a q * crDot b e2 + crDot b p * a2 := by
      dsimp only [wp, crDot, a2]; ring
    have hwp_e3 : crDot wp e3 = ((np * s1 : ℝ) : ℂ) * ((r : ℂ) * a2 * b3 - b2 * a3) := by
      have : crDot wp e3 = crDot a q * b3 + crDot b p * a3 := by dsimp only [wp, crDot, a3, b3]; ring
      rw [this, haq_val, hbp_val]
      have hnq_eq : nq = np * r := by dsimp only [r]; field_simp [ne_of_gt hnp_pos]
      rw [hnq_eq]; push_cast; ring
    have hwp_inplane :
        -(r * s1 : ℂ) * crDot wp e1 + ((1 + r * c : ℝ) : ℂ) * crDot wp e2 =
          ((np * s1 * (r ^ 2 - 1) : ℝ) : ℂ) * (a2 * b2) := by
      rw [hwp_e1, hwp_e2, haq_val, hbp_val, hb_e1_e2.1, hb_e1_e2.2]
      have hnq_eq : nq = np * r := by dsimp only [r]; field_simp [ne_of_gt hnp_pos]
      have hcs_c : (c : ℂ) ^ 2 + (s1 : ℂ) ^ 2 = 1 := by exact_mod_cast hcs_id
      rw [hnq_eq]; push_cast
      linear_combination ((np : ℂ) * (r : ℂ) ^ 2 * (s1 : ℂ) * a2 * b2) * hcs_c
    change cNormSq (lerayProj kp wp) / rNormSq kp = _
    rw [hproj_norm, hwp_inplane, hwp_e3, hkp_val]
    simp only [map_mul, Complex.normSq_ofReal]
    have hne_np : np ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hnp_pos)
    have hne_dp : 1 + r ^ 2 + 2 * r * c ≠ 0 := ne_of_gt hdp_pos
    field_simp [hne_np, hne_dp]
  -- Identical computation for the Hermitian partner `(p, -q, a, cConj b)`!
  have hsym_m_norm :
      cNormSq (symTriad p (fun j => -q j) a (cConj b)) / rNormSq (fun j => p j - q j) =
        s1 ^ 2 / (1 + r ^ 2 - 2 * r * c) *
          ((r ^ 2 - 1) ^ 2 / (1 + r ^ 2 - 2 * r * c) * (Complex.normSq a2 * Complex.normSq b2) +
            Complex.normSq ((r : ℂ) * a2 * star b3 + star b2 * a3)) := by
    let km : Fin 3 → ℝ := fun j => p j - q j
    let wm : Fin 3 → ℂ := fun j => crDot a (fun i => -q i) * cConj b j + crDot (cConj b) p * a j
    have ha_mq : crDot a (fun j => -q j) = -((nq * s1 : ℝ) : ℂ) * a2 := by
      have h1 : crDot a (fun j => -q j) =
          -((nq * c : ℝ) : ℂ) * crDot a e1 - ((nq * s1 : ℝ) : ℂ) * crDot a e2 := by
        dsimp only [crDot]; rw [hq_frame 0, hq_frame 1, hq_frame 2]; push_cast; ring
      rw [h1, ha_e1]; dsimp only [a2]; ring
    have hbc_e1 : crDot (cConj b) e1 = -(s1 : ℂ) * star b2 := by
      rw [crDot_conj, hb_e1_e2.1]; simp
    have hbc_e2 : crDot (cConj b) e2 = (c : ℂ) * star b2 := by
      rw [crDot_conj, hb_e1_e2.2]; simp
    have hbc_e3 : crDot (cConj b) e3 = star b3 := by
      rw [crDot_conj]
    have hbc_p : crDot (cConj b) p = -((np * s1 : ℝ) : ℂ) * star b2 := by
      have h1 : crDot (cConj b) p = (np : ℂ) * crDot (cConj b) e1 := by
        dsimp only [crDot]; rw [hp_frame 0, hp_frame 1, hp_frame 2]; push_cast; ring
      rw [h1, hbc_e1]; push_cast; ring
    have hproj_norm :
        cNormSq (lerayProj km wm) =
          Complex.normSq (((r * s1 : ℝ) : ℂ) * crDot wm e1 + ((1 - r * c : ℝ) : ℂ) * crDot wm e2) /
            (1 + r ^ 2 - 2 * r * c) +
          Complex.normSq (crDot wm e3) := by
      have hpyth := lerayProj_normSq_identity hkm wm
      have hpar := hparseval wm
      have hkm_w : crDot wm km = ((np * (1 - r * c) : ℝ) : ℂ) * crDot wm e1 +
          ((np * (-(r * s1)) : ℝ) : ℂ) * crDot wm e2 := by
        have hrec : ∀ j : Fin 3, km j = (np * (1 - r * c)) * e1 j + (np * (-(r * s1))) * e2 j := fun j => by
          dsimp only [km]; rw [hp_frame j, hq_frame j]; dsimp only [r]
          field_simp [ne_of_gt hnp_pos]; ring
        dsimp only [crDot]; rw [hrec 0, hrec 1, hrec 2]; push_cast; ring
      have hne_dm : 1 + r ^ 2 - 2 * r * c ≠ 0 := ne_of_gt hdm_pos
      have hne_np : np ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hnp_pos)
      have hkm_eq : rNormSq km = np ^ 2 * (1 + r ^ 2 - 2 * r * c) := hkm_val
      have h2d_id :
          (1 + r ^ 2 - 2 * r * c) * (Complex.normSq (crDot wm e1) + Complex.normSq (crDot wm e2)) =
            Complex.normSq (((1 - r * c : ℝ) : ℂ) * crDot wm e1 + ((-(r * s1) : ℝ) : ℂ) * crDot wm e2) +
            Complex.normSq (((r * s1 : ℝ) : ℂ) * crDot wm e1 + ((1 - r * c : ℝ) : ℂ) * crDot wm e2) := by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]
        linear_combination
          (r ^ 2 * ((crDot wm e1).re ^ 2 + (crDot wm e1).im ^ 2 +
            (crDot wm e2).re ^ 2 + (crDot wm e2).im ^ 2)) * (-hcs_id)
      have hkm_nsq : Complex.normSq (crDot wm km) / rNormSq km =
          Complex.normSq (((1 - r * c : ℝ) : ℂ) * crDot wm e1 + ((-(r * s1) : ℝ) : ℂ) * crDot wm e2) /
            (1 + r ^ 2 - 2 * r * c) := by
        rw [hkm_w, hkm_eq]
        have hfac : ((np * (1 - r * c) : ℝ) : ℂ) * crDot wm e1 + ((np * (-(r * s1)) : ℝ) : ℂ) * crDot wm e2 =
            (np : ℂ) * (((1 - r * c : ℝ) : ℂ) * crDot wm e1 + ((-(r * s1) : ℝ) : ℂ) * crDot wm e2) := by
          push_cast; ring
        rw [hfac, map_mul, Complex.normSq_ofReal]
        field_simp [hne_dm, hne_np]
      have hstep : Complex.normSq (crDot wm e1) + Complex.normSq (crDot wm e2) -
          Complex.normSq (((1 - r * c : ℝ) : ℂ) * crDot wm e1 + ((-(r * s1) : ℝ) : ℂ) * crDot wm e2) /
            (1 + r ^ 2 - 2 * r * c) =
          Complex.normSq (((r * s1 : ℝ) : ℂ) * crDot wm e1 + ((1 - r * c : ℝ) : ℂ) * crDot wm e2) /
            (1 + r ^ 2 - 2 * r * c) := by
        rw [eq_div_iff hne_dm, sub_mul, div_mul_cancel₀ _ hne_dm]
        linarith [h2d_id]
      linarith
    have hwm_e1 : crDot wm e1 = crDot a (fun i => -q i) * crDot (cConj b) e1 := by
      have : crDot wm e1 = crDot a (fun i => -q i) * crDot (cConj b) e1 + crDot (cConj b) p * crDot a e1 := by
        dsimp only [wm, crDot]; ring
      rw [this, ha_e1, mul_zero, add_zero]
    have hwm_e2 : crDot wm e2 = crDot a (fun i => -q i) * crDot (cConj b) e2 + crDot (cConj b) p * a2 := by
      dsimp only [wm, crDot, a2]; ring
    have hwm_e3 : crDot wm e3 = -((np * s1 : ℝ) : ℂ) * ((r : ℂ) * a2 * star b3 + star b2 * a3) := by
      have : crDot wm e3 = crDot a (fun i => -q i) * crDot (cConj b) e3 + crDot (cConj b) p * a3 := by
        dsimp only [wm, crDot, a3]; ring
      rw [this, ha_mq, hbc_e3, hbc_p]
      have hnq_eq : nq = np * r := by dsimp only [r]; field_simp [ne_of_gt hnp_pos]
      rw [hnq_eq]; push_cast; ring
    have hwm_inplane :
        ((r * s1 : ℝ) : ℂ) * crDot wm e1 + ((1 - r * c : ℝ) : ℂ) * crDot wm e2 =
          ((np * s1 * (r ^ 2 - 1) : ℝ) : ℂ) * (a2 * star b2) := by
      rw [hwm_e1, hwm_e2, ha_mq, hbc_p, hbc_e1, hbc_e2]
      have hnq_eq : nq = np * r := by dsimp only [r]; field_simp [ne_of_gt hnp_pos]
      have hcs_c : (c : ℂ) ^ 2 + (s1 : ℂ) ^ 2 = 1 := by exact_mod_cast hcs_id
      rw [hnq_eq]; push_cast
      linear_combination ((np : ℂ) * (r : ℂ) ^ 2 * (s1 : ℂ) * a2 * star b2) * hcs_c
    have hkm_eq_neg : (fun j => p j + -q j) = km := by funext j; dsimp only [km]; ring
    have hsym_eq : symTriad p (fun j => -q j) a (cConj b) = lerayProj km wm := by
      dsimp only [symTriad]; rw [hkm_eq_neg]
    rw [hsym_eq, show (fun j => p j - q j) = km from rfl, hproj_norm, hwm_inplane, hwm_e3, hkm_val]
    simp only [Complex.normSq_neg, map_mul, Complex.normSq_ofReal]
    have hstar_b2 : Complex.normSq (star b2) = Complex.normSq b2 := Complex.normSq_conj b2
    rw [hstar_b2]
    have hne_np : np ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hnp_pos)
    have hne_dm : 1 + r ^ 2 - 2 * r * c ≠ 0 := ne_of_gt hdm_pos
    field_simp [hne_np, hne_dm]
  -- Bound both complex out-of-plane norms by the real triangle inequality `(r |a2| |b3| + |b2| |a3|)^2`:
  have hout_p : Complex.normSq ((r : ℂ) * a2 * b3 - b2 * a3) ≤
      (r * Real.sqrt (Complex.normSq a2) * Real.sqrt (Complex.normSq b3) +
        Real.sqrt (Complex.normSq a3) * Real.sqrt (Complex.normSq b2)) ^ 2 := by
    have hnorm : ∀ z : ℂ, ‖z‖ = Real.sqrt (Complex.normSq z) := fun z => by
      rw [← Complex.sq_norm, Real.sqrt_sq (norm_nonneg z)]
    have h1 : ‖(r : ℂ) * a2 * b3 - b2 * a3‖ ≤ ‖(r : ℂ) * a2 * b3‖ + ‖b2 * a3‖ :=
      norm_sub_le _ _
    have h2 : ‖(r : ℂ) * a2 * b3‖ = r * Real.sqrt (Complex.normSq a2) * Real.sqrt (Complex.normSq b3) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos), hnorm a2, hnorm b3]
    have h3 : ‖b2 * a3‖ = Real.sqrt (Complex.normSq a3) * Real.sqrt (Complex.normSq b2) := by
      rw [norm_mul, hnorm b2, hnorm a3, mul_comm]
    rw [h2, h3] at h1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [Complex.sq_norm] at hsq
  have hout_m : Complex.normSq ((r : ℂ) * a2 * star b3 + star b2 * a3) ≤
      (r * Real.sqrt (Complex.normSq a2) * Real.sqrt (Complex.normSq b3) +
        Real.sqrt (Complex.normSq a3) * Real.sqrt (Complex.normSq b2)) ^ 2 := by
    have hnorm : ∀ z : ℂ, ‖z‖ = Real.sqrt (Complex.normSq z) := fun z => by
      rw [← Complex.sq_norm, Real.sqrt_sq (norm_nonneg z)]
    have h1 : ‖(r : ℂ) * a2 * star b3 + star b2 * a3‖ ≤ ‖(r : ℂ) * a2 * star b3‖ + ‖star b2 * a3‖ :=
      norm_add_le _ _
    have h2 : ‖(r : ℂ) * a2 * star b3‖ = r * Real.sqrt (Complex.normSq a2) * Real.sqrt (Complex.normSq b3) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos), norm_star,
        hnorm a2, hnorm b3]
    have h3 : ‖star b2 * a3‖ = Real.sqrt (Complex.normSq a3) * Real.sqrt (Complex.normSq b2) := by
      rw [norm_mul, norm_star, hnorm b2, hnorm a3, mul_comm]
    rw [h2, h3] at h1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [Complex.sq_norm] at hsq
  -- Normalize `a_bar, a'_bar, b_bar, b'_bar` by `cNorm a, cNorm b` and invoke `general_angle_paired_algebraic_sos`!
  set a_bar : ℝ := Real.sqrt (Complex.normSq a2 / cNormSq a)
  set a'_bar : ℝ := Real.sqrt (Complex.normSq a3 / cNormSq a)
  set b_bar : ℝ := Real.sqrt (Complex.normSq b2 / cNormSq b)
  set b'_bar : ℝ := Real.sqrt (Complex.normSq b3 / cNormSq b)
  have hna_bar : a_bar ^ 2 + a'_bar ^ 2 = 1 := by
    dsimp only [a_bar, a'_bar]
    rw [Real.sq_sqrt (div_nonneg (Complex.normSq_nonneg _) (le_of_lt ha_pos)),
      Real.sq_sqrt (div_nonneg (Complex.normSq_nonneg _) (le_of_lt ha_pos)),
      ← add_div, hna_frame, div_self (ne_of_gt ha_pos)]
  have hnb_bar : b_bar ^ 2 + b'_bar ^ 2 = 1 := by
    dsimp only [b_bar, b'_bar]
    rw [Real.sq_sqrt (div_nonneg (Complex.normSq_nonneg _) (le_of_lt hb_pos)),
      Real.sq_sqrt (div_nonneg (Complex.normSq_nonneg _) (le_of_lt hb_pos)),
      ← add_div, hnb_frame, div_self (ne_of_gt hb_pos)]
  have hsos := general_angle_paired_algebraic_sos hr_pos hc_le1 hdp_pos hdm_pos hna_bar hnb_bar
  dsimp only at hsos
  -- Scale `hsos` by `cNormSq a * cNormSq b`!
  have hX_scale : a_bar ^ 2 * b_bar ^ 2 * (cNormSq a * cNormSq b) =
      Complex.normSq a2 * Complex.normSq b2 := by
    dsimp only [a_bar, b_bar]
    rw [Real.sq_sqrt (div_nonneg (Complex.normSq_nonneg _) (le_of_lt ha_pos)),
      Real.sq_sqrt (div_nonneg (Complex.normSq_nonneg _) (le_of_lt hb_pos))]
    field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
  have hQ_scale : (r * a_bar * b'_bar + a'_bar * b_bar) ^ 2 * (cNormSq a * cNormSq b) =
      (r * Real.sqrt (Complex.normSq a2) * Real.sqrt (Complex.normSq b3) +
        Real.sqrt (Complex.normSq a3) * Real.sqrt (Complex.normSq b2)) ^ 2 := by
    have hsq_ab : (Real.sqrt (cNormSq a) * Real.sqrt (cNormSq b)) ^ 2 = cNormSq a * cNormSq b := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt ha_pos), Real.sq_sqrt (le_of_lt hb_pos)]
    rw [← hsq_ab, ← mul_pow]
    congr 1
    dsimp only [a_bar, a'_bar, b_bar, b'_bar]
    rw [Real.sqrt_div (Complex.normSq_nonneg _), Real.sqrt_div (Complex.normSq_nonneg _),
      Real.sqrt_div (Complex.normSq_nonneg _), Real.sqrt_div (Complex.normSq_nonneg _)]
    have hne1 : Real.sqrt (cNormSq a) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha_pos)
    have hne2 : Real.sqrt (cNormSq b) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hb_pos)
    field_simp [hne1, hne2]
  have hrr : r + 1 / r = rNorm p / rNorm q + rNorm q / rNorm p := by
    dsimp only [r, np, nq]; field_simp [ne_of_gt hnp_pos, ne_of_gt hnq_pos]; ring
  rw [hsym_p_norm, hsym_m_norm, hs1_sq]
  have hstep1 :
      (1 / 2 : ℝ) *
        ((1 - c ^ 2) / (1 + r ^ 2 + 2 * r * c) *
            ((r ^ 2 - 1) ^ 2 / (1 + r ^ 2 + 2 * r * c) * (Complex.normSq a2 * Complex.normSq b2) +
              Complex.normSq ((r : ℂ) * a2 * b3 - b2 * a3)) +
          (1 - c ^ 2) / (1 + r ^ 2 - 2 * r * c) *
            ((r ^ 2 - 1) ^ 2 / (1 + r ^ 2 - 2 * r * c) * (Complex.normSq a2 * Complex.normSq b2) +
              Complex.normSq ((r : ℂ) * a2 * star b3 + star b2 * a3))) ≤
      (1 / 2 : ℝ) * (1 - c ^ 2) *
        ((r ^ 2 - 1) ^ 2 * (a_bar ^ 2 * b_bar ^ 2) *
            (1 / (1 + r ^ 2 + 2 * r * c) ^ 2 + 1 / (1 + r ^ 2 - 2 * r * c) ^ 2) +
          (r * a_bar * b'_bar + a'_bar * b_bar) ^ 2 *
            (1 / (1 + r ^ 2 + 2 * r * c) + 1 / (1 + r ^ 2 - 2 * r * c))) *
        (cNormSq a * cNormSq b) := by
    have h1mc : 0 ≤ 1 - c ^ 2 := sub_nonneg.mpr hc_le1
    have hrew :
        (1 / 2 : ℝ) * (1 - c ^ 2) *
          ((r ^ 2 - 1) ^ 2 * (a_bar ^ 2 * b_bar ^ 2) *
              (1 / (1 + r ^ 2 + 2 * r * c) ^ 2 + 1 / (1 + r ^ 2 - 2 * r * c) ^ 2) +
            (r * a_bar * b'_bar + a'_bar * b_bar) ^ 2 *
              (1 / (1 + r ^ 2 + 2 * r * c) + 1 / (1 + r ^ 2 - 2 * r * c))) *
          (cNormSq a * cNormSq b) =
        (1 / 2 : ℝ) *
          ((1 - c ^ 2) / (1 + r ^ 2 + 2 * r * c) *
              ((r ^ 2 - 1) ^ 2 / (1 + r ^ 2 + 2 * r * c) * (a_bar ^ 2 * b_bar ^ 2 * (cNormSq a * cNormSq b)) +
                (r * a_bar * b'_bar + a'_bar * b_bar) ^ 2 * (cNormSq a * cNormSq b)) +
            (1 - c ^ 2) / (1 + r ^ 2 - 2 * r * c) *
              ((r ^ 2 - 1) ^ 2 / (1 + r ^ 2 - 2 * r * c) * (a_bar ^ 2 * b_bar ^ 2 * (cNormSq a * cNormSq b)) +
                (r * a_bar * b'_bar + a'_bar * b_bar) ^ 2 * (cNormSq a * cNormSq b))) := by
      set dp := 1 + r ^ 2 + 2 * r * c
      set dm := 1 + r ^ 2 - 2 * r * c
      have hdp_ne : dp ≠ 0 := ne_of_gt hdp_pos
      have hdm_ne : dm ≠ 0 := ne_of_gt hdm_pos
      field_simp [hdp_ne, hdm_ne]; ring
    rw [hrew, hX_scale, hQ_scale]
    have hp_le := mul_le_mul_of_nonneg_left
      (add_le_add_left hout_p ((r ^ 2 - 1) ^ 2 / (1 + r ^ 2 + 2 * r * c) *
        (Complex.normSq a2 * Complex.normSq b2)))
      (div_nonneg h1mc (le_of_lt hdp_pos))
    have hm_le := mul_le_mul_of_nonneg_left
      (add_le_add_left hout_m ((r ^ 2 - 1) ^ 2 / (1 + r ^ 2 - 2 * r * c) *
        (Complex.normSq a2 * Complex.normSq b2)))
      (div_nonneg h1mc (le_of_lt hdm_pos))
    linarith
  have hstep2 := mul_le_mul_of_nonneg_right hsos (mul_nonneg (le_of_lt ha_pos) (le_of_lt hb_pos))
  rw [hrr] at hstep2
  linarith

/-- Positive Bridge H3b (Sharp General-Angle Arithmetic-Mean Bound `2 / (3 sqrt 3)` & Exact Attainment):
1. For EVERY nonzero `p, q in R^3` (`p + q != 0`, `p - q != 0`) and EVERY complex solenoidal
   `a ⊥ p`, `b ⊥ q` in `C^3`:
     `( |symTriad p q a b| / |p + q| + |symTriad p (-q) a (cConj b)| / |p - q| ) / 2
       <= (2 / (3 sqrt 3)) * (|p| / |q| + |q| / |p|) * |a| * |b|`;
2. Exact equality `2 / (3 sqrt 3)` is strictly attained at `p = (1, 0, 0)`, `q = (0, sqrt 2, 0)`,
   `a = (0, 1, 0)`, `b = (0, 0, 1)`. -/
theorem general_angle_paired_wiener_sharp_two_over_three_sqrt_three :
    (∀ (p q : Fin 3 → ℝ) (a b : Fin 3 → ℂ),
      0 < rNormSq p → 0 < rNormSq q →
      0 < rNormSq (fun j => p j + q j) → 0 < rNormSq (fun j => p j - q j) →
      crDot a p = 0 → crDot b q = 0 →
      (cNorm (symTriad p q a b) / rNorm (fun j => p j + q j) +
        cNorm (symTriad p (fun j => -q j) a (cConj b)) / rNorm (fun j => p j - q j)) / 2 ≤
        (2 / (3 * Real.sqrt 3)) * (rNorm p / rNorm q + rNorm q / rNorm p) * cNorm a * cNorm b) ∧
    (let p : Fin 3 → ℝ := ![1, 0, 0]
     let q : Fin 3 → ℝ := ![0, Real.sqrt 2, 0]
     let a : Fin 3 → ℂ := ![0, 1, 0]
     let b : Fin 3 → ℂ := ![0, 0, 1]
     crDot a p = 0 ∧ crDot b q = 0 ∧
     (cNorm (symTriad p q a b) / rNorm (fun j => p j + q j) +
       cNorm (symTriad p (fun j => -q j) a (cConj b)) / rNorm (fun j => p j - q j)) / 2 =
       (2 / (3 * Real.sqrt 3)) * (rNorm p / rNorm q + rNorm q / rNorm p) * cNorm a * cNorm b) := by
  constructor
  · intro p q a b hp hq hkp hkm hap hbq
    have hrms := general_angle_paired_rms_bound_3d p q a b hp hq hkp hkm hap hbq
    set vp : ℝ := cNorm (symTriad p q a b) / rNorm (fun j => p j + q j)
    set vm : ℝ := cNorm (symTriad p (fun j => -q j) a (cConj b)) / rNorm (fun j => p j - q j)
    have hvp_sq : vp ^ 2 = cNormSq (symTriad p q a b) / rNormSq (fun j => p j + q j) := by
      dsimp only [vp]; rw [div_pow, cNorm_sq, rNorm_sq]
    have hvm_sq : vm ^ 2 = cNormSq (symTriad p (fun j => -q j) a (cConj b)) / rNormSq (fun j => p j - q j) := by
      dsimp only [vm]; rw [div_pow, cNorm_sq, rNorm_sq]
    have ham_sq : ((vp + vm) / 2) ^ 2 ≤ (1 / 2 : ℝ) * (vp ^ 2 + vm ^ 2) := by
      nlinarith [sq_nonneg (vp - vm)]
    rw [hvp_sq, hvm_sq] at ham_sq
    set rhs : ℝ := (2 / (3 * Real.sqrt 3)) * (rNorm p / rNorm q + rNorm q / rNorm p) * cNorm a * cNorm b
    have hrhs_nn : 0 ≤ rhs := by
      dsimp only [rhs]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (add_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hrhs_sq : rhs ^ 2 =
        (4 / 27 : ℝ) * (rNorm p / rNorm q + rNorm q / rNorm p) ^ 2 * cNormSq a * cNormSq b := by
      dsimp only [rhs]
      rw [mul_pow, mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), cNorm_sq, cNorm_sq]
      ring
    have hlhs_nn : 0 ≤ (vp + vm) / 2 :=
      div_nonneg (add_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (by norm_num)
    nlinarith
  · intro p q a b
    have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsp : symTriad p q a b = ![0, 0, (Real.sqrt 2 : ℂ)] := by
      funext j; fin_cases j <;> simp [symTriad, lerayProj, crDot, rNormSq, rDot, p, q, a, b]
    have hsm : symTriad p (fun j => -q j) a (cConj b) = ![0, 0, -(Real.sqrt 2 : ℂ)] := by
      funext j; fin_cases j <;> simp [symTriad, lerayProj, crDot, rNormSq, rDot, cConj, p, q, a, b]
    have hsp_n : cNorm (symTriad p q a b) = Real.sqrt 2 := by
      rw [hsp]; simp [cNorm, cNormSq]
    have hsm_n : cNorm (symTriad p (fun j => -q j) a (cConj b)) = Real.sqrt 2 := by
      rw [hsm]; simp [cNorm, cNormSq]
    have hkp_n : rNorm (fun j => p j + q j) = Real.sqrt 3 := by
      have hsq : rNormSq (fun j => p j + q j) = 3 := by simp [rNormSq, rDot, p, q]; nlinarith [hs2_sq]
      dsimp only [rNorm]; rw [hsq]
    have hkm_n : rNorm (fun j => p j - q j) = Real.sqrt 3 := by
      have hsq : rNormSq (fun j => p j - q j) = 3 := by simp [rNormSq, rDot, p, q]; nlinarith [hs2_sq]
      dsimp only [rNorm]; rw [hsq]
    have hp_n : rNorm p = 1 := by
      have hsq : rNormSq p = 1 := by simp [rNormSq, rDot, p]
      dsimp only [rNorm]; rw [hsq, Real.sqrt_one]
    have hq_n : rNorm q = Real.sqrt 2 := by
      have hsq : rNormSq q = 2 := by simp [rNormSq, rDot, q]
      dsimp only [rNorm]; rw [hsq]
    have ha_n : cNorm a = 1 := by
      have hsq : cNormSq a = 1 := by simp [cNormSq, a]
      dsimp only [cNorm]; rw [hsq, Real.sqrt_one]
    have hb_n : cNorm b = 1 := by
      have hsq : cNormSq b = 1 := by simp [cNormSq, b]
      dsimp only [cNorm]; rw [hsq, Real.sqrt_one]
    refine ⟨by simp [crDot, p, a], by simp [crDot, q, b], ?_⟩
    rw [hsp_n, hsm_n, hkp_n, hkm_n, hp_n, hq_n, ha_n, hb_n]
    have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hne3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hne2, hne3]
    nlinarith [hs2_sq]

-- ============================================================================
-- H4: Global Real-Field Periodic Wiener Bilinear Inequality & Basin Hierarchy
-- ============================================================================

/-- Helper (Diagonal Vanishing): a solenoidal self-triad vanishes identically:
`symTriad p p a a = 0` whenever `a ⊥ p`. -/
lemma symTriad_self_eq_zero (p : Fin 3 → ℝ) (a : Fin 3 → ℂ) (hap : crDot a p = 0) :
    symTriad p p a a = fun _ => 0 := by
  funext j
  dsimp only [symTriad]
  rw [hap]
  simp [lerayProj, crDot]

/-- Helper (Hermitian Conjugate Norm Invariance):
`|symTriad (-p) (-q) (cConj a) (cConj b)| = |symTriad p q a b|`. -/
lemma cNorm_symTriad_neg_conj (p q : Fin 3 → ℝ) (a b : Fin 3 → ℂ) :
    cNorm (symTriad (fun j => -p j) (fun j => -q j) (cConj a) (cConj b)) =
      cNorm (symTriad p q a b) := by
  have hneg : symTriad (fun j => -p j) (fun j => -q j) (cConj a) (cConj b) =
      fun j => -(cConj (symTriad p q a b) j) := by
    have hka : crDot (cConj a) (fun j => -q j) = -star (crDot a q) := by
      dsimp only [crDot, cConj]; simp; ring
    have hkb : crDot (cConj b) (fun j => -p j) = -star (crDot b p) := by
      dsimp only [crDot, cConj]; simp; ring
    have hnsq : rNormSq (fun j => -p j + -q j) = rNormSq (fun j => p j + q j) := by
      dsimp only [rNormSq, rDot]; ring
    funext j
    dsimp only [symTriad, lerayProj, cConj]
    rw [hka, hkb, hnsq]
    have hdot' : crDot (fun i => -star (crDot a q) * star (b i) + -star (crDot b p) * star (a i))
          (fun i => -p i + -q i) =
        star (crDot (fun i => crDot a q * b i + crDot b p * a i) (fun i => p i + q i)) := by
      dsimp only [crDot]; simp; ring
    rw [hdot']
    simp [sub_eq_add_neg]
    ring
  rw [hneg]
  have hneg_norm : cNorm (fun j => -(cConj (symTriad p q a b) j)) =
      cNorm (cConj (symTriad p q a b)) := by
    dsimp only [cNorm, cNormSq]; simp
  rw [hneg_norm, cNorm_conj]

/-- Positive Bridge H4a (Reduced Real-Field Hermitian-Paired Bilinear Double-Sum Inequality `c_W = 2 / (3 sqrt 3)`):
For ANY finite positive half-lattice `Splus : Finset (Fin 3 -> R)` (no zero mode, and `p + q != 0`,
`p - q != 0` for all distinct `p, q in Splus`), and ANY solenoidal mode assignment `u` on `Splus`
(`p . u(p) = 0`), the reduced ordered off-diagonal Hermitian-paired double sum over `Splus` satisfies:
  `sum_{p in Splus} sum_{q in Splus, q != p} ( |symTriad p q (u p) (u q)| / |p + q| + |symTriad p (-q) (u p) (cConj (u q))| / |p - q| )
    <= (2 / (3 sqrt 3)) * A_{-1}(u) * A_1(u)`
where `A_{-1}(u) = 2 * sum_{p in Splus} |u p| / |p|` and `A_1(u) = 2 * sum_{p in Splus} |p| * |u p|`.
Together with `symTriad_self_eq_zero` (diagonal vanishing) and `cNorm_symTriad_neg_conj` (Hermitian
conjugate pairing on `S = Splus cup (-Splus)`), this finite-mode spatial inequality yields the
unforced 3D periodic Navier-Stokes trapping corollary `A_{-1}(0) < (3 sqrt 3 / 2) * nu` (distinct
from the purely spatial inequality proved directly below). -/
theorem global_real_field_wiener_bilinear_two_over_three_sqrt_three
    (Splus : Finset (Fin 3 → ℝ))
    (u : (Fin 3 → ℝ) → (Fin 3 → ℂ))
    (hnonzero : ∀ p ∈ Splus, 0 < rNormSq p)
    (hsum_nz : ∀ p ∈ Splus, ∀ q ∈ Splus, p ≠ q →
      0 < rNormSq (fun j => p j + q j) ∧ 0 < rNormSq (fun j => p j - q j))
    (hsol : ∀ p ∈ Splus, crDot (u p) p = 0) :
    let A_neg1 : ℝ := 2 * ∑ p ∈ Splus, cNorm (u p) / rNorm p
    let A_pos1 : ℝ := 2 * ∑ p ∈ Splus, rNorm p * cNorm (u p)
    (∑ p ∈ Splus, ∑ q ∈ Splus.erase p,
      (cNorm (symTriad p q (u p) (u q)) / rNorm (fun j => p j + q j) +
        cNorm (symTriad p (fun j => -q j) (u p) (cConj (u q))) / rNorm (fun j => p j - q j))) ≤
      (2 / (3 * Real.sqrt 3)) * A_neg1 * A_pos1 := by
  intro A_neg1 A_pos1
  have hpair := general_angle_paired_wiener_sharp_two_over_three_sqrt_three.1
  have hterm : ∀ p ∈ Splus, ∀ q ∈ Splus.erase p,
      cNorm (symTriad p q (u p) (u q)) / rNorm (fun j => p j + q j) +
        cNorm (symTriad p (fun j => -q j) (u p) (cConj (u q))) / rNorm (fun j => p j - q j) ≤
      (2 / (3 * Real.sqrt 3)) * 2 * (rNorm p / rNorm q + rNorm q / rNorm p) *
        cNorm (u p) * cNorm (u q) := by
    intro p hp q hq
    have hq_mem : q ∈ Splus := Finset.mem_of_mem_erase hq
    have hpq_ne : p ≠ q := (Finset.ne_of_mem_erase hq).symm
    have h1 := hpair p q (u p) (u q) (hnonzero p hp) (hnonzero q hq_mem)
      (hsum_nz p hp q hq_mem hpq_ne).1 (hsum_nz p hp q hq_mem hpq_ne).2
      (hsol p hp) (hsol q hq_mem)
    linarith
  have hsum_le :
      (∑ p ∈ Splus, ∑ q ∈ Splus.erase p,
        (cNorm (symTriad p q (u p) (u q)) / rNorm (fun j => p j + q j) +
          cNorm (symTriad p (fun j => -q j) (u p) (cConj (u q))) / rNorm (fun j => p j - q j))) ≤
      (2 / (3 * Real.sqrt 3)) *
        (2 * ∑ p ∈ Splus, ∑ q ∈ Splus.erase p,
          (rNorm p / rNorm q + rNorm q / rNorm p) * cNorm (u p) * cNorm (u q)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have := hterm p hp q hq
    linarith
  -- Compare `2 * sum_{p != q} (|p|/|q| + |q|/|p|) |u p| |u q|` against `A_neg1 * A_pos1`:
  -- `A_neg1 * A_pos1 = 4 * sum_{p, q} (|q|/|p|) |u p| |u q| = 4 * sum_p |u p|^2 + 2 * sum_{p != q} (|p|/|q| + |q|/|p|) |u p| |u q|`!
  have hprod_ge :
      2 * (∑ p ∈ Splus, ∑ q ∈ Splus.erase p,
        (rNorm p / rNorm q + rNorm q / rNorm p) * cNorm (u p) * cNorm (u q)) ≤
      A_neg1 * A_pos1 := by
    have hsplit :
        ∑ p ∈ Splus, ∑ q ∈ Splus.erase p,
          (rNorm p / rNorm q + rNorm q / rNorm p) * cNorm (u p) * cNorm (u q) =
        (∑ p ∈ Splus, ∑ q ∈ Splus.erase p, (rNorm p / rNorm q) * cNorm (u p) * cNorm (u q)) +
        (∑ p ∈ Splus, ∑ q ∈ Splus.erase p, (rNorm q / rNorm p) * cNorm (u p) * cNorm (u q)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have hswap :
        (∑ p ∈ Splus, ∑ q ∈ Splus.erase p, (rNorm p / rNorm q) * cNorm (u p) * cNorm (u q)) =
        (∑ p ∈ Splus, ∑ q ∈ Splus.erase p, (rNorm q / rNorm p) * cNorm (u p) * cNorm (u q)) := by
      have hite1 : ∀ p ∈ Splus,
          (∑ q ∈ Splus.erase p, (rNorm p / rNorm q) * cNorm (u p) * cNorm (u q)) =
          ∑ q ∈ Splus, if q = p then (0 : ℝ) else (rNorm p / rNorm q) * cNorm (u p) * cNorm (u q) := by
        intro p hp
        rw [Finset.sum_erase_eq_sub hp, Finset.sum_ite, Finset.sum_const_zero, zero_add]
        have hfilt : Splus.filter (fun q => ¬q = p) = Splus.erase p := by
          ext q; simp [Finset.mem_erase, and_comm]
        rw [hfilt, Finset.sum_erase_eq_sub hp]
      have hite2 : ∀ p ∈ Splus,
          (∑ q ∈ Splus.erase p, (rNorm q / rNorm p) * cNorm (u p) * cNorm (u q)) =
          ∑ q ∈ Splus, if q = p then (0 : ℝ) else (rNorm q / rNorm p) * cNorm (u p) * cNorm (u q) := by
        intro p hp
        rw [Finset.sum_erase_eq_sub hp, Finset.sum_ite, Finset.sum_const_zero, zero_add]
        have hfilt : Splus.filter (fun q => ¬q = p) = Splus.erase p := by
          ext q; simp [Finset.mem_erase, and_comm]
        rw [hfilt, Finset.sum_erase_eq_sub hp]
      rw [Finset.sum_congr rfl hite1, Finset.sum_congr rfl hite2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      by_cases hqp : p = q
      · subst hqp; simp
      · have hne : q ≠ p := Ne.symm hqp
        simp [hqp, hne]; ring
    have hall :
        (∑ p ∈ Splus, ∑ q ∈ Splus.erase p, (rNorm q / rNorm p) * cNorm (u p) * cNorm (u q)) ≤
        (∑ p ∈ Splus, cNorm (u p) / rNorm p) * (∑ q ∈ Splus, rNorm q * cNorm (u q)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.mul_sum]
      have hsub : Finset.sum (Splus.erase p) (fun q => (rNorm q / rNorm p) * cNorm (u p) * cNorm (u q)) ≤
          Finset.sum Splus (fun q => (rNorm q / rNorm p) * cNorm (u p) * cNorm (u q)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p Splus)
          (fun q _ _ => mul_nonneg (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      have hcongr : ∑ q ∈ Splus, (rNorm q / rNorm p) * cNorm (u p) * cNorm (u q) =
          ∑ q ∈ Splus, (cNorm (u p) / rNorm p) * (rNorm q * cNorm (u q)) :=
        Finset.sum_congr rfl fun q _ => by ring
      linarith
    dsimp only [A_neg1, A_pos1]
    rw [hsplit, hswap]
    linarith
  have hc_pos : 0 ≤ (2 / (3 * Real.sqrt 3) : ℝ) := by positivity
  have hstep := mul_le_mul_of_nonneg_left hprod_ge hc_pos
  linarith

/-- Positive Bridge H4b (Strict Six-Level Threshold Ordering):
Proves the strict numerical ordering across the six dimensionless Wiener-basin constants
(whose dynamical PDE interpretations are noted in parentheses):
  `1` (classical Lei-Lin)
  `< sqrt(3 / 2)` (direct solenoidal `H^1` enstrophy gate)
  `< 3 sqrt(3) / 4` (periodic Agmon product gate)
  `< sqrt(3)` (direct `H^2` gate)
  `< 2` (universal symmetrized single-triad Wiener bound, H2a)
  `< 3 sqrt(3) / 2` (general-angle Hermitian-paired Wiener bound, H3b & H4a). -/
theorem six_level_wiener_basin_hierarchy :
    (1 : ℝ) < Real.sqrt (3 / 2 : ℝ) ∧
    Real.sqrt (3 / 2 : ℝ) < 3 * Real.sqrt 3 / 4 ∧
    3 * Real.sqrt 3 / 4 < Real.sqrt 3 ∧
    Real.sqrt 3 < 2 ∧
    (2 : ℝ) < 3 * Real.sqrt 3 / 2 := by
  have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs32_sq : (Real.sqrt (3 / 2 : ℝ)) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [Real.sqrt_nonneg (3 / 2 : ℝ)]
  · have hsq : (Real.sqrt (3 / 2 : ℝ)) ^ 2 < (3 * Real.sqrt 3 / 4) ^ 2 := by
      rw [hs32_sq, div_pow, mul_pow, hs3_sq]; norm_num
    nlinarith [Real.sqrt_nonneg (3 / 2 : ℝ), Real.sqrt_nonneg 3]
  · linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  · nlinarith [Real.sqrt_nonneg 3]
  · have hsq : (2 : ℝ) ^ 2 < (3 * Real.sqrt 3 / 2) ^ 2 := by
      rw [div_pow, mul_pow, hs3_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 3]

end Navier.GeneralAngleWienerBilinearHypotheses
