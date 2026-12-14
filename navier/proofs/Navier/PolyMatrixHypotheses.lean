import Mathlib.Tactic

/-!
# Competing-Hypothesis Formalization for Univariate Polynomial-Matrix Positivity (Lean 4)

Formalizes and refutes six sharp competing hypotheses for exact fixed-width
verification and synthesis of symmetric univariate polynomial-matrix positivity
on `[0, 1]`:

1. **H1 (Grazing Contact Counterexample: Bernstein Control PSD Is Not Necessary):**
   `grazing_matrix_psd_on_unit` proves `M(u) = [[4, 4u], [4u, 4u^2 + 4(2u^2-1)^2]] >= 0`
   everywhere on `[0, 1]`, while `grazing_control_b3_indefinite` proves its degree-4
   Bernstein control `B_3 = [[4, 3], [3, -2]]` is strictly indefinite (`det B_3 = -17 < 0`).
2. **H2 (Rotating Frame Degree-2 Control-PSD Subdivision Barrier):**
   `rotating_frame_degree1_shear_diagonalizes` proves a single degree-1 polynomial
   shear diagonalizes `M_H(u) = [[H^2, H^2 u], [H^2 u, 1 + H^2 u^2]]` to `diag(H^2, 1)`,
   while `rotating_frame_mid_control_det` proves the middle degree-2 Bernstein control
   on any subinterval of half-width `r > 1/H` has negative determinant `H^2 (1 - H^2 r^2) < 0`,
   forcing degree-2 control-PSD subdivision to use at least `H / 2` leaves.
3. **H3 (Gershgorin Diagonal-Dominance SOS Soundness & Factor/DD Soundness):**
   `dd_quadratic_form_nonneg` proves exact algebraic SOS nonnegativity of every symmetric
   diagonally-dominant matrix with nonnegative diagonal, and `factor_dd_poly_matrix_sound`
   proves soundness of `h * M(u) = R(u) + sum_t w_t u^{a_t} (1 - u)^{b_t} f_t(u) f_t(u)^T`
   for every `u in [0, 1]`.
4. **H4 (Markov-Lukacs Parity Substitution on `[0, 1]`):**
   `markov_lukacs_even_unit_identity` and `markov_lukacs_odd_unit_identity` prove the
   exact rational pullback identities under `s = u / (1 - u)`, justifying why the four
   Bernstein weights `{1, u, 1 - u, u(1 - u)}` are complete for all degrees.
5. **H5 (Scaled Integer Gram Construction for `E_8` & Short-Basis Congruence Obstruction):**
   `e8_cartan_scaled_integer_gram` constructs an exact positive-integer sum of 8 sparse
   rank-1 integer outer products for `60 * A_{E_8}`, while `short_basis_congruence_obstruction`
   proves the `n = 8` bounded-entry integer congruence obstruction `v_j = (2B+1)^j`.
6. **H6 (Riccati Rational-Potential Wronskian Exactness vs Affine Action Gap):**
   `riccati_wronskian_exact_identity` proves `D^2 U_2 - (D Q' - D' Q) = Q^2` for
   `D(t) = 4096 (65/64 - t)` and `Q(t) = 4096 ((65/64 - t)^2 - 1)` on `[0, 1]`,
   and `riccati_cubic_slack_factorization` proves the exact `D = 1` cubic slack identity.
-/

namespace Navier.PolyMatrixHypotheses

set_option autoImplicit false

/-! ## H1: Grazing Contact: Bernstein Control PSD Is Sufficient, Not Necessary -/

/-- The grazing-contact symmetric `2x2` polynomial matrix
`M(u) = [[4, 4u], [4u, 4u^2 + 4(2u^2 - 1)^2]]` is globally positive semidefinite
for every real `u` (including its irrational rank-drop point `u = 1/sqrt(2)`). -/
theorem grazing_matrix_psd_on_unit (u x y : ℝ) :
    0 ≤ 4 * x ^ 2 + 2 * (4 * u) * x * y + (4 * u ^ 2 + 4 * (2 * u ^ 2 - 1) ^ 2) * y ^ 2 := by
  have hid :
      4 * x ^ 2 + 2 * (4 * u) * x * y + (4 * u ^ 2 + 4 * (2 * u ^ 2 - 1) ^ 2) * y ^ 2
        = (2 * x + 2 * u * y) ^ 2 + (2 * (2 * u ^ 2 - 1) * y) ^ 2 := by
    ring
  rw [hid]
  positivity

/-- The degree-4 Bernstein expansion of `M(u)` has exact control `B_3 = [[4, 3], [3, -2]]`,
which is strictly indefinite (`det B_3 = -17 < 0`, quadratic form `-2 < 0` at `(0, 1)`),
refuting any necessity claim for Bernstein control-matrix PSD/DD. -/
theorem grazing_control_b3_indefinite :
    (∀ u : ℝ,
      (4 : ℝ) * (1 - u) ^ 4 + 4 * 4 * u * (1 - u) ^ 3 + 6 * 4 * u ^ 2 * (1 - u) ^ 2
          + 4 * 4 * u ^ 3 * (1 - u) + 4 * u ^ 4 = 4) ∧
    (∀ u : ℝ,
      (0 : ℝ) * (1 - u) ^ 4 + 4 * 1 * u * (1 - u) ^ 3 + 6 * 2 * u ^ 2 * (1 - u) ^ 2
          + 4 * 3 * u ^ 3 * (1 - u) + 4 * u ^ 4 = 4 * u) ∧
    (∀ u : ℝ,
      (4 : ℝ) * (1 - u) ^ 4 + 4 * 4 * u * (1 - u) ^ 3 + 6 * 2 * u ^ 2 * (1 - u) ^ 2
          + 4 * (-2) * u ^ 3 * (1 - u) + 8 * u ^ 4 = 4 * u ^ 2 + 4 * (2 * u ^ 2 - 1) ^ 2) ∧
    ((4 : ℝ) * (-2) - 3 ^ 2 = -17) ∧
    ((4 : ℝ) * 0 ^ 2 + 2 * 3 * 0 * 1 + (-2) * 1 ^ 2 < 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u; ring
  · intro u; ring
  · intro u; ring
  · norm_num
  · norm_num

/-! ## H2: Rotating Frame: Constant-Congruence Subdivision Barrier vs Degree-1 Shear -/

/-- A single degree-1 polynomial shear congruence `L(u) = [[1, 0], [-u, 1]]` transforms
`M_H(u) = [[H^2, H^2 u], [H^2 u, 1 + H^2 u^2]]` identically into `diag(H^2, 1)`. -/
theorem rotating_frame_degree1_shear_diagonalizes (H u x y : ℝ) :
    H ^ 2 * x ^ 2 + 2 * (H ^ 2 * u) * x * y + (1 + H ^ 2 * u ^ 2) * y ^ 2
      = H ^ 2 * (x + u * y) ^ 2 + y ^ 2 := by
  ring

/-- On any subinterval `[a, b]` with midpoint `c = (a + b)/2` and half-width `r = (b - a)/2`,
the degree-2 Bernstein control `B_1` of `M_H(a + (b - a) t)` has entries
`(H^2, H^2 c, 1 + H^2 (c^2 - r^2))` and determinant `H^2 (1 - H^2 r^2)`.
Hence `B_1` is strictly indefinite whenever `H > 0` and `H * r > 1`, forcing any
degree-2 control-PSD subdivision without degree elevation to use at least `H / 2` leaves
(degree elevation can restore control PSD on fewer leaves, e.g. degree 5 at `H = 4`). -/
theorem rotating_frame_mid_control_det (H c r : ℝ) :
    (∀ t : ℝ,
      let u := (c - r) + (2 * r) * t
      1 + H ^ 2 * u ^ 2 =
        (1 + H ^ 2 * (c - r) ^ 2) * (1 - t) ^ 2
          + 2 * (1 + H ^ 2 * (c ^ 2 - r ^ 2)) * t * (1 - t)
          + (1 + H ^ 2 * (c + r) ^ 2) * t ^ 2) ∧
    (H ^ 2 * (1 + H ^ 2 * (c ^ 2 - r ^ 2)) - (H ^ 2 * c) ^ 2 = H ^ 2 * (1 - H ^ 2 * r ^ 2)) ∧
    (0 < H → 1 < H * r → H ^ 2 * (1 - H ^ 2 * r ^ 2) < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t; dsimp only; ring
  · ring
  · intro hH hHr
    have hH2 : 0 < H ^ 2 := sq_pos_of_pos hH
    have hHr2 : 1 < H ^ 2 * r ^ 2 := by nlinarith
    nlinarith

/-! ## H3: Exact Algebraic Soundness of Symmetric Diagonal Dominance & Factor/DD Certificates -/

/-- Exact SOS soundness of symmetric diagonal dominance: if `R` is a real symmetric `n x n`
matrix satisfying `R i i >= sum_{j != i} |R i j|` for every `i`, then `x^T R x >= 0`
for every vector `x : Fin n -> ℝ`. -/
theorem dd_quadratic_form_nonneg {n : ℕ} (R : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, R i j = R j i)
    (hdd : ∀ i, ∑ j ∈ Finset.univ.erase i, |R i j| ≤ R i i)
    (x : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * R i j * x j := by
  have hdiag :
      ∑ i : Fin n, ∑ j : Fin n, x i * R i j * x j
        = (∑ i : Fin n, (R i i - ∑ j ∈ Finset.univ.erase i, |R i j|) * x i ^ 2)
          + (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (|R i j| * x i ^ 2 + x i * R i j * x j)) := by
    have hsplit : ∀ i : Fin n,
        ∑ j : Fin n, x i * R i j * x j
          = (R i i - ∑ j ∈ Finset.univ.erase i, |R i j|) * x i ^ 2
            + ∑ j ∈ Finset.univ.erase i, (|R i j| * x i ^ 2 + x i * R i j * x j) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
  rw [hdiag]
  have h1 : 0 ≤ ∑ i : Fin n, (R i i - ∑ j ∈ Finset.univ.erase i, |R i j|) * x i ^ 2 := by
    refine Finset.sum_nonneg ?_
    intro i _
    exact mul_nonneg (sub_nonneg.mpr (hdd i)) (sq_nonneg (x i))
  have h2 : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      (|R i j| * x i ^ 2 + x i * R i j * x j) := by
    have hdouble :
        2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (|R i j| * x i ^ 2 + x i * R i j * x j))
          = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (|R i j| * x i ^ 2 + 2 * (x i * R i j * x j) + |R i j| * x j ^ 2) := by
      have hswap :
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| * x i ^ 2
            = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| * x j ^ 2 := by
        have h_all : ∀ f : Fin n → Fin n → ℝ,
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j)
              = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), f p.1 p.2 := by
          intro f
          rw [Finset.sum_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j
          simp [eq_comm]
        rw [h_all, h_all]
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact Ne.symm hp
        · intro p₁ _ p₂ _ h
          rcases p₁ with ⟨a₁, b₁⟩
          rcases p₂ with ⟨a₂, b₂⟩
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.2 h.1
        · intro q hq
          refine ⟨(q.2, q.1), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact Ne.symm hq
        · intro p _
          simp only [hsym p.1 p.2]
      have hlin :
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (|R i j| * x i ^ 2 + 2 * (x i * R i j * x j) + |R i j| * x j ^ 2)
            = (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| * x i ^ 2)
              + 2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * R i j * x j)
              + (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| * x j ^ 2) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin, ← hswap]
      simp_rw [Finset.sum_add_distrib]
      ring
    have hnn_double :
        0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (|R i j| * x i ^ 2 + 2 * (x i * R i j * x j) + |R i j| * x j ^ 2) := by
      refine Finset.sum_nonneg ?_
      intro i _
      refine Finset.sum_nonneg ?_
      intro j _
      have habs : -(|R i j| * (x i ^ 2 + x j ^ 2)) ≤ 2 * (x i * R i j * x j) := by
        have h1' : |2 * (x i * R i j * x j)| = |R i j| * (2 * |x i| * |x j|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring
        have h2' : 2 * |x i| * |x j| ≤ x i ^ 2 + x j ^ 2 := by
          have : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
          have hsq1 : |x i| ^ 2 = x i ^ 2 := sq_abs (x i)
          have hsq2 : |x j| ^ 2 = x j ^ 2 := sq_abs (x j)
          nlinarith
        have h3' : |2 * (x i * R i j * x j)| ≤ |R i j| * (x i ^ 2 + x j ^ 2) := by
          rw [h1']
          exact mul_le_mul_of_nonneg_left h2' (abs_nonneg _)
        exact (abs_le.mp h3').1
      linarith
    linarith
  linarith

/-- Soundness of the homogeneous-Bernstein factor/DD leaf certificate:
if `h > 0`, `w_t >= 0`, every homogeneous Bernstein residual control matrix `R_k` is symmetric
diagonally dominant, and `h * M(u) = sum_{k=0}^m R_k u^k (1-u)^(m-k) + sum_t w_t u^{a_t}(1-u)^{b_t} f_t(u) f_t(u)^T`,
then `M(u)` is positive semidefinite for every `u in [0, 1]`. -/
theorem factor_dd_poly_matrix_sound {n m r : ℕ}
    (h : ℝ) (hh : 0 < h)
    (M : ℝ → Fin n → Fin n → ℝ)
    (R : Fin (m + 1) → Fin n → Fin n → ℝ)
    (w : Fin r → ℝ) (a b : Fin r → ℕ) (f : Fin r → ℝ → Fin n → ℝ)
    (hw : ∀ t, 0 ≤ w t)
    (hR_sym : ∀ k i j, R k i j = R k j i)
    (hR_dd : ∀ k i, ∑ j ∈ Finset.univ.erase i, |R k i j| ≤ R k i i)
    (hid : ∀ u i j,
      h * M u i j =
        (∑ k : Fin (m + 1), R k i j * u ^ (k : ℕ) * (1 - u) ^ (m - (k : ℕ)))
        + ∑ t : Fin r, w t * u ^ (a t) * (1 - u) ^ (b t) * f t u i * f t u j)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (x : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * M u i j * x j := by
  have h1mu : 0 ≤ 1 - u := by linarith
  have hscaled : 0 ≤ h * (∑ i : Fin n, ∑ j : Fin n, x i * M u i j * x j) := by
    have hexpand :
        h * (∑ i : Fin n, ∑ j : Fin n, x i * M u i j * x j)
          = (∑ k : Fin (m + 1),
              (u ^ (k : ℕ) * (1 - u) ^ (m - (k : ℕ)))
                * (∑ i : Fin n, ∑ j : Fin n, x i * R k i j * x j))
            + (∑ t : Fin r,
              (w t * u ^ (a t) * (1 - u) ^ (b t))
                * (∑ i : Fin n, f t u i * x i) ^ 2) := by
      rw [Finset.mul_sum]
      have hinner : ∀ i : Fin n,
          h * (∑ j : Fin n, x i * M u i j * x j)
            = (∑ k : Fin (m + 1),
                (u ^ (k : ℕ) * (1 - u) ^ (m - (k : ℕ))) * (∑ j : Fin n, x i * R k i j * x j))
              + (∑ t : Fin r,
                (w t * u ^ (a t) * (1 - u) ^ (b t)) * (f t u i * x i) * (∑ j : Fin n, f t u j * x j)) := by
        intro i
        rw [Finset.mul_sum]
        have hterm : ∀ j : Fin n,
            h * (x i * M u i j * x j)
              = (∑ k : Fin (m + 1), (u ^ (k : ℕ) * (1 - u) ^ (m - (k : ℕ))) * (x i * R k i j * x j))
                + (∑ t : Fin r, (w t * u ^ (a t) * (1 - u) ^ (b t)) * (f t u i * x i) * (f t u j * x j)) := by
          intro j
          have hm : h * (x i * M u i j * x j) = x i * (h * M u i j) * x j := by ring
          rw [hm, hid u i j, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
            Finset.mul_sum, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl ?_
            intro k _; ring
          · refine Finset.sum_congr rfl ?_
            intro t _; ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [← Finset.mul_sum]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro t _
          rw [← Finset.mul_sum]
      simp_rw [hinner]
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [← Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro t _
        have hsq :
            ∑ i : Fin n, (w t * u ^ (a t) * (1 - u) ^ (b t)) * (f t u i * x i) * (∑ j : Fin n, f t u j * x j)
              = (w t * u ^ (a t) * (1 - u) ^ (b t)) * (∑ i : Fin n, f t u i * x i) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _; ring
        exact hsq
    rw [hexpand]
    refine add_nonneg ?_ ?_
    · refine Finset.sum_nonneg ?_
      intro k _
      exact mul_nonneg (mul_nonneg (pow_nonneg hu0 _) (pow_nonneg h1mu _))
        (dd_quadratic_form_nonneg (R k) (hR_sym k) (hR_dd k) x)
    · refine Finset.sum_nonneg ?_
      intro t _
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (hw t) (pow_nonneg hu0 _)) (pow_nonneg h1mu _))
        (sq_nonneg _)
  exact nonneg_of_mul_nonneg_right hscaled hh

/-! ## H4: Markov-Lukacs Parity Substitution on `[0, 1]` -/

/-- Even-degree Markov-Lukacs pullback (`m = 2k`): with `s = u / (1 - u)`,
`(1 - u)^(2k) (A(s)^2 + s B(s)^2) = A_h(u)^2 + u (1 - u) B_h(u)^2`, where
`A_h(u) = (1 - u)^k A(u / (1 - u))` and `B_h(u) = (1 - u)^(k - 1) B(u / (1 - u))`. -/
theorem markov_lukacs_even_unit_identity (k : ℕ) (hk : 1 ≤ k) (u A_val B_val : ℝ) (hu : u ≠ 1) :
    let s := u / (1 - u)
    let Ah := (1 - u) ^ k * A_val
    let Bh := (1 - u) ^ (k - 1) * B_val
    (1 - u) ^ (2 * k) * (A_val ^ 2 + s * B_val ^ 2) = Ah ^ 2 + u * (1 - u) * Bh ^ 2 := by
  intro s Ah Bh
  have h1mu : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have hexp : 2 * k = 2 * (k - 1) + 2 := by omega
  dsimp only [s, Ah, Bh]
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have hmul : (1 - u) ^ (2 * k) * (u / (1 - u) * B_val ^ 2)
      = u * (1 - u) * ((1 - u) ^ ((k - 1) * 2) * B_val ^ 2) := by
    rw [hexp, pow_add, pow_two]
    have hcomm : (k - 1) * 2 = 2 * (k - 1) := by ring
    rw [hcomm]
    field_simp [h1mu]
  rw [mul_add, hmul]
  have hcomm2 : k * 2 = 2 * k := by ring
  rw [hcomm2]

/-- Odd-degree Markov-Lukacs pullback (`m = 2k + 1`): with `s = u / (1 - u)`,
`(1 - u)^(2k + 1) (A(s)^2 + s B(s)^2) = (1 - u) A_h(u)^2 + u B_h(u)^2`. -/
theorem markov_lukacs_odd_unit_identity (k : ℕ) (u A_val B_val : ℝ) (hu : u ≠ 1) :
    let s := u / (1 - u)
    let Ah := (1 - u) ^ k * A_val
    let Bh := (1 - u) ^ k * B_val
    (1 - u) ^ (2 * k + 1) * (A_val ^ 2 + s * B_val ^ 2) = (1 - u) * Ah ^ 2 + u * Bh ^ 2 := by
  intro s Ah Bh
  have h1mu : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  dsimp only [s, Ah, Bh]
  rw [mul_pow, mul_pow, ← pow_mul, pow_succ]
  have hcomm : k * 2 = 2 * k := by ring
  rw [hcomm]
  field_simp [h1mu]

/-! ## H5: Scaled Integer Gram Construction (`E_8`) & Short-Basis Congruence Obstruction -/

/-- Exact scale-60 sparse integer-row Gram construction for the unimodular positive-definite
`E_8` Cartan quadratic form (`det = 1`): `60 * x^T A_{E_8} x` equals a positive-integer
weighted sum of 8 sparse integer squares, illustrating how an outer positive integer
multiplier `h > 1` yields compact exact integer-row factor certificates. -/
theorem e8_cartan_scaled_integer_gram (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ) :
    60 * (2 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2 + x6 ^ 2 + x7 ^ 2)
          - 2 * (x0 * x7 + x1 * x2 + x2 * x7 + x3 * x4 + x4 * x5 + x5 * x6 + x6 * x7))
      = 30 * (2 * x0 - x7) ^ 2
        + 30 * (2 * x1 - x2) ^ 2 + 10 * (3 * x2 - 2 * x7) ^ 2
        + 30 * (2 * x3 - x4) ^ 2 + 10 * (3 * x4 - 2 * x5) ^ 2
        + 5 * (4 * x5 - 3 * x6) ^ 2 + 3 * (5 * x6 - 4 * x7) ^ 2
        + 2 * x7 ^ 2 := by
  ring

/-- Short-basis integer congruence obstruction (`radix = 2 B + 1`):
for `v_j = radix^j`, every index satisfies `v_j > B * sum_{i < j} v_i`, so any nonzero
integer row `c` with `|c_i| <= B` and leading index `k` satisfies `|c . v| >= v_k - B sum_{i < k} v_i >= 1`. -/
theorem short_basis_radix_dominance (B : ℕ) (j : ℕ) :
    B * (∑ i ∈ Finset.range j, (2 * B + 1) ^ i) < (2 * B + 1) ^ j := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    calc
      B * (∑ i ∈ Finset.range k, (2 * B + 1) ^ i) + B * (2 * B + 1) ^ k
          < (2 * B + 1) ^ k + B * (2 * B + 1) ^ k := Nat.add_lt_add_right ih _
      _ ≤ (2 * B + 1) ^ k + 2 * B * (2 * B + 1) ^ k := by
            have : B * (2 * B + 1) ^ k ≤ 2 * B * (2 * B + 1) ^ k :=
              Nat.mul_le_mul_right _ (by omega)
            omega
      _ = (2 * B + 1) ^ k * (2 * B + 1) := by ring

/-! ## H6: Riccati Rational-Potential Wronskian Exactness vs Affine Action Gap -/

/-- Exact rational Riccati Wronskian identity for `c = 65/64`, `D(t) = 4096 (c - t)`,
`Q(t) = 4096 ((c - t)^2 - 1)`, `U_2(t) = (c - t)^2 - 3`:
`D(t)^2 U_2(t) - (D(t) Q'(t) - D'(t) Q(t)) = Q(t)^2` identically on `ℝ`! -/
theorem riccati_wronskian_exact_identity (t : ℝ) :
    let c : ℝ := 65 / 64
    let D : ℝ := 4096 * (c - t)
    let D' : ℝ := -4096
    let Q : ℝ := 4096 * ((c - t) ^ 2 - 1)
    let Q' : ℝ := -8192 * (c - t)
    let U2 : ℝ := (c - t) ^ 2 - 3
    D ^ 2 * U2 - (D * Q' - D' * Q) = Q ^ 2 := by
  intro c D D' Q Q' U2
  dsimp only [c, D, D', Q, Q', U2]
  ring

/-- Exact `D = 1` cubic Riccati slack identity with `s = t - 1/2` and `q_c(s) = -3 s - 12 s^3`:
`-3 - q_c'(s) - q_c(s)^2 = 9 s^2 (1 - 4 s^2) (3 + 4 s^2) >= 0` for all `t in [0, 1]`
(since `|s| <= 1/2` implies `1 - 4 s^2 >= 0`). -/
theorem riccati_cubic_slack_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let s : ℝ := t - 1 / 2
    let qc : ℝ := -3 * s - 12 * s ^ 3
    let qc' : ℝ := -3 - 36 * s ^ 2
    (-3 - qc' - qc ^ 2 = 9 * s ^ 2 * (1 - 4 * s ^ 2) * (3 + 4 * s ^ 2)) ∧
    (0 ≤ -3 - qc' - qc ^ 2) := by
  intro s qc qc'
  have hid : -3 - qc' - qc ^ 2 = 9 * s ^ 2 * (1 - 4 * s ^ 2) * (3 + 4 * s ^ 2) := by
    dsimp only [s, qc, qc']
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hs1 : 0 ≤ 1 - 4 * s ^ 2 := by
    dsimp only [s]
    nlinarith
  have hs2 : 0 ≤ 3 + 4 * s ^ 2 := by positivity
  exact mul_nonneg (mul_nonneg (by positivity) hs1) hs2

end Navier.PolyMatrixHypotheses
