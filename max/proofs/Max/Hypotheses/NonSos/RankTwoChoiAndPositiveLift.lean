import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Max.Hypotheses.NonSos.FatPointMultiplierObstructions

/-!
# Rank-2 Choi Multipliers (`r_min = 2`), Barycentric Local-Jet Trap, Degree-12 Positive Lift (`μ_pos(J) ≤ 12`), and Universal Degree-4 Positive Exclusion (`μ_pos(J) ≥ 6`)

Completely `Complex`-free, Laurent-free, `sorry`-free Lean 4 formalization over
arbitrary linearly ordered fields `K`:

1. **H2a Refuted (`r_min = 2` for Choi's quartic `C_4`):**
   - `c4_rank2_xy_three_squares`: exact 3-square integer identity
     `(x^2 + y^2) C_4 = (x(y^2 - w^2))^2 + (y(x^2 - w^2))^2 + (z(x^2 + y^2) - 2 x y w)^2`.
   - `c4_rank2_xw_four_squares`: exact 4-square integer identity
     `(x^2 + w^2) C_4 = (x w^2 - y z w)^2 + (y x^2 - x z w)^2 + (z x^2 - x y w)^2 + (x y z - w^3)^2`.
   - `c4_gram10_exact_identity` & `c4_symmetric_slice_block_det`: exact 10x10
     11-parameter Gram identity `2 B^T G(q, t) B = 2 q C_4` and exact symmetric-slice
     boundary `D ≤ 6 A` (`det K = (3 A + D)^2 (6 A - D) / 108`).
2. **H2b Local-Jet vs Global Trap (`h_*`):**
   - Exact rational barycentric quartic `h_*` on the 5 points `a_i = (i, i^2, i^3, 2 i^4)`:
     vanishes to order 2 with local quadratic jet
     `H_2(h_*(a_i + δ)) = δ_1^2 + δ_2^2 + δ_3^2 + 3 δ_4^2` strictly in the relative interior of
     the 2D symmetric slice `{A(x^2 + y^2 + z^2) + D w^2}` of `M_2(C_4)` at all 5 points,
     yet `h_*(-2, -4, -20, -224) = -11173280 < 0`.
3. **H2b Constructive Degree-12 Strictly Positive Multiplier (`μ_pos(J) ≤ 12`):**
   - Local 12-square + bilinear identities `(POS1)`: `Q C_4 = ∑ f_j^2`, `C_4 = ∑ f_j l_j`,
     `K = ∑ l_j^2`, `Q - K = (x^2 + y^2 + z^2)/2 + 2 w^2`.
   - 5-factor telescoping identity `(POS4)`-`(POS5)` and `(1 + v^2) R = 1 + (r(1 + v^2) - v)^2` `(POS6)`.
   - `positive_lift_deg12_sos`: `h = (1 + v^2) ∏ Q_i + 1` satisfies `h ≥ 1` everywhere
     and `h * J` is an explicit finite sum of squares over every linearly ordered field `K`.
4. **H2b Universal All-Degree `v`-Independence Obstruction & Degree-4 Positive Exclusion (`μ_pos(J) ≥ 6`):**
   - `jPoly7_no_v_independent_pos_multiplier`: NO polynomial `h(s, z, r)` independent of `v`
     with `h(1, a_0, 0) ≠ 0` (in particular no strictly positive `h`) of ANY degree can make
     `h * J` a sum of squares!
   - `jPoly7_deg4_no_pos_multiplier`: NO strictly positive degree-4 polynomial `h` on `K^7`
     satisfies `h * J ∈ Σ^2` (establishing `6 ≤ μ_pos(J) ≤ 12`).
   - `jPoly7_deg4_sos_multiplier_v_indep_and_sos`: ANY nonzero degree-4 `h` with `h * J ∈ Σ^2`
     is independent of `v` and is itself a sum of squares.
-/

namespace Max.Hypotheses.NonSos.RankTwoChoiAndPositiveLift

open MvPolynomial
open Max.Hypotheses.NonSos.FatPointMultiplierObstructions

private lemma mvPoly_eval_eq_finsupp_prod {σ R : Type*} [CommRing R]
    (x : σ → R) (p : MvPolynomial σ R) :
    eval x p = ∑ d ∈ p.support, coeff d p * d.prod (fun i n => x i ^ n) :=
  MvPolynomial.eval_eq x p

private lemma finsupp_prod_single_pow {σ R : Type*} [CommMonoid R]
    (x : σ → R) (i : σ) (k : ℕ) :
    (Finsupp.single i k).prod (fun j n => x j ^ n) = x i ^ k :=
  Finsupp.prod_single_index (pow_zero (x i))

/-- Over any linearly ordered field `K` (hence infinite), a multivariate polynomial
in `n` variables that evaluates to `0` at every point `x : Fin n → K` is identically `0`. -/
private lemma mvPoly_eq_zero_of_eval_zero
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∀ {n : ℕ} {f : MvPolynomial (Fin n) K}, (∀ x : Fin n → K, eval x f = 0) → f = 0
  | 0, f, h => by
      have h0 : f = C (eval Fin.elim0 f) := by
        ext e
        have he : e = 0 := by ext i; exact Fin.elim0 i
        subst he
        rw [coeff_C, if_pos rfl, MvPolynomial.eval_eq']
        by_cases hmem : (0 : Fin 0 →₀ ℕ) ∈ f.support
        · rw [Finset.sum_eq_single 0]
          · simp
          · intro b _ hb; exact absurd (by ext i; exact Fin.elim0 i) hb
          · intro hn; exact absurd hmem hn
        · rw [Finset.sum_eq_zero]
          · exact (MvPolynomial.notMem_support_iff.mp hmem)
          · intro b hb
            have hb0 : b = 0 := by ext i; exact Fin.elim0 i
            exact absurd (hb0 ▸ hb) hmem
      rw [h0, h Fin.elim0, map_zero]
  | n + 1, f, h => by
      let eqv := MvPolynomial.finSuccEquiv K n
      have heqv0 : eqv f = 0 := by
        apply Polynomial.ext
        intro k
        rw [Polynomial.coeff_zero]
        apply mvPoly_eq_zero_of_eval_zero (n := n)
        intro y
        let p : Polynomial K := (eqv f).map (eval y)
        have hp_eval : ∀ t : K, p.eval t = eval (Fin.cons t y) f := by
          intro t
          dsimp only [p]
          rw [← MvPolynomial.eval_eq_eval_mv_eval']
        have hp0 : p = 0 := by
          by_contra hne
          let S : Finset K := (Finset.range (p.natDegree + 1)).image (fun m : ℕ => (m : K))
          have hinj : Set.InjOn (fun m : ℕ => (m : K)) (Finset.range (p.natDegree + 1) : Set ℕ) :=
            fun a _ b _ hab => Nat.cast_injective hab
          have hcard : S.card = p.natDegree + 1 := by
            rw [Finset.card_image_of_injOn hinj, Finset.card_range]
          have hsub : S ⊆ p.roots.toFinset := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, hp_eval]
            exact h (Fin.cons (m : K) y)
          have hle := Finset.card_le_card hsub
          have hroot_le : p.roots.toFinset.card ≤ p.natDegree :=
            le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)
          omega
        have hc := congrArg (fun q => q.coeff k) hp0
        simpa [p] using hc
      exact eqv.injective (by simpa using heqv0)

/-- Functional extensionality for `MvPolynomial (Fin n) K` over any linearly ordered field `K`. -/
private lemma mvPoly_funext
    {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {f g : MvPolynomial (Fin n) K} (h : ∀ x : Fin n → K, eval x f = eval x g) : f = g :=
  sub_eq_zero.mp (mvPoly_eq_zero_of_eval_zero (fun x => by rw [map_sub, h x, sub_self]))

private lemma sos4_eval_nonneg
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (gs : List (MvPolynomial (Fin 4) K)) (z : Fin 4 → K) :
    0 ≤ eval z (sos4 gs) := by
  induction gs with
  | nil => simp [sos4]
  | cons g rest ih =>
      simp only [sos4, List.map_cons, List.sum_cons, map_add, map_pow] at ih ⊢
      exact add_nonneg (sq_nonneg _) ih

private lemma sos4_eval_zero_mem
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {gs : List (MvPolynomial (Fin 4) K)} {z : Fin 4 → K}
    (h0 : eval z (sos4 gs) = 0) : ∀ g ∈ gs, eval z g = 0 := by
  induction gs with
  | nil => intro _ hg; simp at hg
  | cons g rest ih =>
      have hstep : (eval z g) ^ 2 + eval z (sos4 rest) = 0 := by
        simpa only [sos4, List.map_cons, List.sum_cons, map_add, map_pow] using h0
      have hrest_nn := sos4_eval_nonneg rest z
      have hg0 : (eval z g) ^ 2 = 0 := by nlinarith [sq_nonneg (eval z g)]
      have hr0 : eval z (sos4 rest) = 0 := by linarith
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hr
      · exact sq_eq_zero_iff.mp hg0
      · exact ih hr0 u hr

/-! ## Section 1: Exact Rank-2 Choi Identities (`r_min = 2`) and 10x10 Gram Parameterization -/

/-- ** H2a Refutation (3-Square Integer Identity `(H2.1)`):**
Over every commutative ring `R`, the rank-2 PSD quadratic form `x^2 + y^2` multiplies
Choi's quartic `C_4` into an explicit sum of 3 integer squares. -/
theorem c4_rank2_xy_three_squares {R : Type*} [CommRing R] (x y z w : R) :
    (x ^ 2 + y ^ 2) * c4Eval x y z w =
      (x * (y ^ 2 - w ^ 2)) ^ 2 +
      (y * (x ^ 2 - w ^ 2)) ^ 2 +
      (z * (x ^ 2 + y ^ 2) - 2 * x * y * w) ^ 2 := by
  dsimp only [c4Eval]
  ring

/-- ** H2a Second Rank-2 Witness (4-Square Integer Identity `(H2.2)`):**
Over every commutative ring `R`, the rank-2 PSD quadratic form `x^2 + w^2` multiplies
Choi's quartic `C_4` into an explicit sum of 4 integer squares. -/
theorem c4_rank2_xw_four_squares {R : Type*} [CommRing R] (x y z w : R) :
    (x ^ 2 + w ^ 2) * c4Eval x y z w =
      (x * w ^ 2 - y * z * w) ^ 2 +
      (y * x ^ 2 - x * z * w) ^ 2 +
      (z * x ^ 2 - x * y * w) ^ 2 +
      (x * y * z - w ^ 3) ^ 2 := by
  dsimp only [c4Eval]
  ring

/-- **Exact Minimum Rank Theorem (`r_min = 2` over every linearly ordered field `K`):**
1. No rank-1 PSD quadratic form `c * ℓ^2` (`c > 0`, `ℓ ≠ 0`) multiplies `C_4` into SOS.
2. The rank-2 PSD quadratic form `x^2 + y^2` multiplies `C_4` into a 3-term integer SOS. -/
theorem c4_exact_min_rank_two {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (∀ (c : K) (c0 c1 c2 c3 : K), 0 < c → (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0) →
      ∀ fs : List (MvPolynomial (Fin 4) K),
        sos4 fs ≠ MvPolynomial.C c *
          (MvPolynomial.C c0 * X 0 + MvPolynomial.C c1 * X 1 +
           MvPolynomial.C c2 * X 2 + MvPolynomial.C c3 * X 3) ^ 2 * c4Poly K) ∧
    (∃ fs : List (MvPolynomial (Fin 4) K),
      sos4 fs = (X 0 ^ 2 + X 1 ^ 2) * c4Poly K) := by
  refine ⟨fun c c0 c1 c2 c3 hc hne fs => ?_, ?_⟩
  · let a : Fin 4 → K := ![c0, c1, c2, c3]
    have ha : ∃ i : Fin 4, a i ≠ 0 := by
      rcases hne with h0 | h1 | h2 | h3
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
    have hnot := rank1_quad_mul_c4_not_sos hc a ha fs
    have hell : (∑ i : Fin 4, MvPolynomial.C (a i) * X i) =
        MvPolynomial.C c0 * X 0 + MvPolynomial.C c1 * X 1 +
        MvPolynomial.C c2 * X 2 + MvPolynomial.C c3 * X 3 := by
      simp [a, Fin.sum_univ_four, add_assoc]
    simpa only [hell] using hnot
  let x : MvPolynomial (Fin 4) K := X 0
  let y : MvPolynomial (Fin 4) K := X 1
  let z : MvPolynomial (Fin 4) K := X 2
  let w : MvPolynomial (Fin 4) K := X 3
  refine ⟨[x * (y ^ 2 - w ^ 2), y * (x ^ 2 - w ^ 2), z * (x ^ 2 + y ^ 2) - 2 * x * y * w], ?_⟩
  simp only [sos4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h := c4_rank2_xy_three_squares x y z w
  simp only [c4Eval, c4Poly, x, y, z, w] at h ⊢
  rw [← add_assoc]
  exact h.symm

/-- **Exact 10x10 11-Parameter Gram Identity `(H2.5)` (Integer-Cleared by 2):**
Over every commutative ring `R`, the symmetric 10x10 affine matrix `2 * G(q, t)`
with 10 quadratic coefficients `(a..j)` and 11 free parameters `(t1..t11)` satisfies
`B^T (2 G(q, t)) B = 2 q(x, y, z, w) C_4(x, y, z, w)` identically. -/
theorem c4_gram10_exact_identity {R : Type*} [CommRing R]
    (x y z w : R)
    (a b c d e f g h i j : R)
    (t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 : R) :
    let b0 := x * y ^ 2 - y * z * w
    let b1 := x * z ^ 2 - y * z * w
    let b2 := x * w ^ 2 - y * z * w
    let b3 := y * x ^ 2 - x * z * w
    let b4 := y * z ^ 2 - x * z * w
    let b5 := y * w ^ 2 - x * z * w
    let b6 := z * x ^ 2 - x * y * w
    let b7 := z * y ^ 2 - x * y * w
    let b8 := z * w ^ 2 - x * y * w
    let b9 := x * y * z - w ^ 3
    let k2 := a + b + c - d -- 2 * k
    let q := a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + d * w ^ 2 +
      2 * (e * x * y + f * x * z + g * x * w + h * y * z + i * y * w + j * z * w)
    -- Upper-triangular expansion of `B^T (2 G) B = ∑_u (2 G_uu) b_u^2 + 2 ∑_{u < v} (2 G_uv) b_u b_v`:
    (2 * b) * b0 ^ 2 + (2 * c) * b1 ^ 2 + (2 * a) * b2 ^ 2 +
    (2 * a) * b3 ^ 2 + (2 * c) * b4 ^ 2 + (2 * b) * b5 ^ 2 +
    (2 * a) * b6 ^ 2 + (2 * b) * b7 ^ 2 + (2 * c) * b8 ^ 2 + (2 * d) * b9 ^ 2 +
    2 * (
      -- row 0
      (2 * t1 + 2 * t8 + k2) * b0 * b1 + (-2 * t1 - 2 * t7 - 2 * t8 - 2 * t10 - k2) * b0 * b2 +
      (2 * e) * b0 * b3 + (-2 * t11 + 2 * e) * b0 * b4 +
      (-2 * t2 + 2 * f) * b0 * b6 + (2 * t2 - 2 * f - 2 * i) * b0 * b8 + (-2 * t5 - 2 * t6) * b0 * b9 +
      -- row 1
      (-2 * t3 + 2 * t7 - k2) * b1 * b2 + (-2 * t9 + 2 * e) * b1 * b3 +
      (2 * t9 - 2 * e - 2 * j) * b1 * b5 + (2 * f) * b1 * b6 + (-2 * t4 + 2 * f) * b1 * b7 +
      (2 * t5 + 2 * g + 2 * h) * b1 * b9 +
      -- row 2
      (2 * t11 - 2 * e - 2 * j) * b2 * b4 + (-2 * t9 - 2 * t11 + 2 * e + 2 * j) * b2 * b5 +
      (2 * t4 - 2 * f - 2 * i) * b2 * b7 + (-2 * t2 - 2 * t4 + 2 * f + 2 * i) * b2 * b8 +
      (-2 * g) * b2 * b9 +
      -- row 3
      (-2 * t1 - 2 * t7 - 2 * t8) * b3 * b4 + (2 * t1) * b3 * b5 +
      (2 * t5 + 2 * t6 + 2 * h) * b3 * b7 + (-2 * t5 - 2 * t6 - 2 * g - 2 * h) * b3 * b8 +
      (2 * t2) * b3 * b9 +
      -- row 4
      (2 * t3) * b4 * b5 + (-2 * t5 - 2 * g) * b4 * b6 + (2 * h) * b4 * b7 + (2 * t4) * b4 * b9 +
      -- row 5
      (2 * t5) * b5 * b6 + (2 * t6) * b5 * b8 + (-2 * i) * b5 * b9 +
      -- row 6
      (2 * t7) * b6 * b7 + (2 * t8) * b6 * b8 + (2 * t9) * b6 * b9 +
      -- row 7
      (2 * t10) * b7 * b8 + (2 * t11) * b7 * b9 +
      -- row 8
      (-2 * j) * b8 * b9
    ) = 2 * q * c4Eval x y z w := by
  dsimp only [c4Eval]
  ring

/-- **Symmetric-Slice 3x3 Block Congruence Identity:**
The 3x3 block `6 K = [[6 A, 3 A - D, D - 3 A], [3 A - D, 6 A, D - 3 A], [D - 3 A, D - 3 A, 6 A]]`
satisfies the exact integer congruence
`3 * (6 v^T K v) = (3 A + D) ((v_0 - v_1)^2 + (v_0 + v_2)^2 + (v_1 + v_2)^2) + 2 (6 A - D) (v_0 + v_1 - v_2)^2`. -/
theorem c4_symmetric_slice_block_identity {R : Type*} [CommRing R] (A D v0 v1 v2 : R) :
    let u6 := 3 * A - D -- 6 * u
    let quad6 := 6 * A * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) + 2 * u6 * (v0 * v1 - v0 * v2 - v1 * v2)
    3 * quad6 =
      (3 * A + D) * ((v0 - v1) ^ 2 + (v0 + v2) ^ 2 + (v1 + v2) ^ 2) +
      2 * (6 * A - D) * (v0 + v1 - v2) ^ 2 := by
  dsimp only
  ring

/-- **Symmetric-Slice 3x3 Block Determinant:**
`det(6 K) = 2 * (3 A + D)^2 * (6 A - D)` over every `CommRing R`. -/
theorem c4_symmetric_slice_block_det {R : Type*} [CommRing R] (A D : R) :
    Matrix.det ![![6 * A, 3 * A - D, D - 3 * A],
                 ![3 * A - D, 6 * A, D - 3 * A],
                 ![D - 3 * A, D - 3 * A, 6 * A]] =
      2 * (3 * A + D) ^ 2 * (6 * A - D) := by
  simp [Matrix.det_fin_three]
  ring

/-- **Symmetric-Slice 13-Square Master Identity (Integer-Cleared by 18):**
Over every `CommRing R`, `18 (A (x^2 + y^2 + z^2) + D w^2) C_4` equals an explicit
combination of 13 cubic squares weighted by `(3 A + D)`, `2 (6 A - D)`, and `18 D`. -/
theorem c4_symmetric_slice_13_squares_identity {R : Type*} [CommRing R] (A D x y z w : R) :
    let b0 := x * y ^ 2 - y * z * w
    let b1 := x * z ^ 2 - y * z * w
    let b2 := x * w ^ 2 - y * z * w
    let b3 := y * x ^ 2 - x * z * w
    let b4 := y * z ^ 2 - x * z * w
    let b5 := y * w ^ 2 - x * z * w
    let b6 := z * x ^ 2 - x * y * w
    let b7 := z * y ^ 2 - x * y * w
    let b8 := z * w ^ 2 - x * y * w
    let b9 := x * y * z - w ^ 3
    18 * (A * (x ^ 2 + y ^ 2 + z ^ 2) + D * w ^ 2) * c4Eval x y z w =
      (3 * A + D) * (
        (b0 - b1) ^ 2 + (b0 + b2) ^ 2 + (b1 + b2) ^ 2 +
        (b3 - b4) ^ 2 + (b3 + b5) ^ 2 + (b4 + b5) ^ 2 +
        (b6 - b7) ^ 2 + (b6 + b8) ^ 2 + (b7 + b8) ^ 2) +
      2 * (6 * A - D) * ((b0 + b1 - b2) ^ 2 + (b3 + b4 - b5) ^ 2 + (b6 + b7 - b8) ^ 2) +
      18 * D * b9 ^ 2 := by
  dsimp only [c4Eval]
  ring

private lemma mvPoly_sum_homogeneousComponent_of_totalDegree_le
    {σ R : Type*} [CommRing R] {f : MvPolynomial σ R} {n : ℕ} (hn : f.totalDegree ≤ n) :
    ∑ k ∈ Finset.range (n + 1), MvPolynomial.homogeneousComponent k f = f := by
  ext e
  rw [coeff_sum]
  by_cases he : e ∈ f.support
  · have hdeg : e.degree ≤ n :=
      le_trans (Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ m => m) he) hn
    rw [Finset.sum_eq_single e.degree]
    · rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl]
    · intro k _ hne; rw [MvPolynomial.coeff_homogeneousComponent, if_neg hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · have hc0 : coeff e f = 0 := MvPolynomial.notMem_support_iff.mp he
    rw [hc0]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs <;> simp [hc0]

private lemma mvPoly_mem_support_homogeneousComponent
    {σ R : Type*} [CommRing R] {f : MvPolynomial σ R} {k : ℕ} {e : σ →₀ ℕ}
    (he : e ∈ (MvPolynomial.homogeneousComponent k f).support) :
    e.degree = k := by
  have hne := mem_support_iff.mp he
  rw [MvPolynomial.coeff_homogeneousComponent] at hne
  by_contra hdk
  exact hne (if_neg hdk)

private lemma mvPoly_exists_degree_eq_totalDegree
    {σ R : Type*} [CommRing R] {f : MvPolynomial σ R} (hf : f ≠ 0) :
    ∃ e ∈ f.support, e.degree = f.totalDegree := by
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup f.support hne (fun s : σ →₀ ℕ => s.sum fun _ m => m)
  exact ⟨e, he, hmax.symm⟩

private lemma mvPoly4_deg3_homog_of_sos_deg6
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (fs : List (MvPolynomial (Fin 4) K)) (P : MvPolynomial (Fin 4) K)
    (hP6 : ∀ e ∈ P.support, e.degree = 6)
    (heq : sos4 fs = P) :
    ∀ f ∈ fs, ∀ e ∈ f.support, e.degree = 3 := by
  have hscale : ∀ (f : MvPolynomial (Fin 4) K) (d : ℕ) (x : Fin 4 → K),
      (∀ e ∈ f.support, e.degree = d) →
      ∀ t : K, eval (fun i => t * x i) f = t ^ d * eval x f := by
    intro f d x hfd t
    rw [mvPoly_eval_eq_finsupp_prod, mvPoly_eval_eq_finsupp_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hmul : e.prod (fun i n => (t * x i) ^ n) =
        t ^ e.degree * e.prod (fun i n => x i ^ n) := by
      simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finsupp.degree_apply]
    rw [hmul, hfd e he]; ring
  have hdeg_le3 : ∀ f ∈ fs, ∀ e ∈ f.support, e.degree ≤ 3 := by
    by_contra hnot
    push Not at hnot
    let M : ℕ := fs.foldl (fun acc f => max acc f.totalDegree) 0
    have hM_ge : ∀ f ∈ fs, f.totalDegree ≤ M := by
      have aux : ∀ (ls : List (MvPolynomial (Fin 4) K)) (init : ℕ),
          init ≤ ls.foldl (fun acc f => max acc f.totalDegree) init ∧
          ∀ f ∈ ls, f.totalDegree ≤ ls.foldl (fun acc f => max acc f.totalDegree) init := by
        intro ls
        induction ls with
        | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
        | cons g rest ih =>
            intro init
            have ⟨h1, h2⟩ := ih (max init g.totalDegree)
            refine ⟨le_trans (le_max_left _ _) h1, fun f hf => ?_⟩
            rcases List.mem_cons.mp hf with rfl | hr
            · exact le_trans (le_max_right _ _) h1
            · exact h2 f hr
      exact (aux fs 0).2
    have hM_gt3 : 3 < M := by
      rcases hnot with ⟨f, hf, e, he, hgt⟩
      have hle : e.degree ≤ f.totalDegree := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ n => n) he
      have hfM := hM_ge f hf
      omega
    have htop_zero : ∀ f ∈ fs, MvPolynomial.homogeneousComponent M f = 0 := by
      intro f hf
      apply mvPoly_eq_zero_of_eval_zero
      intro x
      let polyF : MvPolynomial (Fin 4) K → Polynomial K := fun g =>
        ∑ k ∈ Finset.range (M + 1),
          Polynomial.C (eval x (MvPolynomial.homogeneousComponent k g)) * Polynomial.X ^ k
      have heval_polyF : ∀ g ∈ fs, ∀ t : K, (polyF g).eval t = eval (fun i => t * x i) g := by
        intro g hg t
        have hsum_g := mvPoly_sum_homogeneousComponent_of_totalDegree_le (hM_ge g hg)
        conv_rhs => rw [← hsum_g]
        rw [map_sum]
        simp only [polyF, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hscale _ k x (fun e he => mvPoly_mem_support_homogeneousComponent he)]
        ring
      let lhsP : Polynomial K := (fs.map (fun g => polyF g ^ 2)).sum
      let rhsP : Polynomial K := Polynomial.C (eval x P) * Polynomial.X ^ 6
      have hlhs_eq_rhs : lhsP = rhsP := by
        have hdiff_eval : ∀ t : K, (lhsP - rhsP).eval t = 0 := by
          intro t
          rw [Polynomial.eval_sub]
          have hl : lhsP.eval t = eval (fun i => t * x i) (sos4 fs) := by
            have aux : ∀ ls : List (MvPolynomial (Fin 4) K),
                (∀ g ∈ ls, (polyF g).eval t = eval (fun i => t * x i) g) →
                (ls.map (fun g => polyF g ^ 2)).sum.eval t = eval (fun i => t * x i) (sos4 ls) := by
              intro ls
              induction ls with
              | nil => intro _; simp [sos4]
              | cons g rest ih =>
                  intro hls
                  simp only [sos4, List.map_cons, List.sum_cons, Polynomial.eval_add,
                    Polynomial.eval_pow, map_add, map_pow]
                  rw [hls g (by simp), ih (fun u hu => hls u (List.mem_cons_of_mem g hu))]
                  rfl
            exact aux fs (fun g hg => heval_polyF g hg t)
          have hr : rhsP.eval t = eval (fun i => t * x i) P := by
            simp only [rhsP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_X]
            rw [hscale P 6 x hP6 t]; ring
          rw [hl, hr, heq, sub_self]
        by_contra hne
        have hne' : lhsP - rhsP ≠ 0 := sub_ne_zero.mpr hne
        let S : Finset K := (Finset.range ((lhsP - rhsP).natDegree + 1)).image (fun m : ℕ => (m : K))
        have hcard : S.card = (lhsP - rhsP).natDegree + 1 := by
          rw [Finset.card_image_of_injOn (fun a _ b _ hab => Nat.cast_injective hab), Finset.card_range]
        have hsub : S ⊆ (lhsP - rhsP).roots.toFinset := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne', Polynomial.IsRoot.def]
          exact hdiff_eval (m : K)
        have hle := le_trans (Finset.card_le_card hsub)
          (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _))
        omega
      have hc2M := congrArg (fun q => q.coeff (2 * M)) hlhs_eq_rhs
      have hr2M : rhsP.coeff (2 * M) = 0 := by
        simp only [rhsP, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [if_neg (by omega), mul_zero]
      have hl2M : lhsP.coeff (2 * M) =
          (fs.map (fun g => (eval x (MvPolynomial.homogeneousComponent M g)) ^ 2)).sum := by
        have hcoeff_polyF : ∀ g k, (polyF g).coeff k =
            if k ≤ M then eval x (MvPolynomial.homogeneousComponent k g) else 0 := by
          intro g k
          simp only [polyF, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow]
          by_cases hk : k ≤ M
          · rw [if_pos hk, Finset.sum_eq_single k]
            · simp
            · intro j _ hne; rw [if_neg hne.symm, mul_zero]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · rw [if_neg hk]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjM := Finset.mem_range.mp hj
            rw [if_neg (by omega), mul_zero]
        have hsq2M : ∀ g, (polyF g ^ 2).coeff (2 * M) =
            (eval x (MvPolynomial.homogeneousComponent M g)) ^ 2 := by
          intro g
          rw [sq, Polynomial.coeff_mul, Finset.sum_eq_single (M, M)]
          · rw [hcoeff_polyF g M, if_pos le_rfl, sq]
          · intro pq hpq hne
            have hsum := Finset.mem_antidiagonal.mp hpq
            by_cases hp : pq.1 ≤ M
            · have hq : ¬ pq.2 ≤ M := by
                intro hq
                exact hne (Prod.ext (by omega) (by omega))
              rw [hcoeff_polyF g pq.2, if_neg hq, mul_zero]
            · rw [hcoeff_polyF g pq.1, if_neg hp, zero_mul]
          · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
        have aux : ∀ ls : List (MvPolynomial (Fin 4) K),
            (ls.map (fun g => polyF g ^ 2)).sum.coeff (2 * M) =
              (ls.map (fun g => (eval x (MvPolynomial.homogeneousComponent M g)) ^ 2)).sum := by
          intro ls
          induction ls with
          | nil => simp
          | cons g rest ih =>
              simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, hsq2M, ih]
        exact aux fs
      rw [hl2M, hr2M] at hc2M
      have hsq0 : ∀ ls : List (MvPolynomial (Fin 4) K),
          (ls.map (fun g => (eval x (MvPolynomial.homogeneousComponent M g)) ^ 2)).sum = 0 →
          ∀ g ∈ ls, eval x (MvPolynomial.homogeneousComponent M g) = 0 := by
        intro ls
        induction ls with
        | nil => intro _ _ h; simp at h
        | cons g rest ih =>
            intro hsum u hu
            simp only [List.map_cons, List.sum_cons] at hsum
            have hrest_nn : 0 ≤ (rest.map (fun g => (eval x (MvPolynomial.homogeneousComponent M g)) ^ 2)).sum := by
              clear hsum ih hu
              induction rest with
              | nil => simp
              | cons a r ihr =>
                  simp only [List.map_cons, List.sum_cons]
                  exact add_nonneg (sq_nonneg _) ihr
            have hg0 : (eval x (MvPolynomial.homogeneousComponent M g)) ^ 2 = 0 := by
              nlinarith [sq_nonneg (eval x (MvPolynomial.homogeneousComponent M g))]
            have hr0 : (rest.map (fun g => (eval x (MvPolynomial.homogeneousComponent M g)) ^ 2)).sum = 0 := by
              linarith
            rcases List.mem_cons.mp hu with rfl | hr
            · exact sq_eq_zero_iff.mp hg0
            · exact ih hr0 u hr
      exact hsq0 fs hc2M f hf
    have hex_M : ∃ f ∈ fs, f.totalDegree = M := by
      have aux : ∀ (ls : List (MvPolynomial (Fin 4) K)) (init : ℕ),
          ls.foldl (fun acc f => max acc f.totalDegree) init = init ∨
          ∃ f ∈ ls, f.totalDegree = ls.foldl (fun acc f => max acc f.totalDegree) init := by
        intro ls
        induction ls with
        | nil => intro init; exact Or.inl rfl
        | cons g rest ih =>
            intro init
            rcases ih (max init g.totalDegree) with hinit | ⟨f, hf, hfeq⟩
            · by_cases hle : init ≤ g.totalDegree
              · right; refine ⟨g, by simp, ?_⟩
                rw [List.foldl_cons, hinit, max_eq_right hle]
              · left; rw [List.foldl_cons, hinit, max_eq_left (le_of_not_ge hle)]
            · right; exact ⟨f, List.mem_cons_of_mem g hf, hfeq⟩
      rcases aux fs 0 with h0 | hex
      · omega
      · exact hex
    rcases hex_M with ⟨f, hf, htd⟩
    have hf_ne : f ≠ 0 := by
      intro h0; subst h0; simp at htd; omega
    obtain ⟨e, he, hed⟩ := mvPoly_exists_degree_eq_totalDegree hf_ne
    have hcoeff_ne : coeff e (MvPolynomial.homogeneousComponent M f) ≠ 0 := by
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos (hed.trans htd)]
      exact mem_support_iff.mp he
    rw [htop_zero f hf, coeff_zero] at hcoeff_ne
    exact hcoeff_ne rfl
  have hdeg_ge3 : ∀ k < 3, ∀ f ∈ fs, MvPolynomial.homogeneousComponent k f = 0 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro f hf
        apply mvPoly_eq_zero_of_eval_zero
        intro x
        let polyF : MvPolynomial (Fin 4) K → Polynomial K := fun g =>
          ∑ j ∈ Finset.range 4,
            Polynomial.C (eval x (MvPolynomial.homogeneousComponent j g)) * Polynomial.X ^ j
        have heval_polyF : ∀ g ∈ fs, ∀ t : K, (polyF g).eval t = eval (fun i => t * x i) g := by
          intro g hg t
          have htd : g.totalDegree ≤ 3 :=
            Finset.sup_le fun e he => hdeg_le3 g hg e he
          have hsum_g := mvPoly_sum_homogeneousComponent_of_totalDegree_le htd
          conv_rhs => rw [← hsum_g]
          rw [map_sum]
          simp only [polyF, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hscale _ j x (fun e he => mvPoly_mem_support_homogeneousComponent he)]
          ring
        let lhsP : Polynomial K := (fs.map (fun g => polyF g ^ 2)).sum
        let rhsP : Polynomial K := Polynomial.C (eval x P) * Polynomial.X ^ 6
        have hlhs_eq_rhs : lhsP = rhsP := by
          have hdiff_eval : ∀ t : K, (lhsP - rhsP).eval t = 0 := by
            intro t
            rw [Polynomial.eval_sub]
            have hl : lhsP.eval t = eval (fun i => t * x i) (sos4 fs) := by
              have aux : ∀ ls : List (MvPolynomial (Fin 4) K),
                  (∀ g ∈ ls, (polyF g).eval t = eval (fun i => t * x i) g) →
                  (ls.map (fun g => polyF g ^ 2)).sum.eval t = eval (fun i => t * x i) (sos4 ls) := by
                intro ls
                induction ls with
                | nil => intro _; simp [sos4]
                | cons g rest ihr =>
                    intro hls
                    simp only [sos4, List.map_cons, List.sum_cons, Polynomial.eval_add,
                      Polynomial.eval_pow, map_add, map_pow]
                    rw [hls g (by simp), ihr (fun u hu => hls u (List.mem_cons_of_mem g hu))]
                    rfl
              exact aux fs (fun g hg => heval_polyF g hg t)
            have hr : rhsP.eval t = eval (fun i => t * x i) P := by
              simp only [rhsP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
                Polynomial.eval_X]
              rw [hscale P 6 x hP6 t]; ring
            rw [hl, hr, heq, sub_self]
          by_contra hne
          have hne' : lhsP - rhsP ≠ 0 := sub_ne_zero.mpr hne
          let S : Finset K := (Finset.range ((lhsP - rhsP).natDegree + 1)).image (fun m : ℕ => (m : K))
          have hcard : S.card = (lhsP - rhsP).natDegree + 1 := by
            rw [Finset.card_image_of_injOn (fun a _ b _ hab => Nat.cast_injective hab), Finset.card_range]
          have hsub : S ⊆ (lhsP - rhsP).roots.toFinset := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hne', Polynomial.IsRoot.def]
            exact hdiff_eval (m : K)
          have hle := le_trans (Finset.card_le_card hsub)
            (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _))
          omega
        have hc2k := congrArg (fun q => q.coeff (2 * k)) hlhs_eq_rhs
        have hr2k : rhsP.coeff (2 * k) = 0 := by
          simp only [rhsP, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          rw [if_neg (by omega), mul_zero]
        have hcoeff_polyF : ∀ g j, (polyF g).coeff j =
            if j ≤ 3 then eval x (MvPolynomial.homogeneousComponent j g) else 0 := by
          intro g j
          simp only [polyF, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow]
          by_cases hj : j ≤ 3
          · rw [if_pos hj, Finset.sum_eq_single j]
            · simp
            · intro i _ hne; rw [if_neg hne.symm, mul_zero]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · rw [if_neg hj]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hi3 := Finset.mem_range.mp hi
            rw [if_neg (by omega), mul_zero]
        have hsq2k : ∀ g ∈ fs, (polyF g ^ 2).coeff (2 * k) =
            (eval x (MvPolynomial.homogeneousComponent k g)) ^ 2 := by
          intro g hg
          rw [sq, Polynomial.coeff_mul, Finset.sum_eq_single (k, k)]
          · rw [hcoeff_polyF g k, if_pos (by omega), sq]
          · intro pq hpq hne
            have hsum := Finset.mem_antidiagonal.mp hpq
            by_cases hp : pq.1 < k
            · rw [hcoeff_polyF g pq.1, if_pos (by omega), ih pq.1 hp (by omega) g hg, map_zero, zero_mul]
            · have hq : pq.2 < k := by
                by_contra hge
                exact hne (Prod.ext (by omega) (by omega))
              rw [hcoeff_polyF g pq.2, if_pos (by omega), ih pq.2 hq (by omega) g hg, map_zero, mul_zero]
          · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
        have hl2k : lhsP.coeff (2 * k) =
            (fs.map (fun g => (eval x (MvPolynomial.homogeneousComponent k g)) ^ 2)).sum := by
          have aux : ∀ ls : List (MvPolynomial (Fin 4) K),
              (∀ g ∈ ls, (polyF g ^ 2).coeff (2 * k) =
                (eval x (MvPolynomial.homogeneousComponent k g)) ^ 2) →
              (ls.map (fun g => polyF g ^ 2)).sum.coeff (2 * k) =
                (ls.map (fun g => (eval x (MvPolynomial.homogeneousComponent k g)) ^ 2)).sum := by
            intro ls
            induction ls with
            | nil => intro _; simp
            | cons g rest ihr =>
                intro hls
                simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add,
                  hls g (by simp), ihr (fun u hu => hls u (List.mem_cons_of_mem g hu))]
          exact aux fs hsq2k
        rw [hl2k, hr2k] at hc2k
        have hsq0 : ∀ ls : List (MvPolynomial (Fin 4) K),
            (ls.map (fun g => (eval x (MvPolynomial.homogeneousComponent k g)) ^ 2)).sum = 0 →
            ∀ g ∈ ls, eval x (MvPolynomial.homogeneousComponent k g) = 0 := by
          intro ls
          induction ls with
          | nil => intro _ _ h; simp at h
          | cons g rest ihr =>
              intro hsum u hu
              simp only [List.map_cons, List.sum_cons] at hsum
              have hrest_nn : 0 ≤ (rest.map (fun g => (eval x (MvPolynomial.homogeneousComponent k g)) ^ 2)).sum := by
                clear hsum ihr hu
                induction rest with
                | nil => simp
                | cons a r ihrr =>
                    simp only [List.map_cons, List.sum_cons]
                    exact add_nonneg (sq_nonneg _) ihrr
              have hg0 : (eval x (MvPolynomial.homogeneousComponent k g)) ^ 2 = 0 := by
                nlinarith [sq_nonneg (eval x (MvPolynomial.homogeneousComponent k g))]
              have hr0 : (rest.map (fun g => (eval x (MvPolynomial.homogeneousComponent k g)) ^ 2)).sum = 0 := by
                linarith
              rcases List.mem_cons.mp hu with rfl | hr
              · exact sq_eq_zero_iff.mp hg0
              · exact ihr hr0 u hr
        exact hsq0 fs hc2k f hf
  intro f hf e he
  have hle3 := hdeg_le3 f hf e he
  by_contra hne3
  have hlt3 : e.degree < 3 := by omega
  have hc := congrArg (coeff e) (hdeg_ge3 e.degree hlt3 f hf)
  rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl, coeff_zero] at hc
  exact (mem_support_iff.mp he) hc

set_option maxHeartbeats 800000 in
/-- **Universal Linear Bound on Symmetric Choi Multipliers (`0 ≤ A ∧ 0 ≤ D ∧ D ≤ 6 A`):**
Over every linearly ordered field `K`, if `(A (x^2 + y^2 + z^2) + D w^2) * C_4` is a sum of
squares `sos4 fs`, then `0 ≤ A`, `0 ≤ D`, and `D ≤ 6 * A`. -/
theorem c4_symmetric_slice_sos_implies_bounds
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A D : K) (fs : List (MvPolynomial (Fin 4) K))
    (heq : sos4 fs = (C A * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) + C D * X 3 ^ 2) * c4Poly K) :
    0 ≤ A ∧ 0 ≤ D ∧ D ≤ 6 * A := by
  let P : MvPolynomial (Fin 4) K :=
    (C A * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) + C D * X 3 ^ 2) * c4Poly K
  have hA_nn : 0 ≤ A := by
    have hnn := sos4_eval_nonneg fs ![1, 1, 0, 0]
    rw [heq] at hnn
    simp [c4Poly] at hnn
    linarith
  have hD_nn : 0 ≤ D := by
    have hnn := sos4_eval_nonneg fs ![0, 0, 0, 1]
    rw [heq] at hnn
    simp [c4Poly] at hnn
    exact hnn
  let m3 : ℕ → ℕ → ℕ → ℕ → (Fin 4 →₀ ℕ) := fun a b c d =>
    Finsupp.equivFunOnFinite.symm ![a, b, c, d]
  have hm3_apply : ∀ a b c d : ℕ,
      m3 a b c d 0 = a ∧ m3 a b c d 1 = b ∧ m3 a b c d 2 = c ∧ m3 a b c d 3 = d := by
    intro a b c d; exact ⟨rfl, rfl, rfl, rfl⟩
  have hm3_eval : ∀ (a b c d : ℕ) (x : Fin 4 → K),
      (m3 a b c d).prod (fun i n => x i ^ n) = x 0 ^ a * x 1 ^ b * x 2 ^ c * x 3 ^ d := by
    intro a b c d x
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [m3, Fin.prod_univ_four, mul_assoc]
  -- Degree-3 homogeneity of every `f ∈ fs`.
  have hP_exp : P =
      C A * monomial (m3 4 2 0 0) 1 + C A * monomial (m3 2 4 0 0) 1 +
      C A * monomial (m3 4 0 2 0) 1 + C A * monomial (m3 2 0 4 0) 1 +
      C A * monomial (m3 0 4 2 0) 1 + C A * monomial (m3 0 2 4 0) 1 +
      C A * monomial (m3 2 0 0 4) 1 + C A * monomial (m3 0 2 0 4) 1 +
      C A * monomial (m3 0 0 2 4) 1 + C (3 * A) * monomial (m3 2 2 2 0) 1 +
      C D * monomial (m3 2 2 0 2) 1 + C D * monomial (m3 2 0 2 2) 1 +
      C D * monomial (m3 0 2 2 2) 1 + C D * monomial (m3 0 0 0 6) 1 -
      C (4 * A) * monomial (m3 3 1 1 1) 1 - C (4 * A) * monomial (m3 1 3 1 1) 1 -
      C (4 * A) * monomial (m3 1 1 3 1) 1 - C (4 * D) * monomial (m3 1 1 1 3) 1 := by
    apply mvPoly_funext
    intro x
    simp only [P, c4Poly, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_C, eval_X,
      eval_monomial, hm3_eval]
    ring
  have hm3_deg : ∀ a b c d : ℕ, (m3 a b c d).degree = a + b + c + d := by
    intro a b c d
    rw [Finsupp.degree_apply,
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
      Fin.sum_univ_four]
    simp only [(hm3_apply a b c d).1, (hm3_apply a b c d).2.1, (hm3_apply a b c d).2.2.1,
      (hm3_apply a b c d).2.2.2]
  have hP6 : ∀ e ∈ P.support, e.degree = 6 := by
    intro e he
    have hne := mem_support_iff.mp he
    rw [hP_exp] at hne
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_monomial] at hne
    by_contra hne6
    have hzero : ∀ a b c d : ℕ, a + b + c + d = 6 → m3 a b c d ≠ e := by
      intro a b c d h6 heq_e
      apply hne6
      rw [← heq_e, hm3_deg, h6]
    simp [hzero 4 2 0 0 (by decide), hzero 2 4 0 0 (by decide), hzero 4 0 2 0 (by decide),
      hzero 2 0 4 0 (by decide), hzero 0 4 2 0 (by decide), hzero 0 2 4 0 (by decide),
      hzero 2 0 0 4 (by decide), hzero 0 2 0 4 (by decide), hzero 0 0 2 4 (by decide),
      hzero 2 2 2 0 (by decide), hzero 2 2 0 2 (by decide), hzero 2 0 2 2 (by decide),
      hzero 0 2 2 2 (by decide), hzero 0 0 0 6 (by decide), hzero 3 1 1 1 (by decide),
      hzero 1 3 1 1 (by decide), hzero 1 1 3 1 (by decide), hzero 1 1 1 3 (by decide)] at hne
  have hdeg3 : ∀ f ∈ fs, ∀ e ∈ f.support, e.degree = 3 :=
    mvPoly4_deg3_homog_of_sos_deg6 fs P hP6 heq
  -- Explicit 20-monomial expansion of any degree-3 homogeneous `f ∈ fs`.
  have hf_exp : ∀ f ∈ fs,
      f = C (coeff (m3 3 0 0 0) f) * X 0 ^ 3 + C (coeff (m3 0 3 0 0) f) * X 1 ^ 3 +
          C (coeff (m3 0 0 3 0) f) * X 2 ^ 3 + C (coeff (m3 0 0 0 3) f) * X 3 ^ 3 +
          C (coeff (m3 2 1 0 0) f) * X 0 ^ 2 * X 1 + C (coeff (m3 1 2 0 0) f) * X 0 * X 1 ^ 2 +
          C (coeff (m3 2 0 1 0) f) * X 0 ^ 2 * X 2 + C (coeff (m3 1 0 2 0) f) * X 0 * X 2 ^ 2 +
          C (coeff (m3 0 2 1 0) f) * X 1 ^ 2 * X 2 + C (coeff (m3 0 1 2 0) f) * X 1 * X 2 ^ 2 +
          C (coeff (m3 2 0 0 1) f) * X 0 ^ 2 * X 3 + C (coeff (m3 1 0 0 2) f) * X 0 * X 3 ^ 2 +
          C (coeff (m3 0 2 0 1) f) * X 1 ^ 2 * X 3 + C (coeff (m3 0 1 0 2) f) * X 1 * X 3 ^ 2 +
          C (coeff (m3 0 0 2 1) f) * X 2 ^ 2 * X 3 + C (coeff (m3 0 0 1 2) f) * X 2 * X 3 ^ 2 +
          C (coeff (m3 1 1 1 0) f) * X 0 * X 1 * X 2 + C (coeff (m3 1 1 0 1) f) * X 0 * X 1 * X 3 +
          C (coeff (m3 1 0 1 1) f) * X 0 * X 2 * X 3 + C (coeff (m3 0 1 1 1) f) * X 1 * X 2 * X 3 := by
    intro f hf
    let L20 : List (ℕ × ℕ × ℕ × ℕ) :=
      [(3,0,0,0), (0,3,0,0), (0,0,3,0), (0,0,0,3),
       (2,1,0,0), (1,2,0,0), (2,0,1,0), (1,0,2,0),
       (0,2,1,0), (0,1,2,0), (2,0,0,1), (1,0,0,2),
       (0,2,0,1), (0,1,0,2), (0,0,2,1), (0,0,1,2),
       (1,1,1,0), (1,1,0,1), (1,0,1,1), (0,1,1,1)]
    let B20 : List (Fin 4 →₀ ℕ) := L20.map (fun t => m3 t.1 t.2.1 t.2.2.1 t.2.2.2)
    have hnd20 : B20.Nodup := by
      have hinj : Function.Injective (fun t : ℕ × ℕ × ℕ × ℕ => m3 t.1 t.2.1 t.2.2.1 t.2.2.2) := by
        intro a b hab
        rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
        have h0 : a0 = b0 := congrFun (congrArg DFunLike.coe hab) 0
        have h1 : a1 = b1 := congrFun (congrArg DFunLike.coe hab) 1
        have h2 : a2 = b2 := congrFun (congrArg DFunLike.coe hab) 2
        have h3 : a3 = b3 := congrFun (congrArg DFunLike.coe hab) 3
        simp [h0, h1, h2, h3]
      exact (by decide : L20.Nodup).map hinj
    have hsupp_sub : f.support ⊆ B20.toFinset := by
      intro e he
      have hd : e 0 + e 1 + e 2 + e 3 = 3 := by
        have h3 := hdeg3 f hf e he
        rw [Finsupp.degree_apply,
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
          Fin.sum_univ_four] at h3
        omega
      have he_eq : e = m3 (e 0) (e 1) (e 2) (e 3) := by
        ext i; fin_cases i <;> rfl
      rw [he_eq, List.mem_toFinset]
      have hmemL : (e 0, e 1, e 2, e 3) ∈ L20 := by
        have h0 : e 0 ≤ 3 := by omega
        have h1 : e 1 ≤ 3 := by omega
        have h2 : e 2 ≤ 3 := by omega
        have h3 : e 3 ≤ 3 := by omega
        interval_cases (e 0) <;> interval_cases (e 1) <;> interval_cases (e 2) <;>
          interval_cases (e 3) <;> first | omega | decide
      exact List.mem_map.mpr ⟨(e 0, e 1, e 2, e 3), hmemL, rfl⟩
    apply mvPoly_funext
    intro x
    rw [mvPoly_eval_eq_finsupp_prod]
    have hsum_eq :
        ∑ d ∈ f.support, coeff d f * (d.prod fun i n => x i ^ n) =
        ∑ d ∈ B20.toFinset, coeff d f * (d.prod fun i n => x i ^ n) :=
      Finset.sum_subset hsupp_sub fun e _ hnot => by
        rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
    rw [hsum_eq, List.sum_toFinset _ hnd20]
    simp only [B20, L20, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hm3_eval, map_add, map_mul, map_pow, eval_C, eval_X]
    ring
  have hvan_pts : ∀ f ∈ fs,
      eval ![1, 0, 0, 0] f = 0 ∧ eval ![0, 1, 0, 0] f = 0 ∧ eval ![0, 0, 1, 0] f = 0 ∧
      eval ![1, 1, 1, 1] f = 0 ∧ eval ![1, -1, -1, 1] f = 0 ∧
      eval ![-1, 1, -1, 1] f = 0 ∧ eval ![-1, -1, 1, 1] f = 0 := by
    intro f hf
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact sos4_eval_zero_mem (by
        rw [heq]
        simp only [c4Poly, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_C, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring) f hf
  -- Extract the exact linear functional `L(p) = 6 (6 A - D)` on `P` and `≥ 0` on every `f^2`!
  -- Wait: first show `coeff (m3 2 0 0 1) f = coeff (m3 0 2 0 1) f = coeff (m3 0 0 2 1) f = 0`
  -- directly by evaluating `f(x, 0, 0, w)` (i.e. setting `y = z = 0`)!
  -- At `y = z = 0`: `P(x, 0, 0, w) = (A x^2 + D w^2) w^4 = A x^2 w^4 + D w^6`.
  -- So `[x^4 w^2](sos4 fs) = 0`, hence `∑ (coeff (m3 2 0 0 1) f)^2 = 0`!
  have hzero_x2w : ∀ f ∈ fs,
      coeff (m3 3 0 0 0) f = 0 ∧ coeff (m3 0 3 0 0) f = 0 ∧ coeff (m3 0 0 3 0) f = 0 ∧
      coeff (m3 2 0 0 1) f = 0 ∧ coeff (m3 0 2 0 1) f = 0 ∧ coeff (m3 0 0 2 1) f = 0 := by
    have haxes : ∀ f ∈ fs,
        coeff (m3 3 0 0 0) f = 0 ∧ coeff (m3 0 3 0 0) f = 0 ∧ coeff (m3 0 0 3 0) f = 0 := by
      intro f hf
      have ⟨h1, h2, h3, _, _, _, _⟩ := hvan_pts f hf
      rw [hf_exp f hf] at h1 h2 h3
      simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
      exact ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    have hx2w : ∀ (idx : Fin 3), ∀ f ∈ fs,
        coeff (match idx with | 0 => m3 2 0 0 1 | 1 => m3 0 2 0 1 | 2 => m3 0 0 2 1) f = 0 := by
      intro idx
      -- Specialize two variables to `0` and compare coefficients of `x^4 w^2` in `K[t]`!
      have hspec : ∀ (t : K),
          eval (match idx with
            | 0 => ![t, 0, 0, 1]
            | 1 => ![0, t, 0, 1]
            | 2 => ![0, 0, t, 1]) (sos4 fs) = A * t ^ 2 + D := by
        intro t
        rw [heq]
        fin_cases idx <;> simp [c4Poly]
      -- For every `f ∈ fs`, `eval ![t, 0, 0, 1] f = c_2001 * t^2 + c_1002 * t + c_0003` (since `c_3000 = 0`).
      -- Comparing the `t^4` coeff of `∑ (eval f)^2 = A t^2 + D` gives `∑ c_2001^2 = 0`!
      let c2 : MvPolynomial (Fin 4) K → K := fun f =>
        coeff (match idx with | 0 => m3 2 0 0 1 | 1 => m3 0 2 0 1 | 2 => m3 0 0 2 1) f
      let c1 : MvPolynomial (Fin 4) K → K := fun f =>
        coeff (match idx with | 0 => m3 1 0 0 2 | 1 => m3 0 1 0 2 | 2 => m3 0 0 1 2) f
      let c0 : MvPolynomial (Fin 4) K → K := fun f => coeff (m3 0 0 0 3) f
      have hf_line : ∀ f ∈ fs, ∀ t : K,
          eval (match idx with
            | 0 => ![t, 0, 0, 1]
            | 1 => ![0, t, 0, 1]
            | 2 => ![0, 0, t, 1]) f = c2 f * t ^ 2 + c1 f * t + c0 f := by
        intro f hf t
        have ⟨h30, h03, h003⟩ := haxes f hf
        conv_lhs => rw [hf_exp f hf]
        fin_cases idx <;>
          simp only [c2, c1, c0, map_add, map_mul, map_pow, eval_C, eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h30, h03, h003] <;>
          ring
      let lhsQ : Polynomial K :=
        (fs.map (fun f => (Polynomial.C (c2 f) * Polynomial.X ^ 2 +
          Polynomial.C (c1 f) * Polynomial.X + Polynomial.C (c0 f)) ^ 2)).sum
      let rhsQ : Polynomial K := Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C D
      have hQeq : lhsQ = rhsQ := by
        by_contra hne
        have hne' : lhsQ - rhsQ ≠ 0 := sub_ne_zero.mpr hne
        have hev : ∀ t : K, (lhsQ - rhsQ).eval t = 0 := by
          intro t
          rw [Polynomial.eval_sub]
          have hl : lhsQ.eval t = eval (match idx with
              | 0 => ![t, 0, 0, 1] | 1 => ![0, t, 0, 1] | 2 => ![0, 0, t, 1]) (sos4 fs) := by
            have aux : ∀ ls : List (MvPolynomial (Fin 4) K),
                (∀ g ∈ ls, eval (match idx with
                  | 0 => ![t, 0, 0, 1] | 1 => ![0, t, 0, 1] | 2 => ![0, 0, t, 1]) g =
                    c2 g * t ^ 2 + c1 g * t + c0 g) →
                (ls.map (fun f => (Polynomial.C (c2 f) * Polynomial.X ^ 2 +
                  Polynomial.C (c1 f) * Polynomial.X + Polynomial.C (c0 f)) ^ 2)).sum.eval t =
                  eval (match idx with
                    | 0 => ![t, 0, 0, 1] | 1 => ![0, t, 0, 1] | 2 => ![0, 0, t, 1]) (sos4 ls) := by
              intro ls
              induction ls with
              | nil => intro _; simp [sos4]
              | cons g rest ihr =>
                  intro hls
                  simp only [sos4, List.map_cons, List.sum_cons, Polynomial.eval_add,
                    Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
                    map_add, map_pow]
                  rw [hls g (by simp), ihr (fun u hu => hls u (List.mem_cons_of_mem g hu))]
                  rfl
            exact aux fs (fun g hg => hf_line g hg t)
          have hr : rhsQ.eval t = A * t ^ 2 + D := by
            simp [rhsQ]
          rw [hl, hr, hspec t, sub_self]
        let S : Finset K := (Finset.range ((lhsQ - rhsQ).natDegree + 1)).image (fun m : ℕ => (m : K))
        have hcard : S.card = (lhsQ - rhsQ).natDegree + 1 := by
          rw [Finset.card_image_of_injOn (fun a _ b _ hab => Nat.cast_injective hab), Finset.card_range]
        have hsub : S ⊆ (lhsQ - rhsQ).roots.toFinset := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne', Polynomial.IsRoot.def]
          exact hev (m : K)
        have hle := le_trans (Finset.card_le_card hsub)
          (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _))
        omega
      have hc4 := congrArg (fun q => q.coeff 4) hQeq
      have hr4 : rhsQ.coeff 4 = 0 := by
        simp only [rhsQ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_C]
        norm_num
      have hl4 : lhsQ.coeff 4 = (fs.map (fun f => (c2 f) ^ 2)).sum := by
        have aux : ∀ ls : List (MvPolynomial (Fin 4) K),
            (ls.map (fun f => (Polynomial.C (c2 f) * Polynomial.X ^ 2 +
              Polynomial.C (c1 f) * Polynomial.X + Polynomial.C (c0 f)) ^ 2)).sum.coeff 4 =
              (ls.map (fun f => (c2 f) ^ 2)).sum := by
          intro ls
          induction ls with
          | nil => simp
          | cons g rest ihr =>
              simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, ihr]
              congr 1
              have hexp : (Polynomial.C (c2 g) * Polynomial.X ^ 2 +
                  Polynomial.C (c1 g) * Polynomial.X + Polynomial.C (c0 g)) ^ 2 =
                  Polynomial.C (c2 g ^ 2) * Polynomial.X ^ 4 +
                  Polynomial.C (2 * c2 g * c1 g) * Polynomial.X ^ 3 +
                  Polynomial.C (2 * c2 g * c0 g + c1 g ^ 2) * Polynomial.X ^ 2 +
                  Polynomial.C (2 * c1 g * c0 g) * Polynomial.X +
                  Polynomial.C (c0 g ^ 2) := by
                simp only [map_pow, map_mul, map_add, map_ofNat]
                ring
              rw [hexp]
              simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                Polynomial.coeff_X, Polynomial.coeff_C]
              norm_num
        exact aux fs
      rw [hl4, hr4] at hc4
      have hsq0 : ∀ ls : List (MvPolynomial (Fin 4) K),
          (ls.map (fun f => (c2 f) ^ 2)).sum = 0 → ∀ f ∈ ls, c2 f = 0 := by
        intro ls
        induction ls with
        | nil => intro _ _ h; simp at h
        | cons g rest ihr =>
            intro hsum u hu
            simp only [List.map_cons, List.sum_cons] at hsum
            have hrest_nn : 0 ≤ (rest.map (fun f => (c2 f) ^ 2)).sum := by
              clear hsum ihr hu
              induction rest with
              | nil => simp
              | cons a r ihrr =>
                  simp only [List.map_cons, List.sum_cons]
                  exact add_nonneg (sq_nonneg _) ihrr
            have hg0 : (c2 g) ^ 2 = 0 := by nlinarith [sq_nonneg (c2 g)]
            have hr0 : (rest.map (fun f => (c2 f) ^ 2)).sum = 0 := by linarith
            rcases List.mem_cons.mp hu with rfl | hr
            · exact sq_eq_zero_iff.mp hg0
            · exact ihr hr0 u hr
      exact hsq0 fs hc4
    intro f hf
    have ⟨h1, h2, h3⟩ := haxes f hf
    exact ⟨h1, h2, h3, hx2w 0 f hf, hx2w 1 f hf, hx2w 2 f hf⟩
  -- Now every `f ∈ fs` lies in the 10-dimensional Choi basis `b_0..b_9`!
  -- Apply our exact linear functional `L(p) = 3 * ∑(9 pure squares) + 3 [x^2y^2z^2] - 3 [w^6] - ([x^2y^2w^2]+[x^2z^2w^2]+[y^2z^2w^2])`.
  let linFunc : MvPolynomial (Fin 4) K → K := fun p =>
    3 * (coeff (m3 2 4 0 0) p + coeff (m3 2 0 4 0) p + coeff (m3 2 0 0 4) p +
         coeff (m3 4 2 0 0) p + coeff (m3 0 2 4 0) p + coeff (m3 0 2 0 4) p +
         coeff (m3 4 0 2 0) p + coeff (m3 0 4 2 0) p + coeff (m3 0 0 2 4) p) +
    3 * coeff (m3 2 2 2 0) p - 3 * coeff (m3 0 0 0 6) p -
    (coeff (m3 2 2 0 2) p + coeff (m3 2 0 2 2) p + coeff (m3 0 2 2 2) p)
  have hL_add : ∀ p q, linFunc (p + q) = linFunc p + linFunc q := by
    intro p q; simp only [linFunc, coeff_add]; ring
  have hL_zero : linFunc 0 = 0 := by simp [linFunc]
  have hL_P : linFunc P = 6 * (6 * A - D) := by
    have hcm : ∀ (a b c d a' b' c' d' : ℕ),
        coeff (m3 a b c d) (monomial (m3 a' b' c' d') (1 : K)) =
          if a = a' ∧ b = b' ∧ c = c' ∧ d = d' then 1 else 0 := by
      intro a b c d a' b' c' d'
      rw [coeff_monomial]
      by_cases h : m3 a' b' c' d' = m3 a b c d
      · have h0 : a = a' := (congrFun (congrArg DFunLike.coe h) 0).symm
        have h1 : b = b' := (congrFun (congrArg DFunLike.coe h) 1).symm
        have h2 : c = c' := (congrFun (congrArg DFunLike.coe h) 2).symm
        have h3 : d = d' := (congrFun (congrArg DFunLike.coe h) 3).symm
        rw [if_pos h, if_pos ⟨h0, h1, h2, h3⟩]
      · rw [if_neg h, if_neg]
        rintro ⟨rfl, rfl, rfl, rfl⟩; exact h rfl
    have hcP : ∀ (a b c d : ℕ), coeff (m3 a b c d) P =
        (if a = 4 ∧ b = 2 ∧ c = 0 ∧ d = 0 then A else 0) +
        (if a = 2 ∧ b = 4 ∧ c = 0 ∧ d = 0 then A else 0) +
        (if a = 4 ∧ b = 0 ∧ c = 2 ∧ d = 0 then A else 0) +
        (if a = 2 ∧ b = 0 ∧ c = 4 ∧ d = 0 then A else 0) +
        (if a = 0 ∧ b = 4 ∧ c = 2 ∧ d = 0 then A else 0) +
        (if a = 0 ∧ b = 2 ∧ c = 4 ∧ d = 0 then A else 0) +
        (if a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 4 then A else 0) +
        (if a = 0 ∧ b = 2 ∧ c = 0 ∧ d = 4 then A else 0) +
        (if a = 0 ∧ b = 0 ∧ c = 2 ∧ d = 4 then A else 0) +
        (if a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 0 then 3 * A else 0) +
        (if a = 2 ∧ b = 2 ∧ c = 0 ∧ d = 2 then D else 0) +
        (if a = 2 ∧ b = 0 ∧ c = 2 ∧ d = 2 then D else 0) +
        (if a = 0 ∧ b = 2 ∧ c = 2 ∧ d = 2 then D else 0) +
        (if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 6 then D else 0) -
        (if a = 3 ∧ b = 1 ∧ c = 1 ∧ d = 1 then 4 * A else 0) -
        (if a = 1 ∧ b = 3 ∧ c = 1 ∧ d = 1 then 4 * A else 0) -
        (if a = 1 ∧ b = 1 ∧ c = 3 ∧ d = 1 then 4 * A else 0) -
        (if a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 3 then 4 * D else 0) := by
      intro a b c d
      rw [hP_exp]
      simp only [coeff_add, coeff_sub, coeff_C_mul, hcm, mul_ite, mul_one, mul_zero]
    have h1 : coeff (m3 2 4 0 0) P = A := by rw [hcP]; norm_num
    have h2 : coeff (m3 2 0 4 0) P = A := by rw [hcP]; norm_num
    have h3 : coeff (m3 2 0 0 4) P = A := by rw [hcP]; norm_num
    have h4 : coeff (m3 4 2 0 0) P = A := by rw [hcP]; norm_num
    have h5 : coeff (m3 0 2 4 0) P = A := by rw [hcP]; norm_num
    have h6 : coeff (m3 0 2 0 4) P = A := by rw [hcP]; norm_num
    have h7 : coeff (m3 4 0 2 0) P = A := by rw [hcP]; norm_num
    have h8 : coeff (m3 0 4 2 0) P = A := by rw [hcP]; norm_num
    have h9 : coeff (m3 0 0 2 4) P = A := by rw [hcP]; norm_num
    have h10 : coeff (m3 2 2 2 0) P = 3 * A := by rw [hcP]; norm_num
    have h11 : coeff (m3 0 0 0 6) P = D := by rw [hcP]; norm_num
    have h12 : coeff (m3 2 2 0 2) P = D := by rw [hcP]; norm_num
    have h13 : coeff (m3 2 0 2 2) P = D := by rw [hcP]; norm_num
    have h14 : coeff (m3 0 2 2 2) P = D := by rw [hcP]; norm_num
    dsimp only [linFunc]
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
    ring
  have hL_f2 : ∀ f ∈ fs, 0 ≤ linFunc (f ^ 2) := by
    intro f hf
    have ⟨h30, h03, h003, h2001, h0201, h0021⟩ := hzero_x2w f hf
    have ⟨_, _, _, hv1, hv2, hv3, hv4⟩ := hvan_pts f hf
    -- Reduce `f` to its 14 remaining terms and extract the 4 Hadamard relations at `(±1, ±1, ±1, 1)`.
    set c1200 := coeff (m3 1 2 0 0) f
    set c1020 := coeff (m3 1 0 2 0) f
    set c1002 := coeff (m3 1 0 0 2) f
    set c2100 := coeff (m3 2 1 0 0) f
    set c0120 := coeff (m3 0 1 2 0) f
    set c0102 := coeff (m3 0 1 0 2) f
    set c2010 := coeff (m3 2 0 1 0) f
    set c0210 := coeff (m3 0 2 1 0) f
    set c0012 := coeff (m3 0 0 1 2) f
    set c1110 := coeff (m3 1 1 1 0) f
    set c0003 := coeff (m3 0 0 0 3) f
    set c1101 := coeff (m3 1 1 0 1) f
    set c1011 := coeff (m3 1 0 1 1) f
    set c0111 := coeff (m3 0 1 1 1) f
    rw [hf_exp f hf] at hv1 hv2 hv3 hv4
    simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, h30, h03, h003, h2001, h0201, h0021] at hv1 hv2 hv3 hv4
    have hrel_w3 : c0003 = -c1110 := by linarith
    have hrel_yzw : c0111 = -(c1200 + c1020 + c1002) := by linarith
    have hrel_xzw : c1011 = -(c2100 + c0120 + c0102) := by linarith
    have hrel_xyw : c1101 = -(c2010 + c0210 + c0012) := by linarith
    -- Fast exact coefficient extraction for each of the 14 degree-6 target monomials in `linFunc`:
    have hsupp14_mem : ∀ u ∈ f.support,
        u 0 + u 1 + u 2 + u 3 = 3 ∧
        u ≠ m3 3 0 0 0 ∧ u ≠ m3 0 3 0 0 ∧ u ≠ m3 0 0 3 0 ∧
        u ≠ m3 2 0 0 1 ∧ u ≠ m3 0 2 0 1 ∧ u ≠ m3 0 0 2 1 := by
      intro u hu
      have hd : u 0 + u 1 + u 2 + u 3 = 3 := by
        have h3 := hdeg3 f hf u hu
        rw [Finsupp.degree_apply,
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
          Fin.sum_univ_four] at h3
        omega
      refine ⟨hd, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; exact (mem_support_iff.mp hu) (h ▸ h30)
      · intro h; exact (mem_support_iff.mp hu) (h ▸ h03)
      · intro h; exact (mem_support_iff.mp hu) (h ▸ h003)
      · intro h; exact (mem_support_iff.mp hu) (h ▸ h2001)
      · intro h; exact (mem_support_iff.mp hu) (h ▸ h0201)
      · intro h; exact (mem_support_iff.mp hu) (h ▸ h0021)
    have hm3_ext : ∀ (u : Fin 4 →₀ ℕ) (a b c d : ℕ),
        u 0 = a → u 1 = b → u 2 = c → u 3 = d → u = m3 a b c d := by
      intro u a b c d h0 h1 h2 h3
      ext i; fin_cases i <;> assumption
    have hsq_single : ∀ (a b c d : ℕ) (e : Fin 4 →₀ ℕ),
        m3 a b c d + m3 a b c d = e →
        (∀ u v, u ∈ f.support → v ∈ f.support → u + v = e → u = m3 a b c d ∧ v = m3 a b c d) →
        coeff e (f ^ 2) = (coeff (m3 a b c d) f) ^ 2 := by
      intro a b c d e hsum huniq
      rw [sq, coeff_mul, Finset.sum_eq_single (m3 a b c d, m3 a b c d)]
      · rw [sq]
      · intro pq hpq hne
        by_cases hu : pq.1 ∈ f.support
        · by_cases hv : pq.2 ∈ f.support
          · have ⟨h1, h2⟩ := huniq pq.1 pq.2 hu hv (Finset.mem_antidiagonal.mp hpq)
            exact absurd (Prod.ext h1 h2) hne
          · rw [MvPolynomial.notMem_support_iff.mp hv, mul_zero]
        · rw [MvPolynomial.notMem_support_iff.mp hu, zero_mul]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr hsum) hnot
    have hadd_m3 : ∀ a b c d a' b' c' d' : ℕ,
        m3 a b c d + m3 a' b' c' d' = m3 (a + a') (b + b') (c + c') (d + d') := by
      intro a b c d a' b' c' d'
      ext i; fin_cases i <;> rfl
    have hpair_coords : ∀ (u v : Fin 4 →₀ ℕ) (a b c d : ℕ),
        u + v = m3 a b c d →
        u 0 + v 0 = a ∧ u 1 + v 1 = b ∧ u 2 + v 2 = c ∧ u 3 + v 3 = d := by
      intro u v a b c d h
      exact ⟨congrFun (congrArg DFunLike.coe h) 0, congrFun (congrArg DFunLike.coe h) 1,
        congrFun (congrArg DFunLike.coe h) 2, congrFun (congrArg DFunLike.coe h) 3⟩
    have h2400 : coeff (m3 2 4 0 0) (f ^ 2) = c1200 ^ 2 :=
      hsq_single 1 2 0 0 (m3 2 4 0 0) (hadd_m3 1 2 0 0 1 2 0 0) fun u v hu hv h => by
        have ⟨hu3, _, hu03, _, _, _, _⟩ := hsupp14_mem u hu
        have ⟨hv3, _, hv03, _, _, _, _⟩ := hsupp14_mem v hv
        have ⟨h0, h1, h2, h3⟩ := hpair_coords u v 2 4 0 0 h
        have hu1 : u 1 ≠ 3 := fun he => hu03 (hm3_ext u 0 3 0 0 (by omega) he (by omega) (by omega))
        have hv1 : v 1 ≠ 3 := fun he => hv03 (hm3_ext v 0 3 0 0 (by omega) he (by omega) (by omega))
        exact ⟨hm3_ext u 1 2 0 0 (by omega) (by omega) (by omega) (by omega),
               hm3_ext v 1 2 0 0 (by omega) (by omega) (by omega) (by omega)⟩
    have h2040 : coeff (m3 2 0 4 0) (f ^ 2) = c1020 ^ 2 :=
      hsq_single 1 0 2 0 (m3 2 0 4 0) (hadd_m3 1 0 2 0 1 0 2 0) fun u v hu hv h => by
        have ⟨hu3, _, _, hu003, _, _, _⟩ := hsupp14_mem u hu
        have ⟨hv3, _, _, hv003, _, _, _⟩ := hsupp14_mem v hv
        have ⟨h0, h1, h2, h3⟩ := hpair_coords u v 2 0 4 0 h
        have hu2 : u 2 ≠ 3 := fun he => hu003 (hm3_ext u 0 0 3 0 (by omega) (by omega) he (by omega))
        have hv2 : v 2 ≠ 3 := fun he => hv003 (hm3_ext v 0 0 3 0 (by omega) (by omega) he (by omega))
        exact ⟨hm3_ext u 1 0 2 0 (by omega) (by omega) (by omega) (by omega),
               hm3_ext v 1 0 2 0 (by omega) (by omega) (by omega) (by omega)⟩
    have h2004 : coeff (m3 2 0 0 4) (f ^ 2) = c1002 ^ 2 :=
      hsq_single 1 0 0 2 (m3 2 0 0 4) (hadd_m3 1 0 0 2 1 0 0 2) fun u v hu hv h => by
        have ⟨hu3, _, _, _, hu2001, _, _⟩ := hsupp14_mem u hu
        have ⟨hv3, _, _, _, hv2001, _, _⟩ := hsupp14_mem v hv
        have ⟨h0, h1, h2, h3⟩ := hpair_coords u v 2 0 0 4 h
        have hu0 : u 0 ≠ 2 := fun he => hu2001 (hm3_ext u 2 0 0 1 he (by omega) (by omega) (by omega))
        have hv0 : v 0 ≠ 2 := fun he => hv2001 (hm3_ext v 2 0 0 1 he (by omega) (by omega) (by omega))
        exact ⟨hm3_ext u 1 0 0 2 (by omega) (by omega) (by omega) (by omega),
               hm3_ext v 1 0 0 2 (by omega) (by omega) (by omega) (by omega)⟩
    have h4200 : coeff (m3 4 2 0 0) (f ^ 2) = c2100 ^ 2 :=
      hsq_single 2 1 0 0 (m3 4 2 0 0) (hadd_m3 2 1 0 0 2 1 0 0) fun u v hu hv h => by
        have ⟨hu3, hu30, _, _, _, _, _⟩ := hsupp14_mem u hu
        have ⟨hv3, hv30, _, _, _, _, _⟩ := hsupp14_mem v hv
        have ⟨h0, h1, h2, h3⟩ := hpair_coords u v 4 2 0 0 h
        have hu0 : u 0 ≠ 3 := fun he => hu30 (hm3_ext u 3 0 0 0 he (by omega) (by omega) (by omega))
        have hv0 : v 0 ≠ 3 := fun he => hv30 (hm3_ext v 3 0 0 0 he (by omega) (by omega) (by omega))
        exact ⟨hm3_ext u 2 1 0 0 (by omega) (by omega) (by omega) (by omega),
               hm3_ext v 2 1 0 0 (by omega) (by omega) (by omega) (by omega)⟩
    have h0240 : coeff (m3 0 2 4 0) (f ^ 2) = c0120 ^ 2 :=
      hsq_single 0 1 2 0 (m3 0 2 4 0) (hadd_m3 0 1 2 0 0 1 2 0) fun u v hu hv h => by
        have ⟨hu3, _, _, hu003, _, _, _⟩ := hsupp14_mem u hu
        have ⟨hv3, _, _, hv003, _, _, _⟩ := hsupp14_mem v hv
        have ⟨h0, h1, h2, h3⟩ := hpair_coords u v 0 2 4 0 h
        have hu2 : u 2 ≠ 3 := fun he => hu003 (hm3_ext u 0 0 3 0 (by omega) (by omega) he (by omega))
        have hv2 : v 2 ≠ 3 := fun he => hv003 (hm3_ext v 0 0 3 0 (by omega) (by omega) he (by omega))
        exact ⟨hm3_ext u 0 1 2 0 (by omega) (by omega) (by omega) (by omega),
               hm3_ext v 0 1 2 0 (by omega) (by omega) (by omega) (by omega)⟩
    have h0204 : coeff (m3 0 2 0 4) (f ^ 2) = c0102 ^ 2 :=
      hsq_single 0 1 0 2 (m3 0 2 0 4) (hadd_m3 0 1 0 2 0 1 0 2) fun u v hu hv h => by
        have ⟨hu3, _, _, _, _, hu0201, _⟩ := hsupp14_mem u hu
        have ⟨hv3, _, _, _, _, hv0201, _⟩ := hsupp14_mem v hv
        have ⟨h0, h1, h2, h3⟩ := hpair_coords u v 0 2 0 4 h
        have hu1 : u 1 ≠ 2 := fun he => hu0201 (hm3_ext u 0 2 0 1 (by omega) he (by omega) (by omega))
        have hv1 : v 1 ≠ 2 := fun he => hv0201 (hm3_ext v 0 2 0 1 (by omega) he (by omega) (by omega))
        exact ⟨hm3_ext u 0 1 0 2 (by omega) (by omega) (by omega) (by omega),
               hm3_ext v 0 1 0 2 (by omega) (by omega) (by omega) (by omega)⟩
    have h4020 : coeff (m3 4 0 2 0) (f ^ 2) = c2010 ^ 2 :=
      hsq_single 2 0 1 0 (m3 4 0 2 0) (hadd_m3 2 0 1 0 2 0 1 0) fun u v hu hv h => by
        have ⟨hu3, hu30, _, _, _, _, _⟩ := hsupp14_mem u hu
        have ⟨hv3, hv30, _, _, _, _, _⟩ := hsupp14_mem v hv
        have ⟨h0, h1, h2, h3⟩ := hpair_coords u v 4 0 2 0 h
        have hu0 : u 0 ≠ 3 := fun he => hu30 (hm3_ext u 3 0 0 0 he (by omega) (by omega) (by omega))
        have hv0 : v 0 ≠ 3 := fun he => hv30 (hm3_ext v 3 0 0 0 he (by omega) (by omega) (by omega))
        exact ⟨hm3_ext u 2 0 1 0 (by omega) (by omega) (by omega) (by omega),
               hm3_ext v 2 0 1 0 (by omega) (by omega) (by omega) (by omega)⟩
    have h0420 : coeff (m3 0 4 2 0) (f ^ 2) = c0210 ^ 2 :=
      hsq_single 0 2 1 0 (m3 0 4 2 0) (hadd_m3 0 2 1 0 0 2 1 0) fun u v hu hv h => by
        have ⟨hu3, _, hu03, _, _, _, _⟩ := hsupp14_mem u hu
        have ⟨hv3, _, hv03, _, _, _, _⟩ := hsupp14_mem v hv
        have ⟨h0, h1, h2, h3⟩ := hpair_coords u v 0 4 2 0 h
        have hu1 : u 1 ≠ 3 := fun he => hu03 (hm3_ext u 0 3 0 0 (by omega) he (by omega) (by omega))
        have hv1 : v 1 ≠ 3 := fun he => hv03 (hm3_ext v 0 3 0 0 (by omega) he (by omega) (by omega))
        exact ⟨hm3_ext u 0 2 1 0 (by omega) (by omega) (by omega) (by omega),
               hm3_ext v 0 2 1 0 (by omega) (by omega) (by omega) (by omega)⟩
    have h0024 : coeff (m3 0 0 2 4) (f ^ 2) = c0012 ^ 2 :=
      hsq_single 0 0 1 2 (m3 0 0 2 4) (hadd_m3 0 0 1 2 0 0 1 2) fun u v hu hv h => by
        have ⟨hu3, _, _, _, _, _, hu0021⟩ := hsupp14_mem u hu
        have ⟨hv3, _, _, _, _, _, hv0021⟩ := hsupp14_mem v hv
        have ⟨h0, h1, h2, h3⟩ := hpair_coords u v 0 0 2 4 h
        have hu2 : u 2 ≠ 2 := fun he => hu0021 (hm3_ext u 0 0 2 1 (by omega) (by omega) he (by omega))
        have hv2 : v 2 ≠ 2 := fun he => hv0021 (hm3_ext v 0 0 2 1 (by omega) (by omega) he (by omega))
        exact ⟨hm3_ext u 0 0 1 2 (by omega) (by omega) (by omega) (by omega),
               hm3_ext v 0 0 1 2 (by omega) (by omega) (by omega) (by omega)⟩
    have h0006 : coeff (m3 0 0 0 6) (f ^ 2) = c0003 ^ 2 :=
      hsq_single 0 0 0 3 (m3 0 0 0 6) (hadd_m3 0 0 0 3 0 0 0 3) fun u v hu hv h => by
        have ⟨hu3, _, _, _, _, _, _⟩ := hsupp14_mem u hu
        have ⟨hv3, _, _, _, _, _, _⟩ := hsupp14_mem v hv
        have ⟨h0, h1, h2, h3⟩ := hpair_coords u v 0 0 0 6 h
        exact ⟨hm3_ext u 0 0 0 3 (by omega) (by omega) (by omega) (by omega),
               hm3_ext v 0 0 0 3 (by omega) (by omega) (by omega) (by omega)⟩
    -- Helper for the 4 mixed degree-6 monomials via explicit short pair lists (5 or 7 pairs):
    have hsq_list : ∀ (e : Fin 4 →₀ ℕ) (ps : List ((Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ))),
        ps.Nodup →
        (∀ pq ∈ ps, pq.1 + pq.2 = e) →
        (∀ u v, u ∈ f.support → v ∈ f.support → u + v = e → (u, v) ∈ ps) →
        coeff e (f ^ 2) = (ps.map fun pq => coeff pq.1 f * coeff pq.2 f).sum := by
      intro e ps hnd hsum hcov
      rw [sq, coeff_mul, ← List.sum_toFinset _ hnd]
      symm
      refine Finset.sum_subset ?_ ?_
      · intro pq hpq
        exact Finset.mem_antidiagonal.mpr (hsum pq (List.mem_toFinset.mp hpq))
      · intro pq hpq hnot
        by_cases hu : pq.1 ∈ f.support
        · by_cases hv : pq.2 ∈ f.support
          · exact absurd (List.mem_toFinset.mpr (hcov pq.1 pq.2 hu hv (Finset.mem_antidiagonal.mp hpq))) hnot
          · rw [MvPolynomial.notMem_support_iff.mp hv, mul_zero]
        · rw [MvPolynomial.notMem_support_iff.mp hu, zero_mul]
    have hpair_inj : Function.Injective
        (fun t : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
          (m3 t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2, m3 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)) := by
      intro x y hxy
      have h1 := congrArg Prod.fst hxy
      have h2 := congrArg Prod.snd hxy
      rcases x with ⟨⟨a0,a1,a2,a3⟩, ⟨b0,b1,b2,b3⟩⟩
      rcases y with ⟨⟨c0,c1,c2,c3⟩, ⟨d0,d1,d2,d3⟩⟩
      have ha0 : a0 = c0 := congrFun (congrArg DFunLike.coe h1) 0
      have ha1 : a1 = c1 := congrFun (congrArg DFunLike.coe h1) 1
      have ha2 : a2 = c2 := congrFun (congrArg DFunLike.coe h1) 2
      have ha3 : a3 = c3 := congrFun (congrArg DFunLike.coe h1) 3
      have hb0 : b0 = d0 := congrFun (congrArg DFunLike.coe h2) 0
      have hb1 : b1 = d1 := congrFun (congrArg DFunLike.coe h2) 1
      have hb2 : b2 = d2 := congrFun (congrArg DFunLike.coe h2) 2
      have hb3 : b3 = d3 := congrFun (congrArg DFunLike.coe h2) 3
      simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    have h2220 : coeff (m3 2 2 2 0) (f ^ 2) =
        c1110 ^ 2 + 2 * c2100 * c0120 + 2 * c1200 * c1020 + 2 * c2010 * c0210 := by
      let L : List ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) :=
        [((1,1,1,0),(1,1,1,0)), ((2,1,0,0),(0,1,2,0)), ((0,1,2,0),(2,1,0,0)),
         ((1,2,0,0),(1,0,2,0)), ((1,0,2,0),(1,2,0,0)), ((2,0,1,0),(0,2,1,0)), ((0,2,1,0),(2,0,1,0))]
      let ps := L.map fun t => (m3 t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2, m3 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
      have heq_l := hsq_list (m3 2 2 2 0) ps ((by decide : L.Nodup).map hpair_inj)
        (by intro pq hpq; rcases List.mem_map.mp hpq with ⟨t, ht, rfl⟩; simp only [L, List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hadd_m3 _ _ _ _ _ _ _ _)
        (by
          intro u v hu hv h
          have ⟨hu3, _, _, _, _, _, _⟩ := hsupp14_mem u hu
          have ⟨hv3, _, _, _, _, _, _⟩ := hsupp14_mem v hv
          have ⟨h0, h1, h2, h3⟩ := hpair_coords u v 2 2 2 0 h
          have hu0 : u 0 ≤ 2 := by omega
          have hu1 : u 1 ≤ 2 := by omega
          have hu2 : u 2 ≤ 2 := by omega
          have hu3' : u 3 = 0 := by omega
          have hv3' : v 3 = 0 := by omega
          have hmem : ((u 0, u 1, u 2, 0), (2 - u 0, 2 - u 1, 2 - u 2, 0)) ∈ L := by
            interval_cases (u 0) <;> interval_cases (u 1) <;> interval_cases (u 2) <;>
              first | omega | decide
          refine List.mem_map.mpr ⟨((u 0, u 1, u 2, 0), (2 - u 0, 2 - u 1, 2 - u 2, 0)), hmem, ?_⟩
          dsimp only
          exact Prod.ext (hm3_ext u _ _ _ _ rfl rfl rfl hu3').symm
            (hm3_ext v _ _ _ _ (by omega) (by omega) (by omega) hv3').symm)
      rw [heq_l]; simp only [ps, L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      ring
    have h2202 : coeff (m3 2 2 0 2) (f ^ 2) =
        c1101 ^ 2 + 2 * c2100 * c0102 + 2 * c1200 * c1002 := by
      let L : List ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) :=
        [((1,1,0,1),(1,1,0,1)), ((2,1,0,0),(0,1,0,2)), ((0,1,0,2),(2,1,0,0)),
         ((1,2,0,0),(1,0,0,2)), ((1,0,0,2),(1,2,0,0))]
      let ps := L.map fun t => (m3 t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2, m3 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
      have heq_l := hsq_list (m3 2 2 0 2) ps ((by decide : L.Nodup).map hpair_inj)
        (by intro pq hpq; rcases List.mem_map.mp hpq with ⟨t, ht, rfl⟩; simp only [L, List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact hadd_m3 _ _ _ _ _ _ _ _)
        (by
          intro u v hu hv h
          have ⟨hu3, _, _, _, hu2001, hu0201, _⟩ := hsupp14_mem u hu
          have ⟨hv3, _, _, _, hv2001, hv0201, _⟩ := hsupp14_mem v hv
          have ⟨h0, h1, h2, h3⟩ := hpair_coords u v 2 2 0 2 h
          have hu0 : u 0 ≤ 2 := by omega
          have hu1 : u 1 ≤ 2 := by omega
          have hu2' : u 2 = 0 := by omega
          have hv2' : v 2 = 0 := by omega
          have hu3_le : u 3 ≤ 2 := by omega
          have hnot1 : ¬ (u 0 = 2 ∧ u 1 = 0 ∧ u 3 = 1) := by
            rintro ⟨a, b, c⟩; exact hu2001 (hm3_ext u 2 0 0 1 a b hu2' c)
          have hnot2 : ¬ (u 0 = 0 ∧ u 1 = 2 ∧ u 3 = 1) := by
            rintro ⟨a, b, c⟩; exact hu0201 (hm3_ext u 0 2 0 1 a b hu2' c)
          have hmem : ((u 0, u 1, 0, u 3), (2 - u 0, 2 - u 1, 0, 2 - u 3)) ∈ L := by
            interval_cases (u 0) <;> interval_cases (u 1) <;> interval_cases (u 3) <;>
              first | omega | decide
          refine List.mem_map.mpr ⟨((u 0, u 1, 0, u 3), (2 - u 0, 2 - u 1, 0, 2 - u 3)), hmem, ?_⟩
          dsimp only
          exact Prod.ext (hm3_ext u _ _ _ _ rfl rfl hu2' rfl).symm
            (hm3_ext v _ _ _ _ (by omega) (by omega) hv2' (by omega)).symm)
      rw [heq_l]; simp only [ps, L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      ring
    have h2022 : coeff (m3 2 0 2 2) (f ^ 2) =
        c1011 ^ 2 + 2 * c2010 * c0012 + 2 * c1020 * c1002 := by
      let L : List ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) :=
        [((1,0,1,1),(1,0,1,1)), ((2,0,1,0),(0,0,1,2)), ((0,0,1,2),(2,0,1,0)),
         ((1,0,2,0),(1,0,0,2)), ((1,0,0,2),(1,0,2,0))]
      let ps := L.map fun t => (m3 t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2, m3 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
      have heq_l := hsq_list (m3 2 0 2 2) ps ((by decide : L.Nodup).map hpair_inj)
        (by intro pq hpq; rcases List.mem_map.mp hpq with ⟨t, ht, rfl⟩; simp only [L, List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact hadd_m3 _ _ _ _ _ _ _ _)
        (by
          intro u v hu hv h
          have ⟨hu3, _, _, _, hu2001, _, hu0021⟩ := hsupp14_mem u hu
          have ⟨hv3, _, _, _, hv2001, _, hv0021⟩ := hsupp14_mem v hv
          have ⟨h0, h1, h2, h3⟩ := hpair_coords u v 2 0 2 2 h
          have hu0 : u 0 ≤ 2 := by omega
          have hu1' : u 1 = 0 := by omega
          have hv1' : v 1 = 0 := by omega
          have hu2 : u 2 ≤ 2 := by omega
          have hu3_le : u 3 ≤ 2 := by omega
          have hnot1 : ¬ (u 0 = 2 ∧ u 2 = 0 ∧ u 3 = 1) := by
            rintro ⟨a, b, c⟩; exact hu2001 (hm3_ext u 2 0 0 1 a hu1' b c)
          have hnot2 : ¬ (u 0 = 0 ∧ u 2 = 2 ∧ u 3 = 1) := by
            rintro ⟨a, b, c⟩; exact hu0021 (hm3_ext u 0 0 2 1 a hu1' b c)
          have hmem : ((u 0, 0, u 2, u 3), (2 - u 0, 0, 2 - u 2, 2 - u 3)) ∈ L := by
            interval_cases (u 0) <;> interval_cases (u 2) <;> interval_cases (u 3) <;>
              first | omega | decide
          refine List.mem_map.mpr ⟨((u 0, 0, u 2, u 3), (2 - u 0, 0, 2 - u 2, 2 - u 3)), hmem, ?_⟩
          dsimp only
          exact Prod.ext (hm3_ext u _ _ _ _ rfl hu1' rfl rfl).symm
            (hm3_ext v _ _ _ _ (by omega) hv1' (by omega) (by omega)).symm)
      rw [heq_l]; simp only [ps, L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      ring
    have h0222 : coeff (m3 0 2 2 2) (f ^ 2) =
        c0111 ^ 2 + 2 * c0210 * c0012 + 2 * c0120 * c0102 := by
      let L : List ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) :=
        [((0,1,1,1),(0,1,1,1)), ((0,2,1,0),(0,0,1,2)), ((0,0,1,2),(0,2,1,0)),
         ((0,1,2,0),(0,1,0,2)), ((0,1,0,2),(0,1,2,0))]
      let ps := L.map fun t => (m3 t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2, m3 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
      have heq_l := hsq_list (m3 0 2 2 2) ps ((by decide : L.Nodup).map hpair_inj)
        (by intro pq hpq; rcases List.mem_map.mp hpq with ⟨t, ht, rfl⟩; simp only [L, List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact hadd_m3 _ _ _ _ _ _ _ _)
        (by
          intro u v hu hv h
          have ⟨hu3, _, _, _, _, hu0201, hu0021⟩ := hsupp14_mem u hu
          have ⟨hv3, _, _, _, _, hv0201, hv0021⟩ := hsupp14_mem v hv
          have ⟨h0, h1, h2, h3⟩ := hpair_coords u v 0 2 2 2 h
          have hu0' : u 0 = 0 := by omega
          have hv0' : v 0 = 0 := by omega
          have hu1 : u 1 ≤ 2 := by omega
          have hu2 : u 2 ≤ 2 := by omega
          have hu3_le : u 3 ≤ 2 := by omega
          have hnot1 : ¬ (u 1 = 2 ∧ u 2 = 0 ∧ u 3 = 1) := by
            rintro ⟨a, b, c⟩; exact hu0201 (hm3_ext u 0 2 0 1 hu0' a b c)
          have hnot2 : ¬ (u 1 = 0 ∧ u 2 = 2 ∧ u 3 = 1) := by
            rintro ⟨a, b, c⟩; exact hu0021 (hm3_ext u 0 0 2 1 hu0' a b c)
          have hmem : ((0, u 1, u 2, u 3), (0, 2 - u 1, 2 - u 2, 2 - u 3)) ∈ L := by
            interval_cases (u 1) <;> interval_cases (u 2) <;> interval_cases (u 3) <;>
              first | omega | decide
          refine List.mem_map.mpr ⟨((0, u 1, u 2, u 3), (0, 2 - u 1, 2 - u 2, 2 - u 3)), hmem, ?_⟩
          dsimp only
          exact Prod.ext (hm3_ext u _ _ _ _ hu0' rfl rfl rfl).symm
            (hm3_ext v _ _ _ _ hv0' (by omega) (by omega) (by omega)).symm)
      rw [heq_l]; simp only [ps, L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      ring
    have hL_f2_id : linFunc (f ^ 2) =
        2 * (c1200 + c1020 - c1002) ^ 2 +
        2 * (c2100 + c0120 - c0102) ^ 2 +
        2 * (c2010 + c0210 - c0012) ^ 2 := by
      dsimp only [linFunc]
      rw [h2400, h2040, h2004, h4200, h0240, h0204, h4020, h0420, h0024, h2220, h0006,
        h2202, h2022, h0222, hrel_w3, hrel_yzw, hrel_xzw, hrel_xyw]
      ring
    rw [hL_f2_id]
    exact add_nonneg
      (add_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (mul_nonneg zero_le_two (sq_nonneg _)))
      (mul_nonneg zero_le_two (sq_nonneg _))
  have hL_sos : 0 ≤ linFunc (sos4 fs) := by
    have aux : ∀ ls : List (MvPolynomial (Fin 4) K),
        (∀ f ∈ ls, 0 ≤ linFunc (f ^ 2)) → 0 ≤ linFunc (sos4 ls) := by
      intro ls
      induction ls with
      | nil => intro _; simp [sos4, hL_zero]
      | cons g rest ihr =>
          intro hls
          simp only [sos4, List.map_cons, List.sum_cons, hL_add]
          exact add_nonneg (hls g (by simp)) (ihr (fun u hu => hls u (List.mem_cons_of_mem g hu)))
    exact aux fs hL_f2
  rw [heq, hL_P] at hL_sos
  exact ⟨hA_nn, hD_nn, by linarith⟩

/-- **Exact Bidirectional Symmetric-Slice SOS Equivalence over `ℝ` (` H2a`):**
Over `ℝ`, the symmetric quadratic form `A (x^2 + y^2 + z^2) + D w^2` multiplies Choi's
quartic `C_4` into a sum of squares IF AND ONLY IF `0 ≤ A ∧ 0 ≤ D ∧ D ≤ 6 * A`. -/
theorem c4_symmetric_slice_sos_iff_real (A D : ℝ) :
    (∃ fs : List (MvPolynomial (Fin 4) ℝ),
      sos4 fs = (C A * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) + C D * X 3 ^ 2) * c4Poly ℝ) ↔
    0 ≤ A ∧ 0 ≤ D ∧ D ≤ 6 * A := by
  constructor
  · rintro ⟨fs, heq⟩
    exact c4_symmetric_slice_sos_implies_bounds A D fs heq
  · rintro ⟨hA, hD, hDA⟩
    let x : MvPolynomial (Fin 4) ℝ := X 0
    let y : MvPolynomial (Fin 4) ℝ := X 1
    let z : MvPolynomial (Fin 4) ℝ := X 2
    let w : MvPolynomial (Fin 4) ℝ := X 3
    let b0 := x * y ^ 2 - y * z * w
    let b1 := x * z ^ 2 - y * z * w
    let b2 := x * w ^ 2 - y * z * w
    let b3 := y * x ^ 2 - x * z * w
    let b4 := y * z ^ 2 - x * z * w
    let b5 := y * w ^ 2 - x * z * w
    let b6 := z * x ^ 2 - x * y * w
    let b7 := z * y ^ 2 - x * y * w
    let b8 := z * w ^ 2 - x * y * w
    let b9 := x * y * z - w ^ 3
    let α := Real.sqrt ((3 * A + D) / 18)
    let β := Real.sqrt ((6 * A - D) / 9)
    let γ := Real.sqrt D
    refine ⟨[C α * (b0 - b1), C α * (b0 + b2), C α * (b1 + b2),
             C α * (b3 - b4), C α * (b3 + b5), C α * (b4 + b5),
             C α * (b6 - b7), C α * (b6 + b8), C α * (b7 + b8),
             C β * (b0 + b1 - b2), C β * (b3 + b4 - b5), C β * (b6 + b7 - b8),
             C γ * b9], ?_⟩
    have hα2 : α ^ 2 = (3 * A + D) / 18 := Real.sq_sqrt (by linarith)
    have hβ2 : β ^ 2 = (6 * A - D) / 9 := Real.sq_sqrt (by linarith)
    have hγ2 : γ ^ 2 = D := Real.sq_sqrt hD
    apply mvPoly_funext
    intro v
    have h18 := c4_symmetric_slice_13_squares_identity A D (v 0) (v 1) (v 2) (v 3)
    simp only [sos4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      map_add, map_sub, map_mul, map_pow, map_ofNat, eval_C, eval_X, c4Poly, c4Eval,
      x, y, z, w, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] at h18 ⊢
    have hcalc :
        (α * ((v 0 * v 1 ^ 2 - v 1 * v 2 * v 3) - (v 0 * v 2 ^ 2 - v 1 * v 2 * v 3))) ^ 2 +
        (α * ((v 0 * v 1 ^ 2 - v 1 * v 2 * v 3) + (v 0 * v 3 ^ 2 - v 1 * v 2 * v 3))) ^ 2 +
        (α * ((v 0 * v 2 ^ 2 - v 1 * v 2 * v 3) + (v 0 * v 3 ^ 2 - v 1 * v 2 * v 3))) ^ 2 +
        (α * ((v 1 * v 0 ^ 2 - v 0 * v 2 * v 3) - (v 1 * v 2 ^ 2 - v 0 * v 2 * v 3))) ^ 2 +
        (α * ((v 1 * v 0 ^ 2 - v 0 * v 2 * v 3) + (v 1 * v 3 ^ 2 - v 0 * v 2 * v 3))) ^ 2 +
        (α * ((v 1 * v 2 ^ 2 - v 0 * v 2 * v 3) + (v 1 * v 3 ^ 2 - v 0 * v 2 * v 3))) ^ 2 +
        (α * ((v 2 * v 0 ^ 2 - v 0 * v 1 * v 3) - (v 2 * v 1 ^ 2 - v 0 * v 1 * v 3))) ^ 2 +
        (α * ((v 2 * v 0 ^ 2 - v 0 * v 1 * v 3) + (v 2 * v 3 ^ 2 - v 0 * v 1 * v 3))) ^ 2 +
        (α * ((v 2 * v 1 ^ 2 - v 0 * v 1 * v 3) + (v 2 * v 3 ^ 2 - v 0 * v 1 * v 3))) ^ 2 +
        (β * ((v 0 * v 1 ^ 2 - v 1 * v 2 * v 3) + (v 0 * v 2 ^ 2 - v 1 * v 2 * v 3) -
          (v 0 * v 3 ^ 2 - v 1 * v 2 * v 3))) ^ 2 +
        (β * ((v 1 * v 0 ^ 2 - v 0 * v 2 * v 3) + (v 1 * v 2 ^ 2 - v 0 * v 2 * v 3) -
          (v 1 * v 3 ^ 2 - v 0 * v 2 * v 3))) ^ 2 +
        (β * ((v 2 * v 0 ^ 2 - v 0 * v 1 * v 3) + (v 2 * v 1 ^ 2 - v 0 * v 1 * v 3) -
          (v 2 * v 3 ^ 2 - v 0 * v 1 * v 3))) ^ 2 +
        (γ * (v 0 * v 1 * v 2 - v 3 ^ 3)) ^ 2 =
        (A * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + D * v 3 ^ 2) *
          (v 0 ^ 2 * v 1 ^ 2 + v 1 ^ 2 * v 2 ^ 2 + v 2 ^ 2 * v 0 ^ 2 + v 3 ^ 4 -
            4 * v 0 * v 1 * v 2 * v 3) := by
      have hrw : ∀ s t : ℝ, (s * t) ^ 2 = s ^ 2 * t ^ 2 := fun s t => mul_pow s t 2
      simp only [hrw, hα2, hβ2, hγ2]
      linarith [h18]
    linarith [hcalc]

/-- **Relative Interiority of `q_0 = x^2 + y^2 + z^2 + 3 w^2` in the 2D Symmetric Slice of `M_2(C_4)`:**
Every perturbation `(A', D')` in the 2D symmetric slice `A'(x^2 + y^2 + z^2) + D' w^2` within
`1/4` of `(1, 3)` satisfies `0 < A'`, `0 < D'`, `D' < 6 A'`, and multiplies `C_4` into a real
sum of squares (establishing strict relative interiority in the 2D symmetric slice, not full
10-dimensional quadratic interiority). -/
theorem q0_strictly_interior_choi_symmetric_slice (A' D' : ℝ)
    (hA' : |A' - 1| < 1 / 4) (hD' : |D' - 3| < 1 / 4) :
    0 < A' ∧ 0 < D' ∧ D' < 6 * A' ∧
    ∃ fs : List (MvPolynomial (Fin 4) ℝ),
      sos4 fs = (C A' * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) + C D' * X 3 ^ 2) * c4Poly ℝ := by
  have hA_lo : 3 / 4 < A' := by linarith [(abs_lt.mp hA').1]
  have hD_lo : 11 / 4 < D' := by linarith [(abs_lt.mp hD').1]
  have hD_hi : D' < 13 / 4 := by linarith [(abs_lt.mp hD').2]
  refine ⟨by linarith, by linarith, by linarith,
    (c4_symmetric_slice_sos_iff_real A' D').mpr ⟨by linarith, by linarith, by linarith⟩⟩

/-! ## Section 2: Barycentric 5-Point Local-Jet Witness `h_*` vs Global Negativity -/

/-- Integer-scaled barycentric coordinates `L_i(z) = 48 * λ_i(z)` for the 5 points
`a_i = (i, i^2, i^3, 2 i^4)` (`i = 0..4`). -/
def bary48 {R : Type*} [CommRing R] (z0 z1 z2 z3 : R) : Fin 5 → R
  | ⟨0, _⟩ => 48 - 100 * z0 + 70 * z1 - 20 * z2 + z3
  | ⟨1, _⟩ => 192 * z0 - 208 * z1 + 72 * z2 - 4 * z3
  | ⟨2, _⟩ => -144 * z0 + 228 * z1 - 96 * z2 + 6 * z3
  | ⟨3, _⟩ => 64 * z0 - 112 * z1 + 56 * z2 - 4 * z3
  | ⟨4, _⟩ => -12 * z0 + 22 * z1 - 12 * z2 + z3

/-- Exact barycentric partition-of-unity and affine reconstruction identities over every `CommRing R`. -/
theorem bary48_exact_identities {R : Type*} [CommRing R] (z0 z1 z2 z3 : R) :
    (∑ i : Fin 5, bary48 z0 z1 z2 z3 i) = 48 ∧
    (∑ i : Fin 5, bary48 z0 z1 z2 z3 i * fatPoint i 0) = 48 * z0 ∧
    (∑ i : Fin 5, bary48 z0 z1 z2 z3 i * fatPoint i 1) = 48 * z1 ∧
    (∑ i : Fin 5, bary48 z0 z1 z2 z3 i * fatPoint i 2) = 48 * z2 ∧
    (∑ i : Fin 5, bary48 z0 z1 z2 z3 i * fatPoint i 3) = 48 * z3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [bary48, fatPoint, Fin.sum_univ_five] <;> ring

/-- Bilinear form `B_Q(u, v) = u_0 v_0 + u_1 v_1 + u_2 v_2 + 3 u_3 v_3` for `q_0 = x^2 + y^2 + z^2 + 3 w^2`. -/
def bilQ0 {R : Type*} [CommRing R] (u v : Fin 4 → R) : R :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + 3 * u 3 * v 3

/-- barycentric quartic witness `h_*(λ)` evaluated directly in barycentric coordinates
`λ : Fin 5 → R` (with `∑ λ_i = 1`). -/
def hStarBary {R : Type*} [CommRing R] (lam : Fin 5 → R) : R :=
  (∑ i : Fin 5, ∑ j : Fin 5,
    if (i : ℕ) < (j : ℕ) then
      bilQ0 (fun c => fatPoint j c - fatPoint i c) (fun c => fatPoint j c - fatPoint i c) *
        lam i ^ 2 * lam j ^ 2
    else 0) +
  2 * (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
    if (j : ℕ) < (k : ℕ) ∧ j ≠ i ∧ k ≠ i then
      bilQ0 (fun c => fatPoint j c - fatPoint i c) (fun c => fatPoint k c - fatPoint i c) *
        lam i ^ 2 * lam j * lam k
    else 0)

/-- ** H2b Local-Jet vs Global Negativity Counterexample (`h_*`):**
1. At `λ = (3, -2, -1, 2, -1)` (`∑ λ_i = 1`), the affine point is `z = (-2, -4, -20, -224)`
   and `h_*(λ) = -11173280 < 0`, proving `h_*` is NOT globally nonnegative.
2. Near every vertex `i ∈ Fin 5`, writing `λ_j = δ_j` (`j ≠ i`) and `λ_i = 1 - ∑_{j ≠ i} δ_j`
   so `z - a_i = ∑_{j ≠ i} δ_j (a_j - a_i)`, the order-0 and order-1 parts of `h_*` vanish and
   the exact homogeneous quadratic jet of `h_*` at `a_i` equals
   `q_0(z - a_i) = (z_0 - a_{i0})^2 + (z_1 - a_{i1})^2 + (z_2 - a_{i2})^2 + 3 (z_3 - a_{i3})^2 ∈ int M_2(C_4)`! -/
theorem hStar_local_jets_strict_yet_globally_negative {R : Type*} [CommRing R] :
    let bad : Fin 5 → R := ![3, -2, -1, 2, -1]
    (∑ i : Fin 5, bad i) = 1 ∧
    (∑ i : Fin 5, bad i * fatPoint i 0) = -2 ∧
    (∑ i : Fin 5, bad i * fatPoint i 1) = -4 ∧
    (∑ i : Fin 5, bad i * fatPoint i 2) = -20 ∧
    (∑ i : Fin 5, bad i * fatPoint i 3) = -224 ∧
    hStarBary bad = -11173280 ∧
    (∀ (i : Fin 5) (δ : Fin 5 → R), δ i = 0 →
      let disp : Fin 4 → R := fun c => ∑ k : Fin 5, δ k * (fatPoint k c - fatPoint i c)
      ∃ (r3 r4 : R), ∀ (t : R),
        let lam : Fin 5 → R := fun j => if j = i then 1 - t * (∑ k : Fin 5, δ k) else t * δ j
        hStarBary lam = t ^ 2 * bilQ0 disp disp + t ^ 3 * r3 + t ^ 4 * r4) := by
  intro bad
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bad, Fin.sum_univ_five]; ring
  · simp [bad, fatPoint, Fin.sum_univ_five]; ring
  · simp [bad, fatPoint, Fin.sum_univ_five]; ring
  · simp [bad, fatPoint, Fin.sum_univ_five]; ring
  · simp [bad, fatPoint, Fin.sum_univ_five]; ring
  · simp [hStarBary, bad, bilQ0, fatPoint, Fin.sum_univ_five]; ring
  · intro i δ _ disp
    set S : R := ∑ k : Fin 5, δ k
    let lam : R → Fin 5 → R := fun t j => if j = i then 1 - t * S else t * δ j
    have hquad_part :
        (∑ j : Fin 5, if j ≠ i then
          bilQ0 (fun c => fatPoint j c - fatPoint i c) (fun c => fatPoint j c - fatPoint i c) * δ j ^ 2
          else 0) +
        2 * (∑ j : Fin 5, ∑ k : Fin 5, if (j : ℕ) < (k : ℕ) ∧ j ≠ i ∧ k ≠ i then
          bilQ0 (fun c => fatPoint j c - fatPoint i c) (fun c => fatPoint k c - fatPoint i c) * δ j * δ k
          else 0) = bilQ0 disp disp := by
      fin_cases i <;>
        simp [bilQ0, disp, fatPoint, Fin.sum_univ_five] <;> ring
    have hsum_jet : ∀ {ι : Type} (T : Finset ι) (f : R → ι → R) (g : ι → R),
        (∀ x ∈ T, ∃ r3 r4, ∀ t : R, f t x = t ^ 2 * g x + t ^ 3 * r3 + t ^ 4 * r4) →
        ∃ r3 r4, ∀ t : R, (∑ x ∈ T, f t x) = t ^ 2 * (∑ x ∈ T, g x) + t ^ 3 * r3 + t ^ 4 * r4 := by
      intro ι T f g hfg
      classical
      induction T using Finset.induction_on with
      | empty => exact ⟨0, 0, fun _ => by simp⟩
      | @insert x s hx ih =>
          obtain ⟨r3, r4, hr⟩ := hfg x (Finset.mem_insert_self x s)
          obtain ⟨s3, s4, hs⟩ := ih (fun y hy => hfg y (Finset.mem_insert_of_mem hy))
          refine ⟨r3 + s3, r4 + s4, fun t => ?_⟩
          rw [Finset.sum_insert hx, Finset.sum_insert hx, hr t, hs t]; ring
    have hterm1 :
        ∃ r3 r4, ∀ t : R,
          (∑ a : Fin 5, ∑ b : Fin 5,
            if (a : ℕ) < (b : ℕ) then
              bilQ0 (fun c => fatPoint b c - fatPoint a c) (fun c => fatPoint b c - fatPoint a c) *
                lam t a ^ 2 * lam t b ^ 2
            else 0) =
          t ^ 2 * (∑ j : Fin 5, if j ≠ i then
            bilQ0 (fun c => fatPoint j c - fatPoint i c) (fun c => fatPoint j c - fatPoint i c) * δ j ^ 2
            else 0) + t ^ 3 * r3 + t ^ 4 * r4 := by
      have hsub1 :
          ∃ r3 r4, ∀ t : R,
            (∑ a : Fin 5, ∑ b : Fin 5,
              if (a : ℕ) < (b : ℕ) then
                bilQ0 (fun c => fatPoint b c - fatPoint a c) (fun c => fatPoint b c - fatPoint a c) *
                  lam t a ^ 2 * lam t b ^ 2
              else 0) =
            t ^ 2 * (∑ a : Fin 5, ∑ b : Fin 5,
              if (a : ℕ) < (b : ℕ) ∧ (a = i ∨ b = i) then
                bilQ0 (fun c => fatPoint b c - fatPoint a c) (fun c => fatPoint b c - fatPoint a c) *
                  (if a = i then δ b ^ 2 else δ a ^ 2)
              else 0) + t ^ 3 * r3 + t ^ 4 * r4 := by
        refine hsum_jet (Finset.univ : Finset (Fin 5))
          (fun t a => ∑ b : Fin 5, if (a : ℕ) < (b : ℕ) then
            bilQ0 (fun c => fatPoint b c - fatPoint a c) (fun c => fatPoint b c - fatPoint a c) *
              lam t a ^ 2 * lam t b ^ 2 else 0) _ fun a _ => ?_
        refine hsum_jet (Finset.univ : Finset (Fin 5))
          (fun t b => if (a : ℕ) < (b : ℕ) then
            bilQ0 (fun c => fatPoint b c - fatPoint a c) (fun c => fatPoint b c - fatPoint a c) *
              lam t a ^ 2 * lam t b ^ 2 else 0) _ fun b _ => ?_
        by_cases hlt : (a : ℕ) < (b : ℕ)
        · have hab_ne : a ≠ b := fun h => by subst h; omega
          by_cases hai : a = i
          · subst hai
            have hbi : b ≠ a := hab_ne.symm
            refine ⟨-2 * S * bilQ0 (fun c => fatPoint b c - fatPoint a c)
                      (fun c => fatPoint b c - fatPoint a c) * δ b ^ 2,
                    S ^ 2 * bilQ0 (fun c => fatPoint b c - fatPoint a c)
                      (fun c => fatPoint b c - fatPoint a c) * δ b ^ 2, fun t => ?_⟩
            simp only [hlt, true_and, true_or, ↓reduceIte, lam, if_neg hbi]
            ring
          · by_cases hbi : b = i
            · subst hbi
              refine ⟨-2 * S * bilQ0 (fun c => fatPoint b c - fatPoint a c)
                        (fun c => fatPoint b c - fatPoint a c) * δ a ^ 2,
                      S ^ 2 * bilQ0 (fun c => fatPoint b c - fatPoint a c)
                        (fun c => fatPoint b c - fatPoint a c) * δ a ^ 2, fun t => ?_⟩
              simp only [hlt, true_and, or_true, ↓reduceIte, lam, if_neg hai]
              ring
            · refine ⟨0, bilQ0 (fun c => fatPoint b c - fatPoint a c)
                (fun c => fatPoint b c - fatPoint a c) * δ a ^ 2 * δ b ^ 2, fun t => ?_⟩
              simp only [hlt, hai, hbi, or_self, and_false, ↓reduceIte, lam]
              ring
        · refine ⟨0, 0, fun t => ?_⟩
          simp only [hlt, false_and, ↓reduceIte]
          ring
      obtain ⟨r3, r4, hr⟩ := hsub1
      refine ⟨r3, r4, fun t => ?_⟩
      rw [hr t]
      congr 2; congr 1
      fin_cases i <;> simp [Fin.sum_univ_five, bilQ0] <;> ring
    have hterm2 :
        ∃ r3 r4, ∀ t : R,
          (∑ a : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
            if (j : ℕ) < (k : ℕ) ∧ j ≠ a ∧ k ≠ a then
              bilQ0 (fun c => fatPoint j c - fatPoint a c) (fun c => fatPoint k c - fatPoint a c) *
                lam t a ^ 2 * lam t j * lam t k
            else 0) =
          t ^ 2 * (∑ j : Fin 5, ∑ k : Fin 5,
            if (j : ℕ) < (k : ℕ) ∧ j ≠ i ∧ k ≠ i then
              bilQ0 (fun c => fatPoint j c - fatPoint i c) (fun c => fatPoint k c - fatPoint i c) *
                δ j * δ k
            else 0) + t ^ 3 * r3 + t ^ 4 * r4 := by
      have hsub2 :
          ∃ r3 r4, ∀ t : R,
            (∑ a : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
              if (j : ℕ) < (k : ℕ) ∧ j ≠ a ∧ k ≠ a then
                bilQ0 (fun c => fatPoint j c - fatPoint a c) (fun c => fatPoint k c - fatPoint a c) *
                  lam t a ^ 2 * lam t j * lam t k
              else 0) =
            t ^ 2 * (∑ a : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
              if a = i ∧ (j : ℕ) < (k : ℕ) ∧ j ≠ a ∧ k ≠ a then
                bilQ0 (fun c => fatPoint j c - fatPoint a c) (fun c => fatPoint k c - fatPoint a c) *
                  δ j * δ k
              else 0) + t ^ 3 * r3 + t ^ 4 * r4 := by
        refine hsum_jet (Finset.univ : Finset (Fin 5))
          (fun t a => ∑ j : Fin 5, ∑ k : Fin 5,
            if (j : ℕ) < (k : ℕ) ∧ j ≠ a ∧ k ≠ a then
              bilQ0 (fun c => fatPoint j c - fatPoint a c) (fun c => fatPoint k c - fatPoint a c) *
                lam t a ^ 2 * lam t j * lam t k else 0) _ fun a _ => ?_
        refine hsum_jet (Finset.univ : Finset (Fin 5))
          (fun t j => ∑ k : Fin 5,
            if (j : ℕ) < (k : ℕ) ∧ j ≠ a ∧ k ≠ a then
              bilQ0 (fun c => fatPoint j c - fatPoint a c) (fun c => fatPoint k c - fatPoint a c) *
                lam t a ^ 2 * lam t j * lam t k else 0) _ fun j _ => ?_
        refine hsum_jet (Finset.univ : Finset (Fin 5))
          (fun t k => if (j : ℕ) < (k : ℕ) ∧ j ≠ a ∧ k ≠ a then
            bilQ0 (fun c => fatPoint j c - fatPoint a c) (fun c => fatPoint k c - fatPoint a c) *
              lam t a ^ 2 * lam t j * lam t k else 0) _ fun k _ => ?_
        by_cases hcond : (j : ℕ) < (k : ℕ) ∧ j ≠ a ∧ k ≠ a
        · rcases hcond with ⟨hjk, hja, hka⟩
          have hjk_ne : j ≠ k := fun h => by subst h; omega
          by_cases hai : a = i
          · subst hai
            refine ⟨-2 * S * bilQ0 (fun c => fatPoint j c - fatPoint a c)
                      (fun c => fatPoint k c - fatPoint a c) * δ j * δ k,
                    S ^ 2 * bilQ0 (fun c => fatPoint j c - fatPoint a c)
                      (fun c => fatPoint k c - fatPoint a c) * δ j * δ k, fun t => ?_⟩
            rw [if_pos ⟨hjk, hja, hka⟩, if_pos ⟨rfl, hjk, hja, hka⟩]
            simp only [lam, ↓reduceIte, if_neg hja, if_neg hka]
            dsimp only [S]; ring
          · by_cases hji : j = i
            · subst hji
              have hki : k ≠ j := hjk_ne.symm
              refine ⟨bilQ0 (fun c => fatPoint j c - fatPoint a c)
                        (fun c => fatPoint k c - fatPoint a c) * δ a ^ 2 * δ k,
                      -S * bilQ0 (fun c => fatPoint j c - fatPoint a c)
                        (fun c => fatPoint k c - fatPoint a c) * δ a ^ 2 * δ k, fun t => ?_⟩
              rw [if_pos ⟨hjk, hja, hka⟩, if_neg (fun h => hai h.1)]
              simp only [lam, if_neg hai, ↓reduceIte, if_neg hki]
              dsimp only [S]; ring
            · by_cases hki : k = i
              · subst hki
                refine ⟨bilQ0 (fun c => fatPoint j c - fatPoint a c)
                          (fun c => fatPoint k c - fatPoint a c) * δ a ^ 2 * δ j,
                        -S * bilQ0 (fun c => fatPoint j c - fatPoint a c)
                          (fun c => fatPoint k c - fatPoint a c) * δ a ^ 2 * δ j, fun t => ?_⟩
                rw [if_pos ⟨hjk, hja, hka⟩, if_neg (fun h => hai h.1)]
                simp only [lam, if_neg hai, if_neg hji, ↓reduceIte]
                dsimp only [S]; ring
              · refine ⟨0, bilQ0 (fun c => fatPoint j c - fatPoint a c)
                  (fun c => fatPoint k c - fatPoint a c) * δ a ^ 2 * δ j * δ k, fun t => ?_⟩
                rw [if_pos ⟨hjk, hja, hka⟩, if_neg (fun h => hai h.1)]
                simp only [lam, if_neg hai, if_neg hji, if_neg hki]
                ring
        · have hnot : ¬ (a = i ∧ (j : ℕ) < (k : ℕ) ∧ j ≠ a ∧ k ≠ a) := fun h => hcond h.2
          refine ⟨0, 0, fun t => ?_⟩
          simp only [if_neg hcond, if_neg hnot]
          ring
      obtain ⟨r3, r4, hr⟩ := hsub2
      refine ⟨r3, r4, fun t => ?_⟩
      rw [hr t]
      congr 2; congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ hai
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
        simp [hai]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    obtain ⟨r3, r4, h1⟩ := hterm1
    obtain ⟨s3, s4, h2⟩ := hterm2
    refine ⟨r3 + 2 * s3, r4 + 2 * s4, fun t => ?_⟩
    change hStarBary (lam t) = _
    dsimp only [hStarBary]
    rw [h1 t, h2 t, ← hquad_part]
    ring

/-! ## Section 3: Constructive Degree-12 Strictly Positive Multiplier for `J` (`μ_pos(J) ≤ 12`) -/

/-- Local positive definite quadratic `Q(x, y, z, w) = x^2 + y^2 + z^2 + 3 w^2`. -/
def localQ {R : Type*} [CommRing R] (x y z w : R) : R :=
  x ^ 2 + y ^ 2 + z ^ 2 + 3 * w ^ 2

/-- Local quadratic `K(x, y, z, w) = (x^2 + y^2 + z^2)/2 + w^2` (written with `2 K` integral,
or directly over a field `K` where `2 ≠ 0`). -/
def localK {K : Type*} [Field K] (x y z w : K) : K :=
  (x ^ 2 + y ^ 2 + z ^ 2) / 2 + w ^ 2

/-- Twelve cubic polynomials `f_0..f_11` `(POS1)`. -/
def localF12 {R : Type*} [CommRing R] (x y z w : R) (j : Fin 12) : R :=
  match j.val with
  | 0 => x * y ^ 2 - y * z * w
  | 1 => x * z ^ 2 - y * z * w
  | 2 => x * w ^ 2 - y * z * w
  | 3 => y * x ^ 2 - x * z * w
  | 4 => y * z ^ 2 - x * z * w
  | 5 => y * w ^ 2 - x * z * w
  | 6 => z * x ^ 2 - x * y * w
  | 7 => z * y ^ 2 - x * y * w
  | 8 => z * w ^ 2 - x * y * w
  | 9 => x * y * z - w ^ 3
  | 10 => x * y * z - w ^ 3
  | _ => x * y * z - w ^ 3

/-- Matching twelve linear forms `l_0..l_11` `(POS1)` (polymorphic over any `CommRing`
with a distinguished half element `half`). -/
def localL12Ring {R : Type*} [CommRing R] (half : R) (x y z w : R) (j : Fin 12) : R :=
  match j.val with
  | 0 => half * x
  | 1 => half * x
  | 2 => 0
  | 3 => half * y
  | 4 => half * y
  | 5 => 0
  | 6 => half * z
  | 7 => half * z
  | 8 => 0
  | 9 => -w
  | 10 => 0
  | _ => 0

/-- Matching twelve linear forms `l_0..l_11` `(POS1)` over a field. -/
def localL12 {K : Type*} [Field K] (x y z w : K) (j : Fin 12) : K :=
  localL12Ring ((1 : K) / 2) x y z w j

private lemma local_pos1_ring {R : Type*} [CommRing R] (half : R) (h2half : 2 * half = 1)
    (x y z w : R) :
    localQ x y z w * c4Eval x y z w = ∑ j : Fin 12, (localF12 x y z w j) ^ 2 ∧
    c4Eval x y z w = ∑ j : Fin 12, localF12 x y z w j * localL12Ring half x y z w j ∧
    half * (x ^ 2 + y ^ 2 + z ^ 2) + w ^ 2 = ∑ j : Fin 12, (localL12Ring half x y z w j) ^ 2 := by
  have hhalf_sq : half ^ 2 + half ^ 2 = half := by
    calc half ^ 2 + half ^ 2 = (2 * half) * half := by ring
      _ = 1 * half := by rw [h2half]
      _ = half := one_mul half
  refine ⟨?_, ?_, ?_⟩
  · simp only [localQ, localF12, c4Eval, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.val_zero, Fin.val_succ, add_zero]
    ring
  · simp only [localF12, localL12Ring, c4Eval, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.val_zero, Fin.val_succ, add_zero]
    calc x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 + w ^ 4 - 4 * x * y * z * w
        = (2 * half) * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 - 3 * x * y * z * w) +
          (w ^ 4 - x * y * z * w) := by rw [h2half]; ring
      _ = _ := by ring
  · simp only [localL12Ring, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.val_zero, Fin.val_succ, add_zero]
    calc half * (x ^ 2 + y ^ 2 + z ^ 2) + w ^ 2
        = (half ^ 2 + half ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) + w ^ 2 := by rw [hhalf_sq]
      _ = _ := by ring

/-- ** `(POS1)` & `(POS2)` Local Simultaneous Square and Bilinear Identities:**
Over EVERY linearly ordered field `K`:
1. `Q * C_4 = ∑_{j < 12} f_j^2`,
2. `C_4 = ∑_{j < 12} f_j * l_j`,
3. `K = ∑_{j < 12} l_j^2`,
4. `Q - K = 2 (x/2)^2 + 2 (y/2)^2 + 2 (z/2)^2 + 2 w^2`. -/
theorem pos1_pos2_local_identities
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x y z w : K) :
    localQ x y z w * c4Eval x y z w = ∑ j : Fin 12, (localF12 x y z w j) ^ 2 ∧
    c4Eval x y z w = ∑ j : Fin 12, localF12 x y z w j * localL12 x y z w j ∧
    localK x y z w = ∑ j : Fin 12, (localL12 x y z w j) ^ 2 ∧
    localQ x y z w - localK x y z w =
      (x / 2) ^ 2 + (x / 2) ^ 2 + (y / 2) ^ 2 + (y / 2) ^ 2 +
      (z / 2) ^ 2 + (z / 2) ^ 2 + w ^ 2 + w ^ 2 := by
  have h := local_pos1_ring ((1 : K) / 2) (by norm_num) x y z w
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · unfold localK localL12
    rw [← h.2.2]; ring
  · unfold localQ localK; ring

private lemma telescope_fin5 {R : Type*} [CommRing R] (Q K_ : Fin 5 → R) :
    (∏ i : Fin 5, Q i) - (∏ i : Fin 5, K_ i) =
      ∑ i : Fin 5, (Q i - K_ i) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin 5 => j < i), K_ j) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j), Q j) := by
  have hl0 : Finset.univ.filter (fun j : Fin 5 => j < (0 : Fin 5)) = ∅ := by decide
  have hl1 : Finset.univ.filter (fun j : Fin 5 => j < (1 : Fin 5)) = {0} := by decide
  have hl2 : Finset.univ.filter (fun j : Fin 5 => j < (2 : Fin 5)) = {0, 1} := by decide
  have hl3 : Finset.univ.filter (fun j : Fin 5 => j < (3 : Fin 5)) = {0, 1, 2} := by decide
  have hl4 : Finset.univ.filter (fun j : Fin 5 => j < (4 : Fin 5)) = {0, 1, 2, 3} := by decide
  have hr0 : Finset.univ.filter (fun j : Fin 5 => (0 : Fin 5) < j) = {1, 2, 3, 4} := by decide
  have hr1 : Finset.univ.filter (fun j : Fin 5 => (1 : Fin 5) < j) = {2, 3, 4} := by decide
  have hr2 : Finset.univ.filter (fun j : Fin 5 => (2 : Fin 5) < j) = {3, 4} := by decide
  have hr3 : Finset.univ.filter (fun j : Fin 5 => (3 : Fin 5) < j) = {4} := by decide
  have hr4 : Finset.univ.filter (fun j : Fin 5 => (4 : Fin 5) < j) = ∅ := by decide
  rw [Fin.prod_univ_five, Fin.prod_univ_five, Fin.sum_univ_five]
  rw [hl0, hl1, hl2, hl3, hl4, hr0, hr1, hr2, hr3, hr4]
  simp [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]
  ring

/-- ** `(POS4)`, `(POS5)`, `(POS6)`, and `(POS8)` Algebraic Master Identity:**
Over any commutative ring `R` (with `1/4` over a field `K` of char `≠ 2`):
1. Telescoping product identity `∏ Q_i - ∏ K_i = ∑_i (Q_i - K_i) (∏_{j < i} K_j) (∏_{j > i} Q_j)`.
2. `(1 + v^2) (r^2 + (r v - 1)^2) = 1 + (r (1 + v^2) - v)^2`.
3. `((1 + v^2) H + 1) (P + R) = (H P + P + K_*/4) + v^2 H P + H W^2 + (H - K_*/4) + R`. -/
theorem pos4_pos6_pos8_master_identities
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Q K_ : Fin 5 → K) (P r v : K) :
    let H := ∏ i : Fin 5, Q i
    let Kprod := ∏ i : Fin 5, K_ i
    let R_ := r ^ 2 + (r * v - 1) ^ 2
    let W := r * (1 + v ^ 2) - v
    let h := (1 + v ^ 2) * H + 1
    H - Kprod =
      ∑ i : Fin 5, (Q i - K_ i) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin 5 => j < i), K_ j) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j), Q j) ∧
    (1 + v ^ 2) * R_ = 1 + W ^ 2 ∧
    h * (P + R_) =
      (H * P + P + Kprod / 4) + v ^ 2 * H * P + H * W ^ 2 +
      (3 / 4 * H + (H - Kprod) / 4) + R_ := by
  intro H Kprod R_ W h
  refine ⟨telescope_fin5 Q K_, ?_, ?_⟩
  · dsimp only [R_, W]; ring
  · dsimp only [h, R_, W]; ring

/-- Multivariate sum of squares in 7 variables `(s, z_0, z_1, z_2, z_3, r, v)`. -/
noncomputable def sos7 {K : Type*} [CommRing K] (fs : List (MvPolynomial (Fin 7) K)) :
    MvPolynomial (Fin 7) K :=
  (fs.map fun f => f ^ 2).sum

lemma sos7_add {K : Type*} [CommRing K] (fs gs : List (MvPolynomial (Fin 7) K)) :
    sos7 (fs ++ gs) = sos7 fs + sos7 gs := by
  simp [sos7]

private lemma sos7_mul_single {K : Type*} [CommRing K]
    (f : MvPolynomial (Fin 7) K) (gs : List (MvPolynomial (Fin 7) K)) :
    sos7 (gs.map (fun g => f * g)) = f ^ 2 * sos7 gs := by
  induction gs with
  | nil => simp [sos7]
  | cons g gs' ihg =>
      simp only [sos7, List.map_cons, List.sum_cons] at ihg ⊢
      rw [ihg]; ring

/-- Finite sums of squares in `K[s, z, r, v]` are closed under multiplication. -/
lemma sos7_mul {K : Type*} [CommRing K] (fs gs : List (MvPolynomial (Fin 7) K)) :
    ∃ hs : List (MvPolynomial (Fin 7) K), sos7 hs = sos7 fs * sos7 gs := by
  induction fs with
  | nil => exact ⟨[], by simp [sos7]⟩
  | cons f rest ih =>
      obtain ⟨hs, hhs⟩ := ih
      refine ⟨gs.map (fun g => f * g) ++ hs, ?_⟩
      rw [sos7_add, hhs, sos7_mul_single]
      simp only [sos7, List.map_cons, List.sum_cons]
      ring

/-- Finite sum of SOS polynomials is SOS. -/
lemma sos7_finset_sum {K : Type*} [CommRing K] {ι : Type*} (S : Finset ι)
    (F : ι → MvPolynomial (Fin 7) K)
    (hF : ∀ i ∈ S, ∃ fs : List (MvPolynomial (Fin 7) K), sos7 fs = F i) :
    ∃ fs : List (MvPolynomial (Fin 7) K), sos7 fs = ∑ i ∈ S, F i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp [sos7]⟩
  | @insert a s ha ih =>
      obtain ⟨fa, hfa⟩ := hF a (Finset.mem_insert_self a s)
      obtain ⟨fs, hfs⟩ := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
      refine ⟨fa ++ fs, ?_⟩
      rw [sos7_add, hfa, hfs, Finset.sum_insert ha]

/-- Finite product of SOS polynomials is SOS. -/
lemma sos7_finset_prod {K : Type*} [CommRing K] {ι : Type*} (S : Finset ι)
    (F : ι → MvPolynomial (Fin 7) K)
    (hF : ∀ i ∈ S, ∃ fs : List (MvPolynomial (Fin 7) K), sos7 fs = F i) :
    ∃ fs : List (MvPolynomial (Fin 7) K), sos7 fs = ∏ i ∈ S, F i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[1], by simp [sos7]⟩
  | @insert a s ha ih =>
      obtain ⟨fa, hfa⟩ := hF a (Finset.mem_insert_self a s)
      obtain ⟨fs, hfs⟩ := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
      obtain ⟨fp, hfp⟩ := sos7_mul fa fs
      refine ⟨fp, ?_⟩
      rw [hfp, hfa, hfs, Finset.prod_insert ha]

/-- 7-variable homogeneous product `P(s, z) = ∏_{i < 5} C_4(z - s a_i)` in `MvPolynomial (Fin 7) K`. -/
noncomputable def pPoly7 (K : Type*) [CommRing K] : MvPolynomial (Fin 7) K :=
  ∏ i : Fin 5,
    c4Eval (X 1 - C (fatPoint i 0) * X 0)
           (X 2 - C (fatPoint i 1) * X 0)
           (X 3 - C (fatPoint i 2) * X 0)
           (X 4 - C (fatPoint i 3) * X 0)

/-- 7-variable strictly positive lift `J(s, z, r, v) = P(s, z) + r^2 + (r v - 1)^2`. -/
noncomputable def jPoly7 (K : Type*) [CommRing K] : MvPolynomial (Fin 7) K :=
  pPoly7 K + X 5 ^ 2 + (X 5 * X 6 - 1) ^ 2

private lemma eval_jPoly7_inv {K : Type*} [Field K] (z : Fin 4 → K) {t : K} (ht : t ≠ 0) :
    eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] (jPoly7 K) = eval z (p5Poly K) + t ^ 2 := by
  have h0 : (![1, z 0, z 1, z 2, z 3, t, t⁻¹] : Fin 7 → K) 0 = 1 := rfl
  have h1 : (![1, z 0, z 1, z 2, z 3, t, t⁻¹] : Fin 7 → K) 1 = z 0 := rfl
  have h2 : (![1, z 0, z 1, z 2, z 3, t, t⁻¹] : Fin 7 → K) 2 = z 1 := rfl
  have h3 : (![1, z 0, z 1, z 2, z 3, t, t⁻¹] : Fin 7 → K) 3 = z 2 := rfl
  have h4 : (![1, z 0, z 1, z 2, z 3, t, t⁻¹] : Fin 7 → K) 4 = z 3 := rfl
  have h5 : (![1, z 0, z 1, z 2, z 3, t, t⁻¹] : Fin 7 → K) 5 = t := rfl
  have h6 : (![1, z 0, z 1, z 2, z 3, t, t⁻¹] : Fin 7 → K) 6 = t⁻¹ := rfl
  have hp : eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] (pPoly7 K) = eval z (p5Poly K) := by
    simp only [pPoly7, p5Poly, c4ShiftedPoly, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [c4Eval, c4Poly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_add,
      map_mul, map_pow, map_ofNat, aeval_X, eval_X, eval_C, h0, h1, h2, h3, h4, mul_one]
  simp only [jPoly7, map_add, map_pow, map_sub, map_one, map_mul, eval_X, h5, h6,
    mul_inv_cancel₀ ht, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero, hp]

/-- 7-variable degree-12 strictly positive multiplier `h = (1 + v^2) * ∏_{i < 5} Q(z - s a_i) + 1`. -/
noncomputable def posMultDeg12 (K : Type*) [CommRing K] : MvPolynomial (Fin 7) K :=
  (1 + X 6 ^ 2) *
    (∏ i : Fin 5,
      localQ (X 1 - C (fatPoint i 0) * X 0)
             (X 2 - C (fatPoint i 1) * X 0)
             (X 3 - C (fatPoint i 2) * X 0)
             (X 4 - C (fatPoint i 3) * X 0)) + 1

/-- Explicit total-degree certificate `(posMultDeg12 K).totalDegree ≤ 12`. -/
theorem posMultDeg12_totalDegree_le (K : Type*) [CommRing K] :
    (posMultDeg12 K).totalDegree ≤ 12 := by
  have hX_le : ∀ i : Fin 7, (X i : MvPolynomial (Fin 7) K).totalDegree ≤ 1 := by
    intro i
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun s hs => ?_
    have hne := mem_support_iff.mp hs
    rw [MvPolynomial.coeff_X] at hne
    by_cases h : Finsupp.single i 1 = s
    · subst h; simp
    · exact absurd (if_neg h) hne
  have hlin : ∀ (i : Fin 7) (c : K), (X i - C c * X (0 : Fin 7) : MvPolynomial (Fin 7) K).totalDegree ≤ 1 := by
    intro i c
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (hX_le i) ?_)
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hX_le 0
  have hsq : ∀ (p : MvPolynomial (Fin 7) K), p.totalDegree ≤ 1 → (p ^ 2).totalDegree ≤ 2 := by
    intro p hp
    exact le_trans (MvPolynomial.totalDegree_pow p 2) (by omega)
  have hQ : ∀ i : Fin 5,
      (localQ (X 1 - C (fatPoint i 0) * X 0)
              (X 2 - C (fatPoint i 1) * X 0)
              (X 3 - C (fatPoint i 2) * X 0)
              (X 4 - C (fatPoint i 3) * X 0) : MvPolynomial (Fin 7) K).totalDegree ≤ 2 := by
    intro i
    unfold localQ
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · exact hsq _ (hlin 1 _)
        · exact hsq _ (hlin 2 _)
      · exact hsq _ (hlin 3 _)
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have h3 : (3 : MvPolynomial (Fin 7) K).totalDegree = 0 := by
        rw [show (3 : MvPolynomial (Fin 7) K) = C (3 : K) from (map_ofNat C 3).symm,
          MvPolynomial.totalDegree_C]
      rw [h3, zero_add]
      exact hsq _ (hlin 4 _)
  have hprod : (∏ i : Fin 5,
      localQ (X 1 - C (fatPoint i 0) * X 0)
             (X 2 - C (fatPoint i 1) * X 0)
             (X 3 - C (fatPoint i 2) * X 0)
             (X 4 - C (fatPoint i 3) * X 0) : MvPolynomial (Fin 7) K).totalDegree ≤ 10 := by
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    calc ∑ i : Fin 5, _ ≤ ∑ _i : Fin 5, 2 := Finset.sum_le_sum fun i _ => hQ i
      _ = 10 := by simp
  have hv : (1 + X (6 : Fin 7) ^ 2 : MvPolynomial (Fin 7) K).totalDegree ≤ 2 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · rw [show (1 : MvPolynomial (Fin 7) K) = C (1 : K) from (map_one C).symm,
        MvPolynomial.totalDegree_C]; omega
    · exact le_trans (MvPolynomial.totalDegree_pow _ 2) (by have := hX_le 6; omega)
  unfold posMultDeg12
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add hv hprod)
  · rw [show (1 : MvPolynomial (Fin 7) K) = C (1 : K) from (map_one C).symm,
      MvPolynomial.totalDegree_C]; omega

/-- ** H2b Constructive Upper Bound (`μ_pos(J) ≤ 12`):**
Over EVERY linearly ordered field `K`:
1. `(posMultDeg12 K).totalDegree ≤ 12`,
2. `∀ x : Fin 7 → K, 1 ≤ eval x (posMultDeg12 K)` (independent strict positivity `h ≥ 1`),
3. `∃ fs, sos7 fs = posMultDeg12 K * jPoly7 K` (explicit finite rational SOS numerator!). -/
theorem positive_lift_deg12_sos
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (posMultDeg12 K).totalDegree ≤ 12 ∧
    (∀ x : Fin 7 → K, 1 ≤ eval x (posMultDeg12 K)) ∧
    (∃ fs : List (MvPolynomial (Fin 7) K), sos7 fs = posMultDeg12 K * jPoly7 K) := by
  refine ⟨posMultDeg12_totalDegree_le K, ?_⟩
  let shiftX : Fin 5 → MvPolynomial (Fin 7) K := fun i => X 1 - C (fatPoint i 0) * X 0
  let shiftY : Fin 5 → MvPolynomial (Fin 7) K := fun i => X 2 - C (fatPoint i 1) * X 0
  let shiftZ : Fin 5 → MvPolynomial (Fin 7) K := fun i => X 3 - C (fatPoint i 2) * X 0
  let shiftW : Fin 5 → MvPolynomial (Fin 7) K := fun i => X 4 - C (fatPoint i 3) * X 0
  let Qp : Fin 5 → MvPolynomial (Fin 7) K := fun i => localQ (shiftX i) (shiftY i) (shiftZ i) (shiftW i)
  let Kp : Fin 5 → MvPolynomial (Fin 7) K := fun i =>
    C ((1 : K) / 2) * (shiftX i ^ 2 + shiftY i ^ 2 + shiftZ i ^ 2) + shiftW i ^ 2
  let Hp : MvPolynomial (Fin 7) K := ∏ i : Fin 5, Qp i
  let Kprod : MvPolynomial (Fin 7) K := ∏ i : Fin 5, Kp i
  have hQ_sos : ∀ i : Fin 5, ∃ fs : List (MvPolynomial (Fin 7) K), sos7 fs = Qp i := by
    intro i
    refine ⟨[shiftX i, shiftY i, shiftZ i, shiftW i, shiftW i, shiftW i], ?_⟩
    simp only [sos7, Qp, localQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  have hK_sos : ∀ i : Fin 5, ∃ fs : List (MvPolynomial (Fin 7) K), sos7 fs = Kp i := by
    intro i
    refine ⟨[C ((1 : K) / 2) * shiftX i, C ((1 : K) / 2) * shiftX i,
             C ((1 : K) / 2) * shiftY i, C ((1 : K) / 2) * shiftY i,
             C ((1 : K) / 2) * shiftZ i, C ((1 : K) / 2) * shiftZ i,
             shiftW i], ?_⟩
    simp only [sos7, Kp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hhalf : (C ((1 : K) / 2) : MvPolynomial (Fin 7) K) ^ 2 + C ((1 : K) / 2) ^ 2 = C ((1 : K) / 2) := by
      rw [← map_pow, ← map_add]; congr 1; norm_num
    calc _ = (C ((1 : K) / 2) ^ 2 + C ((1 : K) / 2) ^ 2) * (shiftX i ^ 2 + shiftY i ^ 2 + shiftZ i ^ 2) +
          shiftW i ^ 2 := by ring
      _ = C ((1 : K) / 2) * (shiftX i ^ 2 + shiftY i ^ 2 + shiftZ i ^ 2) + shiftW i ^ 2 := by rw [hhalf]
  have hQK_sos : ∀ i : Fin 5, ∃ fs : List (MvPolynomial (Fin 7) K), sos7 fs = Qp i - Kp i := by
    intro i
    refine ⟨[C ((1 : K) / 2) * shiftX i, C ((1 : K) / 2) * shiftX i,
             C ((1 : K) / 2) * shiftY i, C ((1 : K) / 2) * shiftY i,
             C ((1 : K) / 2) * shiftZ i, C ((1 : K) / 2) * shiftZ i,
             shiftW i, shiftW i], ?_⟩
    simp only [sos7, Qp, Kp, localQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hhalf : (C ((1 : K) / 2) : MvPolynomial (Fin 7) K) ^ 2 + C ((1 : K) / 2) ^ 2 = C ((1 : K) / 2) := by
      rw [← map_pow, ← map_add]; congr 1; norm_num
    have hone : (1 : MvPolynomial (Fin 7) K) - C ((1 : K) / 2) = C ((1 : K) / 2) := by
      rw [← map_one C, ← map_sub]; congr 1; norm_num
    calc _ = (C ((1 : K) / 2) ^ 2 + C ((1 : K) / 2) ^ 2) * (shiftX i ^ 2 + shiftY i ^ 2 + shiftZ i ^ 2) +
          2 * shiftW i ^ 2 := by ring
      _ = C ((1 : K) / 2) * (shiftX i ^ 2 + shiftY i ^ 2 + shiftZ i ^ 2) + 2 * shiftW i ^ 2 := by rw [hhalf]
      _ = (1 - C ((1 : K) / 2)) * (shiftX i ^ 2 + shiftY i ^ 2 + shiftZ i ^ 2) + 2 * shiftW i ^ 2 := by rw [hone]
      _ = shiftX i ^ 2 + shiftY i ^ 2 + shiftZ i ^ 2 + 3 * shiftW i ^ 2 -
          (C ((1 : K) / 2) * (shiftX i ^ 2 + shiftY i ^ 2 + shiftZ i ^ 2) + shiftW i ^ 2) := by ring
  constructor
  · -- Part 1: Independent strict positivity `h ≥ 1`.
    intro x
    simp only [posMultDeg12, map_add, map_mul, map_one, map_pow, map_prod, eval_X]
    have hprod_nn : 0 ≤ ∏ i : Fin 5,
        eval x (localQ (shiftX i) (shiftY i) (shiftZ i) (shiftW i)) := by
      refine Finset.prod_nonneg fun i _ => ?_
      simp only [localQ, map_add, map_mul, map_pow, map_ofNat]
      nlinarith [sq_nonneg (eval x (shiftX i)), sq_nonneg (eval x (shiftY i)),
        sq_nonneg (eval x (shiftZ i)), sq_nonneg (eval x (shiftW i))]
    have hv_nn : 0 ≤ 1 + (x 6) ^ 2 := by nlinarith [sq_nonneg (x 6)]
    nlinarith [mul_nonneg hv_nn hprod_nn]
  · -- Part 2: Explicit finite SOS witness for `posMultDeg12 K * jPoly7 K`.
    -- Tensor index `ν : Fin 5 → Fin 12`, `F_ν = ∏_i f_{ν i}(X_i)`, `L_ν = ∏_i l_{ν i}(X_i)`.
    let localLp : Fin 5 → Fin 12 → MvPolynomial (Fin 7) K := fun i j =>
      localL12Ring (C ((1 : K) / 2)) (shiftX i) (shiftY i) (shiftZ i) (shiftW i) j
    let localFp : Fin 5 → Fin 12 → MvPolynomial (Fin 7) K := fun i j =>
      localF12 (shiftX i) (shiftY i) (shiftZ i) (shiftW i) j
    let Fν : (Fin 5 → Fin 12) → MvPolynomial (Fin 7) K := fun ν => ∏ i : Fin 5, localFp i (ν i)
    let Lν : (Fin 5 → Fin 12) → MvPolynomial (Fin 7) K := fun ν => ∏ i : Fin 5, localLp i (ν i)
    have h2half : (2 : MvPolynomial (Fin 7) K) * C ((1 : K) / 2) = 1 := by
      rw [← map_ofNat C 2, ← map_mul]; simp
    have hlocal_all : ∀ i : Fin 5,
        Qp i * c4Eval (shiftX i) (shiftY i) (shiftZ i) (shiftW i) = ∑ j : Fin 12, (localFp i j) ^ 2 ∧
        c4Eval (shiftX i) (shiftY i) (shiftZ i) (shiftW i) = ∑ j : Fin 12, localFp i j * localLp i j ∧
        Kp i = ∑ j : Fin 12, (localLp i j) ^ 2 :=
      fun i => local_pos1_ring (C ((1 : K) / 2)) h2half (shiftX i) (shiftY i) (shiftZ i) (shiftW i)
    have hlocal_F2 := fun i => (hlocal_all i).1
    have hlocal_FL := fun i => (hlocal_all i).2.1
    have hlocal_L2 := fun i => (hlocal_all i).2.2
    have hsum_F2 : ∑ ν : Fin 5 → Fin 12, (Fν ν) ^ 2 = Hp * pPoly7 K := by
      have h1 : ∀ ν : Fin 5 → Fin 12, (Fν ν) ^ 2 = ∏ i : Fin 5, (localFp i (ν i)) ^ 2 := by
        intro ν; simp [Fν, Finset.prod_pow]
      simp_rw [h1]
      rw [← Fintype.prod_sum (fun i j => (localFp i j) ^ 2)]
      dsimp only [Hp]; unfold pPoly7
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => (hlocal_F2 i).symm
    have hsum_FL : ∑ ν : Fin 5 → Fin 12, Fν ν * Lν ν = pPoly7 K := by
      have h1 : ∀ ν : Fin 5 → Fin 12, Fν ν * Lν ν = ∏ i : Fin 5, (localFp i (ν i) * localLp i (ν i)) := by
        intro ν; simp [Fν, Lν, Finset.prod_mul_distrib]
      simp_rw [h1]
      rw [← Fintype.prod_sum (fun i j => localFp i j * localLp i j)]
      refine Finset.prod_congr rfl fun i _ => (hlocal_FL i).symm
    have hsum_L2 : ∑ ν : Fin 5 → Fin 12, (Lν ν) ^ 2 = Kprod := by
      have h1 : ∀ ν : Fin 5 → Fin 12, (Lν ν) ^ 2 = ∏ i : Fin 5, (localLp i (ν i)) ^ 2 := by
        intro ν; simp [Lν, Finset.prod_pow]
      simp_rw [h1]
      rw [← Fintype.prod_sum (fun i j => (localLp i j) ^ 2)]
      refine Finset.prod_congr rfl fun i _ => (hlocal_L2 i).symm
    -- Build SOS witnesses for each of the 5 terms of `(POS8)`!
    obtain ⟨f_t1, hf_t1⟩ := sos7_finset_sum Finset.univ
      (fun ν : Fin 5 → Fin 12 => (Fν ν + C ((1 : K) / 2) * Lν ν) ^ 2)
      (fun ν _ => ⟨[Fν ν + C ((1 : K) / 2) * Lν ν], by simp [sos7]⟩)
    obtain ⟨f_t2, hf_t2⟩ := sos7_finset_sum Finset.univ
      (fun ν : Fin 5 → Fin 12 => (X 6 * Fν ν) ^ 2)
      (fun ν _ => ⟨[X 6 * Fν ν], by simp [sos7]⟩)
    obtain ⟨f_H, hf_H⟩ := sos7_finset_prod Finset.univ Qp (fun i _ => hQ_sos i)
    let Wp : MvPolynomial (Fin 7) K := X 5 * (1 + X 6 ^ 2) - X 6
    obtain ⟨f_HW2, hf_HW2⟩ := sos7_mul f_H [Wp]
    -- Telescoping `H - Kprod` is SOS:
    have htele_eq : Hp - Kprod =
        ∑ i : Fin 5, (Qp i - Kp i) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin 5 => j < i), Kp j) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j), Qp j) :=
      telescope_fin5 Qp Kp
    obtain ⟨f_HK, hf_HK⟩ := sos7_finset_sum Finset.univ
      (fun i : Fin 5 => (Qp i - Kp i) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin 5 => j < i), Kp j) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j), Qp j))
      (fun i _ => by
        obtain ⟨a, ha⟩ := hQK_sos i
        obtain ⟨b, hb⟩ := sos7_finset_prod _ Kp (fun j _ => hK_sos j)
        obtain ⟨c, hc⟩ := sos7_finset_prod _ Qp (fun j _ => hQ_sos j)
        obtain ⟨ab, hab⟩ := sos7_mul a b
        obtain ⟨abc, habc⟩ := sos7_mul ab c
        exact ⟨abc, by rw [habc, hab, ha, hb, hc]⟩)
    obtain ⟨f_34H, hf_34H⟩ := sos7_mul [C ((1 : K) / 2), C ((1 : K) / 2), C ((1 : K) / 2)] f_H
    obtain ⟨f_14HK, hf_14HK⟩ := sos7_mul [C ((1 : K) / 2)] f_HK
    let f_R : List (MvPolynomial (Fin 7) K) := [X 5, X 5 * X 6 - 1]
    refine ⟨f_t1 ++ f_t2 ++ f_HW2 ++ f_34H ++ f_14HK ++ f_R, ?_⟩
    simp only [sos7_add]
    have hsq1 : ∑ ν : Fin 5 → Fin 12, (Fν ν + C ((1 : K) / 2) * Lν ν) ^ 2 =
        Hp * pPoly7 K + pPoly7 K + C ((1 : K) / 2) ^ 2 * Kprod := by
      have hexp : ∀ ν : Fin 5 → Fin 12,
          (Fν ν + C ((1 : K) / 2) * Lν ν) ^ 2 =
            (Fν ν) ^ 2 + (2 * C ((1 : K) / 2)) * (Fν ν * Lν ν) + C ((1 : K) / 2) ^ 2 * (Lν ν) ^ 2 := by
        intro ν; ring
      simp_rw [hexp, h2half, one_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum_F2, hsum_FL, hsum_L2]
    have hsq2 : ∑ ν : Fin 5 → Fin 12, (X 6 * Fν ν) ^ 2 = X 6 ^ 2 * (Hp * pPoly7 K) := by
      have hexp : ∀ ν : Fin 5 → Fin 12, (X 6 * Fν ν) ^ 2 = X 6 ^ 2 * (Fν ν) ^ 2 := by intro ν; ring
      simp_rw [hexp, ← Finset.mul_sum, hsum_F2]
    have h34_eq : sos7 [C ((1 : K) / 2), C ((1 : K) / 2), C ((1 : K) / 2)] =
        (1 : MvPolynomial (Fin 7) K) - C ((1 : K) / 2) ^ 2 := by
      simp only [sos7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [← map_pow, ← map_add, ← map_add, ← map_one C, ← map_sub]
      congr 1; norm_num
    have h14_eq : sos7 [C ((1 : K) / 2)] = C ((1 : K) / 2) ^ 2 := by
      simp [sos7]
    have hW_eq : sos7 [Wp] = Wp ^ 2 := by simp [sos7]
    have hR_eq : sos7 f_R = X 5 ^ 2 + (X 5 * X 6 - 1) ^ 2 := by simp [sos7, f_R]
    rw [hf_t1, hf_t2, hf_HW2, hf_34H, hf_14HK, hf_H, hf_HK, hsq1, hsq2, hW_eq, h34_eq, h14_eq, hR_eq, ← htele_eq]
    change (Hp * pPoly7 K + pPoly7 K + C ((1 : K) / 2) ^ 2 * Kprod) +
      X 6 ^ 2 * (Hp * pPoly7 K) + Hp * Wp ^ 2 +
      (1 - C ((1 : K) / 2) ^ 2) * Hp + C ((1 : K) / 2) ^ 2 * (Hp - Kprod) +
      (X 5 ^ 2 + (X 5 * X 6 - 1) ^ 2) =
      ((1 + X 6 ^ 2) * Hp + 1) * (pPoly7 K + X 5 ^ 2 + (X 5 * X 6 - 1) ^ 2)
    dsimp only [Wp]
    ring

/-! ## Section 4: Universal All-Degree `v`-Independence Obstruction & Degree-4 Exclusion (`μ_pos(J) ≥ 6`) -/

/-- Cleared Laurent substitution `r ↦ t, v ↦ t^{-1}, s ↦ 1` multiplied by `t^M` into the
ordinary polynomial ring `(MvPolynomial (Fin 4) K)[X]` (ZERO `LaurentPolynomial` imports!).
Valid whenever every monomial `e ∈ f.support` satisfies `e 6 ≤ M`. -/
noncomputable def clearVSubst {K : Type*} [CommRing K] (M : ℕ) (f : MvPolynomial (Fin 7) K) :
    Polynomial (MvPolynomial (Fin 4) K) :=
  ∑ e ∈ f.support,
    Polynomial.C (monomial (Finsupp.equivFunOnFinite.symm ![e 1, e 2, e 3, e 4]) (coeff e f)) *
      Polynomial.X ^ (M + e 5 - e 6)

private lemma clearVSubst_eval_nonneg_aux {K : Type*} [CommRing K]
    (M : ℕ) (f : MvPolynomial (Fin 7) K) :
    clearVSubst M f =
      ∑ e ∈ f.support,
        Polynomial.monomial (M + e 5 - e 6)
          (monomial (Finsupp.equivFunOnFinite.symm ![e 1, e 2, e 3, e 4]) (coeff e f)) := by
  unfold clearVSubst
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Polynomial.C_mul_X_pow_eq_monomial]

/-- Evaluates `clearVSubst M f` at any nonzero `t ∈ K` and `z : Fin 4 → K`:
`eval z ((clearVSubst M f).eval (C t)) = t^M * eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] f`
whenever every monomial of `f` has `v`-degree `e 6 ≤ M`. -/
private lemma eval_clearVSubst {K : Type*} [Field K]
    (M : ℕ) (f : MvPolynomial (Fin 7) K) (hM : ∀ e ∈ f.support, e 6 ≤ M)
    (z : Fin 4 → K) (t : K) (ht : t ≠ 0) :
    eval z ((clearVSubst M f).eval (C t)) =
      t ^ M * eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] f := by
  unfold clearVSubst
  rw [Polynomial.eval_finsetSum, map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have heM : e 6 ≤ M := hM e he
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    map_mul, map_pow, eval_C, eval_monomial]
  have hprod4 :
      (Finsupp.equivFunOnFinite.symm ![e 1, e 2, e 3, e 4]).prod (fun i n => z i ^ n) =
        z 0 ^ e 1 * z 1 ^ e 2 * z 2 ^ e 3 * z 3 ^ e 4 := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Fin.prod_univ_four]
  have hprod7 :
      (∏ i : Fin 7, (![1, z 0, z 1, z 2, z 3, t, t⁻¹] : Fin 7 → K) i ^ e i) =
        z 0 ^ e 1 * z 1 ^ e 2 * z 2 ^ e 3 * z 3 ^ e 4 * t ^ e 5 * (t⁻¹) ^ e 6 := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    change 1 ^ e 0 * (z 0 ^ e 1 * (z 1 ^ e 2 * (z 2 ^ e 3 * (z 3 ^ e 4 * (t ^ e 5 * (t⁻¹ ^ e 6 * 1)))))) = _
    ring
  rw [hprod4, hprod7]
  have htpow : t ^ (M + e 5 - e 6) = t ^ M * t ^ e 5 * (t⁻¹) ^ e 6 := by
    have hadd : M + e 5 - e 6 + e 6 = M + e 5 := by omega
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero (e 6) ht), ← pow_add, hadd, pow_add]
  rw [htpow]; ring

private lemma eval_clearVSubst_sos {K : Type*} [Field K]
    (M : ℕ) (fs : List (MvPolynomial (Fin 7) K))
    (hM : ∀ f ∈ fs, ∀ e ∈ f.support, e 6 ≤ M)
    (z : Fin 4 → K) (t : K) (ht : t ≠ 0) :
    eval z (((fs.map (clearVSubst M)).map fun g => g ^ 2).sum.eval (C t)) =
      t ^ (2 * M) * eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] (sos7 fs) := by
  induction fs with
  | nil => simp [sos7]
  | cons f rest ih =>
      simp only [List.map_cons, List.sum_cons, Polynomial.eval_add, Polynomial.eval_pow,
        map_add, map_pow, sos7]
      have hf := eval_clearVSubst M f (hM f (by simp)) z t ht
      have hrest := ih (fun g hg => hM g (List.mem_cons_of_mem f hg))
      rw [hf, hrest]
      have hpow : (t ^ M) ^ 2 = t ^ (2 * M) := by rw [← pow_mul, mul_comm]
      calc (t ^ M * eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] f) ^ 2 +
            t ^ (2 * M) * eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] (sos7 rest)
          = (t ^ M) ^ 2 * (eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] f) ^ 2 +
            t ^ (2 * M) * eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] (sos7 rest) := by ring
        _ = t ^ (2 * M) * ((eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] f) ^ 2 +
            eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] (sos7 rest)) := by rw [hpow]; ring

private lemma fin7_finsupp_ext {e e' : Fin 7 →₀ ℕ}
    (h0 : e 0 = e' 0) (h1 : e 1 = e' 1) (h2 : e 2 = e' 2) (h3 : e 3 = e' 3)
    (h4 : e 4 = e' 4) (h5 : e 5 = e' 5) (h6 : e 6 = e' 6) : e = e' := by
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-- Multiplicativity of `clearVSubst` over any linearly ordered field `K` (characteristic 0,
hence infinite: two polynomials in `(K[z])[t]` agreeing at all nonzero `t` and all `z` are equal!). -/
private lemma poly_mv4_eq_of_eval_eq
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P Q : Polynomial (MvPolynomial (Fin 4) K))
    (heq : ∀ (z : Fin 4 → K) (t : K), t ≠ 0 → eval z (P.eval (C t)) = eval z (Q.eval (C t))) :
    P = Q := by
  -- First show `P.coeff k = Q.coeff k` for all `k` via evaluation at `z`, then finite roots in `t`!
  have hcoeff_eval : ∀ (z : Fin 4 → K) (k : ℕ), eval z (P.coeff k) = eval z (Q.coeff k) := by
    intro z k
    let pz : Polynomial K := P.map (eval z)
    let qz : Polynomial K := Q.map (eval z)
    have hdiff : pz - qz = 0 := by
      by_contra hne
      let S : Finset K := (Finset.range ((pz - qz).natDegree + 1)).image (fun n : ℕ => (n : K) + 1)
      have hinj : Set.InjOn (fun n : ℕ => (n : K) + 1) (Finset.range ((pz - qz).natDegree + 1) : Set ℕ) := by
        intro a _ b _ hab
        exact Nat.cast_injective (by linarith : (a : K) = (b : K))
      have hcard : S.card = (pz - qz).natDegree + 1 := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      have hsub : S ⊆ (pz - qz).roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
        have ht_ne : (n : K) + 1 ≠ 0 :=
          (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one).ne'
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub]
        have hevP : pz.eval ((n : K) + 1) = eval z (P.eval (C ((n : K) + 1))) := by
          have h1 := Polynomial.hom_eval₂ P (RingHom.id _) (eval z) (C ((n : K) + 1))
          rw [eval_C, RingHom.comp_id] at h1
          exact (Polynomial.eval_map (eval z) ((n : K) + 1)).trans h1.symm
        have hevQ : qz.eval ((n : K) + 1) = eval z (Q.eval (C ((n : K) + 1))) := by
          have h1 := Polynomial.hom_eval₂ Q (RingHom.id _) (eval z) (C ((n : K) + 1))
          rw [eval_C, RingHom.comp_id] at h1
          exact (Polynomial.eval_map (eval z) ((n : K) + 1)).trans h1.symm
        rw [hevP, hevQ, heq z ((n : K) + 1) ht_ne, sub_self]
      have hle := Finset.card_le_card hsub
      have hroot_le : (pz - qz).roots.toFinset.card ≤ (pz - qz).natDegree :=
        le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)
      omega
    have hpz_eq : pz = qz := sub_eq_zero.mp hdiff
    have hc := congrArg (fun r => r.coeff k) hpz_eq
    simpa [pz, qz] using hc
  apply Polynomial.ext
  intro k
  exact mvPoly_funext (fun z => hcoeff_eval z k)

/-- Every polynomial `f ∈ K[s, z, r, v]` has a finite `v`-degree bound `M`. -/
private lemma exists_v_deg_bound {K : Type*} [CommRing K] (f : MvPolynomial (Fin 7) K) :
    ∃ M : ℕ, ∀ e ∈ f.support, e 6 ≤ M :=
  ⟨f.support.sup (fun s => s 6), fun _ he => Finset.le_sup (f := fun s : Fin 7 →₀ ℕ => s 6) he⟩

private lemma exists_list_v_deg_bound {K : Type*} [CommRing K] (fs : List (MvPolynomial (Fin 7) K)) :
    ∃ M : ℕ, ∀ f ∈ fs, ∀ e ∈ f.support, e 6 ≤ M := by
  induction fs with
  | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | cons f rest ih =>
      obtain ⟨M₁, hM₁⟩ := exists_v_deg_bound f
      obtain ⟨M₂, hM₂⟩ := ih
      refine ⟨max M₁ M₂, fun g hg e he => ?_⟩
      rcases List.mem_cons.mp hg with rfl | hr
      · exact le_trans (hM₁ e he) (le_max_left _ _)
      · exact le_trans (hM₂ g hr e he) (le_max_right _ _)

/-- **Core Lowest-`t`-Coefficient SOS Extraction Lemma (Over Every Ordered Field `K`):**
In `Polynomial (MvPolynomial (Fin 4) K)`, if `∑ f_k^2 = X^(2 * m) * Q`, then
`Q.coeff 0` is a sum of squares in `MvPolynomial (Fin 4) K` (`∃ gs, sos4 gs = Q.coeff 0`)! -/
private lemma lowest_coeff_sos_of_t_pow_mul
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (fs : List (Polynomial (MvPolynomial (Fin 4) K)))
    (m : ℕ) (Q : Polynomial (MvPolynomial (Fin 4) K))
    (heq : (fs.map fun f => f ^ 2).sum = Polynomial.X ^ (2 * m) * Q) :
    ∃ gs : List (MvPolynomial (Fin 4) K), sos4 gs = Q.coeff 0 := by
  -- Prove by strong induction on `k < m` that every `f ∈ fs` has `f.coeff k = 0`.
  have hvan : ∀ k < m, ∀ f ∈ fs, f.coeff k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        -- Extract `coeff (2 * k)` of `heq`: since `2 * k < 2 * m`, RHS coeff is 0,
        -- while LHS coeff is `∑ f ∈ fs, (f.coeff k)^2`!
        have hlhs_coeff : ((fs.map fun f => f ^ 2).sum).coeff (2 * k) =
            sos4 (fs.map fun f => f.coeff k) := by
          have hsq : ∀ f ∈ fs, (f ^ 2).coeff (2 * k) = (f.coeff k) ^ 2 := by
            intro f hf
            rw [sq, Polynomial.coeff_mul]
            rw [Finset.sum_eq_single (k, k)]
            · ring
            · intro ⟨a, b⟩ hab hne
              rw [Finset.mem_antidiagonal] at hab
              have hne_ab : a ≠ k ∨ b ≠ k := by
                by_contra hall
                push Not at hall
                exact hne (Prod.ext hall.1 hall.2)
              have hlt : a < k ∨ b < k := by omega
              rcases hlt with ha | hb
              · rw [ih a ha (lt_trans ha hk) f hf, zero_mul]
              · rw [ih b hb (lt_trans hb hk) f hf, mul_zero]
            · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem
          clear heq hk ih
          induction fs with
          | nil => simp [sos4]
          | cons f rest ihr =>
              simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, sos4] at ihr ⊢
              rw [hsq f (by simp), ihr (fun g hg => hsq g (List.mem_cons_of_mem f hg))]
        have hrhs_coeff : (Polynomial.X ^ (2 * m) * Q).coeff (2 * k) = 0 := by
          rw [Polynomial.coeff_X_pow_mul']
          exact if_neg (by omega)
        have hsos0 : sos4 (fs.map fun f => f.coeff k) = 0 := by
          rw [← hlhs_coeff, heq, hrhs_coeff]
        intro f hf
        apply mvPoly_funext
        intro z
        rw [map_zero]
        have hev0 : eval z (sos4 (fs.map fun f => f.coeff k)) = 0 := by rw [hsos0, map_zero]
        have hmem : f.coeff k ∈ fs.map (fun g => g.coeff k) := List.mem_map.mpr ⟨f, hf, rfl⟩
        exact sos4_eval_zero_mem hev0 (f.coeff k) hmem
  -- Now extract `coeff (2 * m)` of `heq`: LHS = `sos4 (fs.map (·.coeff m))`, RHS = `Q.coeff 0`!
  refine ⟨fs.map (fun f => f.coeff m), ?_⟩
  have hlhs : ((fs.map fun f => f ^ 2).sum).coeff (2 * m) = sos4 (fs.map fun f => f.coeff m) := by
    have hsq : ∀ f ∈ fs, (f ^ 2).coeff (2 * m) = (f.coeff m) ^ 2 := by
      intro f hf
      rw [sq, Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (m, m)]
      · ring
      · intro ⟨a, b⟩ hab hne
        rw [Finset.mem_antidiagonal] at hab
        have hne_ab : a ≠ m ∨ b ≠ m := by
          by_contra hall
          push Not at hall
          exact hne (Prod.ext hall.1 hall.2)
        have hlt : a < m ∨ b < m := by omega
        rcases hlt with ha | hb
        · rw [hvan a ha f hf, zero_mul]
        · rw [hvan b hb f hf, mul_zero]
      · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem
    clear heq hvan
    induction fs with
    | nil => simp [sos4]
    | cons f rest ihr =>
        simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, sos4] at ihr ⊢
        rw [hsq f (by simp), ihr (fun g hg => hsq g (List.mem_cons_of_mem f hg))]
  rw [← hlhs, heq, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]

/-- ** H2b All-Degree `v`-Independence Obstruction:**
Over EVERY linearly ordered field `K`, if `h ∈ K[s, z_0..z_3, r, v]` is independent of `v`
(`∀ e ∈ h.support, e 6 = 0`) and `h * J ∈ Σ^2` (of ANY degree!), then `h(1, a_i, 0, 0) = 0`
at all 5 bad points `a_0..a_4`. In particular, NO strictly positive `v`-independent
multiplier of `J` exists at ANY degree! -/
theorem jPoly7_no_v_independent_pos_multiplier
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h : MvPolynomial (Fin 7) K) (fs : List (MvPolynomial (Fin 7) K))
    (hv_indep : ∀ e ∈ h.support, e 6 = 0)
    (heq : sos7 fs = h * jPoly7 K) :
    ∀ i : Fin 5, eval ![1, fatPoint i 0, fatPoint i 1, fatPoint i 2, fatPoint i 3, 0, 0] h = 0 := by
  obtain ⟨M, hM⟩ := exists_list_v_deg_bound fs
  let M' := max M 1
  have hM' : ∀ f ∈ fs, ∀ e ∈ f.support, e 6 ≤ M' :=
    fun f hf e he => le_trans (hM f hf e he) (le_max_left _ _)
  let Hpoly : Polynomial (MvPolynomial (Fin 4) K) := clearVSubst 0 h
  let Qpoly : Polynomial (MvPolynomial (Fin 4) K) := Hpoly * (Polynomial.C (p5Poly K) + Polynomial.X ^ 2)
  have hpoly_eq :
      ((fs.map (clearVSubst M')).map fun g => g ^ 2).sum = Polynomial.X ^ (2 * M') * Qpoly := by
    apply poly_mv4_eq_of_eval_eq
    intro z t ht
    -- Evaluate LHS at `(z, t)`:
    have hlhs : eval z (((fs.map (clearVSubst M')).map fun g => g ^ 2).sum.eval (C t)) =
        t ^ (2 * M') * eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] (sos7 fs) := by
      have haux : ∀ (gs : List (MvPolynomial (Fin 7) K)),
          (∀ g ∈ gs, ∀ e ∈ g.support, e 6 ≤ M') →
          eval z (((gs.map (clearVSubst M')).map fun g => g ^ 2).sum.eval (C t)) =
            t ^ (2 * M') * eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] (sos7 gs) := by
        intro gs
        induction gs with
        | nil => intro _; simp [sos7]
        | cons f rest ih =>
            intro hgs
            simp only [List.map_cons, List.sum_cons, Polynomial.eval_add, Polynomial.eval_pow,
              map_add, map_pow, sos7]
            have hf := eval_clearVSubst M' f (hgs f (by simp)) z t ht
            have hrest := ih (fun g hg => hgs g (List.mem_cons_of_mem f hg))
            rw [hf, hrest]
            have hpow : (t ^ M') ^ 2 = t ^ (2 * M') := by rw [← pow_mul, mul_comm]
            calc (t ^ M' * eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] f) ^ 2 +
                  t ^ (2 * M') * eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] (sos7 rest)
                = (t ^ M') ^ 2 * (eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] f) ^ 2 +
                  t ^ (2 * M') * eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] (sos7 rest) := by ring
              _ = t ^ (2 * M') * ((eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] f) ^ 2 +
                  eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] (sos7 rest)) := by rw [hpow]; ring
      exact haux fs hM'
    -- Evaluate RHS at `(z, t)`:
    have hH : eval z (Hpoly.eval (C t)) = eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] h := by
      have := eval_clearVSubst 0 h (fun e he => by rw [hv_indep e he]) z t ht
      simpa [Hpoly] using this
    have hJ : eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] (jPoly7 K) = eval z (p5Poly K) + t ^ 2 :=
      eval_jPoly7_inv z ht
    rw [hlhs, heq, map_mul, hJ]
    simp only [Qpoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_C, map_mul, map_pow, map_add, eval_C, hH]
  obtain ⟨gs, hgs⟩ := lowest_coeff_sos_of_t_pow_mul (fs.map (clearVSubst M')) M' Qpoly hpoly_eq
  -- `Qpoly.coeff 0 = Hpoly.coeff 0 * p5Poly K`!
  have hQ0 : Qpoly.coeff 0 = Hpoly.coeff 0 * p5Poly K := by
    dsimp only [Qpoly]
    rw [Polynomial.mul_coeff_zero]
    simp
  rw [hQ0] at hgs
  intro i
  have hjet := p5_sos_multiplier_fat_point_jets (Hpoly.coeff 0) gs hgs i
  have hval0 : eval (fatPoint i) (Hpoly.coeff 0) = 0 := by
    have h0 := congrArg (eval 0) hjet.1
    simp only [map_zero] at h0
    have hcomp0 : eval 0 (MvPolynomial.homogeneousComponent 0 (shiftHom4 (fatPoint i) (Hpoly.coeff 0))) =
        eval (fatPoint i) (Hpoly.coeff 0) := by
      have h1 : eval 0 (MvPolynomial.homogeneousComponent 0 (shiftHom4 (fatPoint i) (Hpoly.coeff 0))) =
          coeff 0 (shiftHom4 (fatPoint i) (Hpoly.coeff 0)) := by
        rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
          MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)]
      rw [h1, ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
      have hcomp : (eval (0 : Fin 4 → K)).comp (shiftHom4 (fatPoint i)) = eval (fatPoint i) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [shiftHom4]
        · intro j; simp [shiftHom4]
      exact RingHom.congr_fun hcomp (Hpoly.coeff 0)
    rwa [hcomp0] at h0
  -- Relate `eval (fatPoint i) (Hpoly.coeff 0)` to `eval ![1, a_i, 0, 0] h`!
  have hH0_eval : eval (fatPoint i) (Hpoly.coeff 0) =
      eval ![1, fatPoint i 0, fatPoint i 1, fatPoint i 2, fatPoint i 3, 0, 0] h := by
    -- `Hpoly.coeff 0` is the `r = 0` specialization of `clearVSubst 0 h` (`e 5 = 0` terms, since `e 6 = 0`).
    dsimp only [Hpoly, clearVSubst]
    rw [Polynomial.finsetSum_coeff, map_sum, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun e he => ?_
    have he6 : e 6 = 0 := hv_indep e he
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Nat.zero_add, he6, Nat.sub_zero]
    by_cases he5 : e 5 = 0
    · rw [if_pos he5, eval_monomial]
      have hprod4 :
          (Finsupp.equivFunOnFinite.symm ![e 1, e 2, e 3, e 4]).prod (fun j n => fatPoint (R := K) i j ^ n) =
            fatPoint i 0 ^ e 1 * fatPoint i 1 ^ e 2 * fatPoint i 2 ^ e 3 * fatPoint i 3 ^ e 4 := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp [Fin.prod_univ_four]
      have hprod7 :
          (∏ j : Fin 7, (![1, fatPoint (R := K) i 0, fatPoint i 1, fatPoint i 2, fatPoint i 3, 0, 0] : Fin 7 → K) j ^ e j) =
            fatPoint i 0 ^ e 1 * fatPoint i 1 ^ e 2 * fatPoint i 2 ^ e 3 * fatPoint i 3 ^ e 4 := by
        simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
        change 1 ^ e 0 * (fatPoint i 0 ^ e 1 * (fatPoint i 1 ^ e 2 *
          (fatPoint i 2 ^ e 3 * (fatPoint i 3 ^ e 4 * ((0 : K) ^ e 5 * ((0 : K) ^ e 6 * 1)))))) = _
        rw [he5, he6]; ring
      rw [hprod4, hprod7]
    · rw [if_neg he5, map_zero]
      symm
      have hprod7 :
          (∏ j : Fin 7, (![1, fatPoint (R := K) i 0, fatPoint i 1, fatPoint i 2, fatPoint i 3, 0, 0] : Fin 7 → K) j ^ e j) = 0 := by
        exact Finset.prod_eq_zero (Finset.mem_univ (5 : Fin 7)) (by simp [zero_pow he5])
      rw [hprod7, mul_zero]
  rw [← hH0_eval]
  exact hval0

/-- **Elementary Ordered-Field Univariate Nonnegativity Lemma:**
If `p : Polynomial K` is nonnegative everywhere on a linearly ordered field `K`, then
its leading coefficient is nonnegative and its degree is even (`p = 0` or `Even p.natDegree`). -/
private lemma univar_nonneg_lead_and_even
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : Polynomial K) (hnn : ∀ t : K, 0 ≤ p.eval t) :
    0 ≤ p.leadingCoeff ∧ (p ≠ 0 → Even p.natDegree) := by
  by_cases hp : p = 0
  · subst hp; simp
  set n := p.natDegree
  set lc := p.leadingCoeff
  have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hlc_abs : 0 < |lc| := abs_pos.mpr hlc_ne
  let B : K := ∑ k ∈ Finset.range n, |p.coeff k|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set T : K := 2 + B / |lc|
  have hT_gt1 : 1 < T := by
    have hdiv : 0 ≤ B / |lc| := div_nonneg hB_nn hlc_abs.le
    dsimp only [T]; linarith
  have hT_pos : 0 < T := by linarith
  have htail_bound : ∀ t : K, T ≤ |t| →
      |∑ k ∈ Finset.range n, p.coeff k * t ^ k| < |lc| * |t| ^ n := by
    intro t ht
    have ht1 : 1 < |t| := lt_of_lt_of_le hT_gt1 ht
    have ht_pos : 0 < |t| := by linarith
    have hsum_le : |∑ k ∈ Finset.range n, p.coeff k * t ^ k| ≤ B * |t| ^ (n - 1) := by
      calc |∑ k ∈ Finset.range n, p.coeff k * t ^ k|
          ≤ ∑ k ∈ Finset.range n, |p.coeff k * t ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range n, |p.coeff k| * |t| ^ k := by
            refine Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_pow]
        _ ≤ ∑ k ∈ Finset.range n, |p.coeff k| * |t| ^ (n - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkn : k ≤ n - 1 := by have := Finset.mem_range.mp hk; omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1.le hkn) (abs_nonneg _)
        _ = B * |t| ^ (n - 1) := (Finset.sum_mul _ _ _).symm
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · simp only [hn0, Finset.range_zero, Finset.sum_empty, abs_zero, pow_zero, mul_one]
      exact hlc_abs
    · have hpow : |t| ^ n = |t| ^ (n - 1) * |t| := by
        rw [← pow_succ, Nat.sub_add_cancel hn_pos]
      have hB_lt : B < |lc| * |t| := by
        have h1 : B / |lc| < |t| := by
          have : B / |lc| < T := by dsimp only [T]; linarith
          linarith
        have h2 := mul_lt_mul_of_pos_left h1 hlc_abs
        rwa [mul_div_cancel₀ B hlc_abs.ne'] at h2
      have hlt : B * |t| ^ (n - 1) < (|lc| * |t|) * |t| ^ (n - 1) :=
        mul_lt_mul_of_pos_right hB_lt (pow_pos ht_pos _)
      calc |∑ k ∈ Finset.range n, p.coeff k * t ^ k|
          ≤ B * |t| ^ (n - 1) := hsum_le
        _ < (|lc| * |t|) * |t| ^ (n - 1) := hlt
        _ = |lc| * |t| ^ n := by rw [hpow]; ring
  have heval_split : ∀ t : K, p.eval t = lc * t ^ n + ∑ k ∈ Finset.range n, p.coeff k * t ^ k := by
    intro t
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  -- Check `t = T > 0` to prove `0 < lc`:
  have hlc_pos : 0 < lc := by
    by_contra hle
    push Not at hle
    have hlc_neg : lc < 0 := lt_of_le_of_ne hle hlc_ne
    have hT_abs : |T| = T := abs_of_pos hT_pos
    have hbd := htail_bound T (by rw [hT_abs])
    rw [hT_abs, abs_of_neg hlc_neg] at hbd
    have hlt_eval : p.eval T < 0 := by
      rw [heval_split T]
      have h1 := (abs_lt.mp hbd).2
      linarith
    linarith [hnn T]
  refine ⟨hlc_pos.le, fun _ => ?_⟩
  -- Check `t = -T` to rule out odd `n`:
  by_contra hnot_even
  have hodd : Odd n := Nat.not_even_iff_odd.mp hnot_even
  have hT_abs : |-T| = T := by rw [abs_neg, abs_of_pos hT_pos]
  have hbd := htail_bound (-T) (by rw [hT_abs])
  rw [hT_abs, abs_of_pos hlc_pos] at hbd
  have hpow_neg : (-T) ^ n = -(T ^ n) := hodd.neg_pow T
  have hlt_eval : p.eval (-T) < 0 := by
    rw [heval_split (-T), hpow_neg]
    have h1 := (abs_lt.mp hbd).2
    linarith
  linarith [hnn (-T)]

private def tup15 : Fin 15 → ℕ × ℕ × ℕ × ℕ := fun k =>
  match k.val with
  | 0 => (0, 0, 0, 0) | 1 => (1, 0, 0, 0) | 2 => (0, 1, 0, 0) | 3 => (0, 0, 1, 0) | 4 => (0, 0, 0, 1)
  | 5 => (2, 0, 0, 0) | 6 => (1, 1, 0, 0) | 7 => (1, 0, 1, 0) | 8 => (1, 0, 0, 1)
  | 9 => (0, 2, 0, 0) | 10 => (0, 1, 1, 0) | 11 => (0, 1, 0, 1)
  | 12 => (0, 0, 2, 0) | 13 => (0, 0, 1, 1) | _ => (0, 0, 0, 2)

private lemma tup15_injective : Function.Injective tup15 := by
  intro a b hab
  revert a b hab
  decide

/-- **Fat-Point Degree-`≤ 2` Exclusion (`rank 15/15` via `fatPoint_vandermonde_det_and_deg2_exclusion`):**
Over EVERY linearly ordered field `K`, any polynomial `q ∈ K[z_0, z_1, z_2, z_3]` of total
degree `≤ 2` vanishing to order `2` at all 5 points `fatPoint 0..4` is identically zero. -/
private lemma deg2_fat_point_eq_zero
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : MvPolynomial (Fin 4) K)
    (hdeg2 : ∀ e ∈ q.support, e.degree ≤ 2)
    (hfat : ∀ i : Fin 5,
      MvPolynomial.homogeneousComponent 0 (shiftHom4 (fatPoint i) q) = 0 ∧
      MvPolynomial.homogeneousComponent 1 (shiftHom4 (fatPoint i) q) = 0) :
    q = 0 := by
  -- Construct the 5x5 symmetric quadratic matrix `Q` representing `q(z) = (1, z)^T Q (1, z)`.
  let e1 : Fin 4 → (Fin 4 →₀ ℕ) := fun a => Finsupp.single a 1
  let e2 : Fin 4 → Fin 4 → (Fin 4 →₀ ℕ) := fun a b => Finsupp.single a 1 + Finsupp.single b 1
  let Q : Matrix (Fin 5) (Fin 5) K := Matrix.of fun r c =>
    match r, c with
    | ⟨0, _⟩, ⟨0, _⟩ => coeff 0 q
    | ⟨0, _⟩, ⟨b + 1, _⟩ => coeff (e1 ⟨b, by omega⟩) q / 2
    | ⟨a + 1, _⟩, ⟨0, _⟩ => coeff (e1 ⟨a, by omega⟩) q / 2
    | ⟨a + 1, _⟩, ⟨b + 1, _⟩ =>
        if a = b then coeff (e2 ⟨a, by omega⟩ ⟨b, by omega⟩) q
        else coeff (e2 ⟨min a b, by omega⟩ ⟨max a b, by omega⟩) q / 2
  have hQ_eval : ∀ z : Fin 4 → K,
      eval z q = ∑ r : Fin 5, ∑ c : Fin 5,
        (![1, z 0, z 1, z 2, z 3] : Fin 5 → K) r * Q r c *
        (![1, z 0, z 1, z 2, z 3] : Fin 5 → K) c := by
    intro z
    -- Expand `q` over the 15 pairwise distinct monomials of degree `≤ 2` in 4 variables:
    let mon15 : Fin 15 → (Fin 4 →₀ ℕ) := fun k =>
      match k.val with
      | 0 => 0
      | 1 => e1 0
      | 2 => e1 1
      | 3 => e1 2
      | 4 => e1 3
      | 5 => e2 0 0
      | 6 => e2 0 1
      | 7 => e2 0 2
      | 8 => e2 0 3
      | 9 => e2 1 1
      | 10 => e2 1 2
      | 11 => e2 1 3
      | 12 => e2 2 2
      | 13 => e2 2 3
      | _ => e2 3 3
    have hmon_tup : ∀ k : Fin 15, (mon15 k 0, mon15 k 1, mon15 k 2, mon15 k 3) = tup15 k := by
      intro k; fin_cases k <;> simp [mon15, tup15, e1, e2]
    have hmon15_inj : Function.Injective mon15 := fun a b hab =>
      tup15_injective (by rw [← hmon_tup a, ← hmon_tup b, hab])
    have hsupp_sub : q.support ⊆ Finset.univ.image mon15 := by
      intro e he
      have hd := hdeg2 e he
      have hsum : e 0 + e 1 + e 2 + e 3 ≤ 2 := by
        simpa [Finsupp.degree_eq_sum, Fin.sum_univ_four, add_assoc] using hd
      have hfin : ∀ (k : Fin 15), tup15 k = (e 0, e 1, e 2, e 3) → mon15 k = e := by
        intro k hk
        have hmt := (hmon_tup k).trans hk
        have h0 : mon15 k 0 = e 0 := congrArg Prod.fst hmt
        have h1 : mon15 k 1 = e 1 := congrArg (fun p => p.2.1) hmt
        have h2 : mon15 k 2 = e 2 := congrArg (fun p => p.2.2.1) hmt
        have h3 : mon15 k 3 = e 3 := congrArg (fun p => p.2.2.2) hmt
        ext j; fin_cases j <;> assumption
      have hex : ∀ a b c d : ℕ, a + b + c + d ≤ 2 → ∃ k : Fin 15, tup15 k = (a, b, c, d) := by
        intro a b c d habcd
        match a, b, c, d with
        | 0, 0, 0, 0 => exact ⟨0, rfl⟩
        | 1, 0, 0, 0 => exact ⟨1, rfl⟩
        | 0, 1, 0, 0 => exact ⟨2, rfl⟩
        | 0, 0, 1, 0 => exact ⟨3, rfl⟩
        | 0, 0, 0, 1 => exact ⟨4, rfl⟩
        | 2, 0, 0, 0 => exact ⟨5, rfl⟩
        | 1, 1, 0, 0 => exact ⟨6, rfl⟩
        | 1, 0, 1, 0 => exact ⟨7, rfl⟩
        | 1, 0, 0, 1 => exact ⟨8, rfl⟩
        | 0, 2, 0, 0 => exact ⟨9, rfl⟩
        | 0, 1, 1, 0 => exact ⟨10, rfl⟩
        | 0, 1, 0, 1 => exact ⟨11, rfl⟩
        | 0, 0, 2, 0 => exact ⟨12, rfl⟩
        | 0, 0, 1, 1 => exact ⟨13, rfl⟩
        | 0, 0, 0, 2 => exact ⟨14, rfl⟩
        | _ + 3, _, _, _ | _, _ + 3, _, _ | _, _, _ + 3, _ | _, _, _, _ + 3
        | _ + 2, _ + 1, _, _ | _ + 2, _, _ + 1, _ | _ + 2, _, _, _ + 1
        | _ + 1, _ + 2, _, _ | _, _ + 2, _ + 1, _ | _, _ + 2, _, _ + 1
        | _ + 1, _, _ + 2, _ | _, _ + 1, _ + 2, _ | _, _, _ + 2, _ + 1
        | _ + 1, _, _, _ + 2 | _, _ + 1, _, _ + 2 | _, _, _ + 1, _ + 2
        | _ + 1, _ + 1, _ + 1, _ | _ + 1, _ + 1, _, _ + 1
        | _ + 1, _, _ + 1, _ + 1 | _, _ + 1, _ + 1, _ + 1 => omega
      obtain ⟨k, hk⟩ := hex (e 0) (e 1) (e 2) (e 3) hsum
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hfin k hk⟩
    rw [MvPolynomial.eval_eq']
    have hsub_eq :
        ∑ e ∈ q.support, coeff e q * ∏ i : Fin 4, z i ^ e i =
        ∑ e ∈ Finset.univ.image mon15, coeff e q * ∏ i : Fin 4, z i ^ e i :=
      Finset.sum_subset hsupp_sub fun e _ he => by
        rw [MvPolynomial.notMem_support_iff.mp he, zero_mul]
    rw [hsub_eq, Finset.sum_image (fun a _ b _ h => hmon15_inj h)]
    have hprod_eval : ∀ (a b : Fin 4),
        (∏ i : Fin 4, z i ^ (e2 a b) i) = z a * z b := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [e2, Fin.prod_univ_four] <;> ring
    have hprod1 : ∀ (a : Fin 4), (∏ i : Fin 4, z i ^ (e1 a) i) = z a := by
      intro a
      fin_cases a <;> simp [e1, Fin.prod_univ_four]
    have hprod0 : (∏ i : Fin 4, z i ^ (0 : Fin 4 →₀ ℕ) i) = 1 := by simp
    have hsum15 : ∀ g : Fin 15 → K,
        (∑ k : Fin 15, g k) =
        g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩ + g ⟨3, by decide⟩ + g ⟨4, by decide⟩ +
        g ⟨5, by decide⟩ + g ⟨6, by decide⟩ + g ⟨7, by decide⟩ + g ⟨8, by decide⟩ + g ⟨9, by decide⟩ +
        g ⟨10, by decide⟩ + g ⟨11, by decide⟩ + g ⟨12, by decide⟩ + g ⟨13, by decide⟩ + g ⟨14, by decide⟩ := by
      intro g; simp [Fin.sum_univ_succ, add_assoc]
    rw [hsum15]
    dsimp only [mon15]
    simp only [hprod0, mul_one, hprod1, hprod_eval]
    have hQmat : ∑ r : Fin 5, ∑ c : Fin 5,
        (![1, z 0, z 1, z 2, z 3] : Fin 5 → K) r * Q r c *
        (![1, z 0, z 1, z 2, z 3] : Fin 5 → K) c =
        coeff 0 q +
        coeff (e1 0) q * z 0 + coeff (e1 1) q * z 1 + coeff (e1 2) q * z 2 + coeff (e1 3) q * z 3 +
        coeff (e2 0 0) q * (z 0 * z 0) + coeff (e2 0 1) q * (z 0 * z 1) + coeff (e2 0 2) q * (z 0 * z 2) +
        coeff (e2 0 3) q * (z 0 * z 3) + coeff (e2 1 1) q * (z 1 * z 1) + coeff (e2 1 2) q * (z 1 * z 2) +
        coeff (e2 1 3) q * (z 1 * z 3) + coeff (e2 2 2) q * (z 2 * z 2) + coeff (e2 2 3) q * (z 2 * z 3) +
        coeff (e2 3 3) q * (z 3 * z 3) := by
      have h5 : ∀ g : Fin 5 → K,
          (∑ k : Fin 5, g k) = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩ + g ⟨3, by decide⟩ + g ⟨4, by decide⟩ := by
        intro g; simp [Fin.sum_univ_five, add_assoc]
      simp_rw [h5]
      dsimp only [Q, Matrix.of_apply]
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h2 : ∀ h, (⟨2, h⟩ : Fin 4) = 2 := fun _ => rfl
      have h3 : ∀ h, (⟨3, h⟩ : Fin 4) = 3 := fun _ => rfl
      simp only [h2, h3]
      ring
    rw [hQmat]
  -- Show `∑ c, Q r c * fatPointVandermonde i c = 0` for all `i, r : Fin 5`!
  have hQ_ann : ∀ (i r : Fin 5), ∑ c : Fin 5, Q r c * fatPointVandermonde (R := K) i c = 0 := by
    intro i
    let vi : Fin 5 → K := fun c => fatPointVandermonde (R := K) i c
    have hvi : vi = ![1, fatPoint i 0, fatPoint i 1, fatPoint i 2, fatPoint i 3] := by
      ext c; fin_cases c <;> fin_cases i <;> simp [vi, fatPointVandermonde, fatPoint] <;> norm_num
    have hQ_symm : ∀ r c : Fin 5, Q r c = Q c r := by
      intro r c
      fin_cases r <;> fin_cases c <;> simp [Q]
    -- Along `z(t) = a_i + t * e_a`, `q(a_i + t * e_a)` has constant term `0` and `t`-coeff `0`!
    have hval0 : eval (fatPoint i) q = 0 := by
      have h0 := congrArg (eval 0) (hfat i).1
      rw [map_zero, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
        MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)] at h0
      have hcomp : (eval (0 : Fin 4 → K)).comp (shiftHom4 (fatPoint i)) = eval (fatPoint i) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [shiftHom4]
        · intro j; simp [shiftHom4]
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, ← RingHom.comp_apply, hcomp] at h0
      exact h0
    have hlin0 : ∀ a : Fin 4, coeff (e1 a) (shiftHom4 (fatPoint i) q) = 0 := by
      intro a
      have h1 := congrArg (coeff (e1 a)) (hfat i).2
      rw [MvPolynomial.coeff_homogeneousComponent, coeff_zero] at h1
      have hdeg1 : (e1 a).degree = 1 := by simp [e1, Finsupp.degree]
      rwa [if_pos hdeg1] at h1
    -- Express `eval (a_i + t * e_a) q` both via `Q` and via `shiftHom4`:
    have hrow_pos : ∀ a : Fin 4, ∑ c : Fin 5, Q a.succ c * vi c = 0 := by
      intro a
      -- Compute `eval (fun j => if j = a then 1 else 0) (shiftHom4 a_i q) + eval (fun j => if j = a then -1 else 0) ...`
      -- Even cleaner: `q(a_i + e_a) - q(a_i - e_a) = 2 * coeff (e1 a) (shiftHom4 a_i q) = 0` for degree ≤ 2!
      have hdiff_shift :
          eval (fun j => if j = a then (1 : K) else 0) (shiftHom4 (fatPoint i) q) -
          eval (fun j => if j = a then (-1 : K) else 0) (shiftHom4 (fatPoint i) q) =
            2 * coeff (e1 a) (shiftHom4 (fatPoint i) q) := by
        -- For any polynomial of degree ≤ 2, `f(δ) - f(-δ) = 2 * (homogeneousComponent 1 f)(δ)`!
        have hdeg_s : ∀ e ∈ (shiftHom4 (fatPoint i) q).support, e.degree ≤ 2 := by
          intro e he
          have htot : (shiftHom4 (fatPoint i) q).totalDegree ≤ 2 := by
            have hlin : ∀ j : Fin 4, (X j + C (fatPoint i j) : MvPolynomial (Fin 4) K).totalDegree ≤ 1 := by
              intro j
              exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) (by simp))
            have hmon : ∀ (s : Fin 4 →₀ ℕ) (c : K), s.degree ≤ 2 →
                (shiftHom4 (fatPoint i) (monomial s c)).totalDegree ≤ 2 := by
              intro s c hs
              rw [MvPolynomial.monomial_eq, map_mul]
              have hC : (shiftHom4 (fatPoint i) (C c)).totalDegree ≤ 0 := by simp [shiftHom4]
              have hprod_le : (shiftHom4 (fatPoint i) (s.prod fun j k => (X j : MvPolynomial (Fin 4) K) ^ k)).totalDegree ≤ s.degree := by
                change (shiftHom4 (fatPoint i) (∏ j ∈ s.support, (X j : MvPolynomial (Fin 4) K) ^ s j)).totalDegree ≤ s.degree
                rw [map_prod]
                refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
                change ∑ j ∈ s.support, ((shiftHom4 (fatPoint i)) ((X j : MvPolynomial (Fin 4) K) ^ s j)).totalDegree ≤
                  ∑ j ∈ s.support, s j
                refine Finset.sum_le_sum fun j _ => ?_
                rw [map_pow]
                have hpow_le : ∀ (f : MvPolynomial (Fin 4) K) (n : ℕ),
                    f.totalDegree ≤ 1 → (f ^ n).totalDegree ≤ n := by
                  intro f n hf
                  induction n with
                  | zero => simp
                  | succ n ih =>
                      rw [pow_succ]
                      exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
                simpa [shiftHom4] using hpow_le (X j + C (fatPoint i j)) (s j) (hlin j)
              exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
            rw [MvPolynomial.as_sum q, map_sum]
            refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
            exact Finset.sup_le fun s hs => hmon s (coeff s q) (hdeg2 s hs)
          exact le_trans (MvPolynomial.le_totalDegree he) htot
        set s := shiftHom4 (fatPoint i) q
        rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_sub_distrib]
        have hterm : ∀ e ∈ s.support,
            coeff e s * (∏ j : Fin 4, (if j = a then (1 : K) else 0) ^ e j) -
            coeff e s * (∏ j : Fin 4, (if j = a then (-1 : K) else 0) ^ e j) =
              if e = e1 a then 2 * coeff (e1 a) s else 0 := by
          intro e he
          have hd := hdeg_s e he
          by_cases hother : ∀ j : Fin 4, j ≠ a → e j = 0
          · have he_eq : e = Finsupp.single a (e a) := by
              ext j
              by_cases hja : j = a
              · subst hja; simp
              · simp [Finsupp.single_eq_of_ne hja, hother j hja]
            have hea_le : e a ≤ 2 := by
              have h1 : e.degree = e a := by rw [he_eq]; simp [Finsupp.degree_eq_sum]
              omega
            have hp1 : (∏ j : Fin 4, (if j = a then (1 : K) else 0) ^ e j) = (1 : K) ^ (e a) := by
              rw [Finset.prod_eq_single a]
              · simp
              · intro j _ hja; rw [hother j hja, pow_zero]
              · intro ha; exact absurd (Finset.mem_univ a) ha
            have hp2 : (∏ j : Fin 4, (if j = a then (-1 : K) else 0) ^ e j) = (-1 : K) ^ (e a) := by
              rw [Finset.prod_eq_single a]
              · simp
              · intro j _ hja; rw [hother j hja, pow_zero]
              · intro ha; exact absurd (Finset.mem_univ a) ha
            rw [hp1, hp2]
            interval_cases hea : e a
            · have hne : e ≠ e1 a := fun h => by
                have := congrArg (fun f => f a) h; simp [e1] at this; omega
              rw [if_neg hne]; ring
            · have he1 : e = e1 a := he_eq
              rw [if_pos he1, he1]; ring
            · have hne : e ≠ e1 a := fun h => by
                have := congrArg (fun f => f a) h; simp [e1] at this; omega
              rw [if_neg hne]; ring
          · push Not at hother
            obtain ⟨j₀, hj₀_ne, hj₀_pos⟩ := hother
            have hne : e ≠ e1 a := fun h => hj₀_pos (by rw [h]; simp [e1, Finsupp.single_eq_of_ne hj₀_ne])
            rw [if_neg hne]
            have hp0 : ∀ (v : Fin 4 → K), (∀ j, j ≠ a → v j = 0) → (∏ j : Fin 4, v j ^ e j) = 0 := by
              intro v hv
              exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hv j₀ hj₀_ne, zero_pow hj₀_pos])
            rw [hp0 _ (fun j hj => if_neg hj), hp0 _ (fun j hj => if_neg hj)]; ring
        rw [Finset.sum_congr rfl hterm]
        by_cases hmem : e1 a ∈ s.support
        · simp [hmem]
        · simp [MvPolynomial.notMem_support_iff.mp hmem]
      have hdiff_Q :
          eval (fun j => if j = a then (1 : K) else 0) (shiftHom4 (fatPoint i) q) -
          eval (fun j => if j = a then (-1 : K) else 0) (shiftHom4 (fatPoint i) q) =
            4 * ∑ c : Fin 5, Q a.succ c * vi c := by
        have hcomp : ∀ δ : Fin 4 → K,
            eval δ (shiftHom4 (fatPoint i) q) = eval (fun j => fatPoint i j + δ j) q := by
          intro δ
          have hc : (eval δ).comp (shiftHom4 (fatPoint i)) = eval (fun j => fatPoint i j + δ j) := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [shiftHom4]
            · intro j; simp [shiftHom4, add_comm]
          exact RingHom.congr_fun hc q
        rw [hcomp, hcomp, hQ_eval, hQ_eval]
        let δ5 : Fin 5 → K := fun r => if r = a.succ then 1 else 0
        have hvp : (![1, fatPoint i 0 + (if (0 : Fin 4) = a then 1 else 0),
            fatPoint i 1 + (if (1 : Fin 4) = a then 1 else 0),
            fatPoint i 2 + (if (2 : Fin 4) = a then 1 else 0),
            fatPoint i 3 + (if (3 : Fin 4) = a then 1 else 0)] : Fin 5 → K) =
            fun r => vi r + δ5 r := by
          ext r; rw [hvi]
          fin_cases r <;> fin_cases a <;> simp [δ5]
        have hvm : (![1, fatPoint i 0 + (if (0 : Fin 4) = a then (-1 : K) else 0),
            fatPoint i 1 + (if (1 : Fin 4) = a then (-1 : K) else 0),
            fatPoint i 2 + (if (2 : Fin 4) = a then (-1 : K) else 0),
            fatPoint i 3 + (if (3 : Fin 4) = a then (-1 : K) else 0)] : Fin 5 → K) =
            fun r => vi r - δ5 r := by
          ext r; rw [hvi]
          fin_cases r <;> fin_cases a <;> simp [δ5, sub_eq_add_neg]
        rw [hvp, hvm, ← Finset.sum_sub_distrib]
        have hbilin :
            (∑ r : Fin 5, ((∑ c : Fin 5, (vi r + δ5 r) * Q r c * (vi c + δ5 c)) -
                           (∑ c : Fin 5, (vi r - δ5 r) * Q r c * (vi c - δ5 c)))) =
            2 * (∑ r : Fin 5, ∑ c : Fin 5, δ5 r * Q r c * vi c) +
            2 * (∑ r : Fin 5, ∑ c : Fin 5, vi r * Q r c * δ5 c) := by
          simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
        rw [hbilin]
        have hswap : (∑ r : Fin 5, ∑ c : Fin 5, vi r * Q r c * δ5 c) =
            ∑ r : Fin 5, ∑ c : Fin 5, δ5 r * Q r c * vi c := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
          rw [hQ_symm c r]; ring
        rw [hswap]
        have hcollapse : (∑ r : Fin 5, ∑ c : Fin 5, δ5 r * Q r c * vi c) =
            ∑ c : Fin 5, Q a.succ c * vi c := by
          rw [Finset.sum_eq_single a.succ]
          · simp [δ5]
          · intro r _ hne; simp [δ5, hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hcollapse]; ring
      rw [hlin0 a, mul_zero] at hdiff_shift
      linarith
    intro r
    cases r using Fin.cases with
    | zero =>
        -- Euler identity: `0 = vi^T Q vi = vi 0 * (row 0 · vi) + ∑ a, vi a.succ * (row a.succ · vi) = row 0 · vi`!
        have hquad0 : ∑ u : Fin 5, vi u * (∑ c : Fin 5, Q u c * vi c) = 0 := by
          have h1 := hQ_eval (fatPoint i)
          rw [hval0, ← hvi] at h1
          have h2 : (∑ u : Fin 5, ∑ c : Fin 5, vi u * Q u c * vi c) =
              ∑ u : Fin 5, vi u * (∑ c : Fin 5, Q u c * vi c) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
          linarith
        rw [Fin.sum_univ_succ] at hquad0
        have htail0 : (∑ a : Fin 4, vi a.succ * (∑ c : Fin 5, Q a.succ c * vi c)) = 0 :=
          Finset.sum_eq_zero fun a _ => by rw [hrow_pos a, mul_zero]
        have hvi0 : vi 0 = 1 := by rw [hvi]; rfl
        rw [htail0, add_zero, hvi0, one_mul] at hquad0
        exact hquad0
    | succ a =>
        exact hrow_pos a
  have hQ0 : Q = 0 := (fatPoint_vandermonde_det_and_deg2_exclusion (K := K)).2 Q hQ_ann
  apply mvPoly_funext
  intro z
  rw [map_zero, hQ_eval z, hQ0]
  simp

private lemma sos7_eval_nonneg
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (gs : List (MvPolynomial (Fin 7) K)) (x : Fin 7 → K) :
    0 ≤ eval x (sos7 gs) := by
  induction gs with
  | nil => simp [sos7]
  | cons g rest ih =>
      simp only [sos7, List.map_cons, List.sum_cons, map_add, map_pow] at ih ⊢
      exact add_nonneg (sq_nonneg _) ih

private lemma sos7_eval_zero_mem
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {gs : List (MvPolynomial (Fin 7) K)} {x : Fin 7 → K}
    (h0 : eval x (sos7 gs) = 0) : ∀ g ∈ gs, eval x g = 0 := by
  induction gs with
  | nil => intro _ hg; simp at hg
  | cons g rest ih =>
      have hstep : (eval x g) ^ 2 + eval x (sos7 rest) = 0 := by
        simpa only [sos7, List.map_cons, List.sum_cons, map_add, map_pow] using h0
      have hrest_nn := sos7_eval_nonneg rest x
      have hg0 : (eval x g) ^ 2 = 0 := by nlinarith [sq_nonneg (eval x g)]
      have hr0 : eval x (sos7 rest) = 0 := by linarith
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hr
      · exact sq_eq_zero_iff.mp hg0
      · exact ih hr0 u hr

private lemma homogeneousComponent_mul_of_totalDegree_le
    {K : Type*} [CommRing K] (p q : MvPolynomial (Fin 7) K) (dp dq : ℕ)
    (hp : p.totalDegree ≤ dp) (hq : q.totalDegree ≤ dq) :
    MvPolynomial.homogeneousComponent (dp + dq) (p * q) =
      MvPolynomial.homogeneousComponent dp p * MvPolynomial.homogeneousComponent dq q := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hdeg
  · refine Finset.sum_congr rfl fun ⟨u, v⟩ huv => ?_
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    have hsum_deg : u.degree + v.degree = dp + dq := by
      rw [← map_add, Finset.mem_antidiagonal.mp huv, hdeg]
    by_cases hu : u.degree = dp
    · rw [if_pos hu, if_pos (by omega : v.degree = dq)]
    · by_cases hu_lt : u.degree < dp
      · have hqv0 : coeff v q = 0 := by
          by_contra hne
          have := MvPolynomial.le_totalDegree (mem_support_iff.mpr hne)
          have : v.degree = v.sum (fun _ n => n) := rfl
          omega
        rw [if_neg hu, zero_mul, hqv0, mul_zero]
      · have hpu0 : coeff u p = 0 := by
          by_contra hne
          have := MvPolynomial.le_totalDegree (mem_support_iff.mpr hne)
          have : u.degree = u.sum (fun _ n => n) := rfl
          omega
        rw [if_neg hu, zero_mul, hpu0, zero_mul]
  · symm
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv => ?_
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hu hv
    · exfalso; apply hdeg
      rw [← Finset.mem_antidiagonal.mp huv, map_add, hu, hv]
    · simp
    · simp
    · simp

private lemma homogeneousComponent_sos7_of_le
    {K : Type*} [CommRing K] (D : ℕ) (gs : List (MvPolynomial (Fin 7) K))
    (hD : ∀ g ∈ gs, g.totalDegree ≤ D) :
    MvPolynomial.homogeneousComponent (2 * D) (sos7 gs) =
      sos7 (gs.map (MvPolynomial.homogeneousComponent D)) := by
  induction gs with
  | nil => simp [sos7]
  | cons f rest ih =>
      have hf := hD f (by simp)
      have hih := ih (fun g hg => hD g (List.mem_cons_of_mem f hg))
      simp only [sos7, List.map_cons, List.sum_cons, map_add] at hih ⊢
      rw [hih, sq, sq, two_mul, homogeneousComponent_mul_of_totalDegree_le f f D D hf hf]

private lemma pPoly7_isHomogeneous_20 {K : Type*} [CommRing K] :
    (pPoly7 K).IsHomogeneous 20 := by
  unfold pPoly7
  have hfac : ∀ i : Fin 5,
      (c4Eval (X 1 - C (fatPoint i 0) * X 0)
              (X 2 - C (fatPoint i 1) * X 0)
              (X 3 - C (fatPoint i 2) * X 0)
              (X 4 - C (fatPoint i 3) * X 0) : MvPolynomial (Fin 7) K).IsHomogeneous 4 := by
    intro i
    have hlin : ∀ (k : Fin 7) (c : K), (X k - C c * X 0 : MvPolynomial (Fin 7) K).IsHomogeneous 1 := by
      intro k c
      have h1 : (X k : MvPolynomial (Fin 7) K).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X K k
      have h2 : (C c * X 0 : MvPolynomial (Fin 7) K).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 7) c).mul (MvPolynomial.isHomogeneous_X K 0)
      exact h1.sub h2
    have hx := hlin 1 (fatPoint i 0)
    have hy := hlin 2 (fatPoint i 1)
    have hz := hlin 3 (fatPoint i 2)
    have hw := hlin 4 (fatPoint i 3)
    dsimp only [c4Eval]
    have t1 := (hx.pow 2).mul (hy.pow 2)
    have t2 := (hy.pow 2).mul (hz.pow 2)
    have t3 := (hz.pow 2).mul (hx.pow 2)
    have t4 := hw.pow 4
    have t5 := (((MvPolynomial.isHomogeneous_C (Fin 7) (4 : K)).mul hx).mul hy).mul (hz.mul hw)
    have ht5 : ((4 : MvPolynomial (Fin 7) K) * (X 1 - C (fatPoint i 0) * X 0) *
        (X 2 - C (fatPoint i 1) * X 0) * (X 3 - C (fatPoint i 2) * X 0) *
        (X 4 - C (fatPoint i 3) * X 0)).IsHomogeneous 4 := by
      have heq5 : (4 : MvPolynomial (Fin 7) K) * (X 1 - C (fatPoint i 0) * X 0) *
          (X 2 - C (fatPoint i 1) * X 0) * (X 3 - C (fatPoint i 2) * X 0) *
          (X 4 - C (fatPoint i 3) * X 0) =
          C 4 * (X 1 - C (fatPoint i 0) * X 0) * (X 2 - C (fatPoint i 1) * X 0) *
          ((X 3 - C (fatPoint i 2) * X 0) * (X 4 - C (fatPoint i 3) * X 0)) := by
        rw [map_ofNat]; ring
      rw [heq5]; simpa using t5
    exact (((t1.add t2).add t3).add t4).sub ht5
  have hprod := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin 5))
    (fun i => c4Eval (X 1 - C (fatPoint i 0) * X 0) (X 2 - C (fatPoint i 1) * X 0)
                     (X 3 - C (fatPoint i 2) * X 0) (X 4 - C (fatPoint i 3) * X 0))
    (fun _ => 4) (fun i _ => hfac i)
  simpa using hprod

private lemma deg4_leading_sos
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h : MvPolynomial (Fin 7) K) (fs : List (MvPolynomial (Fin 7) K))
    (hdeg4 : ∀ e ∈ h.support, e.degree ≤ 4)
    (heq : sos7 fs = h * jPoly7 K) :
    (∀ f ∈ fs, f.totalDegree ≤ 12) ∧
    sos7 (fs.map (MvPolynomial.homogeneousComponent 12)) =
      MvPolynomial.homogeneousComponent 4 h * pPoly7 K := by
  have hh_tot4 : h.totalDegree ≤ 4 :=
    Finset.sup_le fun e he => hdeg4 e he
  have hP_hom20 : (pPoly7 K).IsHomogeneous 20 := pPoly7_isHomogeneous_20
  have hR_tot4 : (X 5 ^ 2 + (X 5 * X 6 - 1) ^ 2 : MvPolynomial (Fin 7) K).totalDegree ≤ 4 := by
    have h1 : (X 5 ^ 2 : MvPolynomial (Fin 7) K).totalDegree ≤ 2 := by
      rw [sq]; exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
    have h2 : ((X 5 * X 6 - 1 : MvPolynomial (Fin 7) K) ^ 2).totalDegree ≤ 4 := by
      have ha : (X 5 * X 6 - 1 : MvPolynomial (Fin 7) K).totalDegree ≤ 2 := by
        refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (by simp))
        exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
      rw [sq]; exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by omega) h2)
  have hJ_tot20 : (jPoly7 K).totalDegree ≤ 20 := by
    unfold jPoly7
    rw [show pPoly7 K + X 5 ^ 2 + (X 5 * X 6 - 1) ^ 2 =
      pPoly7 K + (X 5 ^ 2 + (X 5 * X 6 - 1) ^ 2) by ring]
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le hP_hom20.totalDegree_le (by omega))
  have hJ_comp20 : MvPolynomial.homogeneousComponent 20 (jPoly7 K) = pPoly7 K := by
    unfold jPoly7
    rw [show pPoly7 K + X 5 ^ 2 + (X 5 * X 6 - 1) ^ 2 =
      pPoly7 K + (X 5 ^ 2 + (X 5 * X 6 - 1) ^ 2) by ring, map_add]
    have hP_self : MvPolynomial.homogeneousComponent 20 (pPoly7 K) = pPoly7 K := by
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent]
      split_ifs with hdeg
      · rfl
      · by_contra hne
        have hnz : coeff m (pPoly7 K) ≠ 0 := fun h0 => hne h0.symm
        exact hdeg (by rw [Finsupp.degree_eq_weight_one]; exact hP_hom20 hnz)
    have hR0 : MvPolynomial.homogeneousComponent 20 (X 5 ^ 2 + (X 5 * X 6 - 1) ^ 2 : MvPolynomial (Fin 7) K) = 0 := by
      apply MvPolynomial.homogeneousComponent_eq_zero'
      intro e he
      have hle := MvPolynomial.le_totalDegree he
      have hdeg_eq : e.degree = e.sum (fun _ n => n) := rfl
      omega
    rw [hP_self, hR0, add_zero]
  have hfs_deg12 : ∀ f ∈ fs, f.totalDegree ≤ 12 := by
    have htot_rhs : (h * jPoly7 K).totalDegree ≤ 24 :=
      le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    let D := fs.foldr (fun f acc => max f.totalDegree acc) 0
    have hD_le : ∀ f ∈ fs, f.totalDegree ≤ D := by
      intro f hf; dsimp only [D]
      clear heq htot_rhs
      induction fs with
      | nil => simp at hf
      | cons g rest ih =>
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hf with rfl | hr
          · exact le_max_left _ _
          · exact le_trans (ih hr) (le_max_right _ _)
    by_contra hnot
    push Not at hnot
    obtain ⟨f₀, hf₀_mem, hf₀_gt⟩ := hnot
    have hD_gt12 : 12 < D := lt_of_lt_of_le hf₀_gt (hD_le f₀ hf₀_mem)
    have hsos_hom := homogeneousComponent_sos7_of_le D fs hD_le
    have hrhs0 : MvPolynomial.homogeneousComponent (2 * D) (h * jPoly7 K) = 0 := by
      apply MvPolynomial.homogeneousComponent_eq_zero'
      intro e he
      have := MvPolynomial.le_totalDegree he
      have : e.degree = e.sum (fun _ n => n) := rfl
      omega
    have hsos0 : sos7 (fs.map (MvPolynomial.homogeneousComponent D)) = 0 := by
      rw [← hsos_hom, heq, hrhs0]
    have hall0 : ∀ f ∈ fs, MvPolynomial.homogeneousComponent D f = 0 := by
      intro f hf
      apply mvPoly_funext
      intro x
      rw [map_zero]
      have hev0 : eval x (sos7 (fs.map (MvPolynomial.homogeneousComponent D))) = 0 := by
        rw [hsos0, map_zero]
      exact sos7_eval_zero_mem hev0 _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
    have hexD : ∃ f ∈ fs, f ≠ 0 ∧ f.totalDegree = D := by
      have hD_pos : 0 < D := by omega
      clear heq htot_rhs hsos_hom hrhs0 hsos0 hall0 hD_le hf₀_mem hf₀_gt hD_gt12
      dsimp only [D] at hD_pos ⊢
      induction fs with
      | nil => simp at hD_pos
      | cons g rest ih =>
          simp only [List.foldr_cons] at hD_pos ⊢
          by_cases hle : rest.foldr (fun f acc => max f.totalDegree acc) 0 ≤ g.totalDegree
          · have hg_pos : 0 < g.totalDegree := by
              rw [max_eq_left hle] at hD_pos; exact hD_pos
            refine ⟨g, by simp, fun h0 => by simp [h0] at hg_pos, (max_eq_left hle).symm⟩
          · have hlt : g.totalDegree < rest.foldr (fun f acc => max f.totalDegree acc) 0 := lt_of_not_ge hle
            have hr_pos : 0 < rest.foldr (fun f acc => max f.totalDegree acc) 0 := by omega
            obtain ⟨f, hf, hf_ne, hf_deg⟩ := ih hr_pos
            exact ⟨f, List.mem_cons_of_mem g hf, hf_ne, by rw [max_eq_right hlt.le, hf_deg]⟩
    obtain ⟨f₁, hf₁_mem, hf₁_ne, hf₁_deg⟩ := hexD
    have hsupp_ne : f₁.support.Nonempty := MvPolynomial.support_nonempty.mpr hf₁_ne
    obtain ⟨m, hm_supp, hm_deg⟩ := Finset.exists_mem_eq_sup' hsupp_ne (fun s => s.sum fun _ n => n)
    have hmd : m.degree = D := by
      change m.sum (fun _ n => n) = D
      rw [← hf₁_deg, MvPolynomial.totalDegree, ← Finset.sup'_eq_sup hsupp_ne]
      exact hm_deg.symm
    have hc := congrArg (coeff m) (hall0 f₁ hf₁_mem)
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos hmd, coeff_zero] at hc
    exact (mem_support_iff.mp hm_supp) hc
  refine ⟨hfs_deg12, ?_⟩
  have hlhs := homogeneousComponent_sos7_of_le 12 fs hfs_deg12
  have hrhs : MvPolynomial.homogeneousComponent 24 (h * jPoly7 K) =
      MvPolynomial.homogeneousComponent 4 h * pPoly7 K := by
    rw [show (24 : ℕ) = 4 + 20 by decide,
      homogeneousComponent_mul_of_totalDegree_le h (jPoly7 K) 4 20 hh_tot4 hJ_tot20, hJ_comp20]
  rw [← hlhs, heq, hrhs]

set_option maxHeartbeats 800000 in
/-- ** H2b Universal Degree-4 Positive-Multiplier Exclusion (`μ_pos(J) ≥ 6`) AND Degree-4 Search Corollary:**
Over EVERY linearly ordered field `K`, if `h ∈ K[s, z_0..z_3, r, v]` has total degree `≤ 4`
and `h * J ∈ Σ^2`, then:
1. `h` is completely independent of `v` (`∀ e ∈ h.support, e 6 = 0`),
2. `h` vanishes at all 5 bad points `(1, a_i, 0, 0)` (so NO strictly positive degree-4 multiplier
   of `J` exists, sharpening `μ_pos(J) ≥ 6`!),
3. `h` itself is a sum of squares in `K[s, z_0..z_3, r, v]` (`∃ gs, sos7 gs = h`). -/
theorem jPoly7_deg4_v_indep_no_pos_and_is_sos
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h : MvPolynomial (Fin 7) K) (fs : List (MvPolynomial (Fin 7) K))
    (hdeg4 : ∀ e ∈ h.support, e.degree ≤ 4)
    (heq : sos7 fs = h * jPoly7 K) :
    (∀ e ∈ h.support, e 6 = 0) ∧
    (∀ i : Fin 5, eval ![1, fatPoint i 0, fatPoint i 1, fatPoint i 2, fatPoint i 3, 0, 0] h = 0) ∧
    (∃ gs : List (MvPolynomial (Fin 7) K), sos7 gs = h) := by
  -- Step 1: Globally `h ≥ 0` on `K^7` because `J > 0` everywhere on `K^7`.
  have hh_nn : ∀ x : Fin 7 → K, 0 ≤ eval x h := by
    intro x
    have hJpos : 0 < eval x (jPoly7 K) := by
      have hJeq : eval x (jPoly7 K) = fatPointJ (x 0) ![x 1, x 2, x 3, x 4] (x 5) (x 6) := by
        simp only [jPoly7, pPoly7, fatPointJ, fatPointP, map_add, map_pow, map_sub, map_one, map_mul,
          map_prod, eval_X]
        congr 2
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [c4Eval, mul_comm]
      rw [hJeq]
      exact (fatPointJ_strictly_pos_and_nonvanishing_at_bad_points (K := K)).2.1 (x 0) ![x 1, x 2, x 3, x 4] (x 5) (x 6)
    have hprod_nn : 0 ≤ eval x h * eval x (jPoly7 K) := by
      rw [← map_mul, ← heq]
      exact sos7_eval_nonneg fs x
    exact nonneg_of_mul_nonneg_left hprod_nn hJpos
  -- Step 2: Leading degree-24 homogeneous SOS identity `h_4 * P = sos7 (fs.map (homogeneousComponent 12))`.
  have ⟨_, hh4_sos⟩ := deg4_leading_sos h fs hdeg4 heq
  -- Step 3: Show `homogeneousComponent 4 h` is independent of `(r, v)` (`e 5 = 0 ∧ e 6 = 0` for all
  -- `e ∈ h.support` with `e.degree = 4`)!
  -- First, for any fixed `(r₀, v₀) : K × K`, specializing `s ↦ 1, r ↦ r₀, v ↦ v₀` gives a
  -- fat-point multiplier of `P_5`. Hence every `(r^k v^l)` coefficient `c_{k,l}(z)` of
  -- `h_4(1, z, r, v)` vanishes to order 2 at all 5 points `a_0..a_4`.
  -- For `k + l ≥ 2`, `deg_z c_{k,l} ≤ 2`, so by `deg2_fat_point_eq_zero`, `c_{k,l} = 0`!
  let h4 := MvPolynomial.homogeneousComponent 4 h
  have hh4_no_rv2 : ∀ e ∈ h4.support, e 5 + e 6 ≤ 1 := by
    -- Extract the `(r^k v^l)` coefficient in `MvPolynomial (Fin 4) K` at `s = 1`:
    let coeffRV : ℕ → ℕ → MvPolynomial (Fin 4) K := fun k l =>
      ∑ e ∈ h4.support.filter (fun e => e 5 = k ∧ e 6 = l),
        monomial (Finsupp.equivFunOnFinite.symm ![e 1, e 2, e 3, e 4]) (coeff e h4)
    have hspec_eq : ∀ (r₀ v₀ : K),
        let spec : MvPolynomial (Fin 7) K →+* MvPolynomial (Fin 4) K :=
          (aeval (R := K) ![1, X 0, X 1, X 2, X 3, C r₀, C v₀]).toRingHom
        spec h4 = ∑ k ∈ Finset.range 5, ∑ l ∈ Finset.range 5,
          C (r₀ ^ k * v₀ ^ l) * coeffRV k l := by
      intro r₀ v₀ spec
      apply mvPoly_funext
      intro z
      have hcomp : (eval z).comp spec = eval ![1, z 0, z 1, z 2, z 3, r₀, v₀] := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [spec]
        · intro j; fin_cases j <;> simp [spec]
      rw [← RingHom.comp_apply, hcomp, MvPolynomial.eval_eq']
      simp only [map_sum, map_mul, eval_C, coeffRV, eval_monomial]
      -- Partition `h4.support` by `(e 5, e 6) ∈ range 5 × range 5`:
      have hbound : ∀ e ∈ h4.support, e 5 < 5 ∧ e 6 < 5 := by
        intro e he
        have hd : e.degree = 4 := by
          have := MvPolynomial.homogeneousComponent_isHomogeneous 4 h (mem_support_iff.mp he)
          rw [Finsupp.degree_eq_weight_one]; exact this
        have hsum : e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 = 4 := by
          simpa [Finsupp.degree_eq_sum, Fin.sum_univ_seven, add_assoc] using hd
        omega
      have hpart : ∀ (f : (Fin 7 →₀ ℕ) → K),
          ∑ e ∈ h4.support, f e =
            ∑ k ∈ Finset.range 5, ∑ l ∈ Finset.range 5,
              ∑ e ∈ h4.support.filter (fun e => e 5 = k ∧ e 6 = l), f e := by
        intro f
        rw [← Finset.sum_product']
        symm
        have hfib := Finset.sum_fiberwise_of_maps_to (s := h4.support)
          (t := Finset.range 5 ×ˢ Finset.range 5) (g := fun e : Fin 7 →₀ ℕ => (e 5, e 6))
          (fun e he => Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hbound e he).1,
            Finset.mem_range.mpr (hbound e he).2⟩) f
        simpa [Prod.ext_iff] using hfib
      rw [hpart]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rcases Finset.mem_filter.mp he with ⟨_, hk, hl⟩
      have hprod4 :
          (Finsupp.equivFunOnFinite.symm ![e 1, e 2, e 3, e 4]).prod (fun j n => z j ^ n) =
            z 0 ^ e 1 * z 1 ^ e 2 * z 2 ^ e 3 * z 3 ^ e 4 := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp [Fin.prod_univ_four]
      have hprod7 :
          (∏ j : Fin 7, (![1, z 0, z 1, z 2, z 3, r₀, v₀] : Fin 7 → K) j ^ e j) =
            z 0 ^ e 1 * z 1 ^ e 2 * z 2 ^ e 3 * z 3 ^ e 4 * r₀ ^ k * v₀ ^ l := by
        simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
        change 1 ^ e 0 * (z 0 ^ e 1 * (z 1 ^ e 2 * (z 2 ^ e 3 * (z 3 ^ e 4 * (r₀ ^ e 5 * (v₀ ^ e 6 * 1)))))) = _
        rw [hk, hl]; ring
      rw [hprod4, hprod7]; ring
    -- For every `(r₀, v₀)`, `spec h4` vanishes to order 2 at all 5 points `a_i`!
    have hspec_fat : ∀ (r₀ v₀ : K) (i : Fin 5),
        MvPolynomial.homogeneousComponent 0 (shiftHom4 (fatPoint i)
          (∑ k ∈ Finset.range 5, ∑ l ∈ Finset.range 5, C (r₀ ^ k * v₀ ^ l) * coeffRV k l)) = 0 ∧
        MvPolynomial.homogeneousComponent 1 (shiftHom4 (fatPoint i)
          (∑ k ∈ Finset.range 5, ∑ l ∈ Finset.range 5, C (r₀ ^ k * v₀ ^ l) * coeffRV k l)) = 0 := by
      intro r₀ v₀ i
      let spec : MvPolynomial (Fin 7) K →+* MvPolynomial (Fin 4) K :=
        (aeval (R := K) ![1, X 0, X 1, X 2, X 3, C r₀, C v₀]).toRingHom
      rw [← hspec_eq r₀ v₀]
      have hsp_eq : sos4 ((fs.map (MvPolynomial.homogeneousComponent 12)).map spec) =
          spec h4 * p5Poly K := by
        have h1 := congrArg spec hh4_sos
        have hmap_sos : ∀ gs : List (MvPolynomial (Fin 7) K), spec (sos7 gs) = sos4 (gs.map spec) := by
          intro gs; induction gs with
          | nil => simp [sos7, sos4]
          | cons g rest ih => simp only [sos7, sos4, List.map_cons, List.sum_cons, map_add, map_pow] at ih ⊢; rw [ih]
        have hsp_P : spec (pPoly7 K) = p5Poly K := by
          simp only [pPoly7, p5Poly, c4ShiftedPoly, map_prod]
          refine Finset.prod_congr rfl fun j _ => ?_
          simp [spec, c4Eval, c4Poly]
        rw [hmap_sos, map_mul, hsp_P] at h1
        exact h1
      have hjet := p5_sos_multiplier_fat_point_jets (spec h4) _ hsp_eq i
      exact ⟨hjet.1, hjet.2.1⟩
    -- Since a bivariate polynomial `∑_{k,l < 5} a_{k,l} r₀^k v₀^l = 0` for all `r₀, v₀ ∈ K`
    -- has every `a_{k,l} = 0` over an infinite field `K`:
    have hbivar_zero : ∀ (a : ℕ → ℕ → K),
        (∀ r₀ v₀ : K, ∑ k ∈ Finset.range 5, ∑ l ∈ Finset.range 5, r₀ ^ k * v₀ ^ l * a k l = 0) →
        ∀ k < 5, ∀ l < 5, a k l = 0 := by
      intro a hall
      have huniv_zero : ∀ (b : ℕ → K),
          (∀ x : K, ∑ k ∈ Finset.range 5, x ^ k * b k = 0) → ∀ k < 5, b k = 0 := by
        intro b hb
        let P : Polynomial K := ∑ k ∈ Finset.range 5, Polynomial.C (b k) * Polynomial.X ^ k
        have hP0 : P = 0 := by
          by_contra hne
          let S : Finset K := (Finset.range (P.natDegree + 1)).image (fun n : ℕ => (n : K))
          have hinj : Set.InjOn (fun n : ℕ => (n : K)) (Finset.range (P.natDegree + 1) : Set ℕ) :=
            fun x _ y _ h => Nat.cast_injective h
          have hsub : S ⊆ P.roots.toFinset := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
            dsimp only [P]
            rw [Polynomial.eval_finsetSum]
            have h1 : (∑ k ∈ Finset.range 5, (Polynomial.C (b k) * Polynomial.X ^ k).eval (n : K)) =
                ∑ k ∈ Finset.range 5, (n : K) ^ k * b k := by
              refine Finset.sum_congr rfl fun k _ => by
                simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
                ring
            rw [h1]; exact hb (n : K)
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_image_of_injOn hinj, Finset.card_range] at h1
          have h2 : P.roots.toFinset.card ≤ P.natDegree :=
            le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' P)
          omega
        intro k hk
        have hc := congrArg (fun q => q.coeff k) hP0
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_zero] at hc
        rw [Finset.sum_eq_single k] at hc
        · simpa using hc
        · intro j _ hjk; rw [if_neg (Ne.symm hjk), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
      intro k hk l hl
      have hinner : ∀ v₀ : K, ∑ l' ∈ Finset.range 5, v₀ ^ l' * a k l' = 0 := by
        intro v₀
        refine huniv_zero (fun k' => ∑ l' ∈ Finset.range 5, v₀ ^ l' * a k' l') (fun r₀ => ?_) k hk
        have h1 := hall r₀ v₀
        rw [← h1]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l' _ => by ring
      exact huniv_zero (fun l' => a k l') hinner l hl
    -- Deduce `coeffRV k l` vanishes to order 2 at all 5 points `a_i` for ALL `k, l < 5`!
    have hcoeffRV_fat : ∀ k < 5, ∀ l < 5, ∀ i : Fin 5,
        MvPolynomial.homogeneousComponent 0 (shiftHom4 (fatPoint i) (coeffRV k l)) = 0 ∧
        MvPolynomial.homogeneousComponent 1 (shiftHom4 (fatPoint i) (coeffRV k l)) = 0 := by
      intro k hk l hl i
      constructor
      · ext m
        rw [coeff_zero]
        refine hbivar_zero (fun k' l' => coeff m (MvPolynomial.homogeneousComponent 0 (shiftHom4 (fatPoint i) (coeffRV k' l'))))
          (fun r₀ v₀ => ?_) k hk l hl
        have h0 := congrArg (coeff m) (hspec_fat r₀ v₀ i).1
        rw [coeff_zero] at h0
        rw [← h0]
        simp only [map_sum, coeff_sum]
        refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l' _ => ?_
        rw [map_mul (shiftHom4 (fatPoint i))]
        have hC : shiftHom4 (fatPoint i) (C (r₀ ^ k' * v₀ ^ l')) = C (r₀ ^ k' * v₀ ^ l') := by simp [shiftHom4]
        rw [hC, ← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul]
      · ext m
        rw [coeff_zero]
        refine hbivar_zero (fun k' l' => coeff m (MvPolynomial.homogeneousComponent 1 (shiftHom4 (fatPoint i) (coeffRV k' l'))))
          (fun r₀ v₀ => ?_) k hk l hl
        have h1 := congrArg (coeff m) (hspec_fat r₀ v₀ i).2
        rw [coeff_zero] at h1
        rw [← h1]
        simp only [map_sum, coeff_sum]
        refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l' _ => ?_
        rw [map_mul (shiftHom4 (fatPoint i))]
        have hC : shiftHom4 (fatPoint i) (C (r₀ ^ k' * v₀ ^ l')) = C (r₀ ^ k' * v₀ ^ l') := by simp [shiftHom4]
        rw [hC, ← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul]
    -- Hence `coeffRV k l = 0` whenever `k + l ≥ 2`!
    have hcoeffRV_zero : ∀ k < 5, ∀ l < 5, 2 ≤ k + l → coeffRV k l = 0 := by
      intro k hk l hl hkl
      refine deg2_fat_point_eq_zero (coeffRV k l) ?_ (hcoeffRV_fat k hk l hl)
      intro m hm
      have hmem := mem_support_iff.mp hm
      dsimp only [coeffRV] at hmem
      rw [coeff_sum] at hmem
      obtain ⟨e, he_filt, hce⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmem
      rcases Finset.mem_filter.mp he_filt with ⟨he_supp, hk_eq, hl_eq⟩
      rw [coeff_monomial] at hce
      split_ifs at hce with hmeq
      · have hd : e.degree = 4 := by
          have := MvPolynomial.homogeneousComponent_isHomogeneous 4 h (mem_support_iff.mp he_supp)
          rw [Finsupp.degree_eq_weight_one]; exact this
        have hsum7 : e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 = 4 := by
          simpa [Finsupp.degree_eq_sum, Fin.sum_univ_seven, add_assoc] using hd
        rw [← hmeq]
        have h4sum : (Finsupp.equivFunOnFinite.symm ![e 1, e 2, e 3, e 4]).degree =
            e 1 + e 2 + e 3 + e 4 := by
          simp [Finsupp.degree_eq_sum, Fin.sum_univ_four, add_assoc]
        omega
      · exact absurd rfl hce
    -- Finally, `h4` is homogeneous of degree 4, so `e 0 = 4 - (e 1 + e 2 + e 3 + e 4 + e 5 + e 6)`
    -- is UNIQUELY determined by `(e 1..4, e 5, e 6)`! Thus `coeffRV (e 5) (e 6) = 0` forces `coeff e h4 = 0`!
    intro e he
    by_contra hgt
    have hge2 : 2 ≤ e 5 + e 6 := by omega
    have hd : e.degree = 4 := by
      have := MvPolynomial.homogeneousComponent_isHomogeneous 4 h (mem_support_iff.mp he)
      rw [Finsupp.degree_eq_weight_one]; exact this
    have hsum7 : e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 = 4 := by
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_seven, add_assoc] using hd
    have hc0 := congrArg (coeff (Finsupp.equivFunOnFinite.symm ![e 1, e 2, e 3, e 4]))
      (hcoeffRV_zero (e 5) (by omega) (e 6) (by omega) hge2)
    rw [coeff_zero] at hc0
    dsimp only [coeffRV] at hc0
    rw [coeff_sum] at hc0
    rw [Finset.sum_eq_single e] at hc0
    · rw [coeff_monomial, if_pos rfl] at hc0
      exact (mem_support_iff.mp he) hc0
    · intro e' he' hne
      rcases Finset.mem_filter.mp he' with ⟨he'_supp, h5', h6'⟩
      rw [coeff_monomial]
      split_ifs with hmeq
      · exfalso
        apply hne
        have hd' : e'.degree = 4 := by
          have := MvPolynomial.homogeneousComponent_isHomogeneous 4 h (mem_support_iff.mp he'_supp)
          rw [Finsupp.degree_eq_weight_one]; exact this
        have hsum7' : e' 0 + e' 1 + e' 2 + e' 3 + e' 4 + e' 5 + e' 6 = 4 := by
          simpa [Finsupp.degree_eq_sum, Fin.sum_univ_seven, add_assoc] using hd'
        have h1 : e' 1 = e 1 := by have := congrArg (fun f => f 0) hmeq; simpa using this
        have h2 : e' 2 = e 2 := by have := congrArg (fun f => f 1) hmeq; simpa using this
        have h3 : e' 3 = e 3 := by have := congrArg (fun f => f 2) hmeq; simpa using this
        have h4' : e' 4 = e 4 := by have := congrArg (fun f => f 3) hmeq; simpa using this
        ext j
        fin_cases j
        · show e' 0 = e 0; omega
        · exact h1
        · exact h2
        · exact h3
        · exact h4'
        · exact h5'
        · exact h6'
      · rfl
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨he, rfl, rfl⟩) hnot
  -- Step 4: `h4 ≥ 0` everywhere on `K^7` (as leading degree-4 form of `h ≥ 0`), and `h4` is
  -- affine in `(r, v)` -> hence `h4` is independent of `(r, v)` (`e 5 = 0 ∧ e 6 = 0` for `e.degree = 4`)!
  have hh4_nn : ∀ x : Fin 7 → K, 0 ≤ eval x h4 := by
    intro x
    let p : Polynomial K := ∑ d ∈ Finset.range 5, Polynomial.C (eval x (MvPolynomial.homogeneousComponent d h)) * Polynomial.X ^ d
    have hp_eval : ∀ t : K, p.eval t = eval (fun j => t * x j) h := by
      intro t
      dsimp only [p]
      rw [Polynomial.eval_finsetSum]
      have hdecomp : h = ∑ d ∈ Finset.range 5, MvPolynomial.homogeneousComponent d h := by
        ext m
        rw [coeff_sum]
        by_cases hm : m ∈ h.support
        · have hd := hdeg4 m hm
          rw [Finset.sum_eq_single m.degree]
          · rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl]
          · intro d _ hne; rw [MvPolynomial.coeff_homogeneousComponent, if_neg hne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [MvPolynomial.notMem_support_iff.mp hm]
          symm
          refine Finset.sum_eq_zero fun d _ => ?_
          rw [MvPolynomial.coeff_homogeneousComponent]
          split_ifs
          · exact MvPolynomial.notMem_support_iff.mp hm
          · rfl
      conv_rhs => rw [hdecomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hhom := MvPolynomial.homogeneousComponent_isHomogeneous d h
      have hscale : eval (fun j => t * x j) (MvPolynomial.homogeneousComponent d h) =
          t ^ d * eval x (MvPolynomial.homogeneousComponent d h) := by
        rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hdm : m.degree = d := by
          rw [Finsupp.degree_eq_weight_one]; exact hhom (mem_support_iff.mp hm)
        have hprod_mul : (∏ j : Fin 7, (t * x j) ^ m j) = t ^ d * ∏ j : Fin 7, x j ^ m j := by
          simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
          have hsum_m : (∑ j : Fin 7, m j) = d := by
            simpa [Finsupp.degree_eq_sum] using hdm
          rw [hsum_m]
        rw [hprod_mul]; ring
      rw [hscale]; ring
    have hp_nn : ∀ t : K, 0 ≤ p.eval t := fun t => by rw [hp_eval t]; exact hh_nn _
    by_cases h40 : eval x h4 = 0
    · exact h40.ge
    · have hp_deg4 : p.natDegree = 4 := by
        apply le_antisymm
        · refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
          refine Finset.sup_le fun d hd => ?_
          have hdl : d < 5 := Finset.mem_range.mp hd
          exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)
        · apply Polynomial.le_natDegree_of_ne_zero
          simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          rw [Finset.sum_eq_single 4]
          · simpa [h4] using h40
          · intro d _ hne; rw [if_neg (Ne.symm hne), mul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      have hlc : p.leadingCoeff = eval x h4 := by
        rw [Polynomial.leadingCoeff, hp_deg4]
        simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single 4]
        · simp [h4]
        · intro d _ hne; rw [if_neg (Ne.symm hne), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [← hlc]
      exact (univar_nonneg_lead_and_even p hp_nn).1
  have hh4_no_rv : ∀ e ∈ h4.support, e 5 = 0 ∧ e 6 = 0 := by
    -- For fixed `(s, z)`, `t ↦ h4(s, z, t, 0)` is linear in `t` and `≥ 0`, so its `t`-coeff vanishes;
    -- similarly `t ↦ h4(s, z, 0, t)` is linear in `t` and `≥ 0`!
    have hcoeff_lin : ∀ (idx : Fin 7), (idx = 5 ∨ idx = 6) → ∀ e ∈ h4.support, e idx = 0 := by
      intro idx hidx
      let linCoeff : MvPolynomial (Fin 7) K :=
        ∑ e ∈ h4.support.filter (fun e => e idx = 1), monomial (e - Finsupp.single idx 1) (coeff e h4)
      have hlin0 : ∀ (x : Fin 7 → K), eval x linCoeff = 0 := by
        intro x
        let p : Polynomial K := Polynomial.C (eval (Function.update x idx 0) h4) +
          Polynomial.C (eval (Function.update x idx 0) linCoeff) * Polynomial.X
        have hp_eval : ∀ t : K, p.eval t = eval (Function.update x idx t) h4 := by
          intro t
          dsimp only [p]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          dsimp only [linCoeff]
          simp only [map_sum, eval_monomial]
          conv_lhs => arg 1; rw [mvPoly_eval_eq_finsupp_prod]
          conv_rhs => rw [mvPoly_eval_eq_finsupp_prod]
          have hpart : h4.support =
              h4.support.filter (fun e => e idx = 0) ∪ h4.support.filter (fun e => e idx = 1) := by
            ext e
            simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · intro he
              have hle := hh4_no_rv2 e he
              have he_le1 : e idx ≤ 1 := by rcases hidx with rfl | rfl <;> omega
              interval_cases hval : e idx
              · left; exact ⟨he, rfl⟩
              · right; exact ⟨he, rfl⟩
            · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
          have hdisj : Disjoint (h4.support.filter (fun e => e idx = 0))
              (h4.support.filter (fun e => e idx = 1)) := by
            rw [Finset.disjoint_filter]
            intro e _ h0 h1; omega
          have hsplit0 :
              ∑ e ∈ h4.support, coeff e h4 * e.prod (fun j n => Function.update x idx 0 j ^ n) =
              ∑ e ∈ h4.support.filter (fun e => e idx = 0),
                coeff e h4 * e.prod (fun j n => Function.update x idx 0 j ^ n) := by
            conv_lhs => rw [hpart, Finset.sum_union hdisj]
            have hzero_term : ∀ e ∈ h4.support.filter (fun e => e idx = 1),
                coeff e h4 * e.prod (fun j n => Function.update x idx 0 j ^ n) = 0 := by
              intro e he
              have h1 := (Finset.mem_filter.mp he).2
              rw [Finsupp.prod]
              have hprod0 : ∏ j ∈ e.support, Function.update x idx 0 j ^ e j = 0 :=
                Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (by omega : e idx ≠ 0)) (by simp [h1])
              rw [hprod0, mul_zero]
            rw [Finset.sum_eq_zero hzero_term, add_zero]
          rw [hsplit0]
          conv_rhs => rw [hpart, Finset.sum_union hdisj]
          congr 1
          · refine Finset.sum_congr rfl fun e he => ?_
            have h0 := (Finset.mem_filter.mp he).2
            congr 1
            refine Finsupp.prod_congr fun j hj => ?_
            have hj_ne : j ≠ idx := fun heq => (Finsupp.mem_support_iff.mp hj) (heq ▸ h0)
            simp [Function.update_of_ne hj_ne]
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun e he => ?_
            have h1 := (Finset.mem_filter.mp he).2
            have he_split : e = (e - Finsupp.single idx 1) + Finsupp.single idx 1 := by
              ext j
              by_cases hji : j = idx
              · subst hji; simp [h1]
              · simp [Finsupp.single_eq_of_ne hji]
            have hsub0 : (e - Finsupp.single idx 1 : Fin 7 →₀ ℕ) idx = 0 := by simp [h1]
            have hprod_t :
                e.prod (fun j n => Function.update x idx t j ^ n) =
                (e - Finsupp.single idx 1).prod (fun j n => Function.update x idx 0 j ^ n) * t := by
              conv_lhs => rw [he_split]
              rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
              rw [finsupp_prod_single_pow]
              simp only [Function.update_self, pow_one]
              congr 1
              refine Finsupp.prod_congr fun j hj => ?_
              have hj_ne : j ≠ idx := fun heq => (Finsupp.mem_support_iff.mp hj) (heq ▸ hsub0)
              simp [Function.update_of_ne hj_ne]
            rw [hprod_t]; ring
        have hp_nn : ∀ t : K, 0 ≤ p.eval t := fun t => by rw [hp_eval t]; exact hh4_nn _
        have hlc_ev : eval (Function.update x idx 0) linCoeff = 0 := by
          by_contra hne
          have hdeg1 : p.natDegree = 1 := by
            dsimp only [p]
            rw [add_comm, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ hne]
          have heven := (univar_nonneg_lead_and_even p hp_nn).2 (fun h0 => by
            have := congrArg Polynomial.natDegree h0; rw [hdeg1] at this; simp at this)
          rw [hdeg1] at heven
          exact absurd heven (by decide)
        -- Notice `linCoeff` does not depend on coordinate `idx`, so `eval x linCoeff = eval (update x idx 0) linCoeff`!
        have hindep : eval x linCoeff = eval (Function.update x idx 0) linCoeff := by
          dsimp only [linCoeff]
          simp only [map_sum, eval_monomial]
          refine Finset.sum_congr rfl fun e he => ?_
          have h1 := (Finset.mem_filter.mp he).2
          congr 1
          refine Finsupp.prod_congr fun j hj => ?_
          have hj_ne : j ≠ idx := fun heq => by
            have := Finsupp.mem_support_iff.mp hj
            rw [heq] at this; simp [h1] at this
          simp [Function.update_of_ne hj_ne]
        rw [hindep, hlc_ev]
      have hlin_zero : linCoeff = 0 := mvPoly_eq_zero_of_eval_zero hlin0
      intro e he
      have hle := hh4_no_rv2 e he
      have he_le1 : e idx ≤ 1 := by rcases hidx with rfl | rfl <;> omega
      by_contra hne0
      have he1 : e idx = 1 := by omega
      have hc := congrArg (coeff (e - Finsupp.single idx 1)) hlin_zero
      rw [coeff_zero] at hc
      dsimp only [linCoeff] at hc
      rw [coeff_sum, Finset.sum_eq_single e] at hc
      · rw [coeff_monomial, if_pos rfl] at hc
        exact (mem_support_iff.mp he) hc
      · intro e' he' hne
        have h1' := (Finset.mem_filter.mp he').2
        rw [coeff_monomial]
        split_ifs with hsub_eq
        · exfalso
          apply hne
          ext j
          by_cases hji : j = idx
          · subst hji; omega
          · have := congrArg (fun f => f j) hsub_eq
            simpa [Finsupp.single_eq_of_ne hji] using this
        · rfl
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨he, he1⟩) hnot
    intro e he
    exact ⟨hcoeff_lin 5 (Or.inl rfl) e he, hcoeff_lin 6 (Or.inr rfl) e he⟩
  -- Step 5: Every monomial `e ∈ h.support` with `e 5 + e 6 ≥ 1` has `e.degree ≤ 3`.
  have hh_rv_deg3 : ∀ e ∈ h.support, 1 ≤ e 5 + e 6 → e.degree ≤ 3 := by
    intro e he hrv
    have hd := hdeg4 e he
    by_contra hgt
    have hd4 : e.degree = 4 := by omega
    have he4 : e ∈ h4.support := by
      rw [mem_support_iff, MvPolynomial.coeff_homogeneousComponent, if_pos hd4]
      exact mem_support_iff.mp he
    have ⟨h5, h6⟩ := hh4_no_rv e he4
    omega
  -- Step 6: Any monomial `e ∈ h.support` has `e 5 + e 6 ≤ 2`, AND if `e 5 + e 6 = 2` then `e.degree = 2`!
  -- Prove both by evaluating `h` along `(s, z, t * u, t * w)` as a polynomial in `t` of degree `≤ 3`!
  -- Its `t^3` coeff is `∑_{e5+e6=3} coeff e h * u^{e5} * w^{e6}` (purely constant in `s, z` since `e.degree ≤ 3`!),
  -- which MUST be 0 because an odd-degree polynomial cannot be `≥ 0` everywhere!
  -- Its `t^2` coeff is affine in `(s, z)` and `≥ 0` for all `(s, z)`, hence CONSTANT in `(s, z)`!
  have hh_quad_const :
      (∀ e ∈ h.support, e 5 + e 6 ≤ 2) ∧
      (∀ e ∈ h.support, e 5 + e 6 = 2 → e.degree = 2) := by
    -- For any fixed `(s, z, u, w)`, `p(t) = h(s, z, t*u, t*w)` has degree `≤ 3` in `t`:
    let polyT : (Fin 5 → K) → K → K → Polynomial K := fun sz u w =>
      ∑ d ∈ Finset.range 4,
        Polynomial.C (∑ e ∈ h.support.filter (fun e => e 5 + e 6 = d),
          coeff e h * sz 0 ^ e 0 * sz 1 ^ e 1 * sz 2 ^ e 2 * sz 3 ^ e 3 * sz 4 ^ e 4 * u ^ e 5 * w ^ e 6) *
        Polynomial.X ^ d
    have hpolyT_eval : ∀ (sz : Fin 5 → K) (u w t : K),
        (polyT sz u w).eval t = eval ![sz 0, sz 1, sz 2, sz 3, sz 4, t * u, t * w] h := by
      intro sz u w t
      dsimp only [polyT]
      rw [Polynomial.eval_finsetSum, mvPoly_eval_eq_finsupp_prod]
      have hbound : ∀ e ∈ h.support, e 5 + e 6 < 4 := by
        intro e he
        by_cases h0 : e 5 + e 6 = 0
        · omega
        · have hd3 := hh_rv_deg3 e he (by omega)
          have hsum7 : e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 ≤ 3 := by
            simpa [Finsupp.degree_eq_sum, Fin.sum_univ_seven, add_assoc] using hd3
          omega
      conv_rhs =>
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : Fin 7 →₀ ℕ => e 5 + e 6)
          (fun e he => Finset.mem_range.mpr (hbound e he))]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he => ?_
      have hd_eq := (Finset.mem_filter.mp he).2
      have hprod7 :
          e.prod (fun j n => (![sz 0, sz 1, sz 2, sz 3, sz 4, t * u, t * w] : Fin 7 → K) j ^ n) =
            sz 0 ^ e 0 * sz 1 ^ e 1 * sz 2 ^ e 2 * sz 3 ^ e 3 * sz 4 ^ e 4 *
              u ^ e 5 * w ^ e 6 * t ^ d := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
        change sz 0 ^ e 0 * (sz 1 ^ e 1 * (sz 2 ^ e 2 * (sz 3 ^ e 3 * (sz 4 ^ e 4 *
          ((t * u) ^ e 5 * ((t * w) ^ e 6 * 1)))))) = _
        rw [mul_pow, mul_pow, ← hd_eq, pow_add]
        ring
      rw [hprod7]; ring
    have hpolyT_nn : ∀ sz u w t, 0 ≤ (polyT sz u w).eval t :=
      fun sz u w t => by rw [hpolyT_eval]; exact hh_nn _
    have hpolyT_deg_le3 : ∀ sz u w, (polyT sz u w).natDegree ≤ 3 := by
      intro sz u w
      refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun d hd => ?_)
      have hdl := Finset.mem_range.mp hd
      exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)
    have hpolyT_coeff : ∀ sz u w d, d < 4 →
        (polyT sz u w).coeff d =
          ∑ e ∈ h.support.filter (fun e => e 5 + e 6 = d),
            coeff e h * sz 0 ^ e 0 * sz 1 ^ e 1 * sz 2 ^ e 2 * sz 3 ^ e 3 * sz 4 ^ e 4 * u ^ e 5 * w ^ e 6 := by
      intro sz u w d hd
      dsimp only [polyT]
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single d]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
      · intro k _ hkd; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hkd), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr hd) hnot
    -- Degree 3 coefficient MUST be 0 for every `sz, u, w`!
    have hdeg3_zero : ∀ sz u w, (polyT sz u w).coeff 3 = 0 := by
      intro sz u w
      by_contra hne
      have hd3 : (polyT sz u w).natDegree = 3 :=
        le_antisymm (hpolyT_deg_le3 sz u w) (Polynomial.le_natDegree_of_ne_zero hne)
      have hev := (univar_nonneg_lead_and_even (polyT sz u w) (hpolyT_nn sz u w)).2 (fun h0 => by
        rw [h0] at hne; simp at hne)
      rw [hd3] at hev
      exact absurd hev (by decide)
    -- Therefore EVERY monomial with `e 5 + e 6 = 3` has `coeff e h = 0`!
    have hno3 : ∀ e ∈ h.support, e 5 + e 6 ≤ 2 := by
      -- For `e 5 + e 6 = 3`, `e 0 = e 1 = e 2 = e 3 = e 4 = 0`, so `(polyT 0 u w).coeff 3 = ∑_{k=0}^3 c_k u^k w^{3-k} = 0`!
      have hsum3 : ∀ u : K, ∑ k ∈ Finset.range 4, u ^ k *
          (∑ e ∈ h.support.filter (fun e => e 5 = k ∧ e 6 = 3 - k), coeff e h) = 0 := by
        intro u
        have h3 := hdeg3_zero (fun _ => 1) u 1
        rw [hpolyT_coeff (fun _ => 1) u 1 3 (by omega)] at h3
        rw [← h3]
        symm
        have hpart : ∀ (f : (Fin 7 →₀ ℕ) → K),
            ∑ e ∈ h.support.filter (fun e => e 5 + e 6 = 3), f e =
              ∑ k ∈ Finset.range 4, ∑ e ∈ h.support.filter (fun e => e 5 = k ∧ e 6 = 3 - k), f e := by
          intro f
          symm
          rw [← Finset.sum_fiberwise_of_maps_to (s := h.support.filter (fun e => e 5 + e 6 = 3))
            (t := Finset.range 4) (g := fun e : Fin 7 →₀ ℕ => e 5)
            (fun e he => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp he).2; omega))]
          refine Finset.sum_congr rfl fun k hk => ?_
          congr 1
          ext e
          simp only [Finset.mem_filter]
          have hkl := Finset.mem_range.mp hk
          constructor
          · rintro ⟨he, hk', h6'⟩; exact ⟨⟨he, by omega⟩, hk'⟩
          · rintro ⟨⟨he, hsum⟩, hk'⟩; exact ⟨he, hk', by omega⟩
        rw [hpart]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        rcases Finset.mem_filter.mp he with ⟨_, hk, _⟩
        simp [hk]; ring
      intro e he
      by_contra hgt
      have hd3 := hh_rv_deg3 e he (by omega)
      have hsum7 : e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 ≤ 3 := by
        simpa [Finsupp.degree_eq_sum, Fin.sum_univ_seven, add_assoc] using hd3
      have h56 : e 5 + e 6 = 3 := by omega
      -- Univariate polynomial in `u` of degree ≤ 3 vanishes for all `u`, so coeff of `u^{e 5}` is 0!
      let P : Polynomial K := ∑ k ∈ Finset.range 4,
        Polynomial.C (∑ e' ∈ h.support.filter (fun e' => e' 5 = k ∧ e' 6 = 3 - k), coeff e' h) *
          Polynomial.X ^ k
      have hP0 : P = 0 := by
        by_contra hne
        let S : Finset K := (Finset.range (P.natDegree + 1)).image (fun n : ℕ => (n : K))
        have hsub : S ⊆ P.roots.toFinset := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
          dsimp only [P]
          rw [Polynomial.eval_finsetSum]
          have h1 : (∑ k ∈ Finset.range 4,
              Polynomial.eval (n : K) (Polynomial.C (∑ e' ∈ h.support.filter (fun e' => e' 5 = k ∧ e' 6 = 3 - k), coeff e' h) *
                Polynomial.X ^ k)) =
              ∑ k ∈ Finset.range 4, (n : K) ^ k *
                (∑ e' ∈ h.support.filter (fun e' => e' 5 = k ∧ e' 6 = 3 - k), coeff e' h) := by
            refine Finset.sum_congr rfl fun k _ => by
              simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
              ring
          rw [h1]; exact hsum3 (n : K)
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn (fun a _ b _ hab => Nat.cast_injective hab), Finset.card_range] at h1
        have h2 : P.roots.toFinset.card ≤ P.natDegree :=
          le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' P)
        omega
      have hc := congrArg (fun q => q.coeff (e 5)) hP0
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single (e 5)] at hc
      · simp only [↓reduceIte, mul_one] at hc
        rw [Finset.sum_eq_single e] at hc
        · exact (mem_support_iff.mp he) hc
        · intro e' he' hne
          rcases Finset.mem_filter.mp he' with ⟨he'_s, h5', h6'⟩
          exfalso; apply hne
          have hd3' := hh_rv_deg3 e' he'_s (by omega)
          have hsum7' : e' 0 + e' 1 + e' 2 + e' 3 + e' 4 + e' 5 + e' 6 ≤ 3 := by
            simpa [Finsupp.degree_eq_sum, Fin.sum_univ_seven, add_assoc] using hd3'
          exact fin7_finsupp_ext (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨he, rfl, by omega⟩) hnot
      · intro k _ hkne; rw [if_neg (Ne.symm hkne), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    -- Now `polyT sz u w` has degree `≤ 2`, and its `t^2` coefficient is `≥ 0` for all `sz, u, w`!
    have hcoeff2_nn : ∀ sz u w, 0 ≤ (polyT sz u w).coeff 2 := by
      intro sz u w
      by_cases hc2 : (polyT sz u w).coeff 2 = 0
      · exact hc2.ge
      · have hdeg2 : (polyT sz u w).natDegree = 2 := by
          apply le_antisymm
          · refine le_trans (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_) le_rfl
            by_cases hk3 : k = 3
            · rw [hk3]; exact hdeg3_zero sz u w
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hpolyT_deg_le3 sz u w) (by omega))
          · exact Polynomial.le_natDegree_of_ne_zero hc2
        have hlc : (polyT sz u w).leadingCoeff = (polyT sz u w).coeff 2 := by
          rw [Polynomial.leadingCoeff, hdeg2]
        rw [← hlc]
        exact (univar_nonneg_lead_and_even (polyT sz u w) (hpolyT_nn sz u w)).1
    -- For every `(u, w)` and every coordinate `idx : Fin 5`, `t ↦ (polyT (update 0 idx t) u w).coeff 2`
    -- is an AFFINE polynomial in `t` nonnegative for all `t`, so its linear `t`-coeff vanishes!
    refine ⟨hno3, fun e he h56 => ?_⟩
    have hd3 := hh_rv_deg3 e he (by omega)
    have hsum7 : e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 ≤ 3 := by
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_seven, add_assoc] using hd3
    by_contra hne2
    have hsum3 : e 0 + e 1 + e 2 + e 3 + e 4 = 1 := by
      have hdeg_e : e.degree = e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 := by
        simp [Finsupp.degree_eq_sum, Fin.sum_univ_seven, add_assoc]
      omega
    -- Pick the unique `idx : Fin 5` with `e idx = 1`.
    have hex_idx : ∃ idx : Fin 5, e idx.castSucc.castSucc = 1 := by
      by_cases h0 : e 0 = 1
      · exact ⟨0, h0⟩
      · by_cases h1 : e 1 = 1
        · exact ⟨1, h1⟩
        · by_cases h2 : e 2 = 1
          · exact ⟨2, h2⟩
          · by_cases h3 : e 3 = 1
            · exact ⟨3, h3⟩
            · exact ⟨4, by change e 4 = 1; omega⟩
    obtain ⟨idx, hidx1⟩ := hex_idx
    -- Show the `idx`-linear coefficient of `(polyT (Function.update 0 idx t) u w).coeff 2` is 0 for all `u, w`!
    have hlin_idx0 : ∀ u w : K,
        ∑ e' ∈ h.support.filter (fun e' => e' 5 + e' 6 = 2 ∧ e' idx.castSucc.castSucc = 1),
          coeff e' h * u ^ e' 5 * w ^ e' 6 = 0 := by
      intro u w
      let c0 := ∑ e' ∈ h.support.filter (fun e' => e' 5 + e' 6 = 2 ∧ e'.degree = 2),
        coeff e' h * u ^ e' 5 * w ^ e' 6
      let c1 := ∑ e' ∈ h.support.filter (fun e' => e' 5 + e' 6 = 2 ∧ e' idx.castSucc.castSucc = 1),
        coeff e' h * u ^ e' 5 * w ^ e' 6
      let q_aff : Polynomial K := Polynomial.C c0 + Polynomial.C c1 * Polynomial.X
      have hq_eval : ∀ t : K, q_aff.eval t = (polyT (Function.update (0 : Fin 5 → K) idx t) u w).coeff 2 := by
        intro t
        rw [hpolyT_coeff _ _ _ 2 (by omega)]
        dsimp only [q_aff, c0, c1]
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
        -- Every `e' ∈ h.support` with `e' 5 + e' 6 = 2` has `e' 0..4` sum either `0` (deg 2) or `1` (deg 3)!
        have hsplit : ∀ e' ∈ h.support.filter (fun e' => e' 5 + e' 6 = 2),
            coeff e' h * (Function.update (0 : Fin 5 → K) idx t 0) ^ e' 0 *
              (Function.update (0 : Fin 5 → K) idx t 1) ^ e' 1 *
              (Function.update (0 : Fin 5 → K) idx t 2) ^ e' 2 *
              (Function.update (0 : Fin 5 → K) idx t 3) ^ e' 3 *
              (Function.update (0 : Fin 5 → K) idx t 4) ^ e' 4 * u ^ e' 5 * w ^ e' 6 =
            (if e'.degree = 2 then coeff e' h * u ^ e' 5 * w ^ e' 6 else 0) +
            (if e' idx.castSucc.castSucc = 1 then coeff e' h * u ^ e' 5 * w ^ e' 6 * t else 0) := by
          intro e' he'
          rcases Finset.mem_filter.mp he' with ⟨he'_s, h56'⟩
          have hd3' := hh_rv_deg3 e' he'_s (by omega)
          have hsum7' : e' 0 + e' 1 + e' 2 + e' 3 + e' 4 + e' 5 + e' 6 ≤ 3 := by
            simpa [Finsupp.degree_eq_sum, Fin.sum_univ_seven, add_assoc] using hd3'
          have hdeg_e' : e'.degree = e' 0 + e' 1 + e' 2 + e' 3 + e' 4 + e' 5 + e' 6 := by
            simp [Finsupp.degree_eq_sum, Fin.sum_univ_seven, add_assoc]
          by_cases h0s : e' 0 + e' 1 + e' 2 + e' 3 + e' 4 = 0
          · have h0' : e' 0 = 0 := by omega
            have h1' : e' 1 = 0 := by omega
            have h2' : e' 2 = 0 := by omega
            have h3' : e' 3 = 0 := by omega
            have h4' : e' 4 = 0 := by omega
            have hidx0 : e' idx.castSucc.castSucc = 0 := by
              fin_cases idx <;> first | exact h0' | exact h1' | exact h2' | exact h3' | exact h4'
            rw [if_pos (by omega), if_neg (by omega), h0', h1', h2', h3', h4']
            ring
          · have h1s : e' 0 + e' 1 + e' 2 + e' 3 + e' 4 = 1 := by omega
            rw [if_neg (by omega), zero_add]
            have h0_le : e' 0 ≤ 1 := by omega
            have h1_le : e' 1 ≤ 1 := by omega
            have h2_le : e' 2 ≤ 1 := by omega
            have h3_le : e' 3 ≤ 1 := by omega
            have h4_le : e' 4 ≤ 1 := by omega
            fin_cases idx <;>
              (interval_cases h0' : e' 0 <;> interval_cases h1' : e' 1 <;> interval_cases h2' : e' 2 <;>
                interval_cases h3' : e' 3 <;> interval_cases h4' : e' 4 <;> try omega) <;>
              (simp [Function.update, h0', h1', h2', h3', h4']; try ring)
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1
        · rw [← Finset.sum_filter, Finset.filter_filter]
        · rw [← Finset.sum_filter, Finset.filter_filter]
      have hq_nn : ∀ t : K, 0 ≤ q_aff.eval t := fun t => by rw [hq_eval t]; exact hcoeff2_nn _ u w
      by_contra hc1_ne
      have hdeg1 : q_aff.natDegree = 1 := by
        dsimp only [q_aff]
        rw [add_comm, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ hc1_ne]
      have hev := (univar_nonneg_lead_and_even q_aff hq_nn).2 (fun h0 => by
        have := congrArg Polynomial.natDegree h0; rw [hdeg1] at this; simp at this)
      rw [hdeg1] at hev
      exact absurd hev (by decide)
    -- Extract the `u^{e 5}` coeff from `hlin_idx0 u 1 = 0` to get `coeff e h = 0`!
    let P2 : Polynomial K := ∑ k ∈ Finset.range 3,
      Polynomial.C (∑ e' ∈ h.support.filter (fun e' => e' 5 = k ∧ e' 6 = 2 - k ∧ e' idx.castSucc.castSucc = 1), coeff e' h) *
        Polynomial.X ^ k
    have hP2_zero : P2 = 0 := by
      by_contra hne
      let S : Finset K := (Finset.range (P2.natDegree + 1)).image (fun n : ℕ => (n : K))
      have hsub : S ⊆ P2.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        dsimp only [P2]
        rw [Polynomial.eval_finsetSum]
        have h1 := hlin_idx0 (n : K) 1
        rw [← h1]
        symm
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := h.support.filter (fun e' => e' 5 + e' 6 = 2 ∧ e' idx.castSucc.castSucc = 1))
          (t := Finset.range 3) (g := fun e' : Fin 7 →₀ ℕ => e' 5)
          (fun e' he' => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp he').2.1; omega))]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkl := Finset.mem_range.mp hk
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
        have hfilt : (h.support.filter (fun e' => e' 5 + e' 6 = 2 ∧ e' idx.castSucc.castSucc = 1)).filter
            (fun e' => e' 5 = k) =
            h.support.filter (fun e' => e' 5 = k ∧ e' 6 = 2 - k ∧ e' idx.castSucc.castSucc = 1) := by
          ext e'; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨hs, hsum, hidx'⟩, h5'⟩; exact ⟨hs, h5', by omega, hidx'⟩
          · rintro ⟨hs, h5', h6', hidx'⟩; exact ⟨⟨hs, by omega, hidx'⟩, h5'⟩
        rw [hfilt]
        refine Finset.sum_congr rfl fun e' he' => ?_
        have h5' := (Finset.mem_filter.mp he').2.1
        simp [h5']
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn (fun a _ b _ hab => Nat.cast_injective hab), Finset.card_range] at h1
      have h2 : P2.roots.toFinset.card ≤ P2.natDegree :=
        le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' P2)
      omega
    have hc := congrArg (fun q => q.coeff (e 5)) hP2_zero
    simp only [P2, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single (e 5)] at hc
    · simp only [↓reduceIte, mul_one] at hc
      rw [Finset.sum_eq_single e] at hc
      · exact (mem_support_iff.mp he) hc
      · intro e' he' hne
        rcases Finset.mem_filter.mp he' with ⟨he'_s, h5', h6', hidx'⟩
        exfalso; apply hne
        have hd3' := hh_rv_deg3 e' he'_s (by omega)
        have hsum7' : e' 0 + e' 1 + e' 2 + e' 3 + e' 4 + e' 5 + e' 6 ≤ 3 := by
          simpa [Finsupp.degree_eq_sum, Fin.sum_univ_seven, add_assoc] using hd3'
        rcases idx with ⟨idx_v, hidx_lt⟩
        interval_cases idx_v
        · change e 0 = 1 at hidx1; change e' 0 = 1 at hidx'
          exact fin7_finsupp_ext (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · change e 1 = 1 at hidx1; change e' 1 = 1 at hidx'
          exact fin7_finsupp_ext (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · change e 2 = 1 at hidx1; change e' 2 = 1 at hidx'
          exact fin7_finsupp_ext (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · change e 3 = 1 at hidx1; change e' 3 = 1 at hidx'
          exact fin7_finsupp_ext (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · change e 4 = 1 at hidx1; change e' 4 = 1 at hidx'
          exact fin7_finsupp_ext (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨he, rfl, by omega, hidx1⟩) hnot
    · intro k _ hkne; rw [if_neg (Ne.symm hkne), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  -- Step 7: Use `clearVSubst` (`r = t, v = t⁻¹`) to kill `B_{vv}`, hence `B_{rv}`, hence `ℓ_v`,
  -- proving `∀ e ∈ h.support, e 6 = 0`!
  let eVV : Fin 7 →₀ ℕ := Finsupp.single 6 2
  let eRV : Fin 7 →₀ ℕ := Finsupp.single 5 1 + Finsupp.single 6 1
  have hBvv_zero : coeff eVV h = 0 := by
    obtain ⟨M, hM⟩ := exists_list_v_deg_bound fs
    let M' := max M 2
    have hM' : ∀ f ∈ fs, ∀ e ∈ f.support, e 6 ≤ M' :=
      fun f hf e he => le_trans (hM f hf e he) (le_max_left _ _)
    have hh_v2 : ∀ e ∈ h.support, e 6 ≤ 2 := fun e he => by
      have := hh_quad_const.1 e he; omega
    let Hpoly : Polynomial (MvPolynomial (Fin 4) K) := clearVSubst 2 h
    let Qpoly : Polynomial (MvPolynomial (Fin 4) K) := Hpoly * (Polynomial.C (p5Poly K) + Polynomial.X ^ 2)
    have hpoly_eq :
        ((fs.map (clearVSubst M')).map fun g => g ^ 2).sum = Polynomial.X ^ (2 * (M' - 1)) * Qpoly := by
      apply poly_mv4_eq_of_eval_eq
      intro z t ht
      have hlhs := eval_clearVSubst_sos M' fs hM' z t ht
      have hH := eval_clearVSubst 2 h hh_v2 z t ht
      have hJ : eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] (jPoly7 K) = eval z (p5Poly K) + t ^ 2 :=
        eval_jPoly7_inv z ht
      rw [hlhs, heq, map_mul, hJ]
      simp only [Qpoly, Hpoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_add, Polynomial.eval_C, map_mul, map_pow, map_add, eval_C, hH]
      have hexp : 2 * (M' - 1) + 2 = 2 * M' := by omega
      calc t ^ (2 * M') * (eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] h * (eval z (p5Poly K) + t ^ 2))
          = (t ^ (2 * (M' - 1)) * t ^ 2) * (eval ![1, z 0, z 1, z 2, z 3, t, t⁻¹] h * (eval z (p5Poly K) + t ^ 2)) := by
              rw [← pow_add, hexp]
        _ = _ := by ring
    obtain ⟨gs, hgs⟩ := lowest_coeff_sos_of_t_pow_mul (fs.map (clearVSubst M')) (M' - 1) Qpoly hpoly_eq
    have hQ0 : Qpoly.coeff 0 = Hpoly.coeff 0 * p5Poly K := by
      dsimp only [Qpoly]; rw [Polynomial.mul_coeff_zero]; simp
    -- Compute `Hpoly.coeff 0 = C (coeff eVV h)`:
    have hH0 : Hpoly.coeff 0 = C (coeff eVV h) := by
      dsimp only [Hpoly, clearVSubst]
      rw [Polynomial.finsetSum_coeff]
      by_cases heVV : eVV ∈ h.support
      · rw [Finset.sum_eq_single eVV]
        · rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
          have h56 : 2 + eVV 5 - eVV 6 = 0 := by simp [eVV]
          rw [if_pos h56]
          have hm0 : Finsupp.equivFunOnFinite.symm ![eVV 1, eVV 2, eVV 3, eVV 4] = 0 := by
            ext j; fin_cases j <;> simp [eVV]
          rw [hm0, monomial_zero']
        · intro e he hne
          rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
          split_ifs with h0
          · exfalso; apply hne
            have hv2 := hh_v2 e he
            have h56 := hh_quad_const.1 e he
            have hdeg2 := hh_quad_const.2 e he (by omega)
            have hsum7 : e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 = 2 := by
              simpa [Finsupp.degree_eq_sum, Fin.sum_univ_seven, add_assoc] using hdeg2
            ext j; fin_cases j <;> simp [eVV] <;> omega
          · rfl
        · intro hnot; exact absurd heVV hnot
      · rw [MvPolynomial.notMem_support_iff.mp heVV, map_zero]
        refine Finset.sum_eq_zero fun e he => ?_
        rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
        split_ifs with h0
        · exfalso; apply heVV
          have hv2 := hh_v2 e he
          have h56 := hh_quad_const.1 e he
          have hdeg2 := hh_quad_const.2 e he (by omega)
          have hsum7 : e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 = 2 := by
            simpa [Finsupp.degree_eq_sum, Fin.sum_univ_seven, add_assoc] using hdeg2
          have heq_e : e = eVV := by ext j; fin_cases j <;> simp [eVV] <;> omega
          rwa [← heq_e]
        · rfl
    rw [hQ0, hH0] at hgs
    have hc_zero := p5_no_nonzero_sos_multiplier_deg_le_3 (C (coeff eVV h)) gs
      (fun e he => by
        rw [coeff_C]
        split_ifs with h0
        · subst h0; simp at he
        · rfl) hgs
    have := congrArg (coeff 0) hc_zero
    simpa using this
  -- Since `B = [[B_rr, B_rv/2], [B_rv/2, B_vv]]` is PSD and `B_vv = 0`, we get `B_rv = 0`!
  have hBrv_zero : coeff eRV h = 0 := by
    -- Evaluate `h(0, 0, 0, 0, 0, 1, t)`: since `e 5 + e 6 ≤ 2`, `eVV` has coeff 0, and
    -- every `e` with `e 5 + e 6 = 2` has `e 0..4 = 0`, `h(0, 0, 0, 0, 0, t, t^2)` or
    -- simply `h(0, 0, 0, 0, 0, r₀, t)` is AFFINE in `t` (`coeff (single 6 1) h + coeff eRV h * r₀` times `t` + const)!
    have haff_v : ∀ (r₀ : K),
        coeff (Finsupp.single 6 1) h + coeff eRV h * r₀ = 0 := by
      intro r₀
      let c0 := ∑ e ∈ h.support.filter (fun e => e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 0 ∧ e 4 = 0 ∧ e 6 = 0),
        coeff e h * r₀ ^ e 5
      let c1 := coeff (Finsupp.single 6 1) h + coeff eRV h * r₀
      let qv : Polynomial K := Polynomial.C c0 + Polynomial.C c1 * Polynomial.X
      have hqv_eval : ∀ t : K, qv.eval t = eval ![0, 0, 0, 0, 0, r₀, t] h := by
        intro t
        dsimp only [qv, c0, c1]
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
        rw [mvPoly_eval_eq_finsupp_prod]
        have hzero_other : ∀ e ∈ h.support,
            coeff e h * e.prod (fun j n => (![0, 0, 0, 0, 0, r₀, t] : Fin 7 → K) j ^ n) =
            (if e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 0 ∧ e 4 = 0 ∧ e 6 = 0 then coeff e h * r₀ ^ e 5 else 0) +
            (if e = Finsupp.single 6 1 then coeff (Finsupp.single 6 1) h * t else 0) +
            (if e = eRV then coeff eRV h * r₀ * t else 0) := by
          intro e he
          have h56 := hh_quad_const.1 e he
          by_cases h04 : e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 0 ∧ e 4 = 0
          · rcases h04 with ⟨h0, h1, h2, h3, h4'⟩
            have hprod7 : e.prod (fun j n => (![0, 0, 0, 0, 0, r₀, t] : Fin 7 → K) j ^ n) = r₀ ^ e 5 * t ^ e 6 := by
              rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
              simp [Fin.prod_univ_succ, h0, h1, h2, h3, h4']
            rw [hprod7]
            have h6_le : e 6 ≤ 2 := by omega
            interval_cases h6 : e 6
            · have hne1 : e ≠ Finsupp.single 6 1 := fun h => by have := congrArg (fun f => f 6) h; simp at this; omega
              have hne2 : e ≠ eRV := fun h => by have := congrArg (fun f => f 6) h; simp [eRV] at this; omega
              rw [if_pos ⟨h0, h1, h2, h3, h4', rfl⟩, if_neg hne1, if_neg hne2]; ring
            · have h5_le : e 5 ≤ 1 := by omega
              interval_cases h5 : e 5
              · have he1 : e = Finsupp.single 6 1 := by ext j; fin_cases j <;> simp <;> omega
                have hne2 : e ≠ eRV := fun h => by have := congrArg (fun f => f 5) h; simp [eRV] at this; omega
                rw [if_neg (by omega), if_pos he1, if_neg hne2, he1]; ring
              · have he2 : e = eRV := by ext j; fin_cases j <;> simp [eRV] <;> omega
                have hne1 : e ≠ Finsupp.single 6 1 := fun h => by have := congrArg (fun f => f 5) h; simp at this; omega
                rw [if_neg (by omega), if_neg hne1, if_pos he2, he2]; ring
            · have he_vv : e = eVV := by ext j; fin_cases j <;> simp [eVV] <;> omega
              rw [he_vv, hBvv_zero, zero_mul]
              have hne1 : eVV ≠ Finsupp.single 6 1 := fun h => by have := congrArg (fun f => f 6) h; simp [eVV] at this
              have hne2 : eVV ≠ eRV := fun h => by have := congrArg (fun f => f 6) h; simp [eVV, eRV] at this
              rw [if_neg (by simp [eVV]), if_neg hne1, if_neg hne2]; ring
          · have hprod0 : e.prod (fun j n => (![0, 0, 0, 0, 0, r₀, t] : Fin 7 → K) j ^ n) = 0 := by
              rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
              simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, mul_one]
              by_cases h0 : e 0 ≠ 0; · simp [zero_pow h0]
              by_cases h1 : e 1 ≠ 0; · simp [zero_pow h1]
              by_cases h2 : e 2 ≠ 0; · simp [zero_pow h2]
              by_cases h3 : e 3 ≠ 0; · simp [zero_pow h3]
              by_cases h4' : e 4 ≠ 0; · simp [zero_pow h4']
              exact absurd ⟨not_ne_iff.mp h0, not_ne_iff.mp h1, not_ne_iff.mp h2,
                not_ne_iff.mp h3, not_ne_iff.mp h4'⟩ h04
            have hne1 : e ≠ Finsupp.single 6 1 := fun h => h04 (by rw [h]; simp)
            have hne2 : e ≠ eRV := fun h => h04 (by rw [h]; simp [eRV])
            rw [hprod0, mul_zero, if_neg (fun hc => h04 ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩),
              if_neg hne1, if_neg hne2]; ring
        rw [Finset.sum_congr rfl hzero_other, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_filter]
        have ht1 : (∑ e ∈ h.support, if e = Finsupp.single 6 1 then coeff (Finsupp.single 6 1) h * t else 0) =
            coeff (Finsupp.single 6 1) h * t := by
          by_cases hm : Finsupp.single 6 1 ∈ h.support
          · simp [hm]
          · simp [MvPolynomial.notMem_support_iff.mp hm]
        have ht2 : (∑ e ∈ h.support, if e = eRV then coeff eRV h * r₀ * t else 0) =
            coeff eRV h * r₀ * t := by
          by_cases hm : eRV ∈ h.support
          · simp [hm]
          · simp [MvPolynomial.notMem_support_iff.mp hm]
        rw [ht1, ht2]; ring
      have hqv_nn : ∀ t : K, 0 ≤ qv.eval t := fun t => by rw [hqv_eval t]; exact hh_nn _
      by_contra hc1_ne
      have hdeg1 : qv.natDegree = 1 := by
        dsimp only [qv]
        rw [add_comm, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ hc1_ne]
      have hev := (univar_nonneg_lead_and_even qv hqv_nn).2 (fun h0 => by
        have := congrArg Polynomial.natDegree h0; rw [hdeg1] at this; simp at this)
      rw [hdeg1] at hev
      exact absurd hev (by decide)
    have h0 := haff_v 0
    have h1 := haff_v 1
    linarith
  -- Now `h` is completely AFFINE in `v` (every monomial `e ∈ h.support` has `e 6 ≤ 1`!),
  -- so since `h ≥ 0` everywhere on `K^7`, EVERY monomial with `e 6 = 1` vanishes!
  have hv_indep : ∀ e ∈ h.support, e 6 = 0 := by
    have hv_le1 : ∀ e ∈ h.support, e 6 ≤ 1 := by
      intro e he
      have h56 := hh_quad_const.1 e he
      by_contra hgt
      have h62 : e 6 = 2 := by omega
      have hdeg2 := hh_quad_const.2 e he (by omega)
      have hsum7 : e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 = 2 := by
        simpa [Finsupp.degree_eq_sum, Fin.sum_univ_seven, add_assoc] using hdeg2
      have he_vv : e = eVV := by ext j; fin_cases j <;> simp [eVV] <;> omega
      exact (mem_support_iff.mp he) (he_vv ▸ hBvv_zero)
    let lv : MvPolynomial (Fin 7) K :=
      ∑ e ∈ h.support.filter (fun e => e 6 = 1), monomial (e - Finsupp.single 6 1) (coeff e h)
    have hlv_eval0 : ∀ x : Fin 7 → K, eval x lv = 0 := by
      intro x
      let qv : Polynomial K := Polynomial.C (eval (Function.update x 6 0) h) +
        Polynomial.C (eval (Function.update x 6 0) lv) * Polynomial.X
      have hqv_eval : ∀ t : K, qv.eval t = eval (Function.update x 6 t) h := by
        intro t
        dsimp only [qv]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [lv]
        simp only [map_sum, eval_monomial]
        conv_lhs => arg 1; rw [mvPoly_eval_eq_finsupp_prod]
        conv_rhs => rw [mvPoly_eval_eq_finsupp_prod]
        have hpart : h.support =
            h.support.filter (fun e => e 6 = 0) ∪ h.support.filter (fun e => e 6 = 1) := by
          ext e
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · intro he
            have hle := hv_le1 e he
            interval_cases h6 : e 6
            · left; exact ⟨he, rfl⟩
            · right; exact ⟨he, rfl⟩
          · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
        have hdisj : Disjoint (h.support.filter (fun e => e 6 = 0))
            (h.support.filter (fun e => e 6 = 1)) := by
          rw [Finset.disjoint_filter]; intro e _ h0 h1; omega
        have hsplit0 :
            ∑ e ∈ h.support, coeff e h * e.prod (fun j n => Function.update x 6 0 j ^ n) =
            ∑ e ∈ h.support.filter (fun e => e 6 = 0),
              coeff e h * e.prod (fun j n => Function.update x 6 0 j ^ n) := by
          conv_lhs => rw [hpart, Finset.sum_union hdisj]
          have hzero_term : ∀ e ∈ h.support.filter (fun e => e 6 = 1),
              coeff e h * e.prod (fun j n => Function.update x 6 0 j ^ n) = 0 := by
            intro e he
            have h1 := (Finset.mem_filter.mp he).2
            rw [Finsupp.prod]
            rw [Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (by omega : e 6 ≠ 0)) (by simp [h1]), mul_zero]
          rw [Finset.sum_eq_zero hzero_term, add_zero]
        rw [hsplit0]
        conv_rhs => rw [hpart, Finset.sum_union hdisj]
        congr 1
        · refine Finset.sum_congr rfl fun e he => ?_
          have h0 := (Finset.mem_filter.mp he).2
          congr 1
          refine Finsupp.prod_congr fun j hj => ?_
          have hj_ne : j ≠ 6 := fun heq => (Finsupp.mem_support_iff.mp hj) (heq ▸ h0)
          simp [Function.update_of_ne hj_ne]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e he => ?_
          have h1 := (Finset.mem_filter.mp he).2
          have he_split : e = (e - Finsupp.single 6 1) + Finsupp.single 6 1 := by
            ext j
            by_cases hj : j = 6
            · subst hj; simp [h1]
            · simp [Finsupp.single_eq_of_ne hj]
          have hsub0 : (e - Finsupp.single 6 1 : Fin 7 →₀ ℕ) 6 = 0 := by simp [h1]
          have hprod_t :
              e.prod (fun j n => Function.update x 6 t j ^ n) =
              (e - Finsupp.single 6 1).prod (fun j n => Function.update x 6 0 j ^ n) * t := by
            conv_lhs => rw [he_split]
            rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
            rw [finsupp_prod_single_pow]
            simp only [Function.update_self, pow_one]
            congr 1
            refine Finsupp.prod_congr fun j hj => ?_
            have hj_ne : j ≠ 6 := fun heq => (Finsupp.mem_support_iff.mp hj) (heq ▸ hsub0)
            simp [Function.update_of_ne hj_ne]
          rw [hprod_t]; ring
      have hqv_nn : ∀ t : K, 0 ≤ qv.eval t := fun t => by rw [hqv_eval t]; exact hh_nn _
      have hlv_upd : eval (Function.update x 6 0) lv = 0 := by
        by_contra hne
        have hdeg1 : qv.natDegree = 1 := by
          dsimp only [qv]
          rw [add_comm, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ hne]
        have hev := (univar_nonneg_lead_and_even qv hqv_nn).2 (fun h0 => by
          have := congrArg Polynomial.natDegree h0; rw [hdeg1] at this; simp at this)
        rw [hdeg1] at hev
        exact absurd hev (by decide)
      have hindep : eval x lv = eval (Function.update x 6 0) lv := by
        dsimp only [lv]
        simp only [map_sum, eval_monomial]
        refine Finset.sum_congr rfl fun e he => ?_
        have h1 := (Finset.mem_filter.mp he).2
        congr 1
        refine Finsupp.prod_congr fun j hj => ?_
        have hj_ne : j ≠ 6 := fun heq => by
          have := Finsupp.mem_support_iff.mp hj
          rw [heq] at this; simp [h1] at this
        simp [Function.update_of_ne hj_ne]
      rw [hindep, hlv_upd]
    have hlv0 : lv = 0 := mvPoly_eq_zero_of_eval_zero hlv_eval0
    intro e he
    have hle := hv_le1 e he
    by_contra hne0
    have h1 : e 6 = 1 := by omega
    have hc := congrArg (coeff (e - Finsupp.single 6 1)) hlv0
    rw [coeff_zero] at hc
    dsimp only [lv] at hc
    rw [coeff_sum, Finset.sum_eq_single e] at hc
    · rw [coeff_monomial, if_pos rfl] at hc
      exact (mem_support_iff.mp he) hc
    · intro e' he' hne
      have h1' := (Finset.mem_filter.mp he').2
      rw [coeff_monomial]
      split_ifs with hsub_eq
      · exfalso; apply hne
        ext j; by_cases hj : j = 6; · subst hj; omega
        · have := congrArg (fun f => f j) hsub_eq; simpa [Finsupp.single_eq_of_ne hj] using this
      · rfl
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨he, h1⟩) hnot
  -- Step 8: Vanishing at all 5 bad points (immediate from `jPoly7_no_v_independent_pos_multiplier`)
  -- AND Degree-4 Search Corollary (`∃ gs, sos7 gs = h`) via leading `v^2` coefficient `∑ A_j^2 = r^2 * h`!
  refine ⟨hv_indep, jPoly7_no_v_independent_pos_multiplier h fs hv_indep heq, ?_⟩
  -- For each `f ∈ fs`, view `f` as a polynomial in `v` (`X 6`) over `K[s, z, r]`:
  -- Since `h * J` has `v`-degree `≤ 2` with `v^2` coefficient `r^2 * h`, every `f ∈ fs` has
  -- `v`-degree `≤ 1`, and the `v^1` coefficients `A_f` satisfy `∑ A_f^2 = r^2 * h`!
  let coeffV : ℕ → MvPolynomial (Fin 7) K → MvPolynomial (Fin 7) K := fun k f =>
    ∑ e ∈ f.support.filter (fun e => e 6 = k), monomial (e - Finsupp.single 6 k) (coeff e f)
  have hfs_v1 : ∀ f ∈ fs, ∀ e ∈ f.support, e 6 ≤ 1 := by
    obtain ⟨M, hM⟩ := exists_list_v_deg_bound fs
    have hM_step : ∀ k : ℕ, 2 ≤ k → (∀ f ∈ fs, ∀ e ∈ f.support, e 6 ≤ k) →
        (∀ f ∈ fs, ∀ e ∈ f.support, e 6 ≤ k - 1) := by
      intro k hk hle
      -- At `v = t`, `t^(2 * k)` coeff of `sos7 fs` is `∑ (coeffV k f)^2`, while `h * J` has `v`-deg `≤ 2 < 2 * k`!
      have hsum_k : sos7 (fs.map (coeffV k)) = 0 := by
        apply mvPoly_funext
        intro x
        rw [map_zero]
        -- Look at univariate polynomial `t ↦ eval (update x 6 t) (sos7 fs) = eval (update x 6 t) (h * J)`:
        let pv : MvPolynomial (Fin 7) K → Polynomial K := fun g =>
          ∑ d ∈ Finset.range (2 * k + 1),
            Polynomial.C (eval (Function.update x 6 0) (coeffV d g)) * Polynomial.X ^ d
        have hpv_eval : ∀ (g : MvPolynomial (Fin 7) K), (∀ e ∈ g.support, e 6 ≤ 2 * k) →
            ∀ t : K, (pv g).eval t = eval (Function.update x 6 t) g := by
          intro g hg t
          dsimp only [pv]
          rw [Polynomial.eval_finsetSum, mvPoly_eval_eq_finsupp_prod]
          conv_rhs =>
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : Fin 7 →₀ ℕ => e 6)
              (fun e he => Finset.mem_range.mpr (Nat.lt_succ_of_le (hg e he)))]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          simp only [coeffV, map_sum, eval_monomial, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e he => ?_
          have hd := (Finset.mem_filter.mp he).2
          have he_split : e = (e - Finsupp.single 6 d) + Finsupp.single 6 d := by
            ext j
            by_cases hj : j = 6
            · subst hj; simp [hd]
            · simp [Finsupp.single_eq_of_ne hj]
          have hsub0 : (e - Finsupp.single 6 d : Fin 7 →₀ ℕ) 6 = 0 := by simp [hd]
          have hprod_t :
              e.prod (fun j n => Function.update x 6 t j ^ n) =
              (e - Finsupp.single 6 d).prod (fun j n => Function.update x 6 0 j ^ n) * t ^ d := by
            conv_lhs => rw [he_split]
            rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
            rw [finsupp_prod_single_pow]
            simp only [Function.update_self]
            congr 1
            refine Finsupp.prod_congr fun j hj => ?_
            have hj_ne : j ≠ 6 := fun heq => (Finsupp.mem_support_iff.mp hj) (heq ▸ hsub0)
            simp [Function.update_of_ne hj_ne]
          rw [hprod_t]; ring
        have hhj_v2 : ∀ e ∈ (h * jPoly7 K).support, e 6 ≤ 2 := by
          intro e he
          have hce := mem_support_iff.mp he
          rw [MvPolynomial.coeff_mul] at hce
          obtain ⟨⟨u, v⟩, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hce
          have hu : u ∈ h.support := mem_support_iff.mpr (left_ne_zero_of_mul hne)
          have hv : v ∈ (jPoly7 K).support := mem_support_iff.mpr (right_ne_zero_of_mul hne)
          have hu6 : u 6 = 0 := hv_indep u hu
          have hv6 : v 6 ≤ 2 := by
            have hJ_v2 : ∀ e' ∈ (jPoly7 K).support, e' 6 ≤ 2 := by
              intro e' he'
              unfold jPoly7 at he'
              have hcl : ∀ (a b : MvPolynomial (Fin 7) K),
                  (∀ s ∈ a.support, s 6 = 0) → (∀ s ∈ b.support, s 6 = 0) →
                  (∀ s ∈ (a + b).support, s 6 = 0) ∧ (∀ s ∈ (a - b).support, s 6 = 0) ∧
                  (∀ s ∈ (a * b).support, s 6 = 0) := by
                intro a b ha hb
                refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
                · rcases Finset.mem_union.mp (Finsupp.support_add hs) with h1 | h2
                  · exact ha s h1
                  · exact hb s h2
                · rcases Finset.mem_union.mp (Finsupp.support_sub hs) with h1 | h2
                  · exact ha s h1
                  · exact hb s h2
                · have hc := mem_support_iff.mp hs
                  rw [MvPolynomial.coeff_mul] at hc
                  obtain ⟨⟨u₁, v₁⟩, huv₁, hne₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
                  have := congrArg (fun f => f 6) (Finset.mem_antidiagonal.mp huv₁)
                  have hu₁ := ha u₁ (mem_support_iff.mpr (left_ne_zero_of_mul hne₁))
                  have hv₁ := hb v₁ (mem_support_iff.mpr (right_ne_zero_of_mul hne₁))
                  simp only [Finsupp.add_apply] at this; omega
              have hpow0 : ∀ (a : MvPolynomial (Fin 7) K) (n : ℕ),
                  (∀ s ∈ a.support, s 6 = 0) → ∀ s ∈ (a ^ n).support, s 6 = 0 := by
                intro a n ha
                induction n with
                | zero =>
                    intro s hs
                    have : s = 0 := by simpa [MvPolynomial.support_one] using hs
                    simp [this]
                | succ n ih =>
                    rw [pow_succ]; exact (hcl _ _ ih ha).2.2
              have hlin0 : ∀ (m : Fin 7) (c : K), m ≠ 6 →
                  ∀ s ∈ (X m - C c * X 0 : MvPolynomial (Fin 7) K).support, s 6 = 0 := by
                intro m c hm
                have hXm : ∀ s ∈ (X m : MvPolynomial (Fin 7) K).support, s 6 = 0 := by
                  intro s hs
                  have : s = Finsupp.single m 1 := by
                    by_contra hne; exact (mem_support_iff.mp hs) (by rw [coeff_X, if_neg (Ne.symm hne)])
                  rw [this, Finsupp.single_eq_of_ne hm.symm]
                have hX0 : ∀ s ∈ (X 0 : MvPolynomial (Fin 7) K).support, s 6 = 0 := by
                  intro s hs
                  have : s = Finsupp.single 0 1 := by
                    by_contra hne; exact (mem_support_iff.mp hs) (by rw [coeff_X, if_neg (Ne.symm hne)])
                  rw [this, Finsupp.single_eq_of_ne (by decide)]
                have hC : ∀ s ∈ (C c : MvPolynomial (Fin 7) K).support, s 6 = 0 := by
                  intro s hs
                  have : s = 0 := by
                    by_contra hne; exact (mem_support_iff.mp hs) (by rw [coeff_C, if_neg (Ne.symm hne)])
                  simp [this]
                exact (hcl _ _ hXm (hcl _ _ hC hX0).2.2).2.1
              have hP0 : ∀ s ∈ (pPoly7 K).support, s 6 = 0 := by
                unfold pPoly7
                refine Finset.prod_induction _ (fun f => ∀ s ∈ f.support, s 6 = 0)
                  (fun a b ha hb => (hcl a b ha hb).2.2)
                  (fun s hs => by
                    have : s = 0 := by simpa [MvPolynomial.support_one] using hs
                    simp [this])
                  (fun i _ => ?_)
                have hx := hlin0 1 (fatPoint i 0) (by decide)
                have hy := hlin0 2 (fatPoint i 1) (by decide)
                have hz := hlin0 3 (fatPoint i 2) (by decide)
                have hw := hlin0 4 (fatPoint i 3) (by decide)
                have h4 : ∀ s ∈ (4 : MvPolynomial (Fin 7) K).support, s 6 = 0 := by
                  intro s hs
                  rw [← map_ofNat C 4] at hs
                  have : s = 0 := by
                    by_contra hne; exact (mem_support_iff.mp hs) (by rw [coeff_C, if_neg (Ne.symm hne)])
                  simp [this]
                dsimp only [c4Eval]
                have h1 := (hcl _ _ (hpow0 _ 2 hx) (hpow0 _ 2 hy)).2.2
                have h2 := (hcl _ _ (hpow0 _ 2 hy) (hpow0 _ 2 hz)).2.2
                have h3 := (hcl _ _ (hpow0 _ 2 hz) (hpow0 _ 2 hx)).2.2
                have h5 := (hcl _ _ (hcl _ _ (hcl _ _ (hcl _ _ h4 hx).2.2 hy).2.2 hz).2.2 hw).2.2
                exact (hcl _ _ (hcl _ _ (hcl _ _ (hcl _ _ h1 h2).1 h3).1 (hpow0 _ 4 hw)).1 h5).2.1
              have h5_deg : ∀ s ∈ (X 5 ^ 2 : MvPolynomial (Fin 7) K).support, s 6 = 0 := by
                refine hpow0 (X 5) 2 fun s hs => ?_
                have : s = Finsupp.single 5 1 := by
                  by_contra hne; exact (mem_support_iff.mp hs) (by rw [coeff_X, if_neg (Ne.symm hne)])
                rw [this, Finsupp.single_eq_of_ne (by decide)]
              have hrv_deg : ∀ s ∈ ((X 5 * X 6 - 1 : MvPolynomial (Fin 7) K) ^ 2).support, s 6 ≤ 2 := by
                intro s hs
                have heq_rv : (X 5 * X 6 - 1 : MvPolynomial (Fin 7) K) ^ 2 =
                    X 5 ^ 2 * X 6 ^ 2 - 2 * X 5 * X 6 + 1 := by ring
                rw [heq_rv] at hs
                have hsupp := Finset.mem_union.mp (Finsupp.support_add hs)
                rcases hsupp with h12 | h3
                · rcases Finset.mem_union.mp (Finsupp.support_sub h12) with h1 | h2
                  · have h1m : (X 5 ^ 2 * X 6 ^ 2 : MvPolynomial (Fin 7) K) =
                        monomial (Finsupp.single 5 2 + Finsupp.single 6 2) (1 : K) := by
                      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, mul_one]
                    rw [h1m] at h1
                    have hs_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
                    rw [hs_eq]; simp
                  · have h2m : (2 : MvPolynomial (Fin 7) K) * X 5 * X 6 =
                        monomial (Finsupp.single 5 1 + Finsupp.single 6 1) (2 : K) := by
                      rw [show (2 : MvPolynomial (Fin 7) K) * X 5 * X 6 = C 2 * (X 5 * X 6) by rw [map_ofNat]; ring]
                      rw [X, X, monomial_mul, C_mul_monomial]; simp
                    rw [h2m] at h2
                    have hs_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h2)
                    rw [hs_eq]; simp
                · have h3m : (1 : MvPolynomial (Fin 7) K) = monomial 0 (1 : K) := rfl
                  rw [h3m] at h3
                  have hs_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h3)
                  rw [hs_eq]; simp
              rcases Finset.mem_union.mp (Finsupp.support_add he') with h12 | h3
              · rcases Finset.mem_union.mp (Finsupp.support_add h12) with h1 | h2
                · rw [hP0 e' h1]; omega
                · rw [h5_deg e' h2]; omega
              · exact hrv_deg e' h3
            exact hJ_v2 v hv
          have heq_e := Finset.mem_antidiagonal.mp huv
          rw [← heq_e]; simp [hu6]; exact hv6
        -- Since `2 * k ≥ 4 > 2`, `pv (h * J)` has `coeff (2 * k) = 0`, while `pv (sos7 fs)` has `coeff (2 * k) = ∑ (eval (update x 6 0) (coeffV k f))^2`!
        have hdeg_2k : ∀ f ∈ fs, ∀ e ∈ f.support, e 6 ≤ k := hle
        let p_lhs : Polynomial K := (fs.map fun f => (∑ d ∈ Finset.range (k + 1),
          Polynomial.C (eval (Function.update x 6 0) (coeffV d f)) * Polynomial.X ^ d) ^ 2).sum
        let p_rhs : Polynomial K := pv (h * jPoly7 K)
        have hp_eq : p_lhs = p_rhs := by
          by_contra hne
          let S : Finset K := (Finset.range ((p_lhs - p_rhs).natDegree + 1)).image (fun n : ℕ => (n : K))
          have hsub : S ⊆ (p_lhs - p_rhs).roots.toFinset := by
            intro t ht
            rcases Finset.mem_image.mp ht with ⟨n, _, rfl⟩
            rw [Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne), Polynomial.IsRoot.def,
              Polynomial.eval_sub]
            have hr := hpv_eval (h * jPoly7 K) (fun e he => le_trans (hhj_v2 e he) (by omega)) (n : K)
            have hl : p_lhs.eval (n : K) = eval (Function.update x 6 (n : K)) (sos7 fs) := by
              have haux : ∀ (gs : List (MvPolynomial (Fin 7) K)),
                  (∀ g ∈ gs, ∀ e ∈ g.support, e 6 ≤ k) →
                  ((gs.map fun f => (∑ d ∈ Finset.range (k + 1),
                    Polynomial.C (eval (Function.update x 6 0) (coeffV d f)) * Polynomial.X ^ d) ^ 2).sum).eval (n : K) =
                    eval (Function.update x 6 (n : K)) (sos7 gs) := by
                intro gs
                induction gs with
                | nil => intro _; simp [sos7]
                | cons f rest ih =>
                    intro hgs
                    simp only [List.map_cons, List.sum_cons, Polynomial.eval_add, Polynomial.eval_pow,
                      map_add, map_pow, sos7]
                    rw [ih (fun g hg => hgs g (List.mem_cons_of_mem f hg))]
                    congr 2
                    have hfe := hpv_eval f (fun e he => le_trans (hgs f (by simp) e he) (by omega)) (n : K)
                    rw [← hfe]
                    dsimp only [pv]
                    rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
                    refine Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ 2 * k + 1)) ?_
                    intro d _ hd
                    have hd_gt : k < d := by simp only [Finset.mem_range] at hd; omega
                    have hc0 : coeffV d f = 0 := by
                      dsimp only [coeffV]
                      refine Finset.sum_eq_zero fun e he => ?_
                      exfalso
                      have h1 := hgs f (by simp) e (Finset.mem_filter.mp he).1
                      have h2 := (Finset.mem_filter.mp he).2
                      omega
                    simp [hc0]
              exact haux fs hle
            rw [hl, hr, heq, sub_self]
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_image_of_injOn (fun a _ b _ hab => Nat.cast_injective hab), Finset.card_range] at h1
          have h2 : (p_lhs - p_rhs).roots.toFinset.card ≤ (p_lhs - p_rhs).natDegree :=
            le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)
          omega
        have hc2k := congrArg (fun q => q.coeff (2 * k)) hp_eq
        have hr2k : p_rhs.coeff (2 * k) = 0 := by
          dsimp only [p_rhs, pv]
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (2 * k)]
          · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
            have hc0 : coeffV (2 * k) (h * jPoly7 K) = 0 := by
              dsimp only [coeffV]
              refine Finset.sum_eq_zero fun e he => ?_
              exfalso
              have h1 := hhj_v2 e (Finset.mem_filter.mp he).1
              have h2 := (Finset.mem_filter.mp he).2
              omega
            rw [hc0, map_zero]
          · intro d _ hne; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hne), mul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        have hl2k : p_lhs.coeff (2 * k) = eval x (sos7 (fs.map (coeffV k))) := by
          -- Every `coeffV k f` is independent of coordinate 6, and `p_lhs.coeff (2*k) = ∑ (eval (update x 6 0) (coeffV k f))^2`!
          have hindep_cV : ∀ f : MvPolynomial (Fin 7) K,
              eval (Function.update x 6 0) (coeffV k f) = eval x (coeffV k f) := by
            intro f
            dsimp only [coeffV]
            simp only [map_sum, eval_monomial]
            refine Finset.sum_congr rfl fun e he => ?_
            have hd := (Finset.mem_filter.mp he).2
            congr 1
            refine Finsupp.prod_congr fun j hj => ?_
            have hj_ne : j ≠ 6 := fun heq => by
              have := Finsupp.mem_support_iff.mp hj; rw [heq] at this; simp [hd] at this
            simp [Function.update_of_ne hj_ne]
          dsimp only [p_lhs]
          have haux : ∀ (gs : List (MvPolynomial (Fin 7) K)),
              ((gs.map fun f =>
                (∑ d ∈ Finset.range (k + 1),
                  Polynomial.C (eval (Function.update x 6 0) (coeffV d f)) * Polynomial.X ^ d) ^ 2).sum).coeff (2 * k) =
                eval x (sos7 (gs.map (coeffV k))) := by
            intro gs
            induction gs with
            | nil => simp [sos7]
            | cons f rest ih =>
                simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, map_add, map_pow, sos7] at ih ⊢
                rw [ih, ← hindep_cV f]
                congr 1
                set qf : Polynomial K := ∑ d ∈ Finset.range (k + 1),
                  Polynomial.C (eval (Function.update x 6 0) (coeffV d f)) * Polynomial.X ^ d
                have hqf_deg : ∀ d > k, qf.coeff d = 0 := by
                  intro d hd
                  dsimp only [qf]
                  rw [Polynomial.finsetSum_coeff]
                  refine Finset.sum_eq_zero fun j hj => ?_
                  have hjl := Finset.mem_range.mp hj
                  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
                rw [sq, Polynomial.coeff_mul, Finset.sum_eq_single (k, k)]
                · have hck : qf.coeff k = eval (Function.update x 6 0) (coeffV k f) := by
                    dsimp only [qf]
                    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
                    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
                    · intro j _ hjk; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hjk), mul_zero]
                    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
                  rw [hck]; ring
                · intro ⟨a, b⟩ hab hne
                  rw [Finset.mem_antidiagonal] at hab
                  have hne_ab : a ≠ k ∨ b ≠ k := by
                    by_contra hall; push Not at hall; exact hne (Prod.ext hall.1 hall.2)
                  have hgt : k < a ∨ k < b := by omega
                  rcases hgt with ha | hb
                  · rw [hqf_deg a ha, zero_mul]
                  · rw [hqf_deg b hb, mul_zero]
                · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
          exact haux fs
        rw [← hl2k, hc2k, hr2k]
      -- From `sos7 (fs.map (coeffV k)) = 0`, every `coeffV k f = 0`, hence `e 6 ≤ k - 1`!
      intro f hf e he
      have hle_k := hle f hf e he
      by_contra hgt
      have hek : e 6 = k := by omega
      have hcf0 : coeffV k f = 0 := by
        apply mvPoly_funext
        intro x
        rw [map_zero]
        have hev0 : eval x (sos7 (fs.map (coeffV k))) = 0 := by rw [hsum_k, map_zero]
        exact sos7_eval_zero_mem hev0 _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
      have hc := congrArg (coeff (e - Finsupp.single 6 k)) hcf0
      rw [coeff_zero] at hc
      dsimp only [coeffV] at hc
      rw [coeff_sum, Finset.sum_eq_single e] at hc
      · rw [coeff_monomial, if_pos rfl] at hc
        exact (mem_support_iff.mp he) hc
      · intro e' he' hne
        have hk' := (Finset.mem_filter.mp he').2
        rw [coeff_monomial]
        split_ifs with hsub_eq
        · exfalso; apply hne
          ext j; by_cases hj : j = 6; · subst hj; omega
          · have := congrArg (fun g => g j) hsub_eq; simpa [Finsupp.single_eq_of_ne hj] using this
        · rfl
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨he, hek⟩) hnot
    -- Descend from `M` down to `1`!
    have hdesc : ∀ d : ℕ, (∀ f ∈ fs, ∀ e ∈ f.support, e 6 ≤ d + 1) →
        ∀ f ∈ fs, ∀ e ∈ f.support, e 6 ≤ 1 := by
      intro d
      induction d with
      | zero => intro h1; simpa using h1
      | succ d ih =>
          intro hle
          exact ih (by simpa using hM_step (d + 2) (by omega) hle)
    exact hdesc M (fun f hf e he => le_trans (hM f hf e he) (by omega))
  -- Now compare the `v^2` coefficient of `sos7 fs = h * jPoly7 K`: `sos7 (fs.map (coeffV 1)) = X 5 ^ 2 * h`!
  have hsq_r2 : sos7 (fs.map (coeffV 1)) = X 5 ^ 2 * h := by
    apply mvPoly_funext
    intro x
    -- Compare the `t^2` coefficient of `t ↦ eval (update x 6 t) (sos7 fs) = eval (update x 6 t) (h * jPoly7 K)`!
    let pL : Polynomial K := (fs.map fun f =>
      Polynomial.C (eval (Function.update x 6 0) (coeffV 0 f)) +
      Polynomial.C (eval (Function.update x 6 0) (coeffV 1 f)) * Polynomial.X).map (· ^ 2) |>.sum
    let pR : Polynomial K :=
      Polynomial.C (eval x h * (eval x (pPoly7 K) + (x 5) ^ 2 + 1)) +
      Polynomial.C (eval x h * (-2 * x 5)) * Polynomial.X +
      Polynomial.C (eval x h * (x 5) ^ 2) * Polynomial.X ^ 2
    have hindep_cV : ∀ (d : ℕ) (f : MvPolynomial (Fin 7) K),
        eval (Function.update x 6 0) (coeffV d f) = eval x (coeffV d f) := by
      intro d f
      dsimp only [coeffV]; simp only [map_sum, eval_monomial]
      refine Finset.sum_congr rfl fun e he => ?_
      have hd := (Finset.mem_filter.mp he).2
      congr 1; refine Finsupp.prod_congr fun j hj => ?_
      have hj_ne : j ≠ 6 := fun heq => by have := Finsupp.mem_support_iff.mp hj; rw [heq] at this; simp [hd] at this
      simp [Function.update_of_ne hj_ne]
    have hh_indep : ∀ t : K, eval (Function.update x 6 t) h = eval x h := by
      intro t
      rw [mvPoly_eval_eq_finsupp_prod, mvPoly_eval_eq_finsupp_prod]
      refine Finset.sum_congr rfl fun e he => ?_
      have h6 := hv_indep e he
      congr 1; refine Finsupp.prod_congr fun j hj => ?_
      have hj_ne : j ≠ 6 := fun heq => (Finsupp.mem_support_iff.mp hj) (heq ▸ h6)
      simp [Function.update_of_ne hj_ne]
    have hp_eq : pL = pR := by
      by_contra hne
      let S : Finset K := (Finset.range ((pL - pR).natDegree + 1)).image (fun n : ℕ => (n : K))
      have hsub : S ⊆ (pL - pR).roots.toFinset := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨n, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne), Polynomial.IsRoot.def,
          Polynomial.eval_sub]
        have hR_ev : pR.eval (n : K) = eval (Function.update x 6 (n : K)) (h * jPoly7 K) := by
          dsimp only [pR]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            Polynomial.eval_pow, map_mul, hh_indep]
          have hJ_ev : eval (Function.update x 6 (n : K)) (jPoly7 K) =
              eval x (pPoly7 K) + x 5 ^ 2 + (x 5 * (n : K) - 1) ^ 2 := by
            simp [jPoly7, pPoly7, c4Eval]
          rw [hJ_ev]; ring
        have hL_ev : pL.eval (n : K) = eval (Function.update x 6 (n : K)) (sos7 fs) := by
          have haux : ∀ (gs : List (MvPolynomial (Fin 7) K)),
              (∀ g ∈ gs, ∀ e ∈ g.support, e 6 ≤ 1) →
              ((gs.map fun f =>
                Polynomial.C (eval (Function.update x 6 0) (coeffV 0 f)) +
                Polynomial.C (eval (Function.update x 6 0) (coeffV 1 f)) * Polynomial.X).map (· ^ 2) |>.sum).eval (n : K) =
                eval (Function.update x 6 (n : K)) (sos7 gs) := by
            intro gs
            induction gs with
            | nil => intro _; simp [sos7]
            | cons f rest ih =>
                intro hgs
                simp only [List.map_cons, List.sum_cons, Polynomial.eval_add, Polynomial.eval_pow,
                  Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, map_add, map_pow, sos7]
                rw [ih (fun g hg => hgs g (List.mem_cons_of_mem f hg))]
                congr 2
                have hf1 := hgs f (by simp)
                conv_rhs => rw [mvPoly_eval_eq_finsupp_prod]
                have hpart : f.support =
                    f.support.filter (fun e => e 6 = 0) ∪ f.support.filter (fun e => e 6 = 1) := by
                  ext e; simp only [Finset.mem_union, Finset.mem_filter]
                  constructor
                  · intro he; have hle := hf1 e he; interval_cases h6 : e 6
                    · left; exact ⟨he, rfl⟩
                    · right; exact ⟨he, rfl⟩
                  · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
                have hdisj : Disjoint (f.support.filter (fun e => e 6 = 0))
                    (f.support.filter (fun e => e 6 = 1)) := by
                  rw [Finset.disjoint_filter]; intro e _ h0 h1; omega
                rw [hpart, Finset.sum_union hdisj]
                simp only [coeffV, map_sum, eval_monomial, Finset.sum_mul]
                congr 1
                · refine Finset.sum_congr rfl fun e he => ?_
                  have h0 := (Finset.mem_filter.mp he).2
                  have hsub : e - Finsupp.single 6 0 = e := by simp
                  rw [hsub]; congr 1
                  refine Finsupp.prod_congr fun j hj => ?_
                  have hj_ne : j ≠ 6 := fun heq => (Finsupp.mem_support_iff.mp hj) (heq ▸ h0)
                  simp [Function.update_of_ne hj_ne]
                · refine Finset.sum_congr rfl fun e he => ?_
                  have h1 := (Finset.mem_filter.mp he).2
                  have he_split : e = (e - Finsupp.single 6 1) + Finsupp.single 6 1 := by
                    ext j
                    by_cases hj : j = 6
                    · subst hj; simp [h1]
                    · simp [Finsupp.single_eq_of_ne hj]
                  have hsub0 : (e - Finsupp.single 6 1 : Fin 7 →₀ ℕ) 6 = 0 := by simp [h1]
                  have hprod_t :
                      e.prod (fun j m => Function.update x 6 (n : K) j ^ m) =
                      (e - Finsupp.single 6 1).prod (fun j m => Function.update x 6 0 j ^ m) * (n : K) := by
                    conv_lhs => rw [he_split]
                    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
                    rw [finsupp_prod_single_pow]
                    simp only [Function.update_self, pow_one]
                    congr 1
                    refine Finsupp.prod_congr fun j hj => ?_
                    have hj_ne : j ≠ 6 := fun heq => (Finsupp.mem_support_iff.mp hj) (heq ▸ hsub0)
                    simp [Function.update_of_ne hj_ne]
                  rw [hprod_t]; ring
          exact haux fs hfs_v1
        rw [hL_ev, hR_ev, heq, sub_self]
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn (fun a _ b _ hab => Nat.cast_injective hab), Finset.card_range] at h1
      have h2 : (pL - pR).roots.toFinset.card ≤ (pL - pR).natDegree :=
        le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)
      omega
    have hc2 := congrArg (fun q => q.coeff 2) hp_eq
    have hr2 : pR.coeff 2 = eval x (X 5 ^ 2 * h) := by
      rw [map_mul, map_pow, eval_X]
      dsimp only [pR]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
        Polynomial.coeff_X, Polynomial.coeff_X_pow]
      norm_num
      ring
    have hl2 : pL.coeff 2 = eval x (sos7 (fs.map (coeffV 1))) := by
      dsimp only [pL]
      have haux : ∀ (gs : List (MvPolynomial (Fin 7) K)),
          ((gs.map fun f =>
            Polynomial.C (eval (Function.update x 6 0) (coeffV 0 f)) +
            Polynomial.C (eval (Function.update x 6 0) (coeffV 1 f)) * Polynomial.X).map
            (· ^ 2) |>.sum).coeff 2 =
            eval x (sos7 (gs.map (coeffV 1))) := by
        intro gs
        induction gs with
        | nil => simp [sos7]
        | cons f rest ih =>
            simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, map_add, map_pow, sos7] at ih ⊢
            rw [ih, ← hindep_cV 1 f]
            congr 1
            set a0 := eval (Function.update x 6 0) (coeffV 0 f)
            set a1 := eval (Function.update x 6 0) (coeffV 1 f)
            have hsq : (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X) ^ 2 =
                Polynomial.C (a0 ^ 2) + Polynomial.C (2 * a0 * a1) * Polynomial.X +
                Polynomial.C (a1 ^ 2) * Polynomial.X ^ 2 := by
              simp only [map_pow, map_mul, map_ofNat]; ring
            rw [hsq]
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
              Polynomial.coeff_X, Polynomial.coeff_X_pow]
            norm_num
      exact haux fs
    rw [← hl2, hc2, hr2]
  -- Setting `r = 0` (`X 5 = 0`) forces `coeffV 1 f` to vanish on `r = 0`, so `X 5 ∣ coeffV 1 f`!
  have hr_div : ∀ f ∈ fs, ∀ e ∈ (coeffV 1 f).support, 1 ≤ e 5 := by
    have hr0 : ∀ f ∈ fs, ∀ x : Fin 7 → K, x 5 = 0 → eval x (coeffV 1 f) = 0 := by
      intro f hf x hx5
      have hev0 : eval x (sos7 (fs.map (coeffV 1))) = 0 := by
        rw [hsq_r2, map_mul, map_pow, eval_X, hx5]; simp
      exact sos7_eval_zero_mem hev0 _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
    intro f hf e he
    by_contra hlt
    have he5 : e 5 = 0 := by omega
    let g0 : MvPolynomial (Fin 7) K :=
      ∑ s ∈ (coeffV 1 f).support.filter (fun s => s 5 = 0), monomial s (coeff s (coeffV 1 f))
    have hg0_eval : ∀ x : Fin 7 → K, eval x g0 = 0 := by
      intro x
      have h1 : eval x g0 = eval (Function.update x 5 0) (coeffV 1 f) := by
        dsimp only [g0]
        rw [map_sum]
        conv_rhs =>
          rw [mvPoly_eval_eq_finsupp_prod, ← Finset.sum_subset (Finset.filter_subset (fun s : Fin 7 →₀ ℕ => s 5 = 0) (coeffV 1 f).support)
            (fun s hs hnot => by
              have hs5 : s 5 ≠ 0 := fun h0 => hnot (Finset.mem_filter.mpr ⟨hs, h0⟩)
              rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hs5) (by simp [zero_pow hs5]), mul_zero])]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs5 := (Finset.mem_filter.mp hs).2
        rw [eval_monomial]; congr 1
        refine Finsupp.prod_congr fun j hj => ?_
        have hj_ne : j ≠ 5 := fun heq => (Finsupp.mem_support_iff.mp hj) (heq ▸ hs5)
        simp [Function.update_of_ne hj_ne]
      rw [h1, hr0 f hf _ (by simp)]
    have hg0_zero : g0 = 0 := mvPoly_eq_zero_of_eval_zero hg0_eval
    have hc := congrArg (coeff e) hg0_zero
    rw [coeff_zero] at hc
    dsimp only [g0] at hc
    rw [coeff_sum, Finset.sum_eq_single e] at hc
    · rw [coeff_monomial, if_pos rfl] at hc
      exact (mem_support_iff.mp he) hc
    · intro s _ hne; rw [coeff_monomial, if_neg hne]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨he, he5⟩) hnot
  -- Divide each `coeffV 1 f` by `X 5` and cancel `X 5 ^ 2`!
  let divR : MvPolynomial (Fin 7) K → MvPolynomial (Fin 7) K := fun g =>
    ∑ e ∈ g.support, monomial (e - Finsupp.single 5 1) (coeff e g)
  have hmulR : ∀ f ∈ fs, X 5 * divR (coeffV 1 f) = coeffV 1 f := by
    intro f hf
    dsimp only [divR]
    rw [Finset.mul_sum]
    conv_rhs => rw [MvPolynomial.as_sum (coeffV 1 f)]
    refine Finset.sum_congr rfl fun e he => ?_
    have he5 := hr_div f hf e he
    rw [X, monomial_mul, one_mul]
    refine congrArg (fun d => monomial d (coeff e (coeffV 1 f))) ?_
    ext j
    by_cases hj : j = (5 : Fin 7)
    · subst hj; simp; omega
    · simp [Finsupp.single_eq_of_ne hj]
  refine ⟨fs.map (fun f => divR (coeffV 1 f)), ?_⟩
  have hmul_sos : X 5 ^ 2 * sos7 (fs.map (fun f => divR (coeffV 1 f))) = X 5 ^ 2 * h := by
    rw [← hsq_r2]
    have haux : ∀ (gs : List (MvPolynomial (Fin 7) K)),
        (∀ g ∈ gs, X 5 * divR (coeffV 1 g) = coeffV 1 g) →
        X 5 ^ 2 * sos7 (gs.map (fun f => divR (coeffV 1 f))) = sos7 (gs.map (coeffV 1)) := by
      intro gs
      induction gs with
      | nil => intro _; simp [sos7]
      | cons f rest ih =>
          intro hgs
          simp only [List.map_cons, List.sum_cons, mul_add, sos7] at ih ⊢
          rw [ih (fun g hg => hgs g (List.mem_cons_of_mem f hg))]
          conv_rhs => rw [← hgs f (by simp)]
          ring
    exact haux fs hmulR
  exact mul_left_cancel₀ (pow_ne_zero 2 (MvPolynomial.X_ne_zero 5)) hmul_sos

/-- Every globally nonnegative multivariate polynomial over a linearly ordered field has even
total degree (odd total degree yields a ray `t ↦ h(t • v)` that takes negative values). -/
theorem nonneg_mvPoly_totalDegree_even
    {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h : MvPolynomial (Fin n) K) (hnn : ∀ x : Fin n → K, 0 ≤ eval x h) :
    Even h.totalDegree := by
  by_contra hnot
  rw [Nat.not_even_iff_odd] at hnot
  set d := h.totalDegree
  have hd_pos : 0 < d := by rcases hnot with ⟨k, hk⟩; omega
  have hh_ne : h ≠ 0 := by intro h0; subst h0; simp [d] at hd_pos
  have htop_ne : MvPolynomial.homogeneousComponent d h ≠ 0 := by
    obtain ⟨e, he, hed⟩ := mvPoly_exists_degree_eq_totalDegree hh_ne
    intro h0
    have hc := congrArg (coeff e) h0
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos hed, coeff_zero] at hc
    exact (mem_support_iff.mp he) hc
  have hex_v : ∃ v : Fin n → K, eval v (MvPolynomial.homogeneousComponent d h) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact htop_ne (mvPoly_eq_zero_of_eval_zero hall)
  rcases hex_v with ⟨v, hv_ne⟩
  set c : ℕ → K := fun k => eval v (MvPolynomial.homogeneousComponent k h)
  have hray : ∀ t : K, eval (fun i => t * v i) h = ∑ k ∈ Finset.range (d + 1), c k * t ^ k := by
    intro t
    have hsum := mvPoly_sum_homogeneousComponent_of_totalDegree_le (f := h) (le_refl d)
    conv_lhs => rw [← hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [c]
    rw [mvPoly_eval_eq_finsupp_prod, mvPoly_eval_eq_finsupp_prod, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    have hed : e.degree = k := mvPoly_mem_support_homogeneousComponent he
    have hmul : e.prod (fun i m => (t * v i) ^ m) =
        t ^ k * e.prod (fun i m => v i ^ m) := by
      rw [← hed]
      simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finsupp.degree_apply]
    rw [hmul]; ring
  set B : K := ∑ k ∈ Finset.range d, |c k|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set R : K := 1 + (B + 1) / |c d|
  have hcd_pos : 0 < |c d| := abs_pos.mpr hv_ne
  have hR_ge1 : 1 ≤ R := by
    have : 0 ≤ (B + 1) / |c d| := div_nonneg (by linarith) (le_of_lt hcd_pos)
    linarith
  have hR_gt : (B + 1) / |c d| < R := by linarith
  have htail_bound : ∀ t : K, R ≤ |t| →
      |∑ k ∈ Finset.range d, c k * t ^ k| ≤ B * |t| ^ (d - 1) := by
    intro t htR
    have ht1 : 1 ≤ |t| := le_trans hR_ge1 htR
    calc |∑ k ∈ Finset.range d, c k * t ^ k|
        ≤ ∑ k ∈ Finset.range d, |c k * t ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range d, |c k| * |t| ^ k := by
            refine Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_pow]
      _ ≤ ∑ k ∈ Finset.range d, |c k| * |t| ^ (d - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkd : k ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hkd) (abs_nonneg _)
      _ = B * |t| ^ (d - 1) := by rw [← Finset.sum_mul]
  let t0 : K := if 0 < c d then -R else R
  have ht0_abs : |t0| = R := by
    by_cases hpos : 0 < c d
    · simp only [t0, if_pos hpos, abs_neg, abs_of_pos (by linarith : 0 < R)]
    · simp only [t0, if_neg hpos, abs_of_pos (by linarith : 0 < R)]
  have hlead : c d * t0 ^ d = -(|c d| * R ^ d) := by
    rcases hnot with ⟨k, hk⟩
    by_cases hpos : 0 < c d
    · have habs : |c d| = c d := abs_of_pos hpos
      rw [habs]
      simp only [t0, if_pos hpos, hk, pow_add, pow_mul, neg_sq, pow_one]
      ring
    · have hneg : c d < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hv_ne
      have habs : |c d| = -c d := abs_of_neg hneg
      rw [habs]
      simp only [t0, if_neg hpos]
      ring
  have hdom : B * R ^ (d - 1) < |c d| * R ^ d := by
    have hpow : R ^ d = R * R ^ (d - 1) := by
      have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
      conv_lhs => rw [← hd1, pow_succ, mul_comm]
    rw [hpow]
    have hBR : B < |c d| * R := by
      have h1 : B + 1 < |c d| * R := by
        have := (div_lt_iff₀ hcd_pos).mp hR_gt
        linarith
      linarith
    have hpow_pos : 0 < R ^ (d - 1) := pow_pos (by linarith) _
    nlinarith
  have hval := hray t0
  rw [Finset.sum_range_succ, hlead] at hval
  have htb := htail_bound t0 (by rw [ht0_abs])
  rw [ht0_abs] at htb
  have htail_le : ∑ k ∈ Finset.range d, c k * t0 ^ k ≤ B * R ^ (d - 1) :=
    le_trans (le_abs_self _) htb
  have hneg_val : eval (fun i => t0 * v i) h < 0 := by linarith
  exact not_lt_of_ge (hnn (fun i => t0 * v i)) hneg_val

/-- ** H2b Complete Lower Bound (`μ_pos(J) ≥ 6`):**
Over EVERY linearly ordered field `K`, EVERY strictly positive polynomial `h` on `K^7`
multiplying `J` into a sum of squares has `6 ≤ h.totalDegree` (ruling out degrees `0..4`
via `jPoly7_deg4_v_indep_no_pos_and_is_sos` and degree `5` via `nonneg_mvPoly_totalDegree_even`).
Combined with `positive_lift_deg12_sos`, this certifies `6 ≤ μ_pos(J) ≤ 12`. -/
theorem positive_lift_deg_ge_6
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h : MvPolynomial (Fin 7) K) (fs : List (MvPolynomial (Fin 7) K))
    (hpos : ∀ x : Fin 7 → K, 0 < eval x h)
    (heq : sos7 fs = h * jPoly7 K) :
    6 ≤ h.totalDegree := by
  have heven := nonneg_mvPoly_totalDegree_even h (fun x => le_of_lt (hpos x))
  by_contra hlt
  have hle5 : h.totalDegree ≤ 5 := by omega
  have hle4 : h.totalDegree ≤ 4 := by
    rcases heven with ⟨k, hk⟩
    omega
  have hdeg4 : ∀ e ∈ h.support, e.degree ≤ 4 := fun e he =>
    le_trans (Finset.le_sup (f := fun s : Fin 7 →₀ ℕ => s.sum fun _ n => n) he) hle4
  have hvan := (jPoly7_deg4_v_indep_no_pos_and_is_sos h fs hdeg4 heq).2.1 0
  have hgt := hpos ![1, fatPoint 0 0, fatPoint 0 1, fatPoint 0 2, fatPoint 0 3, 0, 0]
  linarith

end Max.Hypotheses.NonSos.RankTwoChoiAndPositiveLift
