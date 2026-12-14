import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Max.Arithmetic.CubeProjectionAndThreeLogSchedule

/-!
# Multi-Hypothesis & Counterexample Suite: `Complex`-Free `G_a^2 × G_m` Zero Estimates, `p`-Adic Interpolation Determinants, and Fixed-Support Five-Prime Descents

Completely `Complex`-free, scheme-free, Kummer-free, `sorry`-free, `native_decide`-free
Lean 4 formalization of the hardest in-house mechanization boundary exposed:

## Part I: Positive Elementary Core Theorems
1. `poly_translation_semi_invariant_eigenvalue_one`: Over any characteristic-0 field `F`,
   a nonzero polynomial `P` with `P(X + a) = λ P(X)` forces `λ = 1` (and `a ≠ 0` forces `P` constant).
2. `poly_infinite_order_scaling_monomial`: Over any field `F`, `P(w Y) = λ P(Y)` with `w` of
   infinite multiplicative order forces `P` to be a single monomial `c * Y^k`.
3. `coeff_elim_det_cofactor_identity`: Complete `Complex`-free, scheme-free proof of
 Theorem 4.1 Step 3: for `Q_j(X)` and exponents `k_0 = 0, k_1,...`, the `r x r`
   determinant `R(X) = det(Q_j(X + a_i) z_i^{k_j})` satisfies the exact denominator-free
   cofactor identity `R(x) = ∑_i C_i^*(x) (∑_j Q_j(x + a_i) (z_i y)^{k_j})` for every `(x, y)`.
4. `mordell_243_curve_exact_identity`: H3 §8 elementary algebraic descent
   `X + Y = Z, 4 X Y Z = d u^3 → y^2 = x^3 + d^2` with unique ratio recovery
   `(1 + y / d) / 2 = X / Z`, `(1 - y / d) / 2 = Y / Z`.

## Part II: Eight Ambitious Hypotheses Tested by Powerful Counterexamples (`Z1`-`Z8`)
- `Z1` (FALSE): Every additive stabilizer of `Res_Y(F, G)` lifts to a `G_a^2 × G_m` stabilizer of `Z(F, G)`.
  Refuted by `F = X_1 Y - 1, G = X_2 Y - 1`.
- `Z2` (FALSE): Nonzero `Res_Y(F, G)` for coprime `F, G` uniformly bounds multiplicative fibers.
  Refuted by `F = X_1 Y + X_2, G = X_1 Y + X_2 + X_1` (infinite fiber `(0, 0, y)`).
- `Z3` (FALSE): Any `w ≠ 1` scaling semi-invariance `P(w Y) = λ P(Y)` forces a single `Y`-monomial.
  Refuted by `P(Y) = Y^2 - 1` at `w = -1, λ = 1`.
- `Z4` (FALSE): Integral evaluation points alone force positive 2-variable `p`-adic determinant valuation,
  and generic triangular total-degree weight `S_2(N)` dominates structured `V_{K,L}` excess `μ(K, L)`.
  Refuted by `{1, X, Y}` at `{(0,0), (1,0), (0,1)}` (`det = 1`) and `μ(2, 4) = 30 > S_2(12) = 28`.
- `Z5` (FALSE): Any sub-cutoff perturbation `2^V ∣ ε` with `V < s(K L - 1)` preserves the unperturbed
  valuation lower bound `s(Θ(N) - W_0)`.
  Refuted by an explicit `2 x 2` perturbed matrix at `p = 2, s = 3, K = 1, L = 2, V = 2, ε = 4`.
- `Z6` (FALSE): Eliminating pivot base `γ_3` costs at most `A(h(γ_1) + h(γ_2) + h(γ_3))` (single-pivot).
  Refuted by `γ = (2, 3, 11), a = (1, 1, 1)` (`h(2/11) + h(3/11) = 2 L(11) > L(66)`).
- `Z7` (FALSE): Prime-2 depth `s = 1` (`1 + 2 ℤ`) satisfies principal-unit LTE `v_2(u^n - 1) = v_2(u - 1) + v_2(n)`.
  Refuted by `u = 3, n = 2` (`v_2(3^2 - 1) = 3 ≠ 2`).
- `Z8` (FALSE): A fixed finite family of `m` affine planes covers `[0, q)^3` for all `q`, OR the real
  interval constraint `x ∈ [-1, 0]` alone makes `{2}`-integral rationals finite.
  Refuted by plane counting `m q^2 < q^3` for `q > m` and the infinite `{2}`-integral family `-1 / 2^k ∈ [-1, 0]`.
-/

namespace Max.Hypotheses.Diophantine.ThreeLogZeroAndDeterminantHypotheses

open scoped BigOperators Matrix
open MvPolynomial
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false

/-! ## Part I: Positive Elementary Core Theorems -/

/-- ** H1a Lemma 2.1 (Translation Semi-Invariant Eigenvalue = 1):**
Over any characteristic-0 field `F`, if a nonzero univariate polynomial `P ∈ F[X]` satisfies
`P(X + a) = λ * P(X)`, then `λ = 1`. Moreover, if `a ≠ 0`, then `P` is constant (`P.natDegree = 0`). -/
theorem poly_translation_semi_invariant_eigenvalue_one
    {F : Type*} [Field F] [CharZero F]
    (P : Polynomial F) (hP : P ≠ 0) (a lam : F)
    (hsemi : P.comp (Polynomial.X + Polynomial.C a) = Polynomial.C lam * P) :
    lam = 1 ∧ (a ≠ 0 → P.natDegree = 0) := by
  have hdeg1 : (Polynomial.X + Polynomial.C a).natDegree = 1 := Polynomial.natDegree_X_add_C a
  have hlc1 : (Polynomial.X + Polynomial.C a).leadingCoeff = 1 := Polynomial.leadingCoeff_X_add_C a
  have hdeg_comp : (P.comp (Polynomial.X + Polynomial.C a)).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_comp, hdeg1, mul_one]
  have hlc_comp : (P.comp (Polynomial.X + Polynomial.C a)).leadingCoeff = P.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by rw [hdeg1]; norm_num), hlc1, one_pow, mul_one]
  have hlam : lam = 1 := by
    have hcoeff := congrArg (fun q => q.coeff P.natDegree) hsemi
    rw [← hdeg_comp, Polynomial.coeff_natDegree, hlc_comp, Polynomial.coeff_C_mul,
      hdeg_comp, Polynomial.coeff_natDegree] at hcoeff
    have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have : lam * P.leadingCoeff = 1 * P.leadingCoeff := by rw [one_mul, ← hcoeff]
    exact mul_right_cancel₀ hlc_ne this
  refine ⟨hlam, fun ha => ?_⟩
  subst hlam
  rw [map_one, one_mul] at hsemi
  -- Iterating `P(X + a) = P(X)` gives `P(n * a) = P(0)` for all `n : ℕ`, so `P - C (P.eval 0)`
  -- has infinitely many roots and hence is zero.
  have hiter : ∀ n : ℕ, P.eval ((n : F) * a) = P.eval 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        have hev := congrArg (fun q => q.eval ((k : F) * a)) hsemi
        simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hev
        have hstep : ((k + 1 : ℕ) : F) * a = (k : F) * a + a := by push_cast; ring
        rw [hstep, hev, ih]
  let Q : Polynomial F := P - Polynomial.C (P.eval 0)
  have hQ0 : Q = 0 := by
    classical
    by_contra hQne
    let S : Finset F := (Finset.range (Q.natDegree + 1)).image (fun n : ℕ => (n : F) * a)
    have hinj : Set.InjOn (fun n : ℕ => (n : F) * a) (Finset.range (Q.natDegree + 1) : Set ℕ) := by
      intro n1 _ n2 _ heq
      exact Nat.cast_injective (mul_right_cancel₀ ha heq)
    have hcard : S.card = Q.natDegree + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hsub : S ⊆ Q.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot.def]
      simp [Q, hiter n]
    have hle := le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _))
    omega
  have hP_const : P = Polynomial.C (P.eval 0) := sub_eq_zero.mp hQ0
  rw [hP_const, Polynomial.natDegree_C]

/-- ** H1a Lemma 2.2 (Infinite-Order Scaling Forces Single `Y`-Monomial):**
Over any field `F`, if `w ∈ F^×` has infinite multiplicative order (`w ≠ 0` and
`∀ n > 0, w ^ n ≠ 1`) and `P ∈ F[Y]` satisfies `P(w * Y) = lam * P(Y)`, then any two indices
`i, j` with nonzero coefficients in `P` must be equal (`P` is supported on at most one monomial). -/
theorem poly_infinite_order_unit_scaling_monomial
    {F : Type*} [Field F]
    (P : Polynomial F) (w lam : F)
    (hw : w ≠ 0) (hinf : ∀ n : ℕ, 0 < n → w ^ n ≠ 1)
    (hsemi : P.comp (Polynomial.C w * Polynomial.X) = Polynomial.C lam * P) :
    ∀ i j : ℕ, P.coeff i ≠ 0 → P.coeff j ≠ 0 → i = j := by
  have hcoeff : ∀ k : ℕ, P.coeff k * w ^ k = lam * P.coeff k := by
    intro k
    have hc := congrArg (fun q => q.coeff k) hsemi
    rw [Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff] at hc
    exact hc
  intro i j hi hj
  have hwi : w ^ i = lam := mul_left_cancel₀ hi (by rw [hcoeff i]; ring)
  have hwj : w ^ j = lam := mul_left_cancel₀ hj (by rw [hcoeff j]; ring)
  have hpow : w ^ i = w ^ j := hwi.trans hwj.symm
  have hlt_absurd : ∀ u v : ℕ, u < v → w ^ u = w ^ v → False := by
    intro u v hlt hpow
    have hmul : w ^ u * w ^ (v - u) = w ^ u * 1 := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, hpow]
    have h1 : w ^ (v - u) = 1 := mul_left_cancel₀ (pow_ne_zero u hw) hmul
    exact hinf (v - u) (Nat.sub_pos_of_lt hlt) h1
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim (hlt_absurd i j hlt hpow)
  · exact heq
  · exact False.elim (hlt_absurd j i hgt hpow.symm)

/-- Two-variable additive translation `Q(X_1 + a_1, X_2 + a_2)` on `MvPolynomial (Fin 2) F`. -/
noncomputable def translate2 {F : Type*} [CommRing F] (a : F × F) :
    MvPolynomial (Fin 2) F →+* MvPolynomial (Fin 2) F :=
  (aeval (R := F) ![X 0 + C a.1, X 1 + C a.2]).toRingHom

/-- The `r x r` coefficient-elimination matrix `A_{i, j}(X) = Q_j(X + a_i) * z_i^{k_j}`
from Theorem 4.1 Step 3. -/
noncomputable def coeffElimMatrix {F : Type*} [CommRing F] {r : ℕ}
    (Q : Fin r → MvPolynomial (Fin 2) F) (k : Fin r → ℕ)
    (a : Fin r → F × F) (z : Fin r → F) :
    Matrix (Fin r) (Fin r) (MvPolynomial (Fin 2) F) :=
  Matrix.of fun i j => translate2 (a i) (Q j) * C (z i ^ k j)

/-- ** Theorem 4.1 Step 3 (Denominator-Free Cofactor Identity):**
For ANY `CommRing F`, ANY `r ≥ 1`, ANY `Q : Fin r → MvPolynomial (Fin 2) F`, exponents `k`
with `k ⟨0, hr⟩ = 0`, and ANY points `(a_i, z_i) ∈ F^2 × F`, the determinant
`R(X) = det (coeffElimMatrix Q k a z)` satisfies the exact denominator-free cofactor identity
at EVERY `(x, y) ∈ F^2 × F`:
`eval x R = ∑ i, C_i^*(x) * (∑ j, eval (x + a_i) (Q j) * (z_i * y)^{k_j})`,
where `C_i^* = adjugate(A)_{0, i} ∈ F[X_1, X_2]` is independent of `y`!
In particular, if `P(x + a_i, z_i * y) = 0` for all `i < r`, then `eval x R = 0`! -/
theorem coeff_elim_det_cofactor_identity
    {F : Type*} [CommRing F] {r : ℕ} (hr : 0 < r)
    (Q : Fin r → MvPolynomial (Fin 2) F) (k : Fin r → ℕ)
    (hk0 : k ⟨0, hr⟩ = 0)
    (a : Fin r → F × F) (z : Fin r → F) :
    let A := coeffElimMatrix Q k a z
    let R := A.det
    ∀ (x : Fin 2 → F) (y : F),
      eval x R =
        ∑ i : Fin r,
          eval x (A.adjugate ⟨0, hr⟩ i) *
            (∑ j : Fin r, eval ![x 0 + (a i).1, x 1 + (a i).2] (Q j) * (z i * y) ^ k j) := by
  intro A R x y
  -- Evaluate `A` at `x`: `Ax_{i,j} = eval (x + a_i) (Q j) * z_i^{k_j}`.
  let Ax : Matrix (Fin r) (Fin r) F := A.map (eval x)
  have hdet_eval : eval x R = Ax.det := by
    dsimp only [R, Ax]
    exact RingHom.map_det (eval x) A
  have hadj_eval : ∀ i : Fin r, eval x (A.adjugate ⟨0, hr⟩ i) = Ax.adjugate ⟨0, hr⟩ i := by
    intro i
    have hm : A.adjugate.map (eval x) = Ax.adjugate := by
      simpa [Ax, RingHom.mapMatrix_apply] using RingHom.map_adjugate (eval x) A
    exact congrFun (congrFun hm ⟨0, hr⟩) i
  have hcol_sum : ∀ i : Fin r,
      ∑ j : Fin r, eval ![x 0 + (a i).1, x 1 + (a i).2] (Q j) * (z i * y) ^ k j =
      ∑ j : Fin r, Ax i j * y ^ k j := by
    intro i
    refine Finset.sum_congr rfl fun j _ => ?_
    have htr : eval x (translate2 (a i) (Q j)) = eval ![x 0 + (a i).1, x 1 + (a i).2] (Q j) := by
      dsimp only [translate2]
      have hcomp : ∀ p : MvPolynomial (Fin 2) F,
          eval x ((aeval (R := F) ![X 0 + C (a i).1, X 1 + C (a i).2]) p) =
          eval ![x 0 + (a i).1, x 1 + (a i).2] p := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p n hp =>
            fin_cases n <;> simp [hp]
      exact hcomp (Q j)
    simp only [Ax, Matrix.map_apply, A, coeffElimMatrix, Matrix.of_apply, map_mul, eval_C,
      htr, mul_pow]
    ring
  rw [hdet_eval]
  simp_rw [hadj_eval, hcol_sum]
  -- Now use `(Ax.adjugate * Ax) = Ax.det • 1` summed against `v_j = y^{k_j}`!
  have hmul_adj : ∑ i : Fin r, Ax.adjugate ⟨0, hr⟩ i * (∑ j : Fin r, Ax i j * y ^ k j) =
      ∑ j : Fin r, (∑ i : Fin r, Ax.adjugate ⟨0, hr⟩ i * Ax i j) * y ^ k j := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hmul_adj]
  have hprod : ∀ j : Fin r,
      ∑ i : Fin r, Ax.adjugate ⟨0, hr⟩ i * Ax i j = if ⟨0, hr⟩ = j then Ax.det else 0 := by
    intro j
    have h := congrFun (congrFun (Matrix.adjugate_mul Ax) ⟨0, hr⟩) j
    simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using h
  simp_rw [hprod]
  rw [Finset.sum_eq_single ⟨0, hr⟩]
  · simp [hk0]
  · intro j _ hj; simp [hj.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- ** H3 §8 Elementary 243-Curve Mordell Descent Identity:**
Over any characteristic-0 field `F`, if `X + Y = Z` and `4 * X * Y * Z = d * u ^ 3`
with `u ≠ 0` and `d ≠ 0`, then setting `x = -(4 * X * Y) / u ^ 2` and
`y = 4 * X * Y * (X - Y) / u ^ 3` yields `y ^ 2 = x ^ 3 + d ^ 2` AND exact recovery
`(1 + y / d) / 2 = X / Z` and `(1 - y / d) / 2 = Y / Z` (whenever `Z ≠ 0`). -/
theorem mordell_243_curve_exact_identity
    {F : Type*} [Field F] [CharZero F]
    (X Y Z d u : F) (hsum : X + Y = Z) (hcube : 4 * X * Y * Z = d * u ^ 3)
    (hu : u ≠ 0) (hd : d ≠ 0) (hZ : Z ≠ 0) :
    let x := -(4 * X * Y) / u ^ 2
    let y := 4 * X * Y * (X - Y) / u ^ 3
    y ^ 2 = x ^ 3 + d ^ 2 ∧
    (1 + y / d) / 2 = X / Z ∧
    (1 - y / d) / 2 = Y / Z := by
  intro x y
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  have hu6 : u ^ 6 ≠ 0 := pow_ne_zero 6 hu
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [x, y]
    field_simp [hu, hu2, hu3, hu6]
    have hdu3 : 4 * X * Y * (X + Y) = d * u ^ 3 := by rw [hsum, hcube]
    have h1 : (4 * X * Y * (X - Y)) ^ 2 = -(4 * X * Y) ^ 3 + (4 * X * Y * (X + Y)) ^ 2 := by ring
    have h2 : (4 * X * Y * (X - Y)) ^ 2 = -(4 * X * Y) ^ 3 + (d * u ^ 3) ^ 2 := by rw [h1, hdu3]
    rw [show 4 ^ 2 * X ^ 2 * Y ^ 2 * (X - Y) ^ 2 = (4 * X * Y * (X - Y)) ^ 2 by ring, h2]
    ring
  · dsimp only [y]
    field_simp [hd, hu3, hZ]
    have h1 : (u ^ 3 * d + 4 * X * Y * (X - Y)) * Z = 2 * X * (4 * X * Y * Z) := by
      rw [show u ^ 3 * d = 4 * X * Y * Z by rw [mul_comm, ← hcube], ← hsum]
      ring
    rw [h1, hcube]
    ring
  · dsimp only [y]
    field_simp [hd, hu3, hZ]
    have h1 : (u ^ 3 * d - 4 * X * Y * (X - Y)) * Z = 2 * Y * (4 * X * Y * Z) := by
      rw [show u ^ 3 * d = 4 * X * Y * Z by rw [mul_comm, ← hcube], ← hsum]
      ring
    rw [h1, hcube]
    ring

/-! ## Part II: Eight Ambitious Hypotheses Tested by Powerful Counterexamples (`Z1`-`Z8`) -/

/-- Embeds a bivariate polynomial `p(X_1, X_2) ∈ ℚ[X_1, X_2]` into `ℚ[X_1, X_2, Y]`. -/
noncomputable def liftXY : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 3) ℚ :=
  (MvPolynomial.rename (R := ℚ) (![(0 : Fin 3), (1 : Fin 3)] : Fin 2 → Fin 3)).toRingHom

/-- Constructs the `Y`-linear polynomial `a(X_1, X_2) * Y + b(X_1, X_2) ∈ ℚ[X_1, X_2, Y]`. -/
noncomputable def linY (a b : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 3) ℚ :=
  liftXY a * X 2 + liftXY b

/-- Exact 2x2 Sylvester `Y`-resultant `Res_Y(a_1 Y + b_1, a_2 Y + b_2) = det [[a_1, b_1], [a_2, b_2]]`
in `ℚ[X_1, X_2]`. -/
noncomputable def linYResultant (a1 b1 a2 b2 : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℚ :=
  Matrix.det ![![a1, b1], ![a2, b2]]

private lemma eval_liftXY (x1 x2 y : ℚ) (p : MvPolynomial (Fin 2) ℚ) :
    eval ![x1, x2, y] (liftXY p) = eval ![x1, x2] p := by
  change eval ![x1, x2, y] (MvPolynomial.rename (![(0 : Fin 3), (1 : Fin 3)] : Fin 2 → Fin 3) p) = _
  have hcomp :
      (![x1, x2, y] : Fin 3 → ℚ) ∘ (![(0 : Fin 3), (1 : Fin 3)] : Fin 2 → Fin 3) = ![x1, x2] := by
    ext i
    fin_cases i <;> rfl
  rw [MvPolynomial.eval_rename, hcomp]

/-- **Hypothesis Z1 (FALSE: Projected `Y`-Resultant Stabilizer Faithfulness):**
For any two `Y`-linear polynomials `F = a_1 Y + b_1`, `G = a_2 Y + b_2 ∈ ℚ[X_1, X_2, Y]` with
exact 2x2 Sylvester `Y`-resultant `R = Res_Y(F, G) = linYResultant a_1 b_1 a_2 b_2`, every
additive translation `(u, v)` leaving `R` invariant lifts to a `G_a^2 × G_m` translation
`(u, v, w)` (`w ≠ 0`) preserving `Z(F, G) ∩ (ℚ^2 × ℚ^×)`. -/
def Hypothesis_Z1_ProjectedResultantStabilizerLifts : Prop :=
  ∀ (a1 b1 a2 b2 : MvPolynomial (Fin 2) ℚ),
    let F := linY a1 b1
    let G := linY a2 b2
    let R := linYResultant a1 b1 a2 b2
    ∀ u v : ℚ, (∀ x1 x2, eval ![x1 + u, x2 + v] R = eval ![x1, x2] R) →
      ∃ w : ℚ, w ≠ 0 ∧
        ∀ x1 x2 y, y ≠ 0 → eval ![x1, x2, y] F = 0 → eval ![x1, x2, y] G = 0 →
          eval ![x1 + u, x2 + v, w * y] F = 0 ∧ eval ![x1 + u, x2 + v, w * y] G = 0

/-- **Refutation of Z1:**
`F = X_1 Y - 1`, `G = X_2 Y - 1` have exact Sylvester `Y`-resultant
`Res_Y(F, G) = det [[X_1, -1], [X_2, -1]] = X_2 - X_1`. The projected diagonal `X_1 = X_2` is
invariant under `(1, 1)`, yet no `w ≠ 0` preserves `Z(F, G) = {(y⁻¹, y⁻¹, y)}`. -/
theorem refute_Z1_spurious_projected_stabilizer :
    ¬ Hypothesis_Z1_ProjectedResultantStabilizerLifts := by
  intro hZ1
  let a1 : MvPolynomial (Fin 2) ℚ := X 0
  let b1 : MvPolynomial (Fin 2) ℚ := -1
  let a2 : MvPolynomial (Fin 2) ℚ := X 1
  let b2 : MvPolynomial (Fin 2) ℚ := -1
  have hRes : linYResultant a1 b1 a2 b2 = X 1 - X 0 := by
    simp only [linYResultant, Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      a1, b1, a2, b2]
    ring
  have hinv : ∀ x1 x2 : ℚ, eval ![x1 + 1, x2 + 1] (linYResultant a1 b1 a2 b2) =
      eval ![x1, x2] (linYResultant a1 b1 a2 b2) := by
    intro x1 x2
    rw [hRes]
    simp only [map_sub, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rcases hZ1 a1 b1 a2 b2 1 1 hinv with ⟨w, _, hpres⟩
  have hF_ev : ∀ x1 x2 y : ℚ, eval ![x1, x2, y] (linY a1 b1) = x1 * y - 1 := by
    intro x1 x2 y
    simp only [linY, map_add, map_mul, eval_liftXY, eval_X, a1, b1, map_neg, map_one,
      Matrix.cons_val_zero, Matrix.cons_val]
    ring
  have hG_ev : ∀ x1 x2 y : ℚ, eval ![x1, x2, y] (linY a2 b2) = x2 * y - 1 := by
    intro x1 x2 y
    simp only [linY, map_add, map_mul, eval_liftXY, eval_X, a2, b2, map_neg, map_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h1 := (hpres 1 1 1 (by norm_num) (by rw [hF_ev]; norm_num) (by rw [hG_ev]; norm_num)).1
  have h2 := (hpres (1 / 2) (1 / 2) 2 (by norm_num) (by rw [hF_ev]; norm_num)
    (by rw [hG_ev]; norm_num)).1
  rw [hF_ev] at h1 h2
  linarith

/-- **Hypothesis Z2 (FALSE: Nonzero `Y`-Resultant Bounds Multiplicative Fibers):**
If `Y`-linear polynomials `F = a_1 Y + b_1`, `G = a_2 Y + b_2 ∈ ℚ[X_1, X_2, Y]` share no
nonconstant common factor and their exact 2x2 Sylvester `Y`-resultant
`R = Res_Y(F, G) = linYResultant a_1 b_1 a_2 b_2` is nonzero, then above every `(x_1, x_2) ∈ ℚ^2`
there is a finite bound `B` on the number of nonzero `y ∈ ℚ^×` with `F(x_1, x_2, y) = G(x_1, x_2, y) = 0`. -/
def Hypothesis_Z2_NonzeroResultantBoundsVerticalFibers : Prop :=
  ∀ (a1 b1 a2 b2 : MvPolynomial (Fin 2) ℚ),
    let F := linY a1 b1
    let G := linY a2 b2
    let R := linYResultant a1 b1 a2 b2
    (∀ D : MvPolynomial (Fin 3) ℚ, D ∣ F → D ∣ G → D.totalDegree = 0) →
    R ≠ 0 →
    ∀ x1 x2 : ℚ, ∃ B : ℕ, ∀ S : Finset ℚ,
      (∀ y ∈ S, y ≠ 0 ∧ eval ![x1, x2, y] F = 0 ∧ eval ![x1, x2, y] G = 0) → S.card ≤ B

/-- **Refutation of Z2:**
`F = X_1 Y + X_2`, `G = X_1 Y + (X_2 + X_1)` share no nonconstant common factor and have exact
Sylvester `Y`-resultant `Res_Y(F, G) = det [[X_1, X_2], [X_1, X_2 + X_1]] = X_1^2 ≠ 0`, yet
`(0, 0, y)` is a common zero for every `y ∈ ℚ^×` (giving arbitrarily large finite fibers). -/
theorem refute_Z2_unbounded_vertical_fiber :
    ¬ Hypothesis_Z2_NonzeroResultantBoundsVerticalFibers := by
  intro hZ2
  let a1 : MvPolynomial (Fin 2) ℚ := X 0
  let b1 : MvPolynomial (Fin 2) ℚ := X 1
  let a2 : MvPolynomial (Fin 2) ℚ := X 0
  let b2 : MvPolynomial (Fin 2) ℚ := X 1 + X 0
  have hF_eq : linY a1 b1 = X 0 * X 2 + X 1 := by
    simp [linY, liftXY, a1, b1]
  have hG_eq : linY a2 b2 = X 0 * X 2 + X 1 + X 0 := by
    simp [linY, liftXY, a2, b2]
    ring
  have hRes : linYResultant a1 b1 a2 b2 = X 0 ^ 2 := by
    simp only [linYResultant, Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      a1, b1, a2, b2]
    ring
  have hRne : linYResultant a1 b1 a2 b2 ≠ 0 := by
    rw [hRes]
    intro h0
    have := congrArg (eval ![1, 0]) h0
    simp at this
  have hcop : ∀ D : MvPolynomial (Fin 3) ℚ, D ∣ linY a1 b1 → D ∣ linY a2 b2 → D.totalDegree = 0 := by
    -- Over an integral domain `ℚ`, `totalDegree (p * q) = totalDegree p + totalDegree q` for `p, q ≠ 0`.
    have htd_mul : ∀ p q : MvPolynomial (Fin 3) ℚ, p ≠ 0 → q ≠ 0 →
        (p * q).totalDegree = p.totalDegree + q.totalDegree := by
      intro p q hp hq
      apply le_antisymm (MvPolynomial.totalDegree_mul p q)
      let tp := MvPolynomial.homogeneousComponent p.totalDegree p
      let tq := MvPolynomial.homogeneousComponent q.totalDegree q
      have htp_ne : tp ≠ 0 := by
        obtain ⟨e, he_mem, he_deg⟩ := Finset.exists_mem_eq_sup p.support
          (MvPolynomial.support_nonempty.mpr hp) (fun s => s.sum fun _ k => k)
        have hdeg : e.degree = p.totalDegree := by
          rw [MvPolynomial.totalDegree, he_deg]; rfl
        intro h0
        have hc := congrArg (MvPolynomial.coeff e) h0
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_homogeneousComponent, if_pos hdeg] at hc
        exact (MvPolynomial.mem_support_iff.mp he_mem) hc
      have htq_ne : tq ≠ 0 := by
        obtain ⟨e, he_mem, he_deg⟩ := Finset.exists_mem_eq_sup q.support
          (MvPolynomial.support_nonempty.mpr hq) (fun s => s.sum fun _ k => k)
        have hdeg : e.degree = q.totalDegree := by
          rw [MvPolynomial.totalDegree, he_deg]; rfl
        intro h0
        have hc := congrArg (MvPolynomial.coeff e) h0
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_homogeneousComponent, if_pos hdeg] at hc
        exact (MvPolynomial.mem_support_iff.mp he_mem) hc
      have hprod_ne : tp * tq ≠ 0 := mul_ne_zero htp_ne htq_ne
      obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hprod_ne
      have he_deg : e.degree = p.totalDegree + q.totalDegree := by
        have hhom : (tp * tq).IsHomogeneous (p.totalDegree + q.totalDegree) :=
          (MvPolynomial.homogeneousComponent_isHomogeneous _ _).mul
            (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
        simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum] using hhom (MvPolynomial.mem_support_iff.mp he)
      have hcoeff_eq : MvPolynomial.coeff e (p * q) = MvPolynomial.coeff e (tp * tq) := by
        rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
        refine Finset.sum_congr rfl fun uv huv => ?_
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
        have huv_sum : uv.1 + uv.2 = e := Finset.mem_antidiagonal.mp huv
        have hdeg_add : uv.1.degree + uv.2.degree = p.totalDegree + q.totalDegree := by
          rw [← map_add, huv_sum, he_deg]
        by_cases h1 : uv.1 ∈ p.support
        · by_cases h2 : uv.2 ∈ q.support
          · have hle1 : uv.1.degree ≤ p.totalDegree := MvPolynomial.le_totalDegree h1
            have hle2 : uv.2.degree ≤ q.totalDegree := MvPolynomial.le_totalDegree h2
            rw [if_pos (by omega), if_pos (by omega)]
          · rw [MvPolynomial.notMem_support_iff.mp h2]; split_ifs <;> ring
        · rw [MvPolynomial.notMem_support_iff.mp h1]; split_ifs <;> ring
      have he_pq : e ∈ (p * q).support := by
        rw [MvPolynomial.mem_support_iff, hcoeff_eq]
        exact MvPolynomial.mem_support_iff.mp he
      rw [← he_deg]
      exact MvPolynomial.le_totalDegree he_pq
    intro D ⟨qF, hqF⟩ ⟨qG, hqG⟩
    rw [hF_eq] at hqF
    rw [hG_eq] at hqG
    have hX0 : D * (qG - qF) = X 0 := by
      have : (X 0 * X 2 + X 1 + X 0 : MvPolynomial (Fin 3) ℚ) - (X 0 * X 2 + X 1) = X 0 := by ring
      rw [← this, hqG, hqF]; ring
    have hneD : D ≠ 0 := by intro h0; rw [h0, zero_mul] at hX0; exact X_ne_zero 0 hX0.symm
    have hneQ : qG - qF ≠ 0 := by intro h0; rw [h0, mul_zero] at hX0; exact X_ne_zero 0 hX0.symm
    have htd : D.totalDegree + (qG - qF).totalDegree = 1 := by
      rw [← htd_mul D (qG - qF) hneD hneQ, hX0, MvPolynomial.totalDegree_X]
    by_contra hne0
    have hQ0 : (qG - qF).totalDegree = 0 := by omega
    have hQ_const : qG - qF = C (coeff 0 (qG - qF)) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQ0
    have hc_ne : coeff 0 (qG - qF) ≠ 0 := by
      intro hc; rw [hc, map_zero] at hQ_const; exact hneQ hQ_const
    have hev0 : eval ![0, 1, 0] (D * (qG - qF)) = 0 := by rw [hX0]; simp
    rw [map_mul, hQ_const, eval_C] at hev0
    have hD_ev0 : eval ![0, 1, 0] D = 0 := (mul_eq_zero.mp hev0).resolve_right hc_ne
    have hF_ev : eval ![0, 1, 0] (X 0 * X 2 + X 1 : MvPolynomial (Fin 3) ℚ) = 1 := by simp
    rw [hqF, map_mul, hD_ev0, zero_mul] at hF_ev
    norm_num at hF_ev
  rcases hZ2 a1 b1 a2 b2 hcop hRne 0 0 with ⟨B, hB⟩
  let S : Finset ℚ := (Finset.range (B + 1)).image (fun n : ℕ => ((n + 1 : ℕ) : ℚ))
  have hinj : Set.InjOn (fun n : ℕ => ((n + 1 : ℕ) : ℚ)) (Finset.range (B + 1) : Set ℕ) := by
    intro a _ b _ h
    have : a + 1 = b + 1 := Nat.cast_injective h
    omega
  have hcard : S.card = B + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hmem : ∀ y ∈ S, y ≠ 0 ∧ eval ![0, 0, y] (linY a1 b1) = 0 ∧
      eval ![0, 0, y] (linY a2 b2) = 0 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨n, _, rfl⟩
    refine ⟨by positivity, by rw [hF_eq]; simp, by rw [hG_eq]; simp⟩
  have hle := hB S hmem
  omega

/-- **Hypothesis Z3 (FALSE: Torsion Scaling `w ≠ 1` Forces Single `Y`-Monomial):**
In H1a Lemma 2.2, dropping the infinite-order assumption on `w ∈ ℚ^×` (`w ≠ 0, w ≠ 1`)
still forces any scaling semi-invariant `P(w Y) = λ P(Y)` to be a single monomial. -/
def Hypothesis_Z3_AnyNonunitScalingForcesMonomial : Prop :=
  ∀ (P : Polynomial ℚ) (w lam : ℚ), w ≠ 0 → w ≠ 1 →
    P.comp (Polynomial.C w * Polynomial.X) = Polynomial.C lam * P →
    ∀ i j : ℕ, P.coeff i ≠ 0 → P.coeff j ≠ 0 → i = j

/-- **Refutation of Z3:** `P(Y) = Y^2 - 1` at `w = -1, λ = 1` satisfies `P(-Y) = P(Y)` yet
has nonzero coefficients at both `i = 0` and `j = 2`. -/
theorem refute_Z3_torsion_scaling_not_monomial :
    ¬ Hypothesis_Z3_AnyNonunitScalingForcesMonomial := by
  intro hZ3
  let P : Polynomial ℚ := Polynomial.X ^ 2 - 1
  have hsemi : P.comp (Polynomial.C (-1 : ℚ) * Polynomial.X) = Polynomial.C (1 : ℚ) * P := by
    simp only [P, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
      map_one, one_mul, mul_pow, map_neg, neg_one_sq]
  have hc0 : P.coeff 0 ≠ 0 := by
    simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hc2 : P.coeff 2 ≠ 0 := by
    simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have h02 := hZ3 P (-1) 1 (by norm_num) (by norm_num) hsemi 0 2 hc0 hc2
  omega

/-- Generic 2-variable triangular total-degree weight sum `S_2(N)`: sum of the `N` smallest
monomial total degrees in `ℚ[X_1, X_2]` (`d` appears `d + 1` times for `d = 0, 1, 2, ...`). -/
def triWeight2Aux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, rem, d =>
      let avail := d + 1
      if rem ≤ avail then rem * d
      else avail * d + triWeight2Aux fuel (rem - avail) (d + 1)

def triWeight2 (N : ℕ) : ℕ := triWeight2Aux N N 0

/-- **Hypothesis Z4 (FALSE: Generic Integral-Point Valuation & Triangular Ceiling):**
(a) Evaluating 3 integral polynomials of total degree `≤ 1` at 3 distinct integral points always
yields a determinant divisible by `2`, OR (b) the generic 2-variable triangular weight sum
`S_2(N) = triWeight2 N` always dominates the structured exponential-polynomial excess
`Θ(N) - W_0(K, L)` for `N = jetRowCount K L`. -/
def Hypothesis_Z4_GenericIntegralPointsAndTriangularCeiling : Prop :=
  (∀ (pts : Fin 3 → ℤ × ℤ), Function.Injective pts →
    (2 : ℤ) ∣ Matrix.det (Matrix.of fun (i j : Fin 3) =>
      match i with | 0 => 1 | 1 => (pts j).1 | 2 => (pts j).2)) ∨
  (∀ K L : ℕ, 1 ≤ K → 1 ≤ L →
    jetFullInitialSum K L - jetPolyDegreeSum K L ≤ triWeight2 (jetRowCount K L))

/-- **Refutation of Z4:**
(a) `{1, X, Y}` at `{(0, 0), (1, 0), (0, 1)}` has determinant `1` (not divisible by `2`);
(b) At `K = 2, L = 4` (`N = 12`), `Θ(12) - W_0(2, 4) = 30 > 28 = S_2(12)`. -/
theorem refute_Z4_generic_points_and_triangular_ceiling :
    ¬ Hypothesis_Z4_GenericIntegralPointsAndTriangularCeiling := by
  rintro (h1 | h2)
  · let pts : Fin 3 → ℤ × ℤ := ![(0, 0), (1, 0), (0, 1)]
    have hinj : Function.Injective pts := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [pts] at hij ⊢
    have hdvd := h1 pts hinj
    have hdet : Matrix.det (Matrix.of fun (i j : Fin 3) =>
        match i with | 0 => (1 : ℤ) | 1 => (pts j).1 | 2 => (pts j).2) = 1 := by
      simp [pts, Matrix.det_fin_three]
    rw [hdet] at hdvd
    omega
  · have h30 := h2 2 4 (by decide) (by decide)
    have hN12 : jetRowCount 2 4 = 12 := by decide
    have hS2 : triWeight2 12 = 28 := by decide
    have hspec := (jet_degree_spectrum_closed_forms 2 4).2.2.1 (by decide)
    have hdiff : 12 * (jetFullInitialSum 2 4 - jetPolyDegreeSum 2 4) = 360 := by
      have := hspec.2.1
      norm_num at this
      exact this
    rw [hN12, hS2] at h30
    omega

/-- **Hypothesis Z5 (FALSE: Single Congruence Below Cutoff `V < s(K L - 1)`):**
For a `2 x 2` determinant (`K = 1, L = 2, N = 2, s = 3, p = 2`, unperturbed bound `s * 1 = 3`),
perturbing a row by any `ε` divisible by `2^V` with `V < 3` still leaves `2^3 ∣ det`. -/
def Hypothesis_Z5_SubCutoffPerturbationPreservesValuation : Prop :=
  ∀ (V : ℕ), V < 3 → ∀ (ε : ℤ), (2 : ℤ) ^ V ∣ ε →
    (2 : ℤ) ^ 3 ∣ Matrix.det ![![(1 : ℤ), 1], ![1, (1 + 8) + ε]]

/-- **Refutation of Z5:**
At the sharp sub-cutoff `V = 2 < 3` and `ε = 4` (`2^2 ∣ 4`), the unperturbed determinant is `8`
(`2^3 ∣ 8`) while the perturbed determinant is `12` (`¬ 8 ∣ 12`), showing that the uniform
cutoff `V ≥ s(K L - 1)` can be sharp in the worst case for a mixed perturbation term
(while individual minor bounds depend on how many rows or columns are perturbed). -/
theorem refute_Z5_sub_cutoff_perturbation_drops_valuation :
    ¬ Hypothesis_Z5_SubCutoffPerturbationPreservesValuation := by
  intro hZ5
  have hdvd := hZ5 2 (by decide) 4 (by decide)
  have hdet : Matrix.det ![![(1 : ℤ), 1], ![1, (1 + 8) + 4]] = 12 := by
    simp [Matrix.det_fin_two]
  rw [hdet] at hdvd
  omega

/-- **Hypothesis Z6 (FALSE: Naive Single-Pivot Height Bound `A(h_1 + h_2 + h_3)`):**
For any `RealLogSpec S`, eliminating pivot base `γ_3` via `η_1 = γ_1^{a_2} γ_3^{-a_0}` and
`η_2 = γ_2^{a_2} γ_3^{-a_1}` satisfies the single-pivot bound
`h(η_1) + h(η_2) ≤ A * (h(γ_1) + h(γ_2) + h(γ_3))` without double-counting `h(γ_3)`. -/
def Hypothesis_Z6_SinglePivotHeightSufficient (S : RealLogSpec) : Prop :=
  ∀ (a : Fin 3 → ℤ) (g1 g2 g3 : ℚ), g1 ≠ 0 → g2 ≠ 0 → g3 ≠ 0 →
    ratHeight S (g1 ^ a 2 * g3 ^ (-a 0)) + ratHeight S (g2 ^ a 2 * g3 ^ (-a 1)) ≤
      (vecInfNorm a : ℝ) * (ratHeight S g1 + ratHeight S g2 + ratHeight S g3)

/-- **Refutation of Z6:**
For `γ = (2, 3, 11)` and `a = (1, 1, 1)` (`A = 1`), `η_1 = 2 / 11` and `η_2 = 3 / 11` have
`h(2/11) + h(3/11) = L(11) + L(11) = L(121) > L(66) = L(2) + L(3) + L(11)`. -/
theorem refute_Z6_single_pivot_height_insufficient (S : RealLogSpec) :
    ¬ Hypothesis_Z6_SinglePivotHeightSufficient S := by
  intro hZ6
  have hle := hZ6 ![1, 1, 1] 2 3 11 (by norm_num) (by norm_num) (by norm_num)
  have hA : vecInfNorm ![1, 1, 1] = 1 := by decide
  have h1 : ratHeight S ((2 : ℚ) ^ (1 : ℤ) * (11 : ℚ) ^ (-(1 : ℤ))) = S.L 11 := by
    have hq : ((2 : ℚ) ^ (1 : ℤ) * (11 : ℚ) ^ (-(1 : ℤ))) = (2 / 11 : ℚ) := by norm_num
    rw [hq]; unfold ratHeight; norm_num
  have h2 : ratHeight S ((3 : ℚ) ^ (1 : ℤ) * (11 : ℚ) ^ (-(1 : ℤ))) = S.L 11 := by
    have hq : ((3 : ℚ) ^ (1 : ℤ) * (11 : ℚ) ^ (-(1 : ℤ))) = (3 / 11 : ℚ) := by norm_num
    rw [hq]; unfold ratHeight; norm_num
  have hg1 : ratHeight S (2 : ℚ) = S.L 2 := by unfold ratHeight; norm_num
  have hg2 : ratHeight S (3 : ℚ) = S.L 3 := by unfold ratHeight; norm_num
  have hg3 : ratHeight S (11 : ℚ) = S.L 11 := by unfold ratHeight; norm_num
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hle
  rw [hA, Nat.cast_one, one_mul, h1, h2, hg1, hg2, hg3] at hle
  -- `2 * L 11 ≤ L 2 + L 3 + L 11` implies `L 11 ≤ L 6`, contradicting `6 < 11`!
  have hL6 : S.L 2 + S.L 3 = S.L 6 := by
    rw [← S.map_mul (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3)]; norm_num
  have hlt : S.L 6 < S.L 11 := S.strictMonoOn_pos (by norm_num) (by norm_num)
  linarith

/-- **Hypothesis Z7 (FALSE: Prime-2 Depth `s = 1` Principal-Unit LTE):**
Every integer `u ≡ 1 (mod 2)` (`1 + 2 ℤ`, depth `s = 1` at `p = 2`) satisfies standard
principal-unit LTE `v_2(u^n - 1) = v_2(u - 1) + v_2(n)` for all `n ≥ 1`. -/
def Hypothesis_Z7_PrimeTwoDepthOneLTE : Prop :=
  ∀ (u n : ℕ), 2 ≤ u → u % 2 = 1 → 1 ≤ n →
    (u ^ n - 1).factorization 2 = (u - 1).factorization 2 + n.factorization 2

/-- **Refutation of Z7:** At `u = 3 ∈ 1 + 2 ℤ` and `n = 2`,
`v_2(3^2 - 1) = v_2(8) = 3 ≠ 1 + 1 = v_2(2) + v_2(2)`, proving why squares odd bases
into `1 + 8 ℤ_2` (`s = 3 ≥ 2`). -/
theorem refute_Z7_prime_two_depth_one_lte : ¬ Hypothesis_Z7_PrimeTwoDepthOneLTE := by
  intro hZ7
  have h := hZ7 3 2 (by decide) (by decide) (by decide)
  have h8 : (3 ^ 2 - 1 : ℕ).factorization 2 = 3 := by
    have : (3 ^ 2 - 1 : ℕ) = 2 ^ 3 := by decide
    rw [this, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  have h2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
  rw [h8, show 3 - 1 = 2 by decide, h2] at h
  omega

/-- **Hypothesis Z8 (FALSE: Fixed Finite Plane Cover & Real-Interval `{2}`-Integral Finiteness):**
Either (a) some fixed finite family of `m` affine planes `a_i · x = b_i` (`a_i ≠ 0`) covers
every cube `[0, q)^3` (`q : ℕ`), OR (b) the real interval constraint `x ∈ [-1, 0]` alone
forces `{2}`-integral rationals `x = m / 2^k` to be finite. -/
def Hypothesis_Z8_FixedPlaneCoverOrRealIntervalFiniteness : Prop :=
  (∃ (m : ℕ) (a : Fin m → Fin 3 → ℤ) (b : Fin m → ℤ),
    (∀ i, a i 0 ≠ 0 ∨ a i 1 ≠ 0 ∨ a i 2 ≠ 0) ∧
    ∀ q : ℕ, ∀ p ∈ cubeSet q, ∃ i : Fin m, dotCube (a i) p = b i) ∨
  (∃ B : ℕ, ∀ S : Finset ℚ,
    (∀ x ∈ S, (-1 : ℚ) ≤ x ∧ x ≤ 0 ∧ ∃ k : ℕ, ∃ n : ℤ, x = (n : ℚ) / (2 : ℚ) ^ k) →
    S.card ≤ B)

/-- **Refutation of Z8:**
(a) Each nonzero plane hits at most `q^2` points of `[0, q)^3`, so `m` planes cover at most
`m * q^2 < q^3` points for `q = m + 1`;
(b) `x_k = -1 / 2^k` (`0 ≤ k ≤ B`) yields `B + 1` distinct `{2}`-integral rationals in `[-1, 0]`. -/
theorem refute_Z8_no_fixed_plane_cover_and_infinite_s_integral_interval :
    ¬ Hypothesis_Z8_FixedPlaneCoverOrRealIntervalFiniteness := by
  rintro (⟨m, a, b, hne, hcov⟩ | ⟨B, hfin⟩)
  · -- Each plane `dotCube (a i) p = b i` hits at most `q^2` points of `cubeSet q`.
    let q : ℕ := m + 1
    have hplane_card : ∀ i : Fin m,
        ((cubeSet q).filter (fun p => dotCube (a i) p = b i)).card ≤ q * q := by
      intro i
      rcases hne i with h0 | h1 | h2
      · -- Project `(r, j, t) ↦ (j, t)` injectively into `range q ×ˢ range q`.
        have hinj : Set.InjOn (fun p : ℕ × ℕ × ℕ => (p.2.1, p.2.2))
            (((cubeSet q).filter (fun p => dotCube (a i) p = b i)) : Set (ℕ × ℕ × ℕ)) := by
          intro p1 hp1 p2 hp2 heq
          have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).2
          have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).2
          have hj : p1.2.1 = p2.2.1 := congrArg Prod.fst heq
          have ht : p1.2.2 = p2.2.2 := congrArg Prod.snd heq
          have hr_mul : a i 0 * (p1.1 : ℤ) = a i 0 * (p2.1 : ℤ) := by
            unfold dotCube at h1' h2'; rw [hj, ht] at h1'; linarith
          have hr : p1.1 = p2.1 := Int.ofNat.inj (mul_left_cancel₀ h0 hr_mul)
          exact Prod.ext hr (Prod.ext hj ht)
        have hsub : ((cubeSet q).filter (fun p => dotCube (a i) p = b i)).image
            (fun p => (p.2.1, p.2.2)) ⊆ Finset.range q ×ˢ Finset.range q := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        calc ((cubeSet q).filter (fun p => dotCube (a i) p = b i)).card
            = (((cubeSet q).filter (fun p => dotCube (a i) p = b i)).image
                (fun p => (p.2.1, p.2.2))).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range q ×ˢ Finset.range q).card := Finset.card_le_card hsub
          _ = q * q := by rw [Finset.card_product, Finset.card_range]
      · have hinj : Set.InjOn (fun p : ℕ × ℕ × ℕ => (p.1, p.2.2))
            (((cubeSet q).filter (fun p => dotCube (a i) p = b i)) : Set (ℕ × ℕ × ℕ)) := by
          intro p1 hp1 p2 hp2 heq
          have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).2
          have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).2
          have hr : p1.1 = p2.1 := (Prod.mk.inj (by simpa using heq)).1
          have ht : p1.2.2 = p2.2.2 := (Prod.mk.inj (by simpa using heq)).2
          have hj_mul : a i 1 * (p1.2.1 : ℤ) = a i 1 * (p2.2.1 : ℤ) := by
            unfold dotCube at h1' h2'; rw [hr, ht] at h1'; linarith
          have hj : p1.2.1 = p2.2.1 := Int.ofNat.inj (mul_left_cancel₀ h1 hj_mul)
          exact Prod.ext hr (Prod.ext hj ht)
        have hsub : ((cubeSet q).filter (fun p => dotCube (a i) p = b i)).image
            (fun p => (p.1, p.2.2)) ⊆ Finset.range q ×ˢ Finset.range q := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hr, hjt⟩
          exact Finset.mem_product.mpr ⟨hr, (Finset.mem_product.mp hjt).2⟩
        calc ((cubeSet q).filter (fun p => dotCube (a i) p = b i)).card
            = (((cubeSet q).filter (fun p => dotCube (a i) p = b i)).image
                (fun p => (p.1, p.2.2))).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range q ×ˢ Finset.range q).card := Finset.card_le_card hsub
          _ = q * q := by rw [Finset.card_product, Finset.card_range]
      · have hinj : Set.InjOn (fun p : ℕ × ℕ × ℕ => (p.1, p.2.1))
            (((cubeSet q).filter (fun p => dotCube (a i) p = b i)) : Set (ℕ × ℕ × ℕ)) := by
          intro p1 hp1 p2 hp2 heq
          have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).2
          have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).2
          have hr : p1.1 = p2.1 := (Prod.mk.inj (by simpa using heq)).1
          have hj : p1.2.1 = p2.2.1 := (Prod.mk.inj (by simpa using heq)).2
          have ht_mul : a i 2 * (p1.2.2 : ℤ) = a i 2 * (p2.2.2 : ℤ) := by
            unfold dotCube at h1' h2'; rw [hr, hj] at h1'; linarith
          have ht : p1.2.2 = p2.2.2 := Int.ofNat.inj (mul_left_cancel₀ h2 ht_mul)
          exact Prod.ext hr (Prod.ext hj ht)
        have hsub : ((cubeSet q).filter (fun p => dotCube (a i) p = b i)).image
            (fun p => (p.1, p.2.1)) ⊆ Finset.range q ×ˢ Finset.range q := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hr, hjt⟩
          exact Finset.mem_product.mpr ⟨hr, (Finset.mem_product.mp hjt).1⟩
        calc ((cubeSet q).filter (fun p => dotCube (a i) p = b i)).card
            = (((cubeSet q).filter (fun p => dotCube (a i) p = b i)).image
                (fun p => (p.1, p.2.1))).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range q ×ˢ Finset.range q).card := Finset.card_le_card hsub
          _ = q * q := by rw [Finset.card_product, Finset.card_range]
    have hsub_union : cubeSet q ⊆ Finset.univ.biUnion
        (fun i : Fin m => (cubeSet q).filter (fun p => dotCube (a i) p = b i)) := by
      intro p hp
      rcases hcov q p hp with ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hp, hi⟩⟩
    have hcard_cube : (cubeSet q).card = q * (q * q) := by
      simp [cubeSet, Finset.card_product, Finset.card_range]
    have hle : q * (q * q) ≤ m * (q * q) := by
      calc q * (q * q) = (cubeSet q).card := hcard_cube.symm
        _ ≤ (Finset.univ.biUnion
              (fun i : Fin m => (cubeSet q).filter (fun p => dotCube (a i) p = b i))).card :=
              Finset.card_le_card hsub_union
        _ ≤ ∑ i : Fin m, ((cubeSet q).filter (fun p => dotCube (a i) p = b i)).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin m, q * q := Finset.sum_le_sum fun i _ => hplane_card i
        _ = m * (q * q) := by simp
    have hq2_pos : 0 < q * q := by positivity
    have hqm : q ≤ m := Nat.le_of_mul_le_mul_right hle hq2_pos
    omega
  · let S : Finset ℚ := (Finset.range (B + 1)).image (fun k : ℕ => (-1 : ℚ) / (2 : ℚ) ^ k)
    have hinj : Set.InjOn (fun k : ℕ => (-1 : ℚ) / (2 : ℚ) ^ k) (Finset.range (B + 1) : Set ℕ) := by
      intro k1 _ k2 _ heq
      have hpow : (2 : ℚ) ^ k1 = (2 : ℚ) ^ k2 := by
        have h1 : (2 : ℚ) ^ k1 ≠ 0 := by positivity
        have h2 : (2 : ℚ) ^ k2 ≠ 0 := by positivity
        field_simp [h1, h2] at heq
        linarith
      have hnat : (2 : ℕ) ^ k1 = (2 : ℕ) ^ k2 := by exact_mod_cast hpow
      exact Nat.pow_right_injective (by decide : 1 < 2) hnat
    have hcard : S.card = B + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hmem : ∀ x ∈ S, (-1 : ℚ) ≤ x ∧ x ≤ 0 ∧ ∃ k : ℕ, ∃ n : ℤ, x = (n : ℚ) / (2 : ℚ) ^ k := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      have hpow_ge1 : (1 : ℚ) ≤ (2 : ℚ) ^ k := one_le_pow₀ (by norm_num)
      have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
      refine ⟨?_, ?_, k, -1, by simp⟩
      · rw [le_div_iff₀ hpow_pos]; linarith
      · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hpow_pos)
    have hle := hfin S hmem
    omega

end Max.Hypotheses.Diophantine.ThreeLogZeroAndDeterminantHypotheses
