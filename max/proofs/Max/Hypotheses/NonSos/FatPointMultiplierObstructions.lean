import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fat-Point SOS Multiplier Obstructions, Strict Positivity of `J`, Local 7-Square Identity `(M11)`, and Rank-1 Hessian Non-SOS Refutation

Completely `Complex`-free, spectral-free, `ZLattice`-free Lean 4 formalization of
 H2a's decisive counterexamples and exact algebraic obstructions over any
linearly ordered field `K`:

1. **Exact 7-Square Local Multiplier Identity `(M11)` & Nonnegativity of `C_4`:**
   `4 (x^2 + y^2 + z^2 + 6 w^2) * C_4(x, y, z, w) = 24 (x y z - w^3)^2 + B_x^2 + B_y^2 + B_z^2 + 3 (E_x^2 + E_y^2 + E_z^2)`
   over any commutative ring `R`, yielding an elementary ordered-field proof that
   `0 ≤ C_4(x, y, z, w)` everywhere on `K^4`.
2. **H-FatZero Refuted (`J` Finite Non-Vanishing, Strict Positivity, and Self-Multiplier `μ_pos(J) ≤ 20`):**
   For the 5 points `a_i = (i, i^2, i^3, 2 i^4)` (`i = 0..4`),
   `P(s, z) = ∏_{i=0}^4 C_4(z - s a_i)`, and `J(s, z, r, v) = P(s, z) + r^2 + (r v - 1)^2`:
   - `∀ i v, J(1, a_i, 0, v) = 1 ≠ 0` (refuting finite bad-point vanishing!),
   - `∀ s z r v, 0 < J(s, z, r, v)` everywhere on `K^7`,
   - `J * J = J^2` (explicit strictly positive degree-20 multiplier),
   - all 10 pairwise `C_4(a_i - a_j) > 0` (`11, 1041728, ..., 15005955899`),
   - Vandermonde `det V = 576 ≠ 0` and exact nullspace triviality for 5x5 matrices
     annihilating all five projective points `(1, a_i)`.
3. **H-Rank1Hess Refuted (`c * C_4 ∉ SOS` and `∀ c > 0, ∀ ℓ ≠ 0, c * ℓ^2 * C_4 ∉ SOS`):**
   Proves unconditionally over EVERY linearly ordered field `K` that neither any
   positive scalar multiple `c * C_4` nor any scaled rank-1 quadratic multiplier
   `c * ℓ^2 * C_4` (for ANY nonzero linear form `ℓ = c_0 x + c_1 y + c_2 z + c_3 w`)
   is a sum of squares in `K[x, y, z, w]`.
4. **End-to-End Five-Point Product `P_5` Lowest-Homogeneous SOS Reductions:**
   Directly from `sos4 fs = h * p5Poly K` (where `p5Poly K = ∏_{i < 5} C_4(z - a_i)`):
   - `p5_sos_multiplier_fat_point_jets` derives fat-point vanishing `h(a_i) = 0`,
     `∇h(a_i) = 0`, and local quadratic-jet SOS constraints
     `∃ c_i > 0, ∃ gs, sos4 gs = C c_i * H_2(shift_i h) * C_4` at all 5 points `a_0..a_4`.
   - `p5_no_nonzero_sos_multiplier_deg_le_3` derives `h = 0` for every multiplier
     of total degree `≤ 3`, establishing the exact degree lower bound `deg h ≥ 4`.
   - `p5_no_simple_square_sos_multiplier` proves that NO square multiplier `q^2`
     whose factor `q` has a nonzero linear part (gradient) at any of the 5 bad
     points `a_0..a_4` can make `q^2 * p5Poly K` a sum of squares.
-/

namespace Max.Hypotheses.NonSos.FatPointMultiplierObstructions

open MvPolynomial

/-! ## Section 1: Exact 7-Square Local Identity `(M11)` and Global Nonnegativity of `C_4` -/

/-- Choi's 4-variable quartic form `C_4(x, y, z, w) = x^2 y^2 + y^2 z^2 + z^2 x^2 + w^4 - 4 x y z w`. -/
def c4Eval {R : Type*} [CommRing R] (x y z w : R) : R :=
  x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 + w ^ 4 - 4 * x * y * z * w

/-- **Exact 7-Square Local Multiplier Identity `(M11)`:**
Over every commutative ring `R`, `4 (x^2 + y^2 + z^2 + 6 w^2) * C_4(x, y, z, w)`
decomposes as an explicit sum of 7 positive-integer-weighted squares. -/
theorem c4_local_seven_square_identity {R : Type*} [CommRing R] (x y z w : R) :
    let q0 := x ^ 2 + y ^ 2 + z ^ 2 + 6 * w ^ 2
    let A := x * y * z - w ^ 3
    let Bx := x * (y ^ 2 + z ^ 2 + 2 * w ^ 2) - 4 * y * z * w
    let By := y * (z ^ 2 + x ^ 2 + 2 * w ^ 2) - 4 * z * x * w
    let Bz := z * (x ^ 2 + y ^ 2 + 2 * w ^ 2) - 4 * x * y * w
    let Ex := x * (y ^ 2 - z ^ 2)
    let Ey := y * (z ^ 2 - x ^ 2)
    let Ez := z * (x ^ 2 - y ^ 2)
    4 * q0 * c4Eval x y z w =
      24 * A ^ 2 + Bx ^ 2 + By ^ 2 + Bz ^ 2 + 3 * (Ex ^ 2 + Ey ^ 2 + Ez ^ 2) := by
  dsimp only [c4Eval]
  ring

/-- Global nonnegativity `0 ≤ C_4(x, y, z, w)` over EVERY linearly ordered field `K`,
proved directly from `(M11)` (zero AM-GM or `Real` imports). -/
theorem c4Eval_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y z w : K) : 0 ≤ c4Eval x y z w := by
  by_cases h0 : x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0
  · rcases h0 with ⟨rfl, rfl, rfl, rfl⟩
    simp [c4Eval]
  · have hq0 : 0 < 4 * (x ^ 2 + y ^ 2 + z ^ 2 + 6 * w ^ 2) := by
      have hx : 0 ≤ x ^ 2 := sq_nonneg x
      have hy : 0 ≤ y ^ 2 := sq_nonneg y
      have hz : 0 ≤ z ^ 2 := sq_nonneg z
      have hw : 0 ≤ w ^ 2 := sq_nonneg w
      by_cases hx0 : x ≠ 0
      · have := sq_pos_of_ne_zero hx0; nlinarith
      · by_cases hy0 : y ≠ 0
        · have := sq_pos_of_ne_zero hy0; nlinarith
        · by_cases hz0 : z ≠ 0
          · have := sq_pos_of_ne_zero hz0; nlinarith
          · push Not at hx0 hy0 hz0
            have hw0 : w ≠ 0 := fun hwz => h0 ⟨hx0, hy0, hz0, hwz⟩
            have := sq_pos_of_ne_zero hw0; nlinarith
    have hid := c4_local_seven_square_identity x y z w
    dsimp only at hid
    have hrhs : 0 ≤ 24 * (x * y * z - w ^ 3) ^ 2 +
        (x * (y ^ 2 + z ^ 2 + 2 * w ^ 2) - 4 * y * z * w) ^ 2 +
        (y * (z ^ 2 + x ^ 2 + 2 * w ^ 2) - 4 * z * x * w) ^ 2 +
        (z * (x ^ 2 + y ^ 2 + 2 * w ^ 2) - 4 * x * y * w) ^ 2 +
        3 * ((x * (y ^ 2 - z ^ 2)) ^ 2 + (y * (z ^ 2 - x ^ 2)) ^ 2 + (z * (x ^ 2 - y ^ 2)) ^ 2) := by
      positivity
    rw [← hid] at hrhs
    exact nonneg_of_mul_nonneg_right hrhs hq0

/-! ## Section 2: H-FatZero Refutation, Strict Positivity of `J`, and `det V = 576` -/

/-- the 5 affine bad points `a_i = (i, i^2, i^3, 2 i^4)` (`i = 0..4`). -/
def fatPoint {R : Type*} [CommRing R] (i : Fin 5) : Fin 4 → R :=
  let t : R := (i.val : R)
  ![t, t ^ 2, t ^ 3, 2 * t ^ 4]

/-- Leading degree-20 homogeneous product `P(s, z) = ∏_{i=0}^4 C_4(z - s a_i)`. -/
def fatPointP {R : Type*} [CommRing R] (s : R) (z : Fin 4 → R) : R :=
  ∏ i : Fin 5, c4Eval
    (z 0 - s * fatPoint i 0) (z 1 - s * fatPoint i 1)
    (z 2 - s * fatPoint i 2) (z 3 - s * fatPoint i 3)

/-- the strictly positive inhomogeneous degree-20 polynomial
`J(s, z, r, v) = P(s, z) + r^2 + (r v - 1)^2`. -/
def fatPointJ {R : Type*} [CommRing R] (s : R) (z : Fin 4 → R) (r v : R) : R :=
  fatPointP s z + r ^ 2 + (r * v - 1) ^ 2

/-- **H-FatZero Refuted (Finite Non-Vanishing, Global Strict Positivity, and Self-Multiplier):**
Over EVERY linearly ordered field `K`:
1. `J(1, a_i, 0, v) = 1 ≠ 0` for every `i : Fin 5` and `v : K` (refuting the claim
   that multipliers must vanish at `(1, a_i, 0, v)`),
2. `0 < J(s, z, r, v)` everywhere on `K^7`, and
3. `J * J = J^2` (explicit strictly positive degree-20 multiplier, proving `μ_pos(J) ≤ 20`). -/
theorem fatPointJ_strictly_pos_and_nonvanishing_at_bad_points
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (∀ (i : Fin 5) (v : K), fatPointJ 1 (fatPoint i) 0 v = 1) ∧
    (∀ (s : K) (z : Fin 4 → K) (r v : K), 0 < fatPointJ s z r v) ∧
    (∀ (s : K) (z : Fin 4 → K) (r v : K), fatPointJ s z r v * fatPointJ s z r v = (fatPointJ s z r v) ^ 2) := by
  refine ⟨?_, ?_, fun s z r v => (sq _).symm⟩
  · intro i v
    unfold fatPointJ fatPointP
    have hpi : ∏ j : Fin 5, c4Eval
        (fatPoint (R := K) i 0 - 1 * fatPoint j 0)
        (fatPoint (R := K) i 1 - 1 * fatPoint j 1)
        (fatPoint (R := K) i 2 - 1 * fatPoint j 2)
        (fatPoint (R := K) i 3 - 1 * fatPoint j 3) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [c4Eval]
    rw [hpi]
    ring
  · intro s z r v
    unfold fatPointJ fatPointP
    have hP_nn : 0 ≤ ∏ i : Fin 5, c4Eval
        (z 0 - s * fatPoint i 0) (z 1 - s * fatPoint i 1)
        (z 2 - s * fatPoint i 2) (z 3 - s * fatPoint i 3) :=
      Finset.prod_nonneg fun i _ => c4Eval_nonneg _ _ _ _
    have hsq_pos : 0 < r ^ 2 + (r * v - 1) ^ 2 := by
      by_cases hr : r = 0
      · subst hr; norm_num
      · have := sq_pos_of_ne_zero hr
        have := sq_nonneg (r * v - 1)
        linarith
    linarith

/-- All 10 off-diagonal pairwise values `C_4(a_i - a_j)` are strictly positive
integers (`11, 1041728, ..., 15005955899`), guaranteeing every local initial
quartic `γ_i C_4(u)` of `P` at `(1, a_i)` has strictly positive integer `γ_i`. -/
theorem fatPoint_pairwise_c4_strictly_pos :
    ∀ i j : Fin 5, i ≠ j →
      0 < c4Eval
        (fatPoint (R := ℤ) i 0 - fatPoint j 0)
        (fatPoint (R := ℤ) i 1 - fatPoint j 1)
        (fatPoint (R := ℤ) i 2 - fatPoint j 2)
        (fatPoint (R := ℤ) i 3 - fatPoint j 3) := by
  intro i j hne
  fin_cases i <;> fin_cases j <;> first | exact False.elim (hne rfl) | decide

/-- the 5x5 projective point matrix `V` with rows `(1, a_i)` (`i = 0..4`). -/
def fatPointVandermonde {R : Type*} [CommRing R] : Matrix (Fin 5) (Fin 5) R :=
  ![![1, 0, 0, 0, 0],
    ![1, 1, 1, 1, 2],
    ![1, 2, 4, 8, 32],
    ![1, 3, 9, 27, 162],
    ![1, 4, 16, 64, 512]]

/-- **Exact Vandermonde Non-Degeneracy (`det V = 576`) & Nullspace Triviality:**
`det V = 576 ≠ 0`, and over EVERY field `K` of characteristic zero, any 5x5
matrix `Q` satisfying `Q * v_i = 0` at all 5 projective points `(1, a_i)` is
identically zero (`Q = 0`). Combined with `p5_sos_multiplier_fat_point_jets`
in Section 4, this yields the exact degree lower bound `deg h ≥ 4` for SOS
multipliers of `P_5` without Alexander-Hirschowitz machinery. -/
theorem fatPoint_vandermonde_det_and_deg2_exclusion
    {K : Type*} [Field K] [CharZero K] :
    fatPointVandermonde (R := ℤ).det = 576 ∧
    ∀ Q : Matrix (Fin 5) (Fin 5) K,
      (∀ i : Fin 5, ∀ r : Fin 5, ∑ j : Fin 5, Q r j * fatPointVandermonde (R := K) i j = 0) →
      Q = 0 := by
  have hdet : fatPointVandermonde (R := ℤ).det = 576 := by
    rw [fatPointVandermonde, Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      pow_zero, one_mul]
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  refine ⟨hdet, fun Q hgrad => ?_⟩
  let Vinv : Matrix (Fin 5) (Fin 5) K :=
    ![![1, 0, 0, 0, 0],
      ![-25 / 12, 4, -3, 4 / 3, -1 / 4],
      ![35 / 24, -13 / 3, 19 / 4, -7 / 3, 11 / 24],
      ![-5 / 12, 3 / 2, -2, 7 / 6, -1 / 4],
      ![1 / 48, -1 / 12, 1 / 8, -1 / 12, 1 / 48]]
  have hVVinv : ∀ j k : Fin 5,
      ∑ i : Fin 5, fatPointVandermonde (R := K) i j * Vinv k i = if j = k then 1 else 0 := by
    intro j k
    fin_cases j <;> fin_cases k <;>
      simp [fatPointVandermonde, Vinv, Fin.sum_univ_five] <;> norm_num
  ext r k
  have hsum0 : ∑ i : Fin 5, (∑ j : Fin 5, Q r j * fatPointVandermonde (R := K) i j) * Vinv k i = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hgrad i r, zero_mul]
  have hswap :
      ∑ i : Fin 5, (∑ j : Fin 5, Q r j * fatPointVandermonde (R := K) i j) * Vinv k i = Q r k := by
    calc ∑ i : Fin 5, (∑ j : Fin 5, Q r j * fatPointVandermonde (R := K) i j) * Vinv k i
        = ∑ i : Fin 5, ∑ j : Fin 5, Q r j * (fatPointVandermonde (R := K) i j * Vinv k i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin 5, ∑ i : Fin 5, Q r j * (fatPointVandermonde (R := K) i j * Vinv k i) :=
            Finset.sum_comm
      _ = ∑ j : Fin 5, Q r j * (∑ i : Fin 5, fatPointVandermonde (R := K) i j * Vinv k i) := by
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ j : Fin 5, Q r j * (if j = k then 1 else 0) := by
            refine Finset.sum_congr rfl fun j _ => by rw [hVVinv j k]
      _ = Q r k := by
            rw [Finset.sum_eq_single k]
            · simp
            · intro j _ hne; simp [hne]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ k))
  simpa [hswap] using hsum0

/-! ## Section 3: Unconditional Non-SOS of `c * C_4` and `ℓ^2 * C_4` (H-Rank1Hess) -/

/-- Choi's 4-variable quartic polynomial in `MvPolynomial (Fin 4) K`. -/
noncomputable def c4Poly (K : Type*) [CommRing K] : MvPolynomial (Fin 4) K :=
  (MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1) ^ 2 +
  (MvPolynomial.X 1) ^ 2 * (MvPolynomial.X 2) ^ 2 +
  (MvPolynomial.X 2) ^ 2 * (MvPolynomial.X 0) ^ 2 +
  (MvPolynomial.X 3) ^ 4 -
  4 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3

/-- Sum of squares of a finite list of 4-variable polynomials. -/
noncomputable def sos4 {K : Type*} [CommRing K] (fs : List (MvPolynomial (Fin 4) K)) :
    MvPolynomial (Fin 4) K :=
  (fs.map fun f => f ^ 2).sum

private lemma sos4_nil {K : Type*} [CommRing K] : sos4 ([] : List (MvPolynomial (Fin 4) K)) = 0 := rfl

private lemma sos4_cons {K : Type*} [CommRing K]
    (f : MvPolynomial (Fin 4) K) (rest : List (MvPolynomial (Fin 4) K)) :
    sos4 (f :: rest) = f ^ 2 + sos4 rest := rfl

private lemma map_sos4 {K R : Type*} [CommRing K] [CommRing R]
    (φ : MvPolynomial (Fin 4) K →+* R) (fs : List (MvPolynomial (Fin 4) K)) :
    φ (sos4 fs) = ((fs.map φ).map fun q => q ^ 2).sum := by
  induction fs with
  | nil => simp [sos4_nil]
  | cons f rest ih => rw [sos4_cons, map_add, map_pow, ih]; rfl

private lemma list_sum_sq_nonneg {K α : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (ls : List α) (f : α → K) : 0 ≤ (ls.map fun a => (f a) ^ 2).sum := by
  induction ls with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons]; exact add_nonneg (sq_nonneg _) ih

private lemma list_sum_sq_eq_zero {K α : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ls : List α) (f : α → K) (hsum : (ls.map fun a => (f a) ^ 2).sum = 0) :
    ∀ a ∈ ls, f a = 0 := by
  induction ls with
  | nil => intro a ha; cases ha
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    have hrest := list_sum_sq_nonneg rest f
    have ha0 : (f a) ^ 2 = 0 := by nlinarith [sq_nonneg (f a)]
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hbm
    · exact sq_eq_zero_iff.mp ha0
    · exact ih (by linarith) b hbm

private lemma poly1_eq_zero_of_eval_zero
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : Polynomial K) (hq : ∀ t : K, q.eval t = 0) : q = 0 := by
  by_contra hne
  let pts : Fin (q.natDegree + 1) → K := fun i => (i.val : K)
  have hinj : Function.Injective pts := fun i j h => Fin.ext (Nat.cast_injective h)
  have hcard : q.natDegree + 1 ≤ q.roots.card := by
    have hsub : (Finset.univ.image pts).val ⊆ q.roots := fun x hx => by
      rcases Finset.mem_image.mp (Finset.mem_val.mp hx) with ⟨i, _, rfl⟩
      exact (Polynomial.mem_roots hne).mpr (hq _)
    have hle := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ.image pts).nodup).mpr hsub)
    rw [Finset.card_val, Finset.card_image_of_injective _ hinj, Finset.card_fin] at hle
    exact hle
  have := Polynomial.card_roots' q
  omega

private lemma mvPoly_eq_zero_of_eval_zero
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m : ℕ} (p : MvPolynomial (Fin m) K) (hp : ∀ x : Fin m → K, MvPolynomial.eval x p = 0) :
    p = 0 := by
  induction m with
  | zero =>
    have hC : ∀ r : MvPolynomial (Fin 0) K, r = MvPolynomial.C (MvPolynomial.eval Fin.elim0 r) := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add p1 p2 ih1 ih2 => rw [map_add, map_add, ← ih1, ← ih2]
      | mul_X p1 j _ => exact Fin.elim0 j
    rw [hC p, hp Fin.elim0, map_zero]
  | succ m ih =>
    have h1 : MvPolynomial.finSuccEquiv K m p = 0 := by
      apply Polynomial.ext; intro d; rw [Polynomial.coeff_zero]
      apply ih; intro y
      let q : Polynomial K := (MvPolynomial.finSuccEquiv K m p).map (MvPolynomial.eval y)
      have hq0 : q = 0 := poly1_eq_zero_of_eval_zero q fun t => by
        have hev : q.eval t = MvPolynomial.eval (Fin.cons t y) p := by
          dsimp only [q]; rw [← MvPolynomial.eval_eq_eval_mv_eval']
        rw [hev]; exact hp _
      have hc := congrArg (fun r => r.coeff d) hq0
      simpa [q, Polynomial.coeff_map] using hc
    exact (MvPolynomial.finSuccEquiv K m).injective (by rw [h1, map_zero])

private lemma finsupp_degree_eq_weight_one {σ : Type*} (e : σ →₀ ℕ) :
    Finsupp.degree e = Finsupp.weight (1 : σ → ℕ) e := by
  rw [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum]
  simp

private lemma finsupp_degree_fin4 (e : Fin 4 →₀ ℕ) :
    Finsupp.degree e = e 0 + e 1 + e 2 + e 3 := by
  rw [Finsupp.degree_apply]
  have hsub : ∑ i ∈ e.support, e i = ∑ i : Fin 4, e i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
  rw [hsub, Fin.sum_univ_four]

private lemma homogeneousComponent_monomial_eq {σ K : Type*} [DecidableEq σ] [CommRing K]
    (d : ℕ) (e : σ →₀ ℕ) (r : K) :
    MvPolynomial.homogeneousComponent d (MvPolynomial.monomial e r) =
      if Finsupp.degree e = d then MvPolynomial.monomial e r else 0 := by
  ext e'
  rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases hd : Finsupp.degree e = d
  · rw [if_pos hd]
    by_cases he : e = e'
    · subst he; rw [if_pos hd]
    · rw [MvPolynomial.coeff_monomial, if_neg he]
      split_ifs <;> rfl
  · rw [if_neg hd, MvPolynomial.coeff_zero]
    split_ifs with h1
    · rw [MvPolynomial.coeff_monomial]
      split_ifs with he
      · subst he; exact False.elim (hd h1)
      · rfl
    · rfl

private lemma uni_sum_sq_top_coeff {K : Type*} [CommRing K]
    (ls : List (Polynomial K)) (m : ℕ) (h : ∀ q ∈ ls, ∀ d > m, q.coeff d = 0) :
    ((ls.map fun q => q ^ 2).sum).coeff (2 * m) = (ls.map fun q => (q.coeff m) ^ 2).sum := by
  induction ls with
  | nil => simp
  | cons q rest ih =>
    have hq := h q (by simp)
    have hq2 : (q ^ 2).coeff (2 * m) = (q.coeff m) ^ 2 := by
      rw [sq, Polynomial.coeff_mul, Finset.sum_eq_single (m, m)]
      · ring
      · intro ab hab hne
        rcases ab with ⟨u, v⟩
        rw [Finset.mem_antidiagonal] at hab
        by_cases hu : u > m
        · rw [hq u hu, zero_mul]
        · have hne' : u ≠ m ∨ v ≠ m := by
            by_contra hc
            push Not at hc
            exact hne (Prod.ext hc.1 hc.2)
          have hv : v > m := by omega
          rw [hq v hv, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))
    simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, hq2,
      ih fun r hr => h r (List.mem_cons_of_mem _ hr)]

private lemma uni_sum_sq_coeff_zero {K : Type*} [CommRing K] (ls : List (Polynomial K)) :
    ((ls.map fun q => q ^ 2).sum).coeff 0 = (ls.map fun q => (q.coeff 0) ^ 2).sum := by
  induction ls with
  | nil => simp
  | cons q rest ih =>
    have hq0 : (q ^ 2).coeff 0 = (q.coeff 0) ^ 2 := by
      rw [sq, Polynomial.coeff_mul, Finset.antidiagonal_zero, Finset.sum_singleton, sq]
    simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, hq0, ih]

private lemma uni_sum_sq_coeff_two {K : Type*} [CommRing K]
    (ls : List (Polynomial K)) (h0 : ∀ q ∈ ls, q.coeff 0 = 0) :
    ((ls.map fun q => q ^ 2).sum).coeff 2 = (ls.map fun q => (q.coeff 1) ^ 2).sum := by
  induction ls with
  | nil => simp
  | cons q rest ih =>
    have hq0 := h0 q (by simp)
    have hq2 : (q ^ 2).coeff 2 = (q.coeff 1) ^ 2 := by
      rw [sq, Polynomial.coeff_mul, Finset.sum_eq_single (1, 1)]
      · ring
      · intro ab hab hne
        rcases ab with ⟨u, v⟩
        rw [Finset.mem_antidiagonal] at hab
        have hne' : u ≠ 1 ∨ v ≠ 1 := by
          by_contra hc
          push Not at hc
          exact hne (Prod.ext hc.1 hc.2)
        have : u = 0 ∨ v = 0 := by omega
        rcases this with rfl | rfl
        · rw [hq0, zero_mul]
        · rw [hq0, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
    simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, hq2,
      ih fun r hr => h0 r (List.mem_cons_of_mem _ hr)]

/-- Helper: if `∑ f_i^2 = g` where `g` is homogeneous of degree 4, then every `f_i`
is homogeneous of degree 2 (over any linearly ordered field `K`). -/
private lemma sos4_homog_deg4_reduce
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (fs : List (MvPolynomial (Fin 4) K)) (g : MvPolynomial (Fin 4) K)
    (hg : MvPolynomial.IsHomogeneous g 4)
    (heq : sos4 fs = g) :
    ∀ f ∈ fs, MvPolynomial.IsHomogeneous f 2 := by
  have hvan_all : ∀ (x : Fin 4 → K) (f : MvPolynomial (Fin 4) K), f ∈ fs →
      ∀ d : ℕ, d ≠ 2 → MvPolynomial.eval x (MvPolynomial.homogeneousComponent d f) = 0 := by
    intro x
    let rad : MvPolynomial (Fin 4) K →+* Polynomial K :=
      MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) * Polynomial.X)
    have hrad_hom : ∀ (p : MvPolynomial (Fin 4) K) (d : ℕ),
        (rad p).coeff d = MvPolynomial.eval x (MvPolynomial.homogeneousComponent d p) := by
      intro p d
      induction p using MvPolynomial.induction_on' with
      | monomial e r =>
        have hrad_m : rad (MvPolynomial.monomial e r) =
            Polynomial.C (r * (x 0 ^ e 0 * x 1 ^ e 1 * x 2 ^ e 2 * x 3 ^ e 3)) *
              Polynomial.X ^ (e 0 + e 1 + e 2 + e 3) := by
          have h1 : rad (MvPolynomial.monomial e r) =
              Polynomial.C r * ∏ i : Fin 4, (Polynomial.C (x i) * Polynomial.X) ^ e i := by
            change MvPolynomial.eval₂ Polynomial.C
              (fun i => Polynomial.C (x i) * Polynomial.X) (MvPolynomial.monomial e r) = _
            rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype]
            intro i; simp
          rw [h1, Fin.prod_univ_four]
          simp only [mul_pow, map_mul, map_pow]
          rw [pow_add, pow_add, pow_add]
          ring
        have hsum_e : Finsupp.degree e = e 0 + e 1 + e 2 + e 3 := finsupp_degree_fin4 e
        rw [hrad_m, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          homogeneousComponent_monomial_eq, hsum_e]
        by_cases h : e 0 + e 1 + e 2 + e 3 = d
        · rw [if_pos h.symm, if_pos h, mul_one,
            MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_four]
        · rw [if_neg (Ne.symm h), if_neg h, mul_zero, map_zero]
      | add p q ihp ihq =>
        rw [map_add, Polynomial.coeff_add, map_add, map_add, ihp, ihq]
    have hrad_g : ∀ d : ℕ, d ≠ 4 → (rad g).coeff d = 0 := by
      intro d hd
      rw [hrad_hom, MvPolynomial.homogeneousComponent_eq_zero' d g]
      · simp
      · intro e he hdeg
        have h4 : Finsupp.degree e = 4 :=
          (finsupp_degree_eq_weight_one e).trans (hg (MvPolynomial.mem_support_iff.mp he))
        exact hd (hdeg.symm.trans h4)
    have hrad_sos : ((fs.map rad).map fun q => q ^ 2).sum = rad g := by
      have h := congrArg rad heq
      rwa [map_sos4] at h
    have hhi : ∀ N : ℕ, (∀ q ∈ fs.map rad, ∀ d > N, q.coeff d = 0) →
        ∀ q ∈ fs.map rad, ∀ d > 2, q.coeff d = 0 := by
      intro N
      induction N with
      | zero => intro h q hq d hd; exact h q hq d (by omega)
      | succ m ih =>
        intro h
        by_cases hm : m + 1 ≤ 2
        · intro q hq d hd; exact h q hq d (by omega)
        · have hc : ((fs.map rad).map fun q => (q.coeff (m + 1)) ^ 2).sum = 0 := by
            rw [← uni_sum_sq_top_coeff (fs.map rad) (m + 1) h, hrad_sos]
            exact hrad_g (2 * (m + 1)) (by omega)
          have hkm1 := list_sum_sq_eq_zero (fs.map rad) (fun q => q.coeff (m + 1)) hc
          exact ih fun q hq d hd => by
            by_cases hdeq : d = m + 1
            · rw [hdeq]; exact hkm1 q hq
            · exact h q hq d (by omega)
    let maxDeg : List (Polynomial K) → ℕ := fun ls => ls.foldr (fun q acc => max q.natDegree acc) 0
    have hmaxDeg : ∀ ls : List (Polynomial K), ∀ q ∈ ls, ∀ d > maxDeg ls, q.coeff d = 0 := by
      intro ls; induction ls with
      | nil => intro q hq; cases hq
      | cons r rest ih =>
        intro q hq d hd
        simp only [maxDeg, List.foldr_cons] at hd
        rcases List.mem_cons.mp hq with rfl | hrm
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hd)
        · exact ih q hrm d (lt_of_le_of_lt (le_max_right _ _) hd)
    have hgt2 := hhi (maxDeg (fs.map rad)) (hmaxDeg (fs.map rad))
    have h0 : ∀ q ∈ fs.map rad, q.coeff 0 = 0 := by
      have hc0 : ((fs.map rad).map fun q => (q.coeff 0) ^ 2).sum = 0 := by
        rw [← uni_sum_sq_coeff_zero (fs.map rad), hrad_sos]
        exact hrad_g 0 (by omega)
      exact list_sum_sq_eq_zero (fs.map rad) (fun q => q.coeff 0) hc0
    have h1 : ∀ q ∈ fs.map rad, q.coeff 1 = 0 := by
      have hc2 : ((fs.map rad).map fun q => (q.coeff 1) ^ 2).sum = 0 := by
        rw [← uni_sum_sq_coeff_two (fs.map rad) h0, hrad_sos]
        exact hrad_g 2 (by omega)
      exact list_sum_sq_eq_zero (fs.map rad) (fun q => q.coeff 1) hc2
    intro f hf d hd
    rw [← hrad_hom]
    have hmem : rad f ∈ fs.map rad := List.mem_map_of_mem hf
    by_cases hd0 : d = 0
    · rw [hd0]; exact h0 _ hmem
    · by_cases hd1 : d = 1
      · rw [hd1]; exact h1 _ hmem
      · exact hgt2 _ hmem d (by omega)
  intro f hf e hcoeff
  by_contra hdeg
  have hdeg' : Finsupp.degree e ≠ 2 := by rwa [finsupp_degree_eq_weight_one]
  have hzero : MvPolynomial.homogeneousComponent (Finsupp.degree e) f = 0 :=
    mvPoly_eq_zero_of_eval_zero _ fun x => hvan_all x f hf _ hdeg'
  have hc := congrArg (fun r => r.coeff e) hzero
  rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero] at hc
  exact hcoeff hc

private lemma sos4_pure4_coeff {K : Type*} [CommRing K]
    (gs : List (MvPolynomial (Fin 4) K)) (hgs : ∀ g ∈ gs, MvPolynomial.IsHomogeneous g 2)
    (i : Fin 4) :
    (sos4 gs).coeff (Finsupp.single i 4) = (gs.map fun g => (g.coeff (Finsupp.single i 2)) ^ 2).sum := by
  induction gs with
  | nil => simp [sos4_nil]
  | cons g rest ih =>
    have hg := hgs g (by simp)
    have hg2 : (g ^ 2).coeff (Finsupp.single i 4) = (g.coeff (Finsupp.single i 2)) ^ 2 := by
      rw [sq, MvPolynomial.coeff_mul, Finset.sum_eq_single (Finsupp.single i 2, Finsupp.single i 2)]
      · ring
      · intro ab hab hne
        rcases ab with ⟨a, b⟩
        rw [Finset.mem_antidiagonal] at hab
        by_cases ha : g.coeff a = 0
        · rw [ha, zero_mul]
        · by_cases hb : g.coeff b = 0
          · rw [hb, mul_zero]
          · exfalso
            have hwa : Finsupp.degree a = 2 := (finsupp_degree_eq_weight_one a).trans (hg ha)
            have hwb : Finsupp.degree b = 2 := (finsupp_degree_eq_weight_one b).trans (hg hb)
            have ha_le : ∀ j : Fin 4, j ≠ i → a j = 0 := fun j hj => by
              have := congrArg (fun e : Fin 4 →₀ ℕ => e j) hab
              simp [Finsupp.single_eq_of_ne hj] at this
              omega
            have hb_le : ∀ j : Fin 4, j ≠ i → b j = 0 := fun j hj => by
              have := congrArg (fun e : Fin 4 →₀ ℕ => e j) hab
              simp [Finsupp.single_eq_of_ne hj] at this
              omega
            have hai : a i = 2 := by
              rw [finsupp_degree_fin4] at hwa
              fin_cases i <;>
                (have := ha_le 0; have := ha_le 1; have := ha_le 2; have := ha_le 3; simp_all)
            have hbi : b i = 2 := by
              rw [finsupp_degree_fin4] at hwb
              fin_cases i <;>
                (have := hb_le 0; have := hb_le 1; have := hb_le 2; have := hb_le 3; simp_all)
            have haeq : a = Finsupp.single i 2 := by
              ext j; by_cases hj : j = i
              · subst hj; simp [hai]
              · simp [Finsupp.single_eq_of_ne hj, ha_le j hj]
            have hbeq : b = Finsupp.single i 2 := by
              ext j; by_cases hj : j = i
              · subst hj; simp [hbi]
              · simp [Finsupp.single_eq_of_ne hj, hb_le j hj]
            exact hne (Prod.ext haeq hbeq)
      · intro hnot
        exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by
          ext j; simp only [Finsupp.add_apply]; by_cases hj : j = i <;> simp [hj])))
    rw [sos4_cons, MvPolynomial.coeff_add, hg2, ih fun r hr => hgs r (List.mem_cons_of_mem _ hr)]
    rfl

private lemma sos4_iw_coeff {K : Type*} [CommRing K]
    (gs : List (MvPolynomial (Fin 4) K)) (hgs : ∀ g ∈ gs, MvPolynomial.IsHomogeneous g 2)
    (i : Fin 4) (hi : i ≠ 3) (hpure : ∀ g ∈ gs, g.coeff (Finsupp.single i 2) = 0) :
    (sos4 gs).coeff (Finsupp.single i 2 + Finsupp.single 3 2) =
      (gs.map fun g => (g.coeff (Finsupp.single i 1 + Finsupp.single 3 1)) ^ 2).sum := by
  induction gs with
  | nil => simp [sos4_nil]
  | cons g rest ih =>
    have hg := hgs g (by simp)
    have hgpure := hpure g (by simp)
    have hg2 : (g ^ 2).coeff (Finsupp.single i 2 + Finsupp.single 3 2) =
        (g.coeff (Finsupp.single i 1 + Finsupp.single 3 1)) ^ 2 := by
      rw [sq, MvPolynomial.coeff_mul, Finset.sum_eq_single
        (Finsupp.single i 1 + Finsupp.single 3 1, Finsupp.single i 1 + Finsupp.single 3 1)]
      · ring
      · intro ab hab hne
        rcases ab with ⟨a, b⟩
        rw [Finset.mem_antidiagonal] at hab
        by_cases ha : g.coeff a = 0
        · rw [ha, zero_mul]
        · by_cases hb : g.coeff b = 0
          · rw [hb, mul_zero]
          · exfalso
            have hwa : Finsupp.degree a = 2 := (finsupp_degree_eq_weight_one a).trans (hg ha)
            have hwb : Finsupp.degree b = 2 := (finsupp_degree_eq_weight_one b).trans (hg hb)
            have hother : ∀ j : Fin 4, j ≠ i → j ≠ 3 → a j = 0 ∧ b j = 0 := fun j hji hj3 => by
              have := congrArg (fun e : Fin 4 →₀ ℕ => e j) hab
              simp [Finsupp.single_eq_of_ne hji, Finsupp.single_eq_of_ne hj3] at this
              omega
            have hsumi : a i + b i = 2 := by
              have := congrArg (fun e : Fin 4 →₀ ℕ => e i) hab
              simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hi] at this
              exact this
            have hsum3 : a 3 + b 3 = 2 := by
              have := congrArg (fun e : Fin 4 →₀ ℕ => e 3) hab
              simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hi.symm] at this
              exact this
            have hai3 : a i + a 3 = 2 := by
              rw [finsupp_degree_fin4] at hwa
              fin_cases i <;> (have := hother 0; have := hother 1; have := hother 2; simp_all)
            have hbi3 : b i + b 3 = 2 := by
              rw [finsupp_degree_fin4] at hwb
              fin_cases i <;> (have := hother 0; have := hother 1; have := hother 2; simp_all)
            have hcases : a i = 2 ∨ b i = 2 ∨ (a i = 1 ∧ b i = 1) := by omega
            rcases hcases with ha2 | hb2 | ⟨ha1, hb1⟩
            · have haeq : a = Finsupp.single i 2 := by
                ext j; by_cases hji : j = i
                · subst hji; simp [ha2]
                · by_cases hj3 : j = 3
                  · subst hj3; simp [Finsupp.single_eq_of_ne hi.symm]; omega
                  · simp [Finsupp.single_eq_of_ne hji, (hother j hji hj3).1]
              rw [haeq] at ha; exact ha hgpure
            · have hbeq : b = Finsupp.single i 2 := by
                ext j; by_cases hji : j = i
                · subst hji; simp [hb2]
                · by_cases hj3 : j = 3
                  · subst hj3; simp [Finsupp.single_eq_of_ne hi.symm]; omega
                  · simp [Finsupp.single_eq_of_ne hji, (hother j hji hj3).2]
              rw [hbeq] at hb; exact hb hgpure
            · have haeq : a = Finsupp.single i 1 + Finsupp.single 3 1 := by
                ext j; by_cases hji : j = i
                · subst hji; simp [Finsupp.single_eq_of_ne hi, ha1]
                · by_cases hj3 : j = 3
                  · subst hj3; simp [Finsupp.single_eq_of_ne hi.symm]; omega
                  · simp [Finsupp.single_eq_of_ne hji, Finsupp.single_eq_of_ne hj3, (hother j hji hj3).1]
              have hbeq : b = Finsupp.single i 1 + Finsupp.single 3 1 := by
                ext j; by_cases hji : j = i
                · subst hji; simp [Finsupp.single_eq_of_ne hi, hb1]
                · by_cases hj3 : j = 3
                  · subst hj3; simp [Finsupp.single_eq_of_ne hi.symm]; omega
                  · simp [Finsupp.single_eq_of_ne hji, Finsupp.single_eq_of_ne hj3, (hother j hji hj3).2]
              exact hne (Prod.ext haeq hbeq)
      · intro hnot
        exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by
          ext j
          simp only [Finsupp.add_apply]
          by_cases hji : j = i
          · subst hji; simp [Finsupp.single_eq_of_ne hi]
          · by_cases hj3 : j = 3
            · subst hj3; simp [Finsupp.single_eq_of_ne hi.symm]
            · simp [Finsupp.single_eq_of_ne hji, Finsupp.single_eq_of_ne hj3])))
    rw [sos4_cons, MvPolynomial.coeff_add, hg2,
      ih (fun r hr => hgs r (List.mem_cons_of_mem _ hr))
         (fun r hr => hpure r (List.mem_cons_of_mem _ hr))]
    rfl

private lemma sos4_xyzw_coeff_zero {K : Type*} [CommRing K]
    (gs : List (MvPolynomial (Fin 4) K)) (hgs : ∀ g ∈ gs, MvPolynomial.IsHomogeneous g 2)
    (hiw : ∀ i : Fin 4, i ≠ 3 → ∀ g ∈ gs, g.coeff (Finsupp.single i 1 + Finsupp.single 3 1) = 0) :
    (sos4 gs).coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1) = 0 := by
  induction gs with
  | nil => simp [sos4_nil]
  | cons g rest ih =>
    have hg := hgs g (by simp)
    have hgw : ∀ e : Fin 4 →₀ ℕ, g.coeff e ≠ 0 → e 3 ≠ 1 := by
      intro e he h3
      have hw : Finsupp.degree e = 2 := (finsupp_degree_eq_weight_one e).trans (hg he)
      rw [finsupp_degree_fin4] at hw
      have hcases : (e 0 = 1 ∧ e 1 = 0 ∧ e 2 = 0) ∨ (e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 0) ∨
          (e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 1) := by omega
      rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · have : e = Finsupp.single 0 1 + Finsupp.single 3 1 := by
          ext j; fin_cases j <;> simp [h0, h1, h2, h3]
        rw [this] at he; exact he (hiw 0 (by decide) g (by simp))
      · have : e = Finsupp.single 1 1 + Finsupp.single 3 1 := by
          ext j; fin_cases j <;> simp [h0, h1, h2, h3]
        rw [this] at he; exact he (hiw 1 (by decide) g (by simp))
      · have : e = Finsupp.single 2 1 + Finsupp.single 3 1 := by
          ext j; fin_cases j <;> simp [h0, h1, h2, h3]
        rw [this] at he; exact he (hiw 2 (by decide) g (by simp))
    have hg2 : (g ^ 2).coeff
        (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1) = 0 := by
      rw [sq, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      rcases ab with ⟨a, b⟩
      rw [Finset.mem_antidiagonal] at hab
      by_cases ha : g.coeff a = 0
      · rw [ha, zero_mul]
      · by_cases hb : g.coeff b = 0
        · rw [hb, mul_zero]
        · exfalso
          have h3 : a 3 + b 3 = 1 := by
            have := congrArg (fun e : Fin 4 →₀ ℕ => e 3) hab
            simp at this
            exact this
          have ha3 := hgw a ha
          have hb3 := hgw b hb
          omega
    rw [sos4_cons, MvPolynomial.coeff_add, hg2, zero_add]
    exact ih (fun r hr => hgs r (List.mem_cons_of_mem _ hr))
      (fun i hi r hr => hiw i hi r (List.mem_cons_of_mem _ hr))

/-- **Scalar-Invariant Non-SOS Obstruction for Choi's `C_4`:**
Over EVERY linearly ordered field `K` and EVERY `c > 0`, `C c * c4Poly K` is NOT
a sum of squares in `K[x, y, z, w]`. -/
theorem c4_scalar_not_sos
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {c : K} (hc : 0 < c) (fs : List (MvPolynomial (Fin 4) K)) :
    sos4 fs ≠ MvPolynomial.C c * c4Poly K := by
  intro heq
  have hhom4 : MvPolynomial.IsHomogeneous (MvPolynomial.C c * c4Poly K) 4 := by
    have hX : ∀ i : Fin 4, MvPolynomial.IsHomogeneous (MvPolynomial.X i : MvPolynomial (Fin 4) K) 1 :=
      MvPolynomial.isHomogeneous_X K
    have hc0 : MvPolynomial.IsHomogeneous (MvPolynomial.C c : MvPolynomial (Fin 4) K) 0 :=
      MvPolynomial.isHomogeneous_C _ _
    have h4 : MvPolynomial.IsHomogeneous (c4Poly K) 4 := by
      unfold c4Poly
      have h01 : MvPolynomial.IsHomogeneous ((MvPolynomial.X 0 : MvPolynomial (Fin 4) K) ^ 2 * MvPolynomial.X 1 ^ 2) 4 :=
        ((hX 0).pow 2).mul ((hX 1).pow 2)
      have h12 : MvPolynomial.IsHomogeneous ((MvPolynomial.X 1 : MvPolynomial (Fin 4) K) ^ 2 * MvPolynomial.X 2 ^ 2) 4 :=
        ((hX 1).pow 2).mul ((hX 2).pow 2)
      have h20 : MvPolynomial.IsHomogeneous ((MvPolynomial.X 2 : MvPolynomial (Fin 4) K) ^ 2 * MvPolynomial.X 0 ^ 2) 4 :=
        ((hX 2).pow 2).mul ((hX 0).pow 2)
      have h3 : MvPolynomial.IsHomogeneous ((MvPolynomial.X 3 : MvPolynomial (Fin 4) K) ^ 4) 4 :=
        (hX 3).pow 4
      have hxyzw : MvPolynomial.IsHomogeneous
          (4 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 : MvPolynomial (Fin 4) K) 4 := by
        have h4c : MvPolynomial.IsHomogeneous (4 : MvPolynomial (Fin 4) K) 0 := by
          change MvPolynomial.IsHomogeneous (MvPolynomial.C (4 : K)) 0
          exact MvPolynomial.isHomogeneous_C _ _
        have := (((h4c.mul (hX 0)).mul (hX 1)).mul (hX 2)).mul (hX 3)
        simpa using this
      exact (((h01.add h12).add h20).add h3).sub hxyzw
    simpa using hc0.mul h4
  have hfs_hom := sos4_homog_deg4_reduce fs (MvPolynomial.C c * c4Poly K) hhom4 heq
  have hc4_coeff : ∀ e : Fin 4 →₀ ℕ,
      (MvPolynomial.C c * c4Poly K).coeff e =
        c * ((if e = Finsupp.single 0 2 + Finsupp.single 1 2 then 1 else 0) +
             (if e = Finsupp.single 1 2 + Finsupp.single 2 2 then 1 else 0) +
             (if e = Finsupp.single 2 2 + Finsupp.single 0 2 then 1 else 0) +
             (if e = Finsupp.single 3 4 then 1 else 0) -
             (if e = Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1 then 4 else 0)) := by
    intro e
    rw [MvPolynomial.coeff_C_mul]
    congr 1
    unfold c4Poly
    have hm1 : (MvPolynomial.X 0 : MvPolynomial (Fin 4) K) ^ 2 * MvPolynomial.X 1 ^ 2 =
        MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 2) 1 := by
      simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul]
    have hm2 : (MvPolynomial.X 1 : MvPolynomial (Fin 4) K) ^ 2 * MvPolynomial.X 2 ^ 2 =
        MvPolynomial.monomial (Finsupp.single 1 2 + Finsupp.single 2 2) 1 := by
      simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul]
    have hm3 : (MvPolynomial.X 2 : MvPolynomial (Fin 4) K) ^ 2 * MvPolynomial.X 0 ^ 2 =
        MvPolynomial.monomial (Finsupp.single 2 2 + Finsupp.single 0 2) 1 := by
      simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul]
    have hm4 : (MvPolynomial.X 3 : MvPolynomial (Fin 4) K) ^ 4 =
        MvPolynomial.monomial (Finsupp.single 3 4) 1 := by
      simp [MvPolynomial.X_pow_eq_monomial]
    have hm5 : (4 : MvPolynomial (Fin 4) K) * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1) 4 := by
      have h4m : (4 : MvPolynomial (Fin 4) K) = MvPolynomial.monomial 0 4 := by
        rw [MvPolynomial.monomial_zero', map_ofNat]
      rw [h4m, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X]
      simp only [MvPolynomial.monomial_mul, zero_add, mul_one]
    rw [hm1, hm2, hm3, hm4, hm5]
    simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, eq_comm]
  have hkill_pure : ∀ i : Fin 4, i ≠ 3 → ∀ f ∈ fs, f.coeff (Finsupp.single i 2) = 0 := by
    intro i hi
    have hcoeff0 : (sos4 fs).coeff (Finsupp.single i 4) = 0 := by
      rw [heq, hc4_coeff]
      have hne_of : ∀ (e2 : Fin 4 →₀ ℕ), (Finsupp.single i 4 : Fin 4 →₀ ℕ) i ≠ e2 i →
          Finsupp.single i 4 ≠ e2 := fun e2 h he => h (congrArg (fun f : Fin 4 →₀ ℕ => f i) he)
      fin_cases i
      · have h1 : Finsupp.single (0 : Fin 4) 4 ≠ Finsupp.single 0 2 + Finsupp.single 1 2 := hne_of _ (by simp)
        have h2 : Finsupp.single (0 : Fin 4) 4 ≠ Finsupp.single 1 2 + Finsupp.single 2 2 := hne_of _ (by simp)
        have h3 : Finsupp.single (0 : Fin 4) 4 ≠ Finsupp.single 2 2 + Finsupp.single 0 2 := hne_of _ (by simp)
        have h4 : Finsupp.single (0 : Fin 4) 4 ≠ Finsupp.single 3 4 := hne_of _ (by simp)
        have h5 : Finsupp.single (0 : Fin 4) 4 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1 := hne_of _ (by simp)
        simp [h1, h2, h3, h4, h5]
      · have h1 : Finsupp.single (1 : Fin 4) 4 ≠ Finsupp.single 0 2 + Finsupp.single 1 2 := hne_of _ (by simp)
        have h2 : Finsupp.single (1 : Fin 4) 4 ≠ Finsupp.single 1 2 + Finsupp.single 2 2 := hne_of _ (by simp)
        have h3 : Finsupp.single (1 : Fin 4) 4 ≠ Finsupp.single 2 2 + Finsupp.single 0 2 := hne_of _ (by simp)
        have h4 : Finsupp.single (1 : Fin 4) 4 ≠ Finsupp.single 3 4 := hne_of _ (by simp)
        have h5 : Finsupp.single (1 : Fin 4) 4 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1 := hne_of _ (by simp)
        simp [h1, h2, h3, h4, h5]
      · have h1 : Finsupp.single (2 : Fin 4) 4 ≠ Finsupp.single 0 2 + Finsupp.single 1 2 := hne_of _ (by simp)
        have h2 : Finsupp.single (2 : Fin 4) 4 ≠ Finsupp.single 1 2 + Finsupp.single 2 2 := hne_of _ (by simp)
        have h3 : Finsupp.single (2 : Fin 4) 4 ≠ Finsupp.single 2 2 + Finsupp.single 0 2 := hne_of _ (by simp)
        have h4 : Finsupp.single (2 : Fin 4) 4 ≠ Finsupp.single 3 4 := hne_of _ (by simp)
        have h5 : Finsupp.single (2 : Fin 4) 4 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1 := hne_of _ (by simp)
        simp [h1, h2, h3, h4, h5]
      · exact False.elim (hi rfl)
    rw [sos4_pure4_coeff fs hfs_hom i] at hcoeff0
    exact list_sum_sq_eq_zero fs (fun f => f.coeff (Finsupp.single i 2)) hcoeff0
  have hkill_iw : ∀ i : Fin 4, i ≠ 3 → ∀ f ∈ fs, f.coeff (Finsupp.single i 1 + Finsupp.single 3 1) = 0 := by
    intro i hi
    have hcoeff0 : (sos4 fs).coeff (Finsupp.single i 2 + Finsupp.single 3 2) = 0 := by
      rw [heq, hc4_coeff]
      have hne_of3 : ∀ (e2 : Fin 4 →₀ ℕ),
          (Finsupp.single i 2 + Finsupp.single 3 2 : Fin 4 →₀ ℕ) 3 ≠ e2 3 →
          Finsupp.single i 2 + Finsupp.single 3 2 ≠ e2 := fun e2 h he =>
        h (congrArg (fun f : Fin 4 →₀ ℕ => f 3) he)
      fin_cases i
      · have h1 : Finsupp.single (0 : Fin 4) 2 + Finsupp.single 3 2 ≠ Finsupp.single 0 2 + Finsupp.single 1 2 :=
          hne_of3 _ (by simp)
        have h2 : Finsupp.single (0 : Fin 4) 2 + Finsupp.single 3 2 ≠ Finsupp.single 1 2 + Finsupp.single 2 2 :=
          hne_of3 _ (by simp)
        have h3 : Finsupp.single (0 : Fin 4) 2 + Finsupp.single 3 2 ≠ Finsupp.single 2 2 + Finsupp.single 0 2 :=
          hne_of3 _ (by simp)
        have h4 : Finsupp.single (0 : Fin 4) 2 + Finsupp.single 3 2 ≠ Finsupp.single 3 4 :=
          hne_of3 _ (by simp)
        have h5 : Finsupp.single (0 : Fin 4) 2 + Finsupp.single 3 2 ≠
            Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1 :=
          hne_of3 _ (by simp)
        simp [h1, h2, h3, h4, h5]
      · have h1 : Finsupp.single (1 : Fin 4) 2 + Finsupp.single 3 2 ≠ Finsupp.single 0 2 + Finsupp.single 1 2 :=
          hne_of3 _ (by simp)
        have h2 : Finsupp.single (1 : Fin 4) 2 + Finsupp.single 3 2 ≠ Finsupp.single 1 2 + Finsupp.single 2 2 :=
          hne_of3 _ (by simp)
        have h3 : Finsupp.single (1 : Fin 4) 2 + Finsupp.single 3 2 ≠ Finsupp.single 2 2 + Finsupp.single 0 2 :=
          hne_of3 _ (by simp)
        have h4 : Finsupp.single (1 : Fin 4) 2 + Finsupp.single 3 2 ≠ Finsupp.single 3 4 :=
          hne_of3 _ (by simp)
        have h5 : Finsupp.single (1 : Fin 4) 2 + Finsupp.single 3 2 ≠
            Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1 :=
          hne_of3 _ (by simp)
        simp [h1, h2, h3, h4, h5]
      · have h1 : Finsupp.single (2 : Fin 4) 2 + Finsupp.single 3 2 ≠ Finsupp.single 0 2 + Finsupp.single 1 2 :=
          hne_of3 _ (by simp)
        have h2 : Finsupp.single (2 : Fin 4) 2 + Finsupp.single 3 2 ≠ Finsupp.single 1 2 + Finsupp.single 2 2 :=
          hne_of3 _ (by simp)
        have h3 : Finsupp.single (2 : Fin 4) 2 + Finsupp.single 3 2 ≠ Finsupp.single 2 2 + Finsupp.single 0 2 :=
          hne_of3 _ (by simp)
        have h4 : Finsupp.single (2 : Fin 4) 2 + Finsupp.single 3 2 ≠ Finsupp.single 3 4 :=
          hne_of3 _ (by simp)
        have h5 : Finsupp.single (2 : Fin 4) 2 + Finsupp.single 3 2 ≠
            Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1 :=
          hne_of3 _ (by simp)
        simp [h1, h2, h3, h4, h5]
      · exact False.elim (hi rfl)
    rw [sos4_iw_coeff fs hfs_hom i hi (hkill_pure i hi)] at hcoeff0
    exact list_sum_sq_eq_zero fs (fun f => f.coeff (Finsupp.single i 1 + Finsupp.single 3 1)) hcoeff0
  let e1111 : Fin 4 →₀ ℕ :=
    Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1
  have hlhs0 : (sos4 fs).coeff e1111 = 0 := sos4_xyzw_coeff_zero fs hfs_hom hkill_iw
  have hrhs_ne : (MvPolynomial.C c * c4Poly K).coeff e1111 = -(4 * c) := by
    rw [hc4_coeff]
    have h01 : e1111 ≠ Finsupp.single 0 2 + Finsupp.single 1 2 := fun h => by
      have := congrArg (fun e : Fin 4 →₀ ℕ => e 3) h; simp [e1111] at this
    have h12 : e1111 ≠ Finsupp.single 1 2 + Finsupp.single 2 2 := fun h => by
      have := congrArg (fun e : Fin 4 →₀ ℕ => e 3) h; simp [e1111] at this
    have h20 : e1111 ≠ Finsupp.single 2 2 + Finsupp.single 0 2 := fun h => by
      have := congrArg (fun e : Fin 4 →₀ ℕ => e 3) h; simp [e1111] at this
    have h34 : e1111 ≠ Finsupp.single 3 4 := fun h => by
      have := congrArg (fun e : Fin 4 →₀ ℕ => e 0) h; simp [e1111] at this
    simp only [if_neg h01, if_neg h12, if_neg h20, if_neg h34, e1111, ↓reduceIte]
    ring
  rw [heq, hrhs_ne] at hlhs0
  linarith

private lemma sos4_eval_zero_imp_mem_eval_zero
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (gs : List (MvPolynomial (Fin 4) K)) (x : Fin 4 → K)
    (heval : MvPolynomial.eval x (sos4 gs) = 0) :
    ∀ g ∈ gs, MvPolynomial.eval x g = 0 := by
  have hsum : (gs.map fun g => (MvPolynomial.eval x g) ^ 2).sum = 0 := by
    rw [← heval, map_sos4 (MvPolynomial.eval x), List.map_map]
    rfl
  exact list_sum_sq_eq_zero gs (fun g => MvPolynomial.eval x g) hsum

private lemma sos4_factor_X {K : Type*} [CommRing K] (k : Fin 4)
    (gs : List (MvPolynomial (Fin 4) K))
    (hgs : ∀ g ∈ gs, ∃ q, g = MvPolynomial.X k * q) :
    ∃ qs : List (MvPolynomial (Fin 4) K), sos4 gs = (MvPolynomial.X k) ^ 2 * sos4 qs := by
  induction gs with
  | nil => exact ⟨[], by simp [sos4_nil]⟩
  | cons g rest ih =>
    obtain ⟨q, hq⟩ := hgs g (by simp)
    obtain ⟨qs, hqs⟩ := ih fun r hr => hgs r (List.mem_cons_of_mem _ hr)
    refine ⟨q :: qs, ?_⟩
    rw [sos4_cons, sos4_cons, hq, hqs]
    ring

/-- **H-Rank1Hess Refuted Unconditionally Over Every Linearly Ordered Field `K`:**
For EVERY scalar `c > 0` and EVERY nonzero linear form `ℓ = ∑_i a_i X_i` (`∃ i, a_i ≠ 0`),
`C c * ℓ^2 * C_4` is NOT a sum of squares in `K[x, y, z, w]`. -/
theorem rank1_quad_mul_c4_not_sos
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {c : K} (hc : 0 < c)
    (a : Fin 4 → K) (ha : ∃ i : Fin 4, a i ≠ 0)
    (fs : List (MvPolynomial (Fin 4) K)) :
    let ell : MvPolynomial (Fin 4) K := ∑ i : Fin 4, MvPolynomial.C (a i) * MvPolynomial.X i
    sos4 fs ≠ MvPolynomial.C c * ell ^ 2 * c4Poly K := by
  intro ell heq
  obtain ⟨k, hk⟩ := ha
  let subTail : MvPolynomial (Fin 4) K :=
    ∑ j ∈ Finset.univ.erase k, MvPolynomial.C (a j) * MvPolynomial.X j
  let phiVar : Fin 4 → MvPolynomial (Fin 4) K := fun j =>
    if j = k then MvPolynomial.C (a k)⁻¹ * (MvPolynomial.X k - subTail) else MvPolynomial.X j
  let psiVar : Fin 4 → MvPolynomial (Fin 4) K := fun j =>
    if j = k then ell else MvPolynomial.X j
  let phi : MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 4) K := (MvPolynomial.aeval phiVar).toRingHom
  let psi : MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 4) K := (MvPolynomial.aeval psiVar).toRingHom
  have hphi_ell : phi ell = MvPolynomial.X k := by
    have hsplit : ell = MvPolynomial.C (a k) * MvPolynomial.X k + subTail := by
      dsimp only [ell, subTail]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    rw [hsplit, map_add, map_mul]
    have hC : phi (MvPolynomial.C (a k)) = MvPolynomial.C (a k) := by simp [phi]
    have htail : phi subTail = subTail := by
      dsimp only [subTail]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      simp [phi, phiVar, hjk]
    rw [hC, htail]
    simp only [phi, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, phiVar, ↓reduceIte]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hk, map_one, one_mul, sub_add_cancel]
  have hpsi_phi : ∀ p : MvPolynomial (Fin 4) K, psi (phi p) = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => simp [phi, psi]
    | add p q ihp ihq => rw [map_add, map_add, ihp, ihq]
    | mul_X p j ih =>
      rw [map_mul, map_mul, ih]
      congr 1
      by_cases hjk : j = k
      · subst j
        have htail_psi : psi subTail = subTail := by
          dsimp only [subTail]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hik : i ≠ k := (Finset.mem_erase.mp hi).1
          simp [psi, psiVar, hik]
        have hsplit : ell = MvPolynomial.C (a k) * MvPolynomial.X k + subTail := by
          dsimp only [ell, subTail]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        simp only [phi, psi, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
          phiVar, ↓reduceIte, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          psiVar]
        rw [show (MvPolynomial.aeval psiVar) subTail = subTail from htail_psi, hsplit,
          add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hk, map_one, one_mul]
      · simp [phi, psi, phiVar, psiVar, hjk]
  have hphi_eq : sos4 (fs.map phi) = (MvPolynomial.X k) ^ 2 * (MvPolynomial.C c * phi (c4Poly K)) := by
    have h := congrArg phi heq
    have hphiC : phi (MvPolynomial.C c) = MvPolynomial.C c := by simp [phi]
    rw [map_sos4, map_mul, map_mul, map_pow, hphiC, hphi_ell] at h
    change sos4 (fs.map phi) = _ at h
    rw [h]
    ring
  have hvan_xk : ∀ g ∈ fs.map phi, ∀ x : Fin 4 → K, x k = 0 → MvPolynomial.eval x g = 0 := by
    intro g hg x hxk
    have hev : MvPolynomial.eval x (sos4 (fs.map phi)) = 0 := by
      rw [hphi_eq, map_mul, map_pow, MvPolynomial.eval_X, hxk, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact sos4_eval_zero_imp_mem_eval_zero (fs.map phi) x hev g hg
  have hdvd_Xk : ∀ g : MvPolynomial (Fin 4) K,
      (∀ x : Fin 4 → K, x k = 0 → MvPolynomial.eval x g = 0) →
      ∃ q : MvPolynomial (Fin 4) K, g = MvPolynomial.X k * q := by
    intro g hvg
    let killVar : Fin 4 → MvPolynomial (Fin 4) K := fun j => if j = k then 0 else MvPolynomial.X j
    let killK : MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 4) K :=
      (MvPolynomial.aeval killVar).toRingHom
    have hkill_eval : ∀ (p : MvPolynomial (Fin 4) K) (x : Fin 4 → K),
        MvPolynomial.eval x (killK p) = MvPolynomial.eval (fun j => if j = k then 0 else x j) p := by
      intro p x
      induction p using MvPolynomial.induction_on with
      | C r => simp [killK]
      | add p1 p2 ih1 ih2 => rw [map_add, map_add, map_add, ih1, ih2]
      | mul_X p1 j ih =>
        rw [map_mul, map_mul, map_mul, ih]
        by_cases hjk : j = k
        · subst hjk; simp [killK, killVar]
        · simp [killK, killVar, hjk]
    have hkill_zero : killK g = 0 :=
      mvPoly_eq_zero_of_eval_zero (killK g) fun x => by
        rw [hkill_eval g x]
        exact hvg _ (by simp)
    have hsub_dvd : ∀ p : MvPolynomial (Fin 4) K, ∃ q, p - killK p = MvPolynomial.X k * q := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C r => exact ⟨0, by simp [killK]⟩
      | add p1 p2 ih1 ih2 =>
        obtain ⟨q1, hq1⟩ := ih1
        obtain ⟨q2, hq2⟩ := ih2
        refine ⟨q1 + q2, ?_⟩
        rw [map_add, mul_add, ← hq1, ← hq2]; ring
      | mul_X p1 j ih =>
        obtain ⟨q1, hq1⟩ := ih
        by_cases hjk : j = k
        · subst hjk
          refine ⟨p1, ?_⟩
          simp [killK, killVar, mul_comm]
        · refine ⟨q1 * MvPolynomial.X j, ?_⟩
          have hkj : killK (MvPolynomial.X j) = MvPolynomial.X j := by simp [killK, killVar, hjk]
          rw [map_mul, hkj, show p1 * MvPolynomial.X j - killK p1 * MvPolynomial.X j =
            (p1 - killK p1) * MvPolynomial.X j by ring, hq1, mul_assoc]
    obtain ⟨q, hq⟩ := hsub_dvd g
    rw [hkill_zero, sub_zero] at hq
    exact ⟨q, hq⟩
  obtain ⟨qs, hqs⟩ := sos4_factor_X k (fs.map phi) fun g hg => hdvd_Xk g (hvan_xk g hg)
  rw [hqs] at hphi_eq
  have hXk2_ne : ((MvPolynomial.X k : MvPolynomial (Fin 4) K) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (MvPolynomial.X_ne_zero k)
  have hphi_c4 : sos4 qs = MvPolynomial.C c * phi (c4Poly K) := mul_left_cancel₀ hXk2_ne hphi_eq
  have hc4_sos : sos4 (qs.map psi) = MvPolynomial.C c * c4Poly K := by
    have h := congrArg psi hphi_c4
    have hpsiC : psi (MvPolynomial.C c) = MvPolynomial.C c := by simp [psi]
    rw [map_sos4, map_mul, hpsiC, hpsi_phi] at h
    exact h
  exact c4_scalar_not_sos hc (qs.map psi) hc4_sos

/-! ## Section 4: End-to-End Five-Point Product `P_5` Lowest-Homogeneous SOS Reductions -/

/-- Translation ring endomorphism `X_j ↦ X_j + C (a j)` on `K[x, y, z, w]`. -/
noncomputable def shiftHom4 {K : Type*} [CommRing K] (a : Fin 4 → K) :
    MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 4) K :=
  (MvPolynomial.aeval fun j => MvPolynomial.X j + MvPolynomial.C (a j)).toRingHom

/-- The `i`-th shifted Choi quartic `C_4(z - a_i)` in `K[x, y, z, w]`. -/
noncomputable def c4ShiftedPoly (K : Type*) [CommRing K] (i : Fin 5) : MvPolynomial (Fin 4) K :=
  (MvPolynomial.aeval fun j =>
    MvPolynomial.X j - MvPolynomial.C (fatPoint (R := K) i j)).toRingHom (c4Poly K)

/-- the five-point product `P_5(x, y, z, w) = ∏_{i < 5} C_4(z - a_i)` in `K[x, y, z, w]`. -/
noncomputable def p5Poly (K : Type*) [CommRing K] : MvPolynomial (Fin 4) K :=
  ∏ i : Fin 5, c4ShiftedPoly K i

private noncomputable def radHom4 {K : Type*} [CommRing K] (x : Fin 4 → K) :
    MvPolynomial (Fin 4) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C fun i => Polynomial.C (x i) * Polynomial.X

private lemma radHom4_coeff {K : Type*} [CommRing K]
    (x : Fin 4 → K) (p : MvPolynomial (Fin 4) K) (d : ℕ) :
    (radHom4 x p).coeff d = MvPolynomial.eval x (MvPolynomial.homogeneousComponent d p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    have hrad_m : radHom4 x (MvPolynomial.monomial e r) =
        Polynomial.C (r * (x 0 ^ e 0 * x 1 ^ e 1 * x 2 ^ e 2 * x 3 ^ e 3)) *
          Polynomial.X ^ (e 0 + e 1 + e 2 + e 3) := by
      have h1 : radHom4 x (MvPolynomial.monomial e r) =
          Polynomial.C r * ∏ i : Fin 4, (Polynomial.C (x i) * Polynomial.X) ^ e i := by
        change MvPolynomial.eval₂ Polynomial.C
          (fun i => Polynomial.C (x i) * Polynomial.X) (MvPolynomial.monomial e r) = _
        rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype]
        intro i; simp
      rw [h1, Fin.prod_univ_four]
      simp only [mul_pow, map_mul, map_pow]
      rw [pow_add, pow_add, pow_add]
      ring
    have hsum_e : Finsupp.degree e = e 0 + e 1 + e 2 + e 3 := finsupp_degree_fin4 e
    rw [hrad_m, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      homogeneousComponent_monomial_eq, hsum_e]
    by_cases h : e 0 + e 1 + e 2 + e 3 = d
    · rw [if_pos h.symm, if_pos h, mul_one,
        MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_four]
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero, map_zero]
  | add p q ihp ihq =>
    rw [map_add, Polynomial.coeff_add, map_add, map_add, ihp, ihq]

private lemma uni_sum_sq_low_coeff {K : Type*} [CommRing K]
    (ls : List (Polynomial K)) (d : ℕ) (h : ∀ q ∈ ls, ∀ k < d, q.coeff k = 0) :
    ((ls.map fun q => q ^ 2).sum).coeff (2 * d) = (ls.map fun q => (q.coeff d) ^ 2).sum ∧
    (∀ k < 2 * d, ((ls.map fun q => q ^ 2).sum).coeff k = 0) := by
  induction ls with
  | nil => simp
  | cons q rest ih =>
    have hq := h q (by simp)
    have hr := ih fun r hm => h r (List.mem_cons_of_mem _ hm)
    have hq2_eq : (q ^ 2).coeff (2 * d) = (q.coeff d) ^ 2 := by
      rw [sq, Polynomial.coeff_mul, Finset.sum_eq_single (d, d)]
      · ring
      · intro ab hab hne
        rcases ab with ⟨u, v⟩
        rw [Finset.mem_antidiagonal] at hab
        by_cases hu : u < d
        · rw [hq u hu, zero_mul]
        · have hne' : u ≠ d ∨ v ≠ d := by
            by_contra hc; push Not at hc; exact hne (Prod.ext hc.1 hc.2)
          have hv : v < d := by omega
          rw [hq v hv, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))
    have hq2_lt : ∀ k < 2 * d, (q ^ 2).coeff k = 0 := by
      intro k hk
      rw [sq, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      rcases ab with ⟨u, v⟩
      rw [Finset.mem_antidiagonal] at hab
      by_cases hu : u < d
      · rw [hq u hu, zero_mul]
      · have hv : v < d := by omega
        rw [hq v hv, mul_zero]
    exact ⟨by simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, hq2_eq, hr.1],
      fun k hk => by simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, hq2_lt k hk, hr.2 k hk, add_zero]⟩

private lemma sos4_lowest_homog
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (fs : List (MvPolynomial (Fin 4) K)) (g : MvPolynomial (Fin 4) K)
    (heq : sos4 fs = g) (d : ℕ)
    (hlow : ∀ k < 2 * d, MvPolynomial.homogeneousComponent k g = 0) :
    (∀ f ∈ fs, ∀ k < d, MvPolynomial.homogeneousComponent k f = 0) ∧
    sos4 (fs.map (MvPolynomial.homogeneousComponent d)) = MvPolynomial.homogeneousComponent (2 * d) g := by
  have hkill : ∀ m ≤ d, ∀ f ∈ fs, ∀ k < m, MvPolynomial.homogeneousComponent k f = 0 := by
    intro m
    induction m with
    | zero => intro _ f _ k hk; omega
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hkm : ∀ f ∈ fs, MvPolynomial.homogeneousComponent m f = 0 := by
        have hev0 : ∀ (x : Fin 4 → K), ∀ f ∈ fs,
            MvPolynomial.eval x (MvPolynomial.homogeneousComponent m f) = 0 := by
          intro x
          have hrad_sos : ((fs.map (radHom4 x)).map fun q => q ^ 2).sum = radHom4 x g := by
            have h := congrArg (radHom4 x) heq
            rwa [map_sos4] at h
          have hlow_rad : ∀ q ∈ fs.map (radHom4 x), ∀ k < m, q.coeff k = 0 := by
            intro q hq k hk
            rcases List.mem_map.mp hq with ⟨f, hf, rfl⟩
            rw [radHom4_coeff, hprev f hf k hk, map_zero]
          have hc := (uni_sum_sq_low_coeff (fs.map (radHom4 x)) m hlow_rad).1
          rw [hrad_sos, radHom4_coeff, hlow (2 * m) (by omega), map_zero] at hc
          have hzero := list_sum_sq_eq_zero (fs.map (radHom4 x)) (fun q => q.coeff m) hc.symm
          intro f hf
          rw [← radHom4_coeff]
          exact hzero (radHom4 x f) (List.mem_map_of_mem hf)
        intro f hf
        exact mvPoly_eq_zero_of_eval_zero _ fun x => hev0 x f hf
      intro f hf k hk
      by_cases hkm_eq : k = m
      · rw [hkm_eq]; exact hkm f hf
      · exact hprev f hf k (by omega)
  have hvan := hkill d le_rfl
  refine ⟨hvan, ?_⟩
  apply sub_eq_zero.mp
  apply mvPoly_eq_zero_of_eval_zero
  intro x
  rw [map_sub]
  apply sub_eq_zero.mpr
  have hrad_sos : ((fs.map (radHom4 x)).map fun q => q ^ 2).sum = radHom4 x g := by
    have h := congrArg (radHom4 x) heq
    rwa [map_sos4] at h
  have hlow_rad : ∀ q ∈ fs.map (radHom4 x), ∀ k < d, q.coeff k = 0 := by
    intro q hq k hk
    rcases List.mem_map.mp hq with ⟨f, hf, rfl⟩
    rw [radHom4_coeff, hvan f hf k hk, map_zero]
  have hc := (uni_sum_sq_low_coeff (fs.map (radHom4 x)) d hlow_rad).1
  rw [hrad_sos, radHom4_coeff] at hc
  rw [map_sos4, List.map_map, List.map_map]
  have hmap_eq :
      List.map (((fun q => q ^ 2) ∘ MvPolynomial.eval x) ∘ MvPolynomial.homogeneousComponent d) fs =
      List.map (fun q => (q.coeff d) ^ 2) (fs.map (radHom4 x)) := by
    rw [List.map_map]
    refine List.map_congr_left fun f _ => ?_
    simp only [Function.comp_apply, radHom4_coeff]
  rw [hmap_eq, ← hc]

private lemma sos4_lowest_homog_odd_zero
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (fs : List (MvPolynomial (Fin 4) K)) (g : MvPolynomial (Fin 4) K)
    (heq : sos4 fs = g) (d : ℕ)
    (hlow : ∀ k < 2 * d + 1, MvPolynomial.homogeneousComponent k g = 0) :
    MvPolynomial.homogeneousComponent (2 * d + 1) g = 0 := by
  have hvan_d : ∀ f ∈ fs, ∀ k < d + 1, MvPolynomial.homogeneousComponent k f = 0 := by
    have h1 := (sos4_lowest_homog fs g heq d fun k hk => hlow k (by omega)).1
    have h2 := (sos4_lowest_homog fs g heq d fun k hk => hlow k (by omega)).2
    rw [hlow (2 * d) (by omega)] at h2
    have hd_zero : ∀ f ∈ fs, MvPolynomial.homogeneousComponent d f = 0 := by
      intro f hf
      apply mvPoly_eq_zero_of_eval_zero
      intro x
      have hev : MvPolynomial.eval x (sos4 (fs.map (MvPolynomial.homogeneousComponent d))) = 0 := by
        rw [h2, map_zero]
      exact sos4_eval_zero_imp_mem_eval_zero _ x hev _ (List.mem_map_of_mem hf)
    intro f hf k hk
    by_cases hkd : k = d
    · rw [hkd]; exact hd_zero f hf
    · exact h1 f hf k (by omega)
  apply mvPoly_eq_zero_of_eval_zero
  intro x
  rw [← radHom4_coeff]
  have hrad_sos : ((fs.map (radHom4 x)).map fun q => q ^ 2).sum = radHom4 x g := by
    have h := congrArg (radHom4 x) heq
    rwa [map_sos4] at h
  have hlow_rad : ∀ q ∈ fs.map (radHom4 x), ∀ k < d + 1, q.coeff k = 0 := by
    intro q hq k hk
    rcases List.mem_map.mp hq with ⟨f, hf, rfl⟩
    rw [radHom4_coeff, hvan_d f hf k hk, map_zero]
  rw [← hrad_sos]
  exact (uni_sum_sq_low_coeff (fs.map (radHom4 x)) (d + 1) hlow_rad).2 (2 * d + 1) (by omega)

private lemma homogeneousComponent_mul_of_low
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : MvPolynomial (Fin 4) K) (a b : ℕ)
    (hp : ∀ k < a, MvPolynomial.homogeneousComponent k p = 0)
    (hq : ∀ k < b, MvPolynomial.homogeneousComponent k q = 0) :
    (∀ k < a + b, MvPolynomial.homogeneousComponent k (p * q) = 0) ∧
    MvPolynomial.homogeneousComponent (a + b) (p * q) =
      MvPolynomial.homogeneousComponent a p * MvPolynomial.homogeneousComponent b q := by
  constructor
  · intro k hk
    apply mvPoly_eq_zero_of_eval_zero
    intro x
    rw [← radHom4_coeff, map_mul, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv => ?_
    rcases uv with ⟨u, v⟩
    rw [Finset.mem_antidiagonal] at huv
    by_cases hu : u < a
    · rw [radHom4_coeff x p u, hp u hu, map_zero, zero_mul]
    · have hv : v < b := by omega
      rw [radHom4_coeff x q v, hq v hv, map_zero, mul_zero]
  · apply sub_eq_zero.mp
    apply mvPoly_eq_zero_of_eval_zero
    intro x
    rw [map_sub, ← radHom4_coeff, map_mul, Polynomial.coeff_mul,
      Finset.sum_eq_single (a, b)]
    · rw [radHom4_coeff x p a, radHom4_coeff x q b, map_mul, sub_self]
    · intro uv huv hne
      rcases uv with ⟨u, v⟩
      rw [Finset.mem_antidiagonal] at huv
      by_cases hu : u < a
      · rw [radHom4_coeff x p u, hp u hu, map_zero, zero_mul]
      · have hne' : u ≠ a ∨ v ≠ b := by
          by_contra hc; push Not at hc; exact hne (Prod.ext hc.1 hc.2)
        have hv : v < b := by omega
        rw [radHom4_coeff x q v, hq v hv, map_zero, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))

private lemma homogeneousComponent_mul_of_hi
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : MvPolynomial (Fin 4) K) (a b : ℕ)
    (hp : ∀ k > a, MvPolynomial.homogeneousComponent k p = 0)
    (hq : ∀ k > b, MvPolynomial.homogeneousComponent k q = 0) :
    (∀ k > a + b, MvPolynomial.homogeneousComponent k (p * q) = 0) ∧
    MvPolynomial.homogeneousComponent (a + b) (p * q) =
      MvPolynomial.homogeneousComponent a p * MvPolynomial.homogeneousComponent b q := by
  constructor
  · intro k hk
    apply mvPoly_eq_zero_of_eval_zero
    intro x
    rw [← radHom4_coeff, map_mul, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv => ?_
    rcases uv with ⟨u, v⟩
    rw [Finset.mem_antidiagonal] at huv
    by_cases hu : u > a
    · rw [radHom4_coeff x p u, hp u hu, map_zero, zero_mul]
    · have hv : v > b := by omega
      rw [radHom4_coeff x q v, hq v hv, map_zero, mul_zero]
  · apply sub_eq_zero.mp
    apply mvPoly_eq_zero_of_eval_zero
    intro x
    rw [map_sub, ← radHom4_coeff, map_mul, Polynomial.coeff_mul,
      Finset.sum_eq_single (a, b)]
    · rw [radHom4_coeff x p a, radHom4_coeff x q b, map_mul, sub_self]
    · intro uv huv hne
      rcases uv with ⟨u, v⟩
      rw [Finset.mem_antidiagonal] at huv
      by_cases hu : u > a
      · rw [radHom4_coeff x p u, hp u hu, map_zero, zero_mul]
      · have hne' : u ≠ a ∨ v ≠ b := by
          by_contra hc; push Not at hc; exact hne (Prod.ext hc.1 hc.2)
        have hv : v > b := by omega
        rw [radHom4_coeff x q v, hq v hv, map_zero, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))

private lemma homogeneousComponent_zero_eq_C_eval_zero {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin 4) K) :
    MvPolynomial.homogeneousComponent 0 p = MvPolynomial.C (MvPolynomial.eval 0 p) := by
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C]
  have hdeg0 : Finsupp.degree e = 0 ↔ e = 0 := by
    rw [finsupp_degree_fin4]
    constructor
    · intro h; ext j; fin_cases j <;> simp <;> omega
    · intro h; subst h; simp
  by_cases he : e = 0
  · subst he
    rw [if_pos (hdeg0.mpr rfl), if_pos rfl]
    symm
    induction p using MvPolynomial.induction_on' with
    | monomial e' r =>
      rw [MvPolynomial.eval_monomial, MvPolynomial.coeff_monomial]
      by_cases he' : e' = 0
      · subst he'; simp
      · rw [if_neg he']
        have hne : e' 0 ≠ 0 ∨ e' 1 ≠ 0 ∨ e' 2 ≠ 0 ∨ e' 3 ≠ 0 := by
          by_contra hall; push Not at hall; apply he'; ext j; fin_cases j <;> simp [hall]
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
        rcases hne with h0 | h1 | h2 | h3
        · simp [zero_pow h0]
        · simp [zero_pow h1]
        · simp [zero_pow h2]
        · simp [zero_pow h3]
    | add p1 p2 ih1 ih2 => rw [map_add, MvPolynomial.coeff_add, ih1, ih2]
  · rw [if_neg (mt hdeg0.mp he), if_neg (Ne.symm he)]

private lemma homog_component_self {K : Type*} [CommRing K]
    {p : MvPolynomial (Fin 4) K} {d : ℕ} (hp : MvPolynomial.IsHomogeneous p d) :
    MvPolynomial.homogeneousComponent d p = p := by
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases h : p.coeff e = 0
  · simp [h]
  · rw [if_pos ((finsupp_degree_eq_weight_one e).trans (hp h))]

private lemma shiftHom4_eval {K : Type*} [CommRing K]
    (a x : Fin 4 → K) (p : MvPolynomial (Fin 4) K) :
    MvPolynomial.eval x (shiftHom4 a p) = MvPolynomial.eval (fun j => x j + a j) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [shiftHom4]
  | add p1 p2 ih1 ih2 => rw [map_add, map_add, map_add, ih1, ih2]
  | mul_X p1 j ih =>
    rw [map_mul, map_mul, map_mul, ih]
    simp [shiftHom4]

private lemma eval_c4Poly {K : Type*} [CommRing K] (x : Fin 4 → K) :
    MvPolynomial.eval x (c4Poly K) = c4Eval (x 0) (x 1) (x 2) (x 3) := by
  simp [c4Poly, c4Eval]

private lemma eval_c4ShiftedPoly {K : Type*} [CommRing K] (i : Fin 5) (x : Fin 4 → K) :
    MvPolynomial.eval x (c4ShiftedPoly K i) =
      c4Eval (x 0 - fatPoint i 0) (x 1 - fatPoint i 1)
        (x 2 - fatPoint i 2) (x 3 - fatPoint i 3) := by
  have hev : ∀ p : MvPolynomial (Fin 4) K,
      MvPolynomial.eval x
        ((MvPolynomial.aeval fun j =>
          MvPolynomial.X j - MvPolynomial.C (fatPoint (R := K) i j)).toRingHom p) =
      MvPolynomial.eval (fun j => x j - fatPoint i j) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => simp
    | add p1 p2 ih1 ih2 => rw [map_add, map_add, map_add, ih1, ih2]
    | mul_X p1 j ih =>
      rw [map_mul, map_mul, map_mul, ih]
      simp
  rw [c4ShiftedPoly, hev, eval_c4Poly]

private lemma shiftHom4_c4ShiftedPoly_self
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (i : Fin 5) :
    shiftHom4 (fatPoint i) (c4ShiftedPoly K i) = c4Poly K := by
  apply sub_eq_zero.mp
  apply mvPoly_eq_zero_of_eval_zero
  intro x
  rw [map_sub, shiftHom4_eval, eval_c4ShiftedPoly, eval_c4Poly]
  simp only [add_sub_cancel_right, sub_self]

private lemma c4Poly_isHomogeneous4 (K : Type*) [CommRing K] :
    MvPolynomial.IsHomogeneous (c4Poly K) 4 := by
  have hX : ∀ i : Fin 4, MvPolynomial.IsHomogeneous (MvPolynomial.X i : MvPolynomial (Fin 4) K) 1 :=
    MvPolynomial.isHomogeneous_X K
  unfold c4Poly
  have h01 : MvPolynomial.IsHomogeneous ((MvPolynomial.X 0 : MvPolynomial (Fin 4) K) ^ 2 * MvPolynomial.X 1 ^ 2) 4 :=
    ((hX 0).pow 2).mul ((hX 1).pow 2)
  have h12 : MvPolynomial.IsHomogeneous ((MvPolynomial.X 1 : MvPolynomial (Fin 4) K) ^ 2 * MvPolynomial.X 2 ^ 2) 4 :=
    ((hX 1).pow 2).mul ((hX 2).pow 2)
  have h20 : MvPolynomial.IsHomogeneous ((MvPolynomial.X 2 : MvPolynomial (Fin 4) K) ^ 2 * MvPolynomial.X 0 ^ 2) 4 :=
    ((hX 2).pow 2).mul ((hX 0).pow 2)
  have h3 : MvPolynomial.IsHomogeneous ((MvPolynomial.X 3 : MvPolynomial (Fin 4) K) ^ 4) 4 :=
    (hX 3).pow 4
  have hxyzw : MvPolynomial.IsHomogeneous
      (4 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 : MvPolynomial (Fin 4) K) 4 := by
    have h4c : MvPolynomial.IsHomogeneous (4 : MvPolynomial (Fin 4) K) 0 := by
      change MvPolynomial.IsHomogeneous (MvPolynomial.C (4 : K)) 0
      exact MvPolynomial.isHomogeneous_C _ _
    simpa using (((h4c.mul (hX 0)).mul (hX 1)).mul (hX 2)).mul (hX 3)
  exact (((h01.add h12).add h20).add h3).sub hxyzw

private lemma c4Poly_homog_ne {K : Type*} [CommRing K] (k : ℕ) (hk : k ≠ 4) :
    MvPolynomial.homogeneousComponent k (c4Poly K) = 0 := by
  apply MvPolynomial.homogeneousComponent_eq_zero'
  intro e he hdeg
  have h4 : Finsupp.degree e = 4 :=
    (finsupp_degree_eq_weight_one e).trans (c4Poly_isHomogeneous4 K (MvPolynomial.mem_support_iff.mp he))
  exact hk (hdeg.symm.trans h4)

private lemma c4Poly_homog_4 {K : Type*} [CommRing K] :
    MvPolynomial.homogeneousComponent 4 (c4Poly K) = c4Poly K :=
  homog_component_self (c4Poly_isHomogeneous4 K)

private lemma c4Poly_ne_zero {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    c4Poly K ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval ![1, 1, 1, 2]) h0
  rw [eval_c4Poly, map_zero] at hev
  simp only [c4Eval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hev
  norm_num at hev

private lemma fatPoint_cast_int {K : Type*} [CommRing K] (i : Fin 5) (j : Fin 4) :
    ((fatPoint (R := ℤ) i j : ℤ) : K) = fatPoint (R := K) i j := by
  fin_cases i <;> fin_cases j <;> simp [fatPoint] <;> norm_num

private lemma p5_shift_factor
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (i : Fin 5) :
    ∃ Q : MvPolynomial (Fin 4) K,
      shiftHom4 (fatPoint i) (p5Poly K) = c4Poly K * Q ∧
      0 < MvPolynomial.eval 0 Q := by
  refine ⟨∏ j ∈ Finset.univ.erase i, shiftHom4 (fatPoint i) (c4ShiftedPoly K j), ?_, ?_⟩
  · unfold p5Poly
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), shiftHom4_c4ShiftedPoly_self]
  · rw [map_prod]
    refine Finset.prod_pos fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [shiftHom4_eval, eval_c4ShiftedPoly]
    simp only [Pi.zero_apply, zero_add]
    have hpos_int : (0 : ℤ) < c4Eval
        (fatPoint (R := ℤ) i 0 - fatPoint j 0)
        (fatPoint (R := ℤ) i 1 - fatPoint j 1)
        (fatPoint (R := ℤ) i 2 - fatPoint j 2)
        (fatPoint (R := ℤ) i 3 - fatPoint j 3) :=
      fatPoint_pairwise_c4_strictly_pos i j hij
    have hcast :
        ((c4Eval
          (fatPoint (R := ℤ) i 0 - fatPoint j 0)
          (fatPoint (R := ℤ) i 1 - fatPoint j 1)
          (fatPoint (R := ℤ) i 2 - fatPoint j 2)
          (fatPoint (R := ℤ) i 3 - fatPoint j 3) : ℤ) : K) =
        c4Eval
          (fatPoint (R := K) i 0 - fatPoint j 0)
          (fatPoint (R := K) i 1 - fatPoint j 1)
          (fatPoint (R := K) i 2 - fatPoint j 2)
          (fatPoint (R := K) i 3 - fatPoint j 3) := by
      simp only [c4Eval, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        fatPoint_cast_int]
    rw [← hcast]
    exact_mod_cast hpos_int

/-- **End-to-End Fat-Point Vanishing & Local Quadratic-Jet SOS Derivation for `P_5`:**
Directly from ANY SOS identity `sos4 fs = h * p5Poly K` over ANY linearly ordered
field `K`, shifting to each of the five bad points `a_i` (`i = 0..4`) yields:
1. `h(a_i) = 0` (`homogeneousComponent 0 (shiftHom4 a_i h) = 0`),
2. `∇h(a_i) = 0` (`homogeneousComponent 1 (shiftHom4 a_i h) = 0`), and
3. a positive scalar `c_i > 0` (`∏_{j ≠ i} C_4(a_i - a_j)`) and an explicit finite
   SOS witness `gs` satisfying
   `sos4 gs = C c_i * homogeneousComponent 2 (shiftHom4 a_i h) * c4Poly K`. -/
theorem p5_sos_multiplier_fat_point_jets
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h : MvPolynomial (Fin 4) K) (fs : List (MvPolynomial (Fin 4) K))
    (heq : sos4 fs = h * p5Poly K) (i : Fin 5) :
    let hi := shiftHom4 (fatPoint i) h
    MvPolynomial.homogeneousComponent 0 hi = 0 ∧
    MvPolynomial.homogeneousComponent 1 hi = 0 ∧
    ∃ (c_i : K) (gs : List (MvPolynomial (Fin 4) K)),
      0 < c_i ∧ sos4 gs = MvPolynomial.C c_i * MvPolynomial.homogeneousComponent 2 hi * c4Poly K := by
  intro hi
  obtain ⟨Qi, hQi_eq, hQi_pos⟩ := p5_shift_factor (K := K) i
  set ci : K := MvPolynomial.eval 0 Qi
  have hshift_eq : sos4 (fs.map (shiftHom4 (fatPoint i))) = (hi * Qi) * c4Poly K := by
    have hs := congrArg (shiftHom4 (fatPoint i)) heq
    rw [map_sos4, map_mul, hQi_eq] at hs
    change sos4 (fs.map (shiftHom4 (fatPoint i))) = _ at hs
    rw [hs]
    ring
  have hc4_low : ∀ k < 4, MvPolynomial.homogeneousComponent k (c4Poly K) = 0 := fun k hk =>
    c4Poly_homog_ne k (by omega)
  have hprod0 := homogeneousComponent_mul_of_low (hi * Qi) (c4Poly K) 0 4
    (fun k hk => by omega) hc4_low
  have hprod0_4 :
      MvPolynomial.homogeneousComponent 4 ((hi * Qi) * c4Poly K) =
        MvPolynomial.C (MvPolynomial.eval 0 hi * ci) * c4Poly K := by
    have h4 := hprod0.2
    change MvPolynomial.homogeneousComponent 4 ((hi * Qi) * c4Poly K) =
      MvPolynomial.homogeneousComponent 0 (hi * Qi) * MvPolynomial.homogeneousComponent 4 (c4Poly K) at h4
    rw [h4, homogeneousComponent_zero_eq_C_eval_zero, map_mul, c4Poly_homog_4]
  have hsos2 := (sos4_lowest_homog _ _ hshift_eq 2 (by simpa using hprod0.1)).2
  rw [hprod0_4] at hsos2
  have hhi0_val : MvPolynomial.eval 0 hi = 0 := by
    rcases lt_trichotomy (MvPolynomial.eval 0 hi) 0 with hlt | heq0 | hgt
    · exfalso
      have hev := congrArg (MvPolynomial.eval ![1, 1, 1, 2]) hsos2
      have hnn : 0 ≤ MvPolynomial.eval ![1, 1, 1, 2]
          (sos4 ((fs.map (shiftHom4 (fatPoint i))).map (MvPolynomial.homogeneousComponent 2))) := by
        rw [map_sos4, List.map_map]
        exact list_sum_sq_nonneg _ _
      rw [map_mul, MvPolynomial.eval_C, eval_c4Poly] at hev
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hev
      have hc4_11 : c4Eval (1 : K) 1 1 2 = 11 := by norm_num [c4Eval]
      rw [hc4_11] at hev
      have hneg : MvPolynomial.eval 0 hi * ci * 11 < 0 := by nlinarith
      linarith
    · exact heq0
    · exfalso
      exact c4_scalar_not_sos (mul_pos hgt hQi_pos) _ hsos2
  have hhi0 : MvPolynomial.homogeneousComponent 0 hi = 0 := by
    rw [homogeneousComponent_zero_eq_C_eval_zero, hhi0_val, map_zero]
  have hhiQi_low1 := homogeneousComponent_mul_of_low hi Qi 1 0
    (fun k hk => by
      have hk0 : k = 0 := by omega
      rw [hk0]; exact hhi0)
    (fun k hk => by omega)
  have hprod1 := homogeneousComponent_mul_of_low (hi * Qi) (c4Poly K) 1 4
    (by simpa using hhiQi_low1.1) hc4_low
  have hdeg5_zero : MvPolynomial.homogeneousComponent 5 ((hi * Qi) * c4Poly K) = 0 :=
    sos4_lowest_homog_odd_zero _ _ hshift_eq 2 (by simpa using hprod1.1)
  have hhi1 : MvPolynomial.homogeneousComponent 1 hi = 0 := by
    have h5 := hprod1.2
    change MvPolynomial.homogeneousComponent 5 ((hi * Qi) * c4Poly K) =
      MvPolynomial.homogeneousComponent 1 (hi * Qi) * MvPolynomial.homogeneousComponent 4 (c4Poly K) at h5
    have h1' := hhiQi_low1.2
    change MvPolynomial.homogeneousComponent 1 (hi * Qi) =
      MvPolynomial.homogeneousComponent 1 hi * MvPolynomial.homogeneousComponent 0 Qi at h1'
    rw [h5, h1', homogeneousComponent_zero_eq_C_eval_zero, c4Poly_homog_4] at hdeg5_zero
    have hprod_ne : MvPolynomial.C ci * c4Poly K ≠ 0 :=
      mul_ne_zero (MvPolynomial.C_ne_zero.mpr (ne_of_gt hQi_pos)) c4Poly_ne_zero
    have hrearr : MvPolynomial.homogeneousComponent 1 hi * (MvPolynomial.C ci * c4Poly K) = 0 := by
      rw [← hdeg5_zero]; ring
    exact (mul_eq_zero.mp hrearr).resolve_right hprod_ne
  have hhiQi_low2 := homogeneousComponent_mul_of_low hi Qi 2 0
    (fun k hk => by
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · exact hhi0
      · exact hhi1)
    (fun k hk => by omega)
  have hprod2 := homogeneousComponent_mul_of_low (hi * Qi) (c4Poly K) 2 4
    (by simpa using hhiQi_low2.1) hc4_low
  have hsos3 := (sos4_lowest_homog _ _ hshift_eq 3 (by simpa using hprod2.1)).2
  have h6 := hprod2.2
  change MvPolynomial.homogeneousComponent 6 ((hi * Qi) * c4Poly K) =
    MvPolynomial.homogeneousComponent 2 (hi * Qi) * MvPolynomial.homogeneousComponent 4 (c4Poly K) at h6
  have h2' := hhiQi_low2.2
  change MvPolynomial.homogeneousComponent 2 (hi * Qi) =
    MvPolynomial.homogeneousComponent 2 hi * MvPolynomial.homogeneousComponent 0 Qi at h2'
  change sos4 _ = MvPolynomial.homogeneousComponent 6 ((hi * Qi) * c4Poly K) at hsos3
  rw [h6, h2', homogeneousComponent_zero_eq_C_eval_zero, c4Poly_homog_4] at hsos3
  refine ⟨hhi0, hhi1, ci, (fs.map (shiftHom4 (fatPoint i))).map (MvPolynomial.homogeneousComponent 3),
    hQi_pos, ?_⟩
  rw [hsos3]; ring

private lemma sos4_top_homog_odd_zero
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (fs : List (MvPolynomial (Fin 4) K)) (g : MvPolynomial (Fin 4) K)
    (heq : sos4 fs = g) (d : ℕ)
    (hhi : ∀ k > 2 * d + 1, MvPolynomial.homogeneousComponent k g = 0) :
    MvPolynomial.homogeneousComponent (2 * d + 1) g = 0 := by
  apply mvPoly_eq_zero_of_eval_zero
  intro x
  rw [← radHom4_coeff]
  have hrad_sos : ((fs.map (radHom4 x)).map fun q => q ^ 2).sum = radHom4 x g := by
    have h := congrArg (radHom4 x) heq
    rwa [map_sos4] at h
  have hrad_g_hi : ∀ k > 2 * d + 1, (radHom4 x g).coeff k = 0 := fun k hk => by
    rw [radHom4_coeff, hhi k hk, map_zero]
  have hdesc : ∀ N : ℕ, (∀ q ∈ fs.map (radHom4 x), ∀ k > N, q.coeff k = 0) →
      ∀ q ∈ fs.map (radHom4 x), ∀ k > d, q.coeff k = 0 := by
    intro N
    induction N with
    | zero => intro h q hq k hk; exact h q hq k (by omega)
    | succ m ih =>
      intro h
      by_cases hm : m + 1 ≤ d
      · intro q hq k hk; exact h q hq k (by omega)
      · have hc : ((fs.map (radHom4 x)).map fun q => (q.coeff (m + 1)) ^ 2).sum = 0 := by
          rw [← uni_sum_sq_top_coeff (fs.map (radHom4 x)) (m + 1) h, hrad_sos]
          exact hrad_g_hi (2 * (m + 1)) (by omega)
        have hkm1 := list_sum_sq_eq_zero (fs.map (radHom4 x)) (fun q => q.coeff (m + 1)) hc
        exact ih fun q hq k hk => by
          by_cases hkeq : k = m + 1
          · rw [hkeq]; exact hkm1 q hq
          · exact h q hq k (by omega)
  let maxDeg : List (Polynomial K) → ℕ := fun ls => ls.foldr (fun q acc => max q.natDegree acc) 0
  have hmaxDeg : ∀ ls : List (Polynomial K), ∀ q ∈ ls, ∀ k > maxDeg ls, q.coeff k = 0 := by
    intro ls; induction ls with
    | nil => intro q hq; cases hq
    | cons r rest ih =>
      intro q hq k hk
      simp only [maxDeg, List.foldr_cons] at hk
      rcases List.mem_cons.mp hq with rfl | hrm
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hk)
      · exact ih q hrm k (lt_of_le_of_lt (le_max_right _ _) hk)
  have hfs_d := hdesc (maxDeg (fs.map (radHom4 x))) (hmaxDeg (fs.map (radHom4 x)))
  rw [← hrad_sos]
  have hsum_hi : ∀ ls : List (Polynomial K), (∀ q ∈ ls, ∀ k > d, q.coeff k = 0) →
      ((ls.map fun q => q ^ 2).sum).coeff (2 * d + 1) = 0 := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons q rest ih =>
      have hq := hls q (by simp)
      have hq2 : (q ^ 2).coeff (2 * d + 1) = 0 := by
        rw [sq, Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun uv huv => ?_
        rcases uv with ⟨u, v⟩
        rw [Finset.mem_antidiagonal] at huv
        by_cases hu : u > d
        · rw [hq u hu, zero_mul]
        · have hv : v > d := by omega
          rw [hq v hv, mul_zero]
      simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, hq2, zero_add]
      exact ih fun r hr => hls r (List.mem_cons_of_mem _ hr)
  exact hsum_hi (fs.map (radHom4 x)) hfs_d

private lemma c4ShiftedPoly_top_homog
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (i : Fin 5) :
    (∀ k > 4, MvPolynomial.homogeneousComponent k (c4ShiftedPoly K i) = 0) ∧
    MvPolynomial.homogeneousComponent 4 (c4ShiftedPoly K i) = c4Poly K := by
  have hvar : ∀ j : Fin 4,
      (∀ k > 1, MvPolynomial.homogeneousComponent k
        (MvPolynomial.X j - MvPolynomial.C (fatPoint (R := K) i j)) = 0) ∧
      MvPolynomial.homogeneousComponent 1
        (MvPolynomial.X j - MvPolynomial.C (fatPoint (R := K) i j)) = MvPolynomial.X j := by
    intro j
    have hX1 : MvPolynomial.IsHomogeneous (MvPolynomial.X j : MvPolynomial (Fin 4) K) 1 :=
      MvPolynomial.isHomogeneous_X K j
    have hC0 : MvPolynomial.IsHomogeneous (MvPolynomial.C (fatPoint (R := K) i j) : MvPolynomial (Fin 4) K) 0 :=
      MvPolynomial.isHomogeneous_C _ _
    constructor
    · intro k hk
      rw [map_sub]
      have h1 : MvPolynomial.homogeneousComponent k (MvPolynomial.X j : MvPolynomial (Fin 4) K) = 0 := by
        apply MvPolynomial.homogeneousComponent_eq_zero'; intro e he hdeg
        have := (finsupp_degree_eq_weight_one e).trans (hX1 (MvPolynomial.mem_support_iff.mp he))
        omega
      have h2 : MvPolynomial.homogeneousComponent k (MvPolynomial.C (fatPoint (R := K) i j) : MvPolynomial (Fin 4) K) = 0 := by
        apply MvPolynomial.homogeneousComponent_eq_zero'; intro e he hdeg
        have := (finsupp_degree_eq_weight_one e).trans (hC0 (MvPolynomial.mem_support_iff.mp he))
        omega
      rw [h1, h2, sub_zero]
    · rw [map_sub, homog_component_self hX1]
      have h2 : MvPolynomial.homogeneousComponent 1 (MvPolynomial.C (fatPoint (R := K) i j) : MvPolynomial (Fin 4) K) = 0 := by
        apply MvPolynomial.homogeneousComponent_eq_zero'; intro e he hdeg
        have := (finsupp_degree_eq_weight_one e).trans (hC0 (MvPolynomial.mem_support_iff.mp he))
        omega
      rw [h2, sub_zero]
  set y0 : MvPolynomial (Fin 4) K := MvPolynomial.X 0 - MvPolynomial.C (fatPoint i 0)
  set y1 : MvPolynomial (Fin 4) K := MvPolynomial.X 1 - MvPolynomial.C (fatPoint i 1)
  set y2 : MvPolynomial (Fin 4) K := MvPolynomial.X 2 - MvPolynomial.C (fatPoint i 2)
  set y3 : MvPolynomial (Fin 4) K := MvPolynomial.X 3 - MvPolynomial.C (fatPoint i 3)
  have hdef : c4ShiftedPoly K i =
      y0 ^ 2 * y1 ^ 2 + y1 ^ 2 * y2 ^ 2 + y2 ^ 2 * y0 ^ 2 + y3 ^ 4 - 4 * y0 * y1 * y2 * y3 := by
    simp [c4ShiftedPoly, c4Poly, y0, y1, y2, y3]
  have hsq : ∀ (p : MvPolynomial (Fin 4) K) (t : MvPolynomial (Fin 4) K),
      (∀ k > 1, MvPolynomial.homogeneousComponent k p = 0) →
      MvPolynomial.homogeneousComponent 1 p = t →
      (∀ k > 2, MvPolynomial.homogeneousComponent k (p ^ 2) = 0) ∧
      MvPolynomial.homogeneousComponent 2 (p ^ 2) = t ^ 2 := fun p t hp1 hpt => by
    rw [sq, sq]
    have h := homogeneousComponent_mul_of_hi p p 1 1 hp1 hp1
    exact ⟨h.1, by rw [h.2, hpt]⟩
  have hy0_2 := hsq y0 (MvPolynomial.X 0) (hvar 0).1 (hvar 0).2
  have hy1_2 := hsq y1 (MvPolynomial.X 1) (hvar 1).1 (hvar 1).2
  have hy2_2 := hsq y2 (MvPolynomial.X 2) (hvar 2).1 (hvar 2).2
  have hy3_2 := hsq y3 (MvPolynomial.X 3) (hvar 3).1 (hvar 3).2
  have ht01 := homogeneousComponent_mul_of_hi (y0 ^ 2) (y1 ^ 2) 2 2 hy0_2.1 hy1_2.1
  have ht12 := homogeneousComponent_mul_of_hi (y1 ^ 2) (y2 ^ 2) 2 2 hy1_2.1 hy2_2.1
  have ht20 := homogeneousComponent_mul_of_hi (y2 ^ 2) (y0 ^ 2) 2 2 hy2_2.1 hy0_2.1
  have ht34 := homogeneousComponent_mul_of_hi (y3 ^ 2) (y3 ^ 2) 2 2 hy3_2.1 hy3_2.1
  have hy01 := homogeneousComponent_mul_of_hi y0 y1 1 1 (hvar 0).1 (hvar 1).1
  have hy23 := homogeneousComponent_mul_of_hi y2 y3 1 1 (hvar 2).1 (hvar 3).1
  have hy0123 := homogeneousComponent_mul_of_hi (y0 * y1) (y2 * y3) 2 2 hy01.1 hy23.1
  have h4eq : 4 * y0 * y1 * y2 * y3 = MvPolynomial.C (4 : K) * ((y0 * y1) * (y2 * y3)) := by
    simp only [map_ofNat]; ring
  have hC4 : ∀ k > 0, MvPolynomial.homogeneousComponent k (MvPolynomial.C (4 : K) : MvPolynomial (Fin 4) K) = 0 := by
    intro k hk
    apply MvPolynomial.homogeneousComponent_eq_zero'; intro e he hdeg
    have := (finsupp_degree_eq_weight_one e).trans
      ((MvPolynomial.isHomogeneous_C (Fin 4) (4 : K)) (MvPolynomial.mem_support_iff.mp he))
    omega
  have ht4 := homogeneousComponent_mul_of_hi (MvPolynomial.C (4 : K)) ((y0 * y1) * (y2 * y3)) 0 4 hC4 hy0123.1
  have hy3_pow4 : y3 ^ 4 = y3 ^ 2 * y3 ^ 2 := by ring
  constructor
  · intro k hk
    rw [hdef, hy3_pow4, h4eq, map_sub, map_add, map_add, map_add,
      ht01.1 k hk, ht12.1 k hk, ht20.1 k hk, ht34.1 k hk, ht4.1 k hk]
    ring
  · have e01 : MvPolynomial.homogeneousComponent 4 (y0 ^ 2 * y1 ^ 2) =
        MvPolynomial.homogeneousComponent 2 (y0 ^ 2) * MvPolynomial.homogeneousComponent 2 (y1 ^ 2) := ht01.2
    have e12 : MvPolynomial.homogeneousComponent 4 (y1 ^ 2 * y2 ^ 2) =
        MvPolynomial.homogeneousComponent 2 (y1 ^ 2) * MvPolynomial.homogeneousComponent 2 (y2 ^ 2) := ht12.2
    have e20 : MvPolynomial.homogeneousComponent 4 (y2 ^ 2 * y0 ^ 2) =
        MvPolynomial.homogeneousComponent 2 (y2 ^ 2) * MvPolynomial.homogeneousComponent 2 (y0 ^ 2) := ht20.2
    have e34 : MvPolynomial.homogeneousComponent 4 (y3 ^ 2 * y3 ^ 2) =
        MvPolynomial.homogeneousComponent 2 (y3 ^ 2) * MvPolynomial.homogeneousComponent 2 (y3 ^ 2) := ht34.2
    have e4 : MvPolynomial.homogeneousComponent 4 (MvPolynomial.C (4 : K) * (y0 * y1 * (y2 * y3))) =
        MvPolynomial.homogeneousComponent 0 (MvPolynomial.C (4 : K)) *
          MvPolynomial.homogeneousComponent 4 (y0 * y1 * (y2 * y3)) := ht4.2
    have e0123 : MvPolynomial.homogeneousComponent 4 (y0 * y1 * (y2 * y3)) =
        MvPolynomial.homogeneousComponent 2 (y0 * y1) * MvPolynomial.homogeneousComponent 2 (y2 * y3) := hy0123.2
    have e01' : MvPolynomial.homogeneousComponent 2 (y0 * y1) =
        MvPolynomial.homogeneousComponent 1 y0 * MvPolynomial.homogeneousComponent 1 y1 := hy01.2
    have e23' : MvPolynomial.homogeneousComponent 2 (y2 * y3) =
        MvPolynomial.homogeneousComponent 1 y2 * MvPolynomial.homogeneousComponent 1 y3 := hy23.2
    rw [hdef, hy3_pow4, h4eq, map_sub, map_add, map_add, map_add,
      e01, e12, e20, e34, e4, homog_component_self (MvPolynomial.isHomogeneous_C (Fin 4) (4 : K)),
      e0123, e01', e23',
      hy0_2.2, hy1_2.2, hy2_2.2, hy3_2.2, (hvar 0).2, (hvar 1).2, (hvar 2).2, (hvar 3).2]
    unfold c4Poly
    simp only [map_ofNat]
    ring

private lemma p5Poly_top_homog
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (∀ k > 20, MvPolynomial.homogeneousComponent k (p5Poly K) = 0) ∧
    MvPolynomial.homogeneousComponent 20 (p5Poly K) = (c4Poly K) ^ 5 := by
  have hp5 : p5Poly K =
      c4ShiftedPoly K 0 * (c4ShiftedPoly K 1 * (c4ShiftedPoly K 2 * (c4ShiftedPoly K 3 * c4ShiftedPoly K 4))) := by
    unfold p5Poly
    rw [Fin.prod_univ_five]
    ring
  have h0 := c4ShiftedPoly_top_homog (K := K) 0
  have h1 := c4ShiftedPoly_top_homog (K := K) 1
  have h2 := c4ShiftedPoly_top_homog (K := K) 2
  have h3 := c4ShiftedPoly_top_homog (K := K) 3
  have h4 := c4ShiftedPoly_top_homog (K := K) 4
  have h34 := homogeneousComponent_mul_of_hi _ _ 4 4 h3.1 h4.1
  have h234 := homogeneousComponent_mul_of_hi _ _ 4 8 h2.1 h34.1
  have h1234 := homogeneousComponent_mul_of_hi _ _ 4 12 h1.1 h234.1
  have h01234 := homogeneousComponent_mul_of_hi _ _ 4 16 h0.1 h1234.1
  rw [hp5]
  refine ⟨h01234.1, ?_⟩
  have e20 : MvPolynomial.homogeneousComponent 20 _ = _ := h01234.2
  have e16 : MvPolynomial.homogeneousComponent 16 _ = _ := h1234.2
  have e12 : MvPolynomial.homogeneousComponent 12 _ = _ := h234.2
  have e8 : MvPolynomial.homogeneousComponent 8 _ = _ := h34.2
  rw [e20, e16, e12, e8, h0.2, h1.2, h2.2, h3.2, h4.2]
  ring

private lemma homog1_eq_sum_X {K : Type*} [CommRing K] (p : MvPolynomial (Fin 4) K) :
    MvPolynomial.homogeneousComponent 1 p =
      ∑ j : Fin 4, MvPolynomial.C (p.coeff (Finsupp.single j 1)) * MvPolynomial.X j := by
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  have hterm : ∀ j : Fin 4,
      (MvPolynomial.C (p.coeff (Finsupp.single j 1)) * MvPolynomial.X j).coeff e =
        if e = Finsupp.single j 1 then p.coeff (Finsupp.single j 1) else 0 := by
    intro j
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    by_cases he : e = Finsupp.single j 1
    · rw [if_pos he.symm, if_pos he, mul_one]
    · rw [if_neg (Ne.symm he), if_neg he, mul_zero]
  simp_rw [hterm]
  by_cases h1 : Finsupp.degree e = 1
  · rw [if_pos h1]
    rw [finsupp_degree_fin4] at h1
    have hex : ∃ j : Fin 4, e = Finsupp.single j 1 := by
      have hcases : (e 0 = 1 ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 0) ∨
          (e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 0 ∧ e 3 = 0) ∨
          (e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 1 ∧ e 3 = 0) ∨
          (e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 1) := by omega
      rcases hcases with ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩
      · exact ⟨0, by ext j; fin_cases j <;> simp [c0, c1, c2, c3]⟩
      · exact ⟨1, by ext j; fin_cases j <;> simp [c0, c1, c2, c3]⟩
      · exact ⟨2, by ext j; fin_cases j <;> simp [c0, c1, c2, c3]⟩
      · exact ⟨3, by ext j; fin_cases j <;> simp [c0, c1, c2, c3]⟩
    obtain ⟨j0, rfl⟩ := hex
    rw [Finset.sum_eq_single j0]
    · simp
    · intro j _ hne
      rw [if_neg]
      intro hsingle
      exact hne ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp hsingle).symm
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j0))
  · rw [if_neg h1]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    intro he
    apply h1
    rw [he, finsupp_degree_fin4]
    fin_cases j <;> simp

private noncomputable def deg2GramMatrix {K : Type*} [Field K] (h : MvPolynomial (Fin 4) K) :
    Matrix (Fin 5) (Fin 5) K :=
  let c0 := h.coeff 0
  let l0 := h.coeff (Finsupp.single 0 1) / 2
  let l1 := h.coeff (Finsupp.single 1 1) / 2
  let l2 := h.coeff (Finsupp.single 2 1) / 2
  let l3 := h.coeff (Finsupp.single 3 1) / 2
  let q00 := h.coeff (Finsupp.single 0 2)
  let q11 := h.coeff (Finsupp.single 1 2)
  let q22 := h.coeff (Finsupp.single 2 2)
  let q33 := h.coeff (Finsupp.single 3 2)
  let q01 := h.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) / 2
  let q02 := h.coeff (Finsupp.single 0 1 + Finsupp.single 2 1) / 2
  let q03 := h.coeff (Finsupp.single 0 1 + Finsupp.single 3 1) / 2
  let q12 := h.coeff (Finsupp.single 1 1 + Finsupp.single 2 1) / 2
  let q13 := h.coeff (Finsupp.single 1 1 + Finsupp.single 3 1) / 2
  let q23 := h.coeff (Finsupp.single 2 1 + Finsupp.single 3 1) / 2
  ![![c0,  l0,  l1,  l2,  l3],
    ![l0, q00, q01, q02, q03],
    ![l1, q01, q11, q12, q13],
    ![l2, q02, q12, q22, q23],
    ![l3, q03, q13, q23, q33]]

private lemma fin4_finsupp_eq_iff (e1 e2 : Fin 4 →₀ ℕ) :
    e1 = e2 ↔ e1 0 = e2 0 ∧ e1 1 = e2 1 ∧ e1 2 = e2 2 ∧ e1 3 = e2 3 := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩
    ext j
    fin_cases j <;> assumption

private lemma homog2_eval_eq {K : Type*} [CommRing K]
    (h : MvPolynomial (Fin 4) K) (v : Fin 4 → K) :
    MvPolynomial.eval v (MvPolynomial.homogeneousComponent 2 h) =
      h.coeff (Finsupp.single 0 2) * v 0 ^ 2 +
      h.coeff (Finsupp.single 1 2) * v 1 ^ 2 +
      h.coeff (Finsupp.single 2 2) * v 2 ^ 2 +
      h.coeff (Finsupp.single 3 2) * v 3 ^ 2 +
      h.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * (v 0 * v 1) +
      h.coeff (Finsupp.single 0 1 + Finsupp.single 2 1) * (v 0 * v 2) +
      h.coeff (Finsupp.single 0 1 + Finsupp.single 3 1) * (v 0 * v 3) +
      h.coeff (Finsupp.single 1 1 + Finsupp.single 2 1) * (v 1 * v 2) +
      h.coeff (Finsupp.single 1 1 + Finsupp.single 3 1) * (v 1 * v 3) +
      h.coeff (Finsupp.single 2 1 + Finsupp.single 3 1) * (v 2 * v 3) := by
  induction h using MvPolynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, MvPolynomial.coeff_add, ihp, ihq]
    ring
  | monomial e r =>
    rw [homogeneousComponent_monomial_eq]
    by_cases h2 : Finsupp.degree e = 2
    · rw [if_pos h2, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
      rw [finsupp_degree_fin4] at h2
      have hcases :
          (e 0 = 2 ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 0) ∨
          (e 0 = 0 ∧ e 1 = 2 ∧ e 2 = 0 ∧ e 3 = 0) ∨
          (e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 2 ∧ e 3 = 0) ∨
          (e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 2) ∨
          (e 0 = 1 ∧ e 1 = 1 ∧ e 2 = 0 ∧ e 3 = 0) ∨
          (e 0 = 1 ∧ e 1 = 0 ∧ e 2 = 1 ∧ e 3 = 0) ∨
          (e 0 = 1 ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 = 1) ∨
          (e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 1 ∧ e 3 = 0) ∨
          (e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 0 ∧ e 3 = 1) ∨
          (e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 1 ∧ e 3 = 1) := by
        have h0 : e 0 = 0 ∨ e 0 = 1 ∨ e 0 = 2 := by omega
        have h1 : e 1 = 0 ∨ e 1 = 1 ∨ e 1 = 2 := by omega
        have h2' : e 2 = 0 ∨ e 2 = 1 ∨ e 2 = 2 := by omega
        rcases h0 with c0 | c0 | c0
        · rcases h1 with c1 | c1 | c1
          · rcases h2' with c2 | c2 | c2
            · right; right; right; left; exact ⟨c0, c1, c2, by omega⟩
            · right; right; right; right; right; right; right; right; right; exact ⟨c0, c1, c2, by omega⟩
            · right; right; left; exact ⟨c0, c1, c2, by omega⟩
          · rcases h2' with c2 | c2 | c2
            · right; right; right; right; right; right; right; right; left; exact ⟨c0, c1, c2, by omega⟩
            · right; right; right; right; right; right; right; left; exact ⟨c0, c1, c2, by omega⟩
            · omega
          · right; left; exact ⟨c0, c1, by omega, by omega⟩
        · rcases h1 with c1 | c1 | c1
          · rcases h2' with c2 | c2 | c2
            · right; right; right; right; right; right; left; exact ⟨c0, c1, c2, by omega⟩
            · right; right; right; right; right; left; exact ⟨c0, c1, c2, by omega⟩
            · omega
          · right; right; right; right; left; exact ⟨c0, c1, by omega, by omega⟩
          · omega
        · left; exact ⟨c0, by omega, by omega, by omega⟩
      rcases hcases with ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ |
          ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ |
          ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ <;>
        (simp only [MvPolynomial.coeff_monomial, fin4_finsupp_eq_iff, Finsupp.add_apply,
          Finsupp.single_apply, c0, c1, c2, c3]; simp)
    · rw [if_neg h2, map_zero]
      have hne : ∀ e' : Fin 4 →₀ ℕ, Finsupp.degree e' = 2 → e ≠ e' := fun e' hd he => h2 (he ▸ hd)
      have d0 : Finsupp.degree (Finsupp.single (0 : Fin 4) 2) = 2 := by simp
      have d1 : Finsupp.degree (Finsupp.single (1 : Fin 4) 2) = 2 := by simp
      have d2 : Finsupp.degree (Finsupp.single (2 : Fin 4) 2) = 2 := by simp
      have d3 : Finsupp.degree (Finsupp.single (3 : Fin 4) 2) = 2 := by simp
      have d01 : Finsupp.degree (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1) = 2 := by simp [finsupp_degree_fin4]
      have d02 : Finsupp.degree (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1) = 2 := by simp [finsupp_degree_fin4]
      have d03 : Finsupp.degree (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 3 1) = 2 := by simp [finsupp_degree_fin4]
      have d12 : Finsupp.degree (Finsupp.single (1 : Fin 4) 1 + Finsupp.single 2 1) = 2 := by simp [finsupp_degree_fin4]
      have d13 : Finsupp.degree (Finsupp.single (1 : Fin 4) 1 + Finsupp.single 3 1) = 2 := by simp [finsupp_degree_fin4]
      have d23 : Finsupp.degree (Finsupp.single (2 : Fin 4) 1 + Finsupp.single 3 1) = 2 := by simp [finsupp_degree_fin4]
      simp only [MvPolynomial.coeff_monomial,
        if_neg (hne _ d0), if_neg (hne _ d1), if_neg (hne _ d2), if_neg (hne _ d3),
        if_neg (hne _ d01), if_neg (hne _ d02), if_neg (hne _ d03),
        if_neg (hne _ d12), if_neg (hne _ d13), if_neg (hne _ d23)]
      ring

private lemma deg2_eval_eq_quadForm
    {K : Type*} [Field K] [CharZero K]
    (h : MvPolynomial (Fin 4) K)
    (hdeg2 : ∀ e : Fin 4 →₀ ℕ, Finsupp.degree e > 2 → h.coeff e = 0) :
    (∀ r s : Fin 5, deg2GramMatrix h s r = deg2GramMatrix h r s) ∧
    ∀ v : Fin 4 → K,
      MvPolynomial.eval v h =
        ∑ r : Fin 5, ∑ s : Fin 5,
          (Fin.cons (1 : K) v : Fin 5 → K) r * deg2GramMatrix h r s *
            (Fin.cons (1 : K) v : Fin 5 → K) s := by
  have hsym : ∀ r s : Fin 5, deg2GramMatrix h s r = deg2GramMatrix h r s := by
    intro r s
    fin_cases r <;> fin_cases s <;> rfl
  refine ⟨hsym, fun v => ?_⟩
  have hsum_deg : h =
      MvPolynomial.homogeneousComponent 0 h +
      MvPolynomial.homogeneousComponent 1 h +
      MvPolynomial.homogeneousComponent 2 h := by
    ext e
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add,
      MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent,
      MvPolynomial.coeff_homogeneousComponent]
    by_cases h0 : Finsupp.degree e = 0
    · simp [h0]
    · by_cases h1 : Finsupp.degree e = 1
      · simp [h1]
      · by_cases h2 : Finsupp.degree e = 2
        · simp [h2]
        · have hgt : Finsupp.degree e > 2 := by omega
          simp [h0, h1, h2, hdeg2 e hgt]
  have hh0 : MvPolynomial.homogeneousComponent 0 h = MvPolynomial.C (h.coeff 0) := by
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C]
    have hdeg0 : Finsupp.degree e = 0 ↔ e = 0 := by
      rw [finsupp_degree_fin4]
      exact ⟨fun h => by ext j; fin_cases j <;> simp <;> omega, fun h => by subst h; simp⟩
    by_cases he : e = 0
    · subst he; simp [hdeg0.mpr rfl]
    · simp [mt hdeg0.mp he, Ne.symm he]
  have hlhs : MvPolynomial.eval v h =
      h.coeff 0 +
      (∑ j : Fin 4, h.coeff (Finsupp.single j 1) * v j) +
      (h.coeff (Finsupp.single 0 2) * v 0 ^ 2 +
       h.coeff (Finsupp.single 1 2) * v 1 ^ 2 +
       h.coeff (Finsupp.single 2 2) * v 2 ^ 2 +
       h.coeff (Finsupp.single 3 2) * v 3 ^ 2 +
       h.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * (v 0 * v 1) +
       h.coeff (Finsupp.single 0 1 + Finsupp.single 2 1) * (v 0 * v 2) +
       h.coeff (Finsupp.single 0 1 + Finsupp.single 3 1) * (v 0 * v 3) +
       h.coeff (Finsupp.single 1 1 + Finsupp.single 2 1) * (v 1 * v 2) +
       h.coeff (Finsupp.single 1 1 + Finsupp.single 3 1) * (v 1 * v 3) +
       h.coeff (Finsupp.single 2 1 + Finsupp.single 3 1) * (v 2 * v 3)) := by
    conv_lhs => rw [hsum_deg]
    rw [map_add, map_add, hh0, MvPolynomial.eval_C, homog1_eq_sum_X, map_sum, homog2_eval_eq]
    congr 2
    refine Finset.sum_congr rfl fun j _ => by simp
  rw [hlhs]
  have hc0 : (Fin.cons (1 : K) v : Fin 5 → K) 0 = 1 := rfl
  have hc1 : (Fin.cons (1 : K) v : Fin 5 → K) 1 = v 0 := rfl
  have hc2 : (Fin.cons (1 : K) v : Fin 5 → K) 2 = v 1 := rfl
  have hc3 : (Fin.cons (1 : K) v : Fin 5 → K) 3 = v 2 := rfl
  have hc4 : (Fin.cons (1 : K) v : Fin 5 → K) 4 = v 3 := rfl
  simp only [Fin.sum_univ_five, Fin.sum_univ_four, hc0, hc1, hc2, hc3, hc4, deg2GramMatrix,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **End-to-End Degree Lower Bound (`deg h ≥ 4`) for SOS Multipliers of `P_5`:**
Directly from `sos4 fs = h * p5Poly K`, over EVERY linearly ordered field `K`,
every polynomial multiplier `h` of total degree `≤ 3` is identically zero (`h = 0`).
Hence any nonzero SOS multiplier `h` for `P_5` MUST satisfy `deg h ≥ 4`. -/
theorem p5_no_nonzero_sos_multiplier_deg_le_3
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h : MvPolynomial (Fin 4) K) (fs : List (MvPolynomial (Fin 4) K))
    (hdeg3 : ∀ e : Fin 4 →₀ ℕ, Finsupp.degree e > 3 → h.coeff e = 0)
    (heq : sos4 fs = h * p5Poly K) :
    h = 0 := by
  have hh_hi3 : ∀ k > 3, MvPolynomial.homogeneousComponent k h = 0 := by
    intro k hk
    apply MvPolynomial.homogeneousComponent_eq_zero'
    intro e he hdeg
    exact MvPolynomial.mem_support_iff.mp he (hdeg3 e (by omega))
  have hp5_hi := p5Poly_top_homog (K := K)
  have hprod_hi := homogeneousComponent_mul_of_hi h (p5Poly K) 3 20 hh_hi3 hp5_hi.1
  have hdeg23_zero : MvPolynomial.homogeneousComponent 23 (h * p5Poly K) = 0 :=
    sos4_top_homog_odd_zero fs (h * p5Poly K) heq 11 hprod_hi.1
  have e23 : MvPolynomial.homogeneousComponent 23 (h * p5Poly K) =
      MvPolynomial.homogeneousComponent 3 h * MvPolynomial.homogeneousComponent 20 (p5Poly K) :=
    hprod_hi.2
  rw [e23, hp5_hi.2] at hdeg23_zero
  have hh3_zero : MvPolynomial.homogeneousComponent 3 h = 0 :=
    (mul_eq_zero.mp hdeg23_zero).resolve_right (pow_ne_zero 5 c4Poly_ne_zero)
  have hdeg2 : ∀ e : Fin 4 →₀ ℕ, Finsupp.degree e > 2 → h.coeff e = 0 := by
    intro e he
    by_cases h3 : Finsupp.degree e = 3
    · have hc := congrArg (fun p => p.coeff e) hh3_zero
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos h3, MvPolynomial.coeff_zero] at hc
      exact hc
    · exact hdeg3 e (by omega)
  obtain ⟨hQsym, hQeval⟩ := deg2_eval_eq_quadForm h hdeg2
  set Q : Matrix (Fin 5) (Fin 5) K := deg2GramMatrix h
  have hV_eq : ∀ (i : Fin 5) (r : Fin 5),
      (Fin.cons (1 : K) (fatPoint (R := K) i) : Fin 5 → K) r = fatPointVandermonde (R := K) i r := by
    intro i r
    fin_cases i <;> fin_cases r <;> simp [fatPoint, fatPointVandermonde] <;> norm_num
  have hQ_ann : ∀ i : Fin 5, ∀ r : Fin 5,
      ∑ s : Fin 5, Q r s * fatPointVandermonde (R := K) i s = 0 := by
    intro i
    obtain ⟨h0, h1, _⟩ := p5_sos_multiplier_fat_point_jets h fs heq i
    have hev_shift : ∀ (δ : Fin 4 → K) (t : K),
        MvPolynomial.eval (fun j => t * δ j) (shiftHom4 (fatPoint i) h) =
          (∑ r : Fin 5, ∑ s : Fin 5, fatPointVandermonde (R := K) i r * Q r s * fatPointVandermonde (R := K) i s) +
          t * (2 * ∑ j : Fin 4, δ j * (∑ s : Fin 5, Q j.succ s * fatPointVandermonde (R := K) i s)) +
          t ^ 2 * (∑ j : Fin 4, ∑ l : Fin 4, δ j * Q j.succ l.succ * δ l) := by
      intro δ t
      rw [shiftHom4_eval, hQeval]
      have hcons : ∀ r : Fin 5,
          (Fin.cons (1 : K) (fun j => t * δ j + fatPoint i j) : Fin 5 → K) r =
            fatPointVandermonde (R := K) i r + t * (Fin.cons (0 : K) δ : Fin 5 → K) r := by
        intro r
        cases r using Fin.cases with
        | zero => simp [← hV_eq i 0]
        | succ j => simp [← hV_eq i j.succ, add_comm]
      simp_rw [hcons]
      have hsplit :
          ∑ r : Fin 5, ∑ s : Fin 5,
            (fatPointVandermonde (R := K) i r + t * (Fin.cons (0 : K) δ : Fin 5 → K) r) * Q r s *
              (fatPointVandermonde (R := K) i s + t * (Fin.cons (0 : K) δ : Fin 5 → K) s) =
          (∑ r : Fin 5, ∑ s : Fin 5, fatPointVandermonde (R := K) i r * Q r s * fatPointVandermonde (R := K) i s) +
          t * ((∑ r : Fin 5, ∑ s : Fin 5, (Fin.cons (0 : K) δ : Fin 5 → K) r * Q r s * fatPointVandermonde (R := K) i s) +
               (∑ r : Fin 5, ∑ s : Fin 5, fatPointVandermonde (R := K) i r * Q r s * (Fin.cons (0 : K) δ : Fin 5 → K) s)) +
          t ^ 2 * (∑ r : Fin 5, ∑ s : Fin 5, (Fin.cons (0 : K) δ : Fin 5 → K) r * Q r s * (Fin.cons (0 : K) δ : Fin 5 → K) s) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      rw [hsplit]
      have hcross :
          ∑ r : Fin 5, ∑ s : Fin 5, fatPointVandermonde (R := K) i r * Q r s * (Fin.cons (0 : K) δ : Fin 5 → K) s =
            ∑ r : Fin 5, ∑ s : Fin 5, (Fin.cons (0 : K) δ : Fin 5 → K) r * Q r s * fatPointVandermonde (R := K) i s := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
          rw [hQsym r s]; ring
      have hlin :
          ∑ r : Fin 5, ∑ s : Fin 5, (Fin.cons (0 : K) δ : Fin 5 → K) r * Q r s * fatPointVandermonde (R := K) i s =
            ∑ j : Fin 4, δ j * (∑ s : Fin 5, Q j.succ s * fatPointVandermonde (R := K) i s) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.cons_succ]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      have hquad :
          ∑ r : Fin 5, ∑ s : Fin 5, (Fin.cons (0 : K) δ : Fin 5 → K) r * Q r s * (Fin.cons (0 : K) δ : Fin 5 → K) s =
            ∑ j : Fin 4, ∑ l : Fin 4, δ j * Q j.succ l.succ * δ l := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.cons_succ]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, mul_zero, zero_add, Fin.cons_succ]
      rw [hcross, hlin, hquad]
      ring
    have hval0 :
        ∑ r : Fin 5, ∑ s : Fin 5, fatPointVandermonde (R := K) i r * Q r s * fatPointVandermonde (R := K) i s = 0 := by
      have h0' := congrArg (MvPolynomial.eval 0) h0
      rw [homogeneousComponent_zero_eq_C_eval_zero, MvPolynomial.eval_C, map_zero] at h0'
      have h := hev_shift 0 0
      simp only [zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] at h
      have h0eq : (fun j : Fin 4 => (0 : K)) = (0 : Fin 4 → K) := rfl
      rw [h0eq, h0'] at h
      exact h.symm
    have hsucc : ∀ j : Fin 4, ∑ s : Fin 5, Q j.succ s * fatPointVandermonde (R := K) i s = 0 := by
      intro j
      let δ : Fin 4 → K := fun l => if l = j then 1 else 0
      have hrad_eval : ∀ t : K,
          (radHom4 δ (shiftHom4 (fatPoint i) h)).eval t =
            MvPolynomial.eval (fun l => t * δ l) (shiftHom4 (fatPoint i) h) := by
        intro t
        have hp : ∀ p : MvPolynomial (Fin 4) K,
            (radHom4 δ p).eval t = MvPolynomial.eval (fun l => t * δ l) p := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C a => simp [radHom4]
          | add p1 p2 ih1 ih2 => rw [map_add, Polynomial.eval_add, map_add, ih1, ih2]
          | mul_X p1 l ih =>
            rw [map_mul, Polynomial.eval_mul, map_mul, ih]
            simp only [radHom4, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X]
            ring
        exact hp _
      have h1_c : (radHom4 δ (shiftHom4 (fatPoint i) h)).coeff 1 = 0 := by
        rw [radHom4_coeff, h1, map_zero]
      have hpoly_eq : radHom4 δ (shiftHom4 (fatPoint i) h) =
          Polynomial.C (2 * ∑ l : Fin 4, δ l * (∑ s : Fin 5, Q l.succ s * fatPointVandermonde (R := K) i s)) * Polynomial.X +
          Polynomial.C (∑ l : Fin 4, ∑ m : Fin 4, δ l * Q l.succ m.succ * δ m) * Polynomial.X ^ 2 := by
        apply sub_eq_zero.mp
        apply poly1_eq_zero_of_eval_zero
        intro t
        rw [Polynomial.eval_sub, hrad_eval t, hev_shift δ t, hval0, zero_add]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_pow]
        ring
      have hc1 := congrArg (fun p : Polynomial K => p.coeff 1) hpoly_eq
      rw [h1_c, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc1
      simp only [↓reduceIte, mul_one, show (1 : ℕ) ≠ 2 by decide, mul_zero, add_zero] at hc1
      have hsum_single :
          ∑ l : Fin 4, δ l * (∑ s : Fin 5, Q l.succ s * fatPointVandermonde (R := K) i s) =
            ∑ s : Fin 5, Q j.succ s * fatPointVandermonde (R := K) i s := by
        rw [Finset.sum_eq_single j]
        · simp [δ]
        · intro l _ hne; simp [δ, hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
      rw [hsum_single] at hc1
      linarith
    intro r
    cases r using Fin.cases with
    | zero =>
      rw [Fin.sum_univ_succ] at hval0
      have htail :
          ∑ j : Fin 4, ∑ s : Fin 5,
            fatPointVandermonde (R := K) i j.succ * Q j.succ s * fatPointVandermonde (R := K) i s = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hfac :
            ∑ s : Fin 5, fatPointVandermonde (R := K) i j.succ * Q j.succ s * fatPointVandermonde (R := K) i s =
              fatPointVandermonde (R := K) i j.succ * (∑ s : Fin 5, Q j.succ s * fatPointVandermonde (R := K) i s) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hfac, hsucc j, mul_zero]
      rw [htail, add_zero] at hval0
      have hV0 : fatPointVandermonde (R := K) i 0 = 1 := by
        rw [← hV_eq i 0]; rfl
      simpa [hV0] using hval0
    | succ j => exact hsucc j
  have hQ0 : Q = 0 := (fatPoint_vandermonde_det_and_deg2_exclusion (K := K)).2 Q hQ_ann
  apply mvPoly_eq_zero_of_eval_zero
  intro v
  rw [hQeval v, hQ0]
  simp

/-- **End-to-End Simple-Square Multiplier Obstruction for `P_5`:**
Over EVERY linearly ordered field `K`, for EVERY polynomial `q ∈ K[x, y, z, w]`
that has a nonzero linear part (nonzero gradient) at ANY of the five bad points
`a_0, ..., a_4`, the square-multiplied product `q^2 * p5Poly K` is NEVER a sum
of squares in `K[x, y, z, w]`. -/
theorem p5_no_simple_square_sos_multiplier
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : MvPolynomial (Fin 4) K)
    (hgrad : ∃ i : Fin 5, MvPolynomial.homogeneousComponent 1 (shiftHom4 (fatPoint i) q) ≠ 0)
    (fs : List (MvPolynomial (Fin 4) K)) :
    sos4 fs ≠ q ^ 2 * p5Poly K := by
  intro heq
  obtain ⟨i, hgrad_i⟩ := hgrad
  obtain ⟨h0, _, ci, gs, hci_pos, hgs_eq⟩ := p5_sos_multiplier_fat_point_jets (q ^ 2) fs heq i
  set qi := shiftHom4 (fatPoint i) q
  have hq2_shift : shiftHom4 (fatPoint i) (q ^ 2) = qi ^ 2 := map_pow _ _ _
  rw [hq2_shift] at h0 hgs_eq
  have hqi0_val : MvPolynomial.eval 0 qi = 0 := by
    have h0' := congrArg (MvPolynomial.eval 0) h0
    rw [homogeneousComponent_zero_eq_C_eval_zero, MvPolynomial.eval_C, map_pow, map_zero] at h0'
    exact sq_eq_zero_iff.mp h0'
  have hqi0 : MvPolynomial.homogeneousComponent 0 qi = 0 := by
    rw [homogeneousComponent_zero_eq_C_eval_zero, hqi0_val, map_zero]
  have hlow1 : ∀ k < 1, MvPolynomial.homogeneousComponent k qi = 0 := fun k hk => by
    have hk0 : k = 0 := by omega
    rw [hk0]; exact hqi0
  have hmul1 := homogeneousComponent_mul_of_low qi qi 1 1 hlow1 hlow1
  have hsq2 : MvPolynomial.homogeneousComponent 2 (qi ^ 2) =
      (MvPolynomial.homogeneousComponent 1 qi) ^ 2 := by
    rw [sq, sq]
    exact hmul1.2
  rw [hsq2] at hgs_eq
  let a : Fin 4 → K := fun j => qi.coeff (Finsupp.single j 1)
  have hlin_eq : MvPolynomial.homogeneousComponent 1 qi =
      ∑ j : Fin 4, MvPolynomial.C (a j) * MvPolynomial.X j :=
    homog1_eq_sum_X qi
  have ha_ne : ∃ j : Fin 4, a j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hgrad_i
    rw [hlin_eq]
    exact Finset.sum_eq_zero fun j _ => by rw [hall j, map_zero, zero_mul]
  rw [hlin_eq] at hgs_eq
  exact rank1_quad_mul_c4_not_sos hci_pos a ha_ne gs hgs_eq

end Max.Hypotheses.NonSos.FatPointMultiplierObstructions
