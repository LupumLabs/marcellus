import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Max.Arithmetic.OrderedFieldPSD

/-!
# Weak LMI Infeasibility, Preordering vs Quadratic Module, and LMI Matrix Module Separation

Mechanizes three foundational ordered-field LMI and Positivstellensatz
separations:
1. `weakInfeasibleLmi`: epsilon-feasible for every `ε > 0`, yet infeasible via
   `Max.Arithmetic.OrderedFieldPSD.trace_mul_eq_zero_iff`.
2. Non-LMI preordering vs quadratic module separation: `-1` lies in the
   preordering `T(x, y, -x * y - 1)` yet outside the quadratic module
   `M(x, y, -x * y - 1)` of every degree.
3. LMI matrix module vs scalar-minor quadratic module separation:
   `a + 2 * b + c` lies in the matrix module of `!![a, b; b, c]` yet outside
   the scalar-minor quadratic module `M(a, c, a * c - b^2)`.
-/

namespace Max.Hypotheses.Lmi.ModuleVsPreordering

set_option autoImplicit false

open scoped Matrix BigOperators
open Max.Arithmetic.OrderedFieldPSD

/-- The 3x3 weakly infeasible LMI `A_3(x, y) = !![0, x, 0; x, y, 1; 0, 1, x]`. -/
def weakInfeasibleLmi (x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, x, 0; x, y, 1; 0, 1, x]

lemma weakInfeasibleLmi_symm (x y : ℝ) (i j : Fin 3) :
    weakInfeasibleLmi x y i j = weakInfeasibleLmi x y j i := by
  fin_cases i <;> fin_cases j <;> simp [weakInfeasibleLmi]

private lemma algPSD_vecMulVec {n : ℕ} (e : Fin n → ℝ) :
    AlgPSD (Matrix.vecMulVec e e) := by
  refine ⟨fun i j => by simp [Matrix.vecMulVec_apply, mul_comm], fun x => ?_⟩
  have hq : qf (Matrix.vecMulVec e e) x = (∑ i : Fin n, x i * e i) ^ 2 := by
    unfold qf
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.vecMulVec_apply]
    ring
  rw [hq]
  exact sq_nonneg _

/-- H1a (Positive epsilon-feasibility): for every `ε > 0`, `A_3(ε, 1/(2ε) + ε) + ε I`
is algebraically PSD. -/
theorem weakInfeasibleLmi_eps_feasible {ε : ℝ} (hε : 0 < ε) :
    AlgPSD (weakInfeasibleLmi ε (1 / (2 * ε) + ε) + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [weakInfeasibleLmi]
  · intro v
    have hq :
        qf (weakInfeasibleLmi ε (1 / (2 * ε) + ε) + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)) v =
        ε * (v 0 + v 1) ^ 2 + (1 / (2 * ε)) * (v 1 + 2 * ε * v 2) ^ 2 + ε * (v 1) ^ 2 := by
      unfold qf
      simp [weakInfeasibleLmi, Fin.sum_univ_three]
      have hne : ε ≠ 0 := ne_of_gt hε
      field_simp [hne]
      ring
    rw [hq]
    positivity

/-- H1a (Refutation): `weakInfeasibleLmi x y` has NO PSD point `(x, y) ∈ ℝ²`,
proved via `trace_mul_eq_zero_iff`. -/
theorem weakInfeasibleLmi_infeasible (x y : ℝ) :
    ¬ AlgPSD (weakInfeasibleLmi x y) := by
  intro hA
  let e0 : Fin 3 → ℝ := ![1, 0, 0]
  let S0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.vecMulVec e0 e0
  have hS0 : AlgPSD S0 := algPSD_vecMulVec e0
  have htr0 : Matrix.trace (S0 * weakInfeasibleLmi x y) = 0 := by
    simp [S0, e0, weakInfeasibleLmi, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
  have hmul0 : S0 * weakInfeasibleLmi x y = 0 :=
    (trace_mul_eq_zero_iff hS0 hA).mp htr0
  have hx : x = 0 := by
    have h01 := congrFun (congrFun hmul0 0) 1
    simpa [S0, e0, weakInfeasibleLmi, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Fin.sum_univ_three] using h01
  let e2 : Fin 3 → ℝ := ![0, 0, 1]
  let S2 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.vecMulVec e2 e2
  have hS2 : AlgPSD S2 := algPSD_vecMulVec e2
  have htr2 : Matrix.trace (S2 * weakInfeasibleLmi x y) = 0 := by
    simp [S2, e2, weakInfeasibleLmi, hx, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
  have hmul2 : S2 * weakInfeasibleLmi x y = 0 :=
    (trace_mul_eq_zero_iff hS2 hA).mp htr2
  have h1 : (1 : ℝ) = 0 := by
    have h21 := congrFun (congrFun hmul2 2) 1
    simp [S2, e2, weakInfeasibleLmi, Matrix.mul_apply, Fin.sum_univ_three] at h21
  norm_num at h1

/-! ### Bivariate polynomial helpers for H1b (no `MvPolynomial` needed) -/

/-- A bivariate polynomial represented as a polynomial in `Y` with coefficients in `ℝ[X]`. -/
abbrev BivPoly := Polynomial (Polynomial ℝ)

/-- Indeterminate `X` in `BivPoly = (ℝ[X])[Y]`. -/
noncomputable def bivX : BivPoly := Polynomial.C Polynomial.X

/-- Indeterminate `Y` in `BivPoly = (ℝ[X])[Y]`. -/
noncomputable def bivY : BivPoly := Polynomial.X

/-- The `(i, j)` scalar coefficient of `p(X, Y)` (coefficient of `X^i Y^j`). -/
noncomputable def bivCoeff (p : BivPoly) (i j : ℕ) : ℝ :=
  (p.coeff j).coeff i

/-- `p` has total degree at most `d` when every monomial `X^i Y^j` with `i + j > d` vanishes. -/
def BivTotDegLe (d : ℕ) (p : BivPoly) : Prop :=
  ∀ i j, d < i + j → bivCoeff p i j = 0

/-- Every bivariate polynomial admits a finite total degree upper bound. -/
lemma exists_bivTotDegLe (p : BivPoly) : ∃ d : ℕ, BivTotDegLe d p := by
  let S := Finset.range (p.natDegree + 1)
  refine ⟨p.natDegree + S.sup (fun j => (p.coeff j).natDegree), ?_⟩
  intro i j hij
  unfold bivCoeff
  by_cases hj : p.natDegree < j
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, Polynomial.coeff_zero]
  · push Not at hj
    have hjS : j ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hdegj : (p.coeff j).natDegree ≤ S.sup (fun k => (p.coeff k).natDegree) :=
      Finset.le_sup (f := fun k => (p.coeff k).natDegree) hjS
    have hi : (p.coeff j).natDegree < i := by omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hi

lemma exists_bivTotDegLe_list (ps : List BivPoly) :
    ∃ d : ℕ, ∀ p ∈ ps, BivTotDegLe d p := by
  induction ps with
  | nil => exact ⟨0, fun _ h => by simp at h⟩
  | cons p ps ih =>
    obtain ⟨dp, hdp⟩ := exists_bivTotDegLe p
    obtain ⟨dps, hdps⟩ := ih
    refine ⟨max dp dps, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · intro i j hij
      exact hdp i j (lt_of_le_of_lt (le_max_left _ _) hij)
    · intro i j hij
      exact hdps q hq i j (lt_of_le_of_lt (le_max_right _ _) hij)

/-- Univariate ray restriction `R ↦ p(t * R, s * R)` in `ℝ[R]`. -/
noncomputable def bivRay (p : BivPoly) (t s : ℝ) : Polynomial ℝ :=
  p.eval₂ (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C t * Polynomial.X))
    (Polynomial.C s * Polynomial.X)

lemma bivRay_zero (t s : ℝ) : bivRay 0 t s = 0 := by
  simp [bivRay]

lemma bivRay_one (t s : ℝ) : bivRay 1 t s = 1 := by
  simp [bivRay]

lemma bivRay_neg (p : BivPoly) (t s : ℝ) : bivRay (-p) t s = -bivRay p t s := by
  simp [bivRay, Polynomial.eval₂_neg]

lemma bivRay_add (p q : BivPoly) (t s : ℝ) :
    bivRay (p + q) t s = bivRay p t s + bivRay q t s := by
  simp [bivRay, Polynomial.eval₂_add]

lemma bivRay_sub (p q : BivPoly) (t s : ℝ) :
    bivRay (p - q) t s = bivRay p t s - bivRay q t s := by
  simp [bivRay, Polynomial.eval₂_sub]

lemma bivRay_mul (p q : BivPoly) (t s : ℝ) :
    bivRay (p * q) t s = bivRay p t s * bivRay q t s := by
  simp [bivRay, Polynomial.eval₂_mul]

lemma bivRay_pow (p : BivPoly) (n : ℕ) (t s : ℝ) :
    bivRay (p ^ n) t s = (bivRay p t s) ^ n := by
  simp [bivRay, Polynomial.eval₂_pow]

lemma bivRay_sum_list (ps : List BivPoly) (t s : ℝ) :
    bivRay ps.sum t s = (ps.map (fun p => bivRay p t s)).sum := by
  induction ps with
  | nil => simp [bivRay_zero]
  | cons p ps ih => simp [bivRay_add, ih]

lemma bivRay_bivX (t s : ℝ) : bivRay bivX t s = Polynomial.C t * Polynomial.X := by
  simp [bivRay, bivX]

lemma bivRay_bivY (t s : ℝ) : bivRay bivY t s = Polynomial.C s * Polynomial.X := by
  simp [bivRay, bivY]

private lemma scaleX_coeff (a : Polynomial ℝ) (t : ℝ) (m : ℕ) :
    (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C t * Polynomial.X) a).coeff m =
      a.coeff m * t ^ m := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, hp, hq, Polynomial.coeff_add]
    ring
  | monomial n c =>
    change (Polynomial.eval₂ Polynomial.C (Polynomial.C t * Polynomial.X)
      (Polynomial.monomial n c)).coeff m = (Polynomial.monomial n c).coeff m * t ^ m
    rw [Polynomial.eval₂_monomial, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← map_mul]
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; ring
    · simp

/-- Exact formula for the degree-`k` coefficient of the ray restriction `p(t * R, s * R)`. -/
lemma bivRay_coeff (p : BivPoly) (t s : ℝ) (k : ℕ) :
    (bivRay p t s).coeff k =
      ∑ i ∈ Finset.range (k + 1), bivCoeff p i (k - i) * t ^ i * s ^ (k - i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [bivRay_add, Polynomial.coeff_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [bivCoeff, Polynomial.coeff_add]
    ring
  | monomial j a =>
    unfold bivRay
    rw [Polynomial.eval₂_monomial, mul_pow, ← Polynomial.C_pow]
    have hmul :
        Polynomial.eval₂RingHom Polynomial.C (Polynomial.C t * Polynomial.X) a *
            (Polynomial.C (s ^ j) * Polynomial.X ^ j) =
          (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C t * Polynomial.X) a *
            Polynomial.C (s ^ j)) * Polynomial.X ^ j := by ring
    rw [hmul]
    by_cases hjk : j ≤ k
    · have hk : k = (k - j) + j := (Nat.sub_add_cancel hjk).symm
      have hlhs :
          ((Polynomial.eval₂RingHom Polynomial.C (Polynomial.C t * Polynomial.X) a *
            Polynomial.C (s ^ j)) * Polynomial.X ^ j).coeff k =
            a.coeff (k - j) * t ^ (k - j) * s ^ j := by
        conv_lhs => rw [hk]
        rw [Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_C, scaleX_coeff]
      rw [hlhs]
      have hmem : k - j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (k - j)]
      · have hsub : k - (k - j) = j := by omega
        simp [bivCoeff, hsub]
      · intro i hi hne
        have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub_ne : j ≠ k - i := by omega
        simp [bivCoeff, Polynomial.coeff_monomial, hsub_ne]
      · intro habs; exact False.elim (habs hmem)
    · have hk_lt : k < j := Nat.lt_of_not_ge hjk
      have hlhs :
          ((Polynomial.eval₂RingHom Polynomial.C (Polynomial.C t * Polynomial.X) a *
            Polynomial.C (s ^ j)) * Polynomial.X ^ j).coeff k = 0 := by
        rw [Polynomial.coeff_mul_X_pow']
        simp [hk_lt]
      rw [hlhs]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      have hsub_ne : j ≠ k - i := by omega
      simp [bivCoeff, Polynomial.coeff_monomial, hsub_ne]

lemma bivRay_coeff_eq_zero_of_totDegLe {d : ℕ} {p : BivPoly} (hp : BivTotDegLe d p)
    (t s : ℝ) {k : ℕ} (hk : d < k) :
    (bivRay p t s).coeff k = 0 := by
  rw [bivRay_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsum : d < i + (k - i) := by omega
  rw [hp i (k - i) hsum]
  ring

lemma bivRay_sq_coeff_top {d : ℕ} {p : BivPoly} (hp : BivTotDegLe d p) (t s : ℝ) :
    ((bivRay p t s) ^ 2).coeff (2 * d) = ((bivRay p t s).coeff d) ^ 2 := by
  rw [sq, Polynomial.coeff_mul]
  have hmem : (d, d) ∈ Finset.antidiagonal (2 * d) := by
    simp [Finset.mem_antidiagonal, two_mul]
  rw [Finset.sum_eq_single (d, d)]
  · ring
  · intro x hx hne
    have hsum : x.1 + x.2 = 2 * d := Finset.mem_antidiagonal.mp hx
    by_cases h1 : d < x.1
    · rw [bivRay_coeff_eq_zero_of_totDegLe hp t s h1, zero_mul]
    · have h2 : d < x.2 := by
        have hxne : x.1 ≠ d ∨ x.2 ≠ d := by
          by_contra h
          push Not at h
          exact hne (Prod.ext h.1 h.2)
        omega
      rw [bivRay_coeff_eq_zero_of_totDegLe hp t s h2, mul_zero]
  · intro habs; exact False.elim (habs hmem)

lemma bivRay_sq_coeff_gt {d : ℕ} {p : BivPoly} (hp : BivTotDegLe d p) (t s : ℝ)
    {k : ℕ} (hk : 2 * d < k) :
    ((bivRay p t s) ^ 2).coeff k = 0 := by
  rw [sq, Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
  by_cases h1 : d < x.1
  · rw [bivRay_coeff_eq_zero_of_totDegLe hp t s h1, zero_mul]
  · have h2 : d < x.2 := by omega
    rw [bivRay_coeff_eq_zero_of_totDegLe hp t s h2, mul_zero]

/-- A real univariate polynomial that vanishes on all positive reals is identically zero. -/
lemma poly_eq_zero_of_eval_pos_eq_zero (q : Polynomial ℝ) (hq : ∀ t : ℝ, 0 < t → q.eval t = 0) :
    q = 0 := by
  by_contra hne
  let n := q.natDegree + 1
  let S : Finset ℝ := (Finset.range n).image (fun k : ℕ => (k + 1 : ℝ))
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range n
    · intro a b hab
      have : (a : ℝ) = (b : ℝ) := by linarith
      exact Nat.cast_injective this
  have hsub : S ⊆ q.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hq (k + 1 : ℝ) (by positivity)
  have hle1 : S.card ≤ q.roots.toFinset.card := Finset.card_le_card hsub
  have hle2 : q.roots.toFinset.card ≤ q.roots.card := Multiset.toFinset_card_le q.roots
  have hle3 : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
  omega

/-- If the homogeneous degree-`d` slice of `p` vanishes on `(t, s)` for all `t > 0`
at a nonzero fixed `s`, then `p` actually has total degree at most `d - 1`. -/
lemma bivTotDegLe_pred_of_ray_top_zero {d : ℕ} {p : BivPoly} (hp : BivTotDegLe (d + 1) p)
    {s : ℝ} (hs : s ≠ 0)
    (htop : ∀ t : ℝ, 0 < t → (bivRay p t s).coeff (d + 1) = 0) :
    BivTotDegLe d p := by
  let q : Polynomial ℝ :=
    ∑ i ∈ Finset.range (d + 2),
      Polynomial.monomial i (bivCoeff p i (d + 1 - i) * s ^ (d + 1 - i))
  have hq_eval : ∀ t : ℝ, 0 < t → q.eval t = 0 := by
    intro t ht
    have h1 := htop t ht
    rw [bivRay_coeff] at h1
    rw [← h1]
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hq0 : q = 0 := poly_eq_zero_of_eval_pos_eq_zero q hq_eval
  have hdeg_eq : ∀ i j, i + j = d + 1 → bivCoeff p i j = 0 := by
    intro i j hij
    have hi : i ∈ Finset.range (d + 2) := Finset.mem_range.mpr (by omega)
    have hcoeff : q.coeff i = 0 := by rw [hq0, Polynomial.coeff_zero]
    rw [Polynomial.finsetSum_coeff] at hcoeff
    rw [Finset.sum_eq_single i] at hcoeff
    · simp only [Polynomial.coeff_monomial, ↓reduceIte] at hcoeff
      have hj : d + 1 - i = j := by omega
      rw [hj] at hcoeff
      rcases mul_eq_zero.mp hcoeff with h | hpow
      · exact h
      · exact False.elim (pow_ne_zero j hs hpow)
    · intro k _ hki
      simp [Polynomial.coeff_monomial, hki]
    · intro habs; exact False.elim (habs hi)
  intro i j hij
  by_cases hgt : d + 1 < i + j
  · exact hp i j hgt
  · exact hdeg_eq i j (by omega)

/-- Sum of squares of bivariate polynomials. -/
noncomputable def bivSos (ps : List BivPoly) : BivPoly :=
  (ps.map (fun p => p ^ 2)).sum

lemma bivRay_sos_coeff_top {d : ℕ} {ps : List BivPoly} (hps : ∀ p ∈ ps, BivTotDegLe d p)
    (t s : ℝ) :
    (bivRay (bivSos ps) t s).coeff (2 * d) =
      (ps.map (fun p => ((bivRay p t s).coeff d) ^ 2)).sum := by
  induction ps with
  | nil => simp [bivSos, bivRay_zero]
  | cons p ps ih =>
    have hp : BivTotDegLe d p := hps p (by simp)
    have hps' : ∀ q ∈ ps, BivTotDegLe d q := fun q hq => hps q (by simp [hq])
    have hcons : bivSos (p :: ps) = p ^ 2 + bivSos ps := by simp [bivSos]
    rw [hcons, bivRay_add, Polynomial.coeff_add, bivRay_pow, bivRay_sq_coeff_top hp t s, ih hps']
    simp

lemma bivRay_sos_coeff_gt {d : ℕ} {ps : List BivPoly} (hps : ∀ p ∈ ps, BivTotDegLe d p)
    (t s : ℝ) {k : ℕ} (hk : 2 * d < k) :
    (bivRay (bivSos ps) t s).coeff k = 0 := by
  induction ps with
  | nil => simp [bivSos, bivRay_zero]
  | cons p ps ih =>
    have hp : BivTotDegLe d p := hps p (by simp)
    have hps' : ∀ q ∈ ps, BivTotDegLe d q := fun q hq => hps q (by simp [hq])
    have hcons : bivSos (p :: ps) = p ^ 2 + bivSos ps := by simp [bivSos]
    rw [hcons, bivRay_add, Polynomial.coeff_add, bivRay_pow, bivRay_sq_coeff_gt hp t s hk,
      ih hps', add_zero]

private lemma list_sum_map_zero {α : Type*} (l : List α) (f : α → ℝ) (h : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, h x (by simp), zero_add]
    exact ih (fun y hy => h y (by simp [hy]))

private lemma list_sum_sq_eq_zero {xs : List ℝ} (hsum : (xs.map (fun x => x ^ 2)).sum = 0) :
    ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => intro _ h; simp at h
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    have hrest : 0 ≤ (xs.map (fun x => x ^ 2)).sum := by
      clear hsum ih a
      induction xs with
      | nil => simp
      | cons b bs ihb =>
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg (sq_nonneg b) ihb
    have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, hrest]
    have hxs : (xs.map (fun x => x ^ 2)).sum = 0 := by linarith
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact sq_eq_zero_iff.mp ha
    · exact ih hxs x hx

private lemma list_sum_sq_nonneg (xs : List ℝ) : 0 ≤ (xs.map (fun x => x ^ 2)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (sq_nonneg a) ih

/-- H1b (Positive preordering membership): `-1 = (-x * y - 1) + 1^2 * (x * y)` lies in the
preordering `T(x, y, -x * y - 1)`. -/
theorem nonLmi_preordering_contains_neg_one :
    (-1 : BivPoly) = (-bivX * bivY - 1) + (1 : BivPoly) ^ 2 * (bivX * bivY) := by
  ring

/-- H1b (Refutation of quadratic-module completeness for non-LMI systems):
`-1` does NOT lie in the quadratic module `M(x, y, -x * y - 1)` of any degree. -/
theorem nonLmi_module_not_contains_neg_one (s0 s1 s2 s3 : List BivPoly) :
    (-1 : BivPoly) ≠
      bivSos s0 + bivX * bivSos s1 + bivY * bivSos s2 + (-bivX * bivY - 1) * bivSos s3 := by
  intro heq
  obtain ⟨d0, hd0⟩ := exists_bivTotDegLe_list s0
  obtain ⟨d1, hd1⟩ := exists_bivTotDegLe_list s1
  obtain ⟨d2, hd2⟩ := exists_bivTotDegLe_list s2
  obtain ⟨d3, hd3⟩ := exists_bivTotDegLe_list s3
  -- Strong degree descent on `D = max(2*d0, 2*d1 + 1, 2*d2 + 1, 2*d3 + 2)`
  have hdesc :
      ∀ N : ℕ, ∀ (a0 a1 a2 a3 : ℕ),
        2 * a0 ≤ N → 2 * a1 + 1 ≤ N → 2 * a2 + 1 ≤ N → 2 * a3 + 2 ≤ N →
        (∀ p ∈ s0, BivTotDegLe a0 p) →
        (∀ p ∈ s1, BivTotDegLe a1 p) →
        (∀ p ∈ s2, BivTotDegLe a2 p) →
        (∀ p ∈ s3, BivTotDegLe a3 p) →
        False := by
    intro N
    induction N with
    | zero =>
      intro _ _ _ _ _ h1 _ _ _ _ _ _
      omega
    | succ M ih =>
      intro a0 a1 a2 a3 h0 h1 h2 h3 hs0 hs1 hs2 hs3
      have hray : ∀ t s : ℝ,
          (-1 : Polynomial ℝ) =
            bivRay (bivSos s0) t s +
            (Polynomial.C t * Polynomial.X) * bivRay (bivSos s1) t s +
            (Polynomial.C s * Polynomial.X) * bivRay (bivSos s2) t s +
            (Polynomial.C (-t * s) * Polynomial.X ^ 2 - 1) * bivRay (bivSos s3) t s := by
        intro t s
        have h := congrArg (fun p => bivRay p t s) heq
        simp only [bivRay_neg, bivRay_one, bivRay_add, bivRay_sub, bivRay_mul,
          bivRay_bivX, bivRay_bivY] at h
        have hC : Polynomial.C (-t * s) = -(Polynomial.C t * Polynomial.C s) := by
          rw [← map_mul, ← map_neg]; congr 1; ring
        rw [h, hC]
        ring
      by_cases hM0 : M = 0
      · subst hM0
        omega
      · rcases Nat.even_or_odd (M + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hm1 : 1 ≤ m := by omega
          have hcoeff_eq : ∀ t : ℝ,
              0 = (bivRay (bivSos s0) t (-1)).coeff (2 * m) +
                  t * (bivRay (bivSos s3) t (-1)).coeff (2 * (m - 1)) := by
            intro t
            have hc := congrArg (fun P => P.coeff (2 * m)) (hray t (-1))
            have hneg1 : ((-1 : Polynomial ℝ).coeff (2 * m)) = 0 := by
              rw [Polynomial.coeff_neg, Polynomial.coeff_one]
              have : 2 * m ≠ 0 := by omega
              simp [this]
            rw [hneg1] at hc
            have h1z : ((Polynomial.C t * Polynomial.X) * bivRay (bivSos s1) t (-1)).coeff (2 * m) = 0 := by
              have hmul : (Polynomial.C t * Polynomial.X) * bivRay (bivSos s1) t (-1) =
                  Polynomial.C t * (bivRay (bivSos s1) t (-1) * Polynomial.X) := by ring
              rw [hmul, Polynomial.coeff_C_mul]
              have hidx : 2 * m = (2 * m - 1) + 1 := by omega
              conv_lhs => rw [hidx]
              rw [Polynomial.coeff_mul_X]
              rw [bivRay_sos_coeff_gt hs1 t (-1) (by omega), mul_zero]
            have h2z : ((Polynomial.C (-1 : ℝ) * Polynomial.X) * bivRay (bivSos s2) t (-1)).coeff (2 * m) = 0 := by
              have hmul : (Polynomial.C (-1 : ℝ) * Polynomial.X) * bivRay (bivSos s2) t (-1) =
                  Polynomial.C (-1 : ℝ) * (bivRay (bivSos s2) t (-1) * Polynomial.X) := by ring
              rw [hmul, Polynomial.coeff_C_mul]
              have hidx : 2 * m = (2 * m - 1) + 1 := by omega
              conv_lhs => rw [hidx]
              rw [Polynomial.coeff_mul_X]
              rw [bivRay_sos_coeff_gt hs2 t (-1) (by omega), mul_zero]
            have h3eq :
                ((Polynomial.C (-t * (-1 : ℝ)) * Polynomial.X ^ 2 - 1) *
                  bivRay (bivSos s3) t (-1)).coeff (2 * m) =
                  t * (bivRay (bivSos s3) t (-1)).coeff (2 * (m - 1)) := by
              have hsplit :
                  (Polynomial.C (-t * (-1 : ℝ)) * Polynomial.X ^ 2 - 1) *
                    bivRay (bivSos s3) t (-1) =
                  Polynomial.C t * (bivRay (bivSos s3) t (-1) * Polynomial.X ^ 2) -
                    bivRay (bivSos s3) t (-1) := by
                have : -t * (-1 : ℝ) = t := by ring
                rw [this]
                ring
              rw [hsplit, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
              have hidx : 2 * m = 2 * (m - 1) + 2 := by omega
              have hterm1 : (bivRay (bivSos s3) t (-1) * Polynomial.X ^ 2).coeff (2 * m) =
                  (bivRay (bivSos s3) t (-1)).coeff (2 * (m - 1)) := by
                conv_lhs => rw [hidx]
                exact Polynomial.coeff_mul_X_pow _ 2 _
              have hterm2 : (bivRay (bivSos s3) t (-1)).coeff (2 * m) = 0 :=
                bivRay_sos_coeff_gt hs3 t (-1) (by omega)
              rw [hterm1, hterm2, sub_zero]
            simp only [Polynomial.coeff_add] at hc
            rw [h1z, h2z, h3eq] at hc
            linarith
          have hs0_down : ∀ p ∈ s0, BivTotDegLe (m - 1) p := by
            by_cases ha0 : a0 = m
            · subst ha0
              intro p hp
              have htop : ∀ t : ℝ, 0 < t → (bivRay p t (-1)).coeff a0 = 0 := by
                intro t ht
                have hc := hcoeff_eq t
                have h0_nn : 0 ≤ (bivRay (bivSos s0) t (-1)).coeff (2 * a0) := by
                  rw [bivRay_sos_coeff_top hs0 t (-1)]
                  have hmap :
                      (s0.map (fun q => ((bivRay q t (-1)).coeff a0) ^ 2)) =
                      ((s0.map (fun q => (bivRay q t (-1)).coeff a0)).map (fun x => x ^ 2)) := by
                    simp [List.map_map]
                  rw [hmap]
                  exact list_sum_sq_nonneg _
                have h3_nn : 0 ≤ (bivRay (bivSos s3) t (-1)).coeff (2 * (a0 - 1)) := by
                  by_cases ha3 : a3 = a0 - 1
                  · rw [← ha3, bivRay_sos_coeff_top hs3 t (-1)]
                    have hmap :
                        (s3.map (fun q => ((bivRay q t (-1)).coeff a3) ^ 2)) =
                        ((s3.map (fun q => (bivRay q t (-1)).coeff a3)).map (fun x => x ^ 2)) := by
                      simp [List.map_map]
                    rw [hmap]
                    exact list_sum_sq_nonneg _
                  · have hlt : 2 * a3 < 2 * (a0 - 1) := by omega
                    rw [bivRay_sos_coeff_gt hs3 t (-1) hlt]
                have h0_zero : (bivRay (bivSos s0) t (-1)).coeff (2 * a0) = 0 := by
                  nlinarith
                rw [bivRay_sos_coeff_top hs0 t (-1)] at h0_zero
                have hmap :
                    (s0.map (fun q => ((bivRay q t (-1)).coeff a0) ^ 2)) =
                    ((s0.map (fun q => (bivRay q t (-1)).coeff a0)).map (fun x => x ^ 2)) := by
                  simp [List.map_map]
                rw [hmap] at h0_zero
                exact list_sum_sq_eq_zero h0_zero _ (List.mem_map_of_mem hp)
              have hsucc : (a0 - 1) + 1 = a0 := by omega
              have hp' : BivTotDegLe ((a0 - 1) + 1) p := by rw [hsucc]; exact hs0 p hp
              have htop' : ∀ t : ℝ, 0 < t → (bivRay p t (-1)).coeff ((a0 - 1) + 1) = 0 := by
                rw [hsucc]; exact htop
              exact bivTotDegLe_pred_of_ray_top_zero hp' (by norm_num) htop'
            · intro p hp i j hij
              exact hs0 p hp i j (by omega)
          by_cases hm_one : m = 1
          · subst hm_one
            have hs3_zero : ∀ q ∈ s3, bivCoeff q 0 0 = 0 := by
              intro q hq
              have hc := hcoeff_eq 1
              have h0_zero : (bivRay (bivSos s0) 1 (-1)).coeff 2 = 0 :=
                bivRay_sos_coeff_gt hs0_down 1 (-1) (by omega)
              rw [h0_zero, zero_add, one_mul] at hc
              have ha3 : a3 = 0 := by omega
              have h3_zero : (bivRay (bivSos s3) 1 (-1)).coeff (2 * a3) = 0 := by
                simpa [ha3] using hc.symm
              rw [bivRay_sos_coeff_top hs3 1 (-1)] at h3_zero
              have hmap :
                  (s3.map (fun r => ((bivRay r 1 (-1)).coeff a3) ^ 2)) =
                  ((s3.map (fun r => (bivRay r 1 (-1)).coeff a3)).map (fun x => x ^ 2)) := by
                simp [List.map_map]
              rw [hmap] at h3_zero
              have hq0 := list_sum_sq_eq_zero h3_zero _ (List.mem_map_of_mem hq)
              rw [ha3, bivRay_coeff] at hq0
              simpa using hq0
            have h00 := congrArg (fun P => P.coeff 0) (hray 0 0)
            have h3_00 : (bivRay (bivSos s3) 0 0).coeff 0 = 0 := by
              have ha3 : a3 = 0 := by omega
              have htop3 := bivRay_sos_coeff_top hs3 0 0
              rw [ha3] at htop3
              simp only [Nat.mul_zero] at htop3
              rw [htop3]
              refine list_sum_map_zero s3 _ fun q hq => ?_
              rw [bivRay_coeff, Finset.sum_range_one]
              simp [hs3_zero q hq]
            have h0_nn : 0 ≤ (bivRay (bivSos s0) 0 0).coeff 0 := by
              have h0eq := bivRay_sos_coeff_top hs0_down 0 0
              simp only [Nat.sub_self, Nat.mul_zero] at h0eq
              rw [h0eq]
              have hmap :
                  (s0.map (fun q => ((bivRay q 0 0).coeff 0) ^ 2)) =
                  ((s0.map (fun q => (bivRay q 0 0).coeff 0)).map (fun x => x ^ 2)) := by
                simp [List.map_map]
              rw [hmap]
              exact list_sum_sq_nonneg _
            simp only [Polynomial.coeff_neg, Polynomial.coeff_one_zero, Polynomial.coeff_add,
              Polynomial.C_0, zero_mul, add_zero, neg_zero,
              zero_sub, neg_mul, one_mul, h3_00] at h00
            linarith
          · have hs3_down : ∀ p ∈ s3, BivTotDegLe (m - 2) p := by
              by_cases ha3 : a3 = m - 1
              · intro p hp
                have htop : ∀ t : ℝ, 0 < t → (bivRay p t (-1)).coeff (m - 1) = 0 := by
                  intro t ht
                  have hc := hcoeff_eq t
                  have h0_zero : (bivRay (bivSos s0) t (-1)).coeff (2 * m) = 0 :=
                    bivRay_sos_coeff_gt hs0_down t (-1) (by omega)
                  rw [h0_zero, zero_add] at hc
                  have h3_zero : (bivRay (bivSos s3) t (-1)).coeff (2 * (m - 1)) = 0 := by
                    nlinarith
                  rw [← ha3, bivRay_sos_coeff_top hs3 t (-1)] at h3_zero
                  have hmap :
                      (s3.map (fun q => ((bivRay q t (-1)).coeff a3) ^ 2)) =
                      ((s3.map (fun q => (bivRay q t (-1)).coeff a3)).map (fun x => x ^ 2)) := by
                    simp [List.map_map]
                  rw [hmap] at h3_zero
                  simpa [ha3] using list_sum_sq_eq_zero h3_zero _ (List.mem_map_of_mem hp)
                have hsucc : (m - 2) + 1 = m - 1 := by omega
                have hp' : BivTotDegLe ((m - 2) + 1) p := by rw [hsucc, ← ha3]; exact hs3 p hp
                have htop' : ∀ t : ℝ, 0 < t → (bivRay p t (-1)).coeff ((m - 2) + 1) = 0 := by
                  rw [hsucc]; exact htop
                exact bivTotDegLe_pred_of_ray_top_zero hp' (by norm_num) htop'
              · intro p hp i j hij
                exact hs3 p hp i j (by omega)
            exact ih (m - 1) a1 a2 (m - 2) (by omega) (by omega) (by omega) (by omega)
              hs0_down hs1 hs2 hs3_down
        · have hm1 : 1 ≤ m := by omega
          have hcoeff_eq : ∀ t : ℝ,
              0 = t * (bivRay (bivSos s1) t 1).coeff (2 * m) +
                  (bivRay (bivSos s2) t 1).coeff (2 * m) := by
            intro t
            have hc := congrArg (fun P => P.coeff (2 * m + 1)) (hray t 1)
            have hneg1 : ((-1 : Polynomial ℝ).coeff (2 * m + 1)) = 0 := by
              rw [Polynomial.coeff_neg, Polynomial.coeff_one]
              simp
            rw [hneg1] at hc
            have h0z : (bivRay (bivSos s0) t 1).coeff (2 * m + 1) = 0 :=
              bivRay_sos_coeff_gt hs0 t 1 (by omega)
            have h3z :
                ((Polynomial.C (-t * 1) * Polynomial.X ^ 2 - 1) *
                  bivRay (bivSos s3) t 1).coeff (2 * m + 1) = 0 := by
              have hsplit :
                  (Polynomial.C (-t * 1) * Polynomial.X ^ 2 - 1) * bivRay (bivSos s3) t 1 =
                  Polynomial.C (-t) * (bivRay (bivSos s3) t 1 * Polynomial.X ^ 2) -
                    bivRay (bivSos s3) t 1 := by rw [mul_one]; ring
              rw [hsplit, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
              have hidx : 2 * m + 1 = (2 * m - 1) + 2 := by omega
              have ht1 : (bivRay (bivSos s3) t 1 * Polynomial.X ^ 2).coeff (2 * m + 1) = 0 := by
                conv_lhs => rw [hidx]
                rw [Polynomial.coeff_mul_X_pow]
                exact bivRay_sos_coeff_gt hs3 t 1 (by omega)
              have ht2 : (bivRay (bivSos s3) t 1).coeff (2 * m + 1) = 0 :=
                bivRay_sos_coeff_gt hs3 t 1 (by omega)
              rw [ht1, ht2, mul_zero, sub_zero]
            have h1eq :
                ((Polynomial.C t * Polynomial.X) * bivRay (bivSos s1) t 1).coeff (2 * m + 1) =
                  t * (bivRay (bivSos s1) t 1).coeff (2 * m) := by
              have hmul : (Polynomial.C t * Polynomial.X) * bivRay (bivSos s1) t 1 =
                  Polynomial.C t * (bivRay (bivSos s1) t 1 * Polynomial.X) := by ring
              rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
            have h2eq :
                ((Polynomial.C (1 : ℝ) * Polynomial.X) * bivRay (bivSos s2) t 1).coeff (2 * m + 1) =
                  (bivRay (bivSos s2) t 1).coeff (2 * m) := by
              have hmul : (Polynomial.C (1 : ℝ) * Polynomial.X) * bivRay (bivSos s2) t 1 =
                  bivRay (bivSos s2) t 1 * Polynomial.X := by simp [mul_comm]
              rw [hmul, Polynomial.coeff_mul_X]
            simp only [Polynomial.coeff_add] at hc
            rw [h0z, h1eq, h2eq, h3z] at hc
            linarith
          have hs1_down : ∀ p ∈ s1, BivTotDegLe (m - 1) p := by
            by_cases ha1 : a1 = m
            · intro p hp
              have htop : ∀ t : ℝ, 0 < t → (bivRay p t 1).coeff m = 0 := by
                intro t ht
                have hc := hcoeff_eq t
                have h1_nn : 0 ≤ (bivRay (bivSos s1) t 1).coeff (2 * m) := by
                  rw [← ha1, bivRay_sos_coeff_top hs1 t 1]
                  have hmap :
                      (s1.map (fun q => ((bivRay q t 1).coeff a1) ^ 2)) =
                      ((s1.map (fun q => (bivRay q t 1).coeff a1)).map (fun x => x ^ 2)) := by
                    simp [List.map_map]
                  rw [hmap]
                  exact list_sum_sq_nonneg _
                have h2_nn : 0 ≤ (bivRay (bivSos s2) t 1).coeff (2 * m) := by
                  by_cases ha2 : a2 = m
                  · rw [← ha2, bivRay_sos_coeff_top hs2 t 1]
                    have hmap :
                        (s2.map (fun q => ((bivRay q t 1).coeff a2) ^ 2)) =
                        ((s2.map (fun q => (bivRay q t 1).coeff a2)).map (fun x => x ^ 2)) := by
                      simp [List.map_map]
                    rw [hmap]
                    exact list_sum_sq_nonneg _
                  · rw [bivRay_sos_coeff_gt hs2 t 1 (by omega)]
                have h1_zero : (bivRay (bivSos s1) t 1).coeff (2 * m) = 0 := by nlinarith
                rw [← ha1, bivRay_sos_coeff_top hs1 t 1] at h1_zero
                have hmap :
                    (s1.map (fun q => ((bivRay q t 1).coeff a1) ^ 2)) =
                    ((s1.map (fun q => (bivRay q t 1).coeff a1)).map (fun x => x ^ 2)) := by
                  simp [List.map_map]
                rw [hmap] at h1_zero
                simpa [ha1] using list_sum_sq_eq_zero h1_zero _ (List.mem_map_of_mem hp)
              have hsucc : (m - 1) + 1 = m := by omega
              have hp' : BivTotDegLe ((m - 1) + 1) p := by rw [hsucc, ← ha1]; exact hs1 p hp
              have htop' : ∀ t : ℝ, 0 < t → (bivRay p t 1).coeff ((m - 1) + 1) = 0 := by
                rw [hsucc]; exact htop
              exact bivTotDegLe_pred_of_ray_top_zero hp' one_ne_zero htop'
            · intro p hp i j hij
              exact hs1 p hp i j (by omega)
          have hs2_down : ∀ p ∈ s2, BivTotDegLe (m - 1) p := by
            by_cases ha2 : a2 = m
            · intro p hp
              have htop : ∀ t : ℝ, 0 < t → (bivRay p t 1).coeff m = 0 := by
                intro t ht
                have hc := hcoeff_eq t
                have h1_zero : (bivRay (bivSos s1) t 1).coeff (2 * m) = 0 :=
                  bivRay_sos_coeff_gt hs1_down t 1 (by omega)
                rw [h1_zero, mul_zero, zero_add] at hc
                have h2_zero : (bivRay (bivSos s2) t 1).coeff (2 * m) = 0 := hc.symm
                rw [← ha2, bivRay_sos_coeff_top hs2 t 1] at h2_zero
                have hmap :
                    (s2.map (fun q => ((bivRay q t 1).coeff a2) ^ 2)) =
                    ((s2.map (fun q => (bivRay q t 1).coeff a2)).map (fun x => x ^ 2)) := by
                  simp [List.map_map]
                rw [hmap] at h2_zero
                simpa [ha2] using list_sum_sq_eq_zero h2_zero _ (List.mem_map_of_mem hp)
              have hsucc : (m - 1) + 1 = m := by omega
              have hp' : BivTotDegLe ((m - 1) + 1) p := by rw [hsucc, ← ha2]; exact hs2 p hp
              have htop' : ∀ t : ℝ, 0 < t → (bivRay p t 1).coeff ((m - 1) + 1) = 0 := by
                rw [hsucc]; exact htop
              exact bivTotDegLe_pred_of_ray_top_zero hp' one_ne_zero htop'
            · intro p hp i j hij
              exact hs2 p hp i j (by omega)
          exact ih a0 (m - 1) (m - 1) a3 (by omega) (by omega) (by omega) (by omega)
            hs0 hs1_down hs2_down hs3
  exact hdesc (max (max (2 * d0) (2 * d1 + 1)) (max (2 * d2 + 1) (2 * d3 + 2)))
    d0 d1 d2 d3 (by omega) (by omega) (by omega) (by omega) hd0 hd1 hd2 hd3

/-- H1c (LMI matrix module membership): `a + 2 * b + c` lies in the matrix module of
`A(a, b, c) = !![a, b; b, c]`. -/
theorem lmi_matrix_module_contains_sum (a b c : ℝ) :
    (![1, 1] : Fin 2 → ℝ) ⬝ᵥ (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 1] =
      a + 2 * b + c := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- H1c (Refutation of scalar-minor quadratic module): restricting any purported identity
`a + 2 * b + c = s0(a,b,c) + a * s1 + c * s2 + (a * c - b^2) * s3` to the line
`a = 0, c = 0, b = t` yields `2 * X = ∑ p^2 - X^2 * ∑ q^2` in `ℝ[X]`, which is impossible
because vanishing at `X = 0` forces `X^2` to divide the right-hand side. -/
theorem scalar_minor_module_not_contains_sum (ps qs : List (Polynomial ℝ)) :
    (Polynomial.C (2 : ℝ) * Polynomial.X) ≠
      (ps.map (fun p => p ^ 2)).sum - Polynomial.X ^ 2 * (qs.map (fun q => q ^ 2)).sum := by
  intro heq
  have hev0 := congrArg (fun P => P.eval 0) heq
  have hsum_eval : ∀ ls : List (Polynomial ℝ),
      ((ls.map (fun p => p ^ 2)).sum).eval 0 = (ls.map (fun p => (p.eval 0) ^ 2)).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons p ls ih => simp [ih]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero,
    Polynomial.eval_sub, Polynomial.eval_pow, zero_pow (by norm_num : 2 ≠ 0),
    zero_mul, sub_zero, hsum_eval] at hev0
  have hp0 : ∀ p ∈ ps, p.coeff 0 = 0 := by
    intro p hp
    have hmap :
        (ps.map (fun r => (r.eval 0) ^ 2)) =
        ((ps.map (fun r => r.eval 0)).map (fun x => x ^ 2)) := by
      simp [List.map_map]
    rw [hmap] at hev0
    have hev : p.eval 0 = 0 := list_sum_sq_eq_zero hev0.symm _ (List.mem_map_of_mem hp)
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hev
  have hc1 := congrArg (fun P => P.coeff 1) heq
  have hlhs1 : (Polynomial.C (2 : ℝ) * Polynomial.X).coeff 1 = 2 := by
    simp
  have hps1 : ((ps.map (fun p => p ^ 2)).sum).coeff 1 = 0 := by
    clear hc1 heq hev0 qs
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add]
      have hp1 : (p ^ 2).coeff 1 = 0 := by
        rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
        simp [hp0 p (by simp)]
      rw [hp1, zero_add]
      exact ih (fun r hr => hp0 r (by simp [hr]))
  have hqs1 : (Polynomial.X ^ 2 * (qs.map (fun q => q ^ 2)).sum).coeff 1 = 0 := by
    rw [mul_comm, Polynomial.coeff_mul_X_pow']
    simp
  rw [hlhs1, Polynomial.coeff_sub, hps1, hqs1, sub_zero] at hc1
  norm_num at hc1

end Max.Hypotheses.Lmi.ModuleVsPreordering
