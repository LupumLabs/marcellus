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
# All-Minor LMI Preordering vs Quadratic Module, Direct Schur Lift Collapse, and Modular Bareiss Edge Obstructions

Five real-algebraic hypotheses tested and resolved with sharp counterexamples over
arbitrary linearly ordered fields `K` (zero `Complex`, zero spectral theory, zero
`ZLattice`, zero `sorry`, zero `native_decide`):

1. **H1-DirectSchur (Direct Block-Schur Lift Separates `M_min` from `T`): REFUTED.**
   Lifting `{x ≥ 0, y ≥ 0, -x y - 1 ≥ 0}` into the 3x3 pencil
   `L(x, y) = [[x, 1, 0], [1, -y, 0], [0, 0, y]]` collapses immediately: the sum
   of two 2x2 principal minors `Δ_{1,2}(L) + Δ_{1,3}(L) = (-x y - 1) + x y = -1`
   lies in the single-minor module `M_min(L)` at degree 0.
2. **H2-QuadMod (`M(x, y, -x y - 1) = T(x, y, -x y - 1)`): REFUTED.**
   While `-1 = x * y + (-x y - 1) ∈ T(x, y, -x y - 1)` in the preordering,
   `-1 ∉ M(x, y, -x y - 1)` over EVERY linearly ordered field `K`: in any
   candidate `s_0 + X s_1 + Y s_2 + (-X Y - 1) s_3`, the lex-maximum monomial
   exponents of the four terms lie in pairwise-disjoint parity classes
   `(even, even)`, `(odd, even)`, `(even, odd)`, `(odd, odd)` and cannot cancel.
3. **H3-Generic2x2 (`M_G ⊆ M(a, c, a c - b^2)` for generic 2x2 `G = [[a, b], [b, c]]`): REFUTED.**
   `a + 2 b + c = (1, 1) G (1, 1)^T ∈ M_G`, yet `a + 2 b + c ∉ M(a, c, a c - b^2)`
   over EVERY linearly ordered field `K` (proved via radial degree descent on
   the open positive-definite cube `[1, 2] × [0, 1/2] × [1, 2] ⊆ PD_2`),
   witnessing `M_G ⊈ M(a, c, a c - b^2)`.
4. **H4-NonSquarefreeBracket & H5-UnpermutedBareiss: REFUTED.**
   The even-multiplicity root `1` of `(T - 1)^2` admits no strict sign-change
   root bracket over any ordered field `K` (showing strict sign-change isolation
   fails at even-multiplicity roots of the supplied modulus), and
   `diag(0, 1, 1, 1)` is PSD of rank 3 with zero `(0, 0)` pivot (motivating
   symmetric pivot permutation in `verify_modular_bareiss_ldl_4x4`).
-/

namespace Max.Hypotheses.Lmi.AllMinorPreorderingAndSchurLift

open MvPolynomial

/-! ## Section 1: Direct Block-Schur Lift Collapse (H1-DirectSchur) -/

/-- Direct 3x3 block-Schur lift `L(x, y) = [[x, 1, 0], [1, -y, 0], [0, 0, y]]`
of `{x ≥ 0, y ≥ 0, -x y - 1 ≥ 0}`. -/
def schurLift3 {R : Type*} [CommRing R] (x y : R) : Matrix (Fin 3) (Fin 3) R :=
  ![![x, 1, 0],
    ![1, -y, 0],
    ![0, 0, y]]

/-- **H1-DirectSchur Refuted (`Δ_{1,2}(L) + Δ_{1,3}(L) = -1`):**
Over every commutative ring `R`, the direct block-Schur lift `schurLift3 x y`
has 2x2 principal minors `Δ_{0,1} = -x y - 1` and `Δ_{0,2} = x y`, whose sum
is identically `-1`, collapsing the lift into `M_min(L)` at degree 0. -/
theorem direct_schur_lift_collapses_in_mmin {R : Type*} [CommRing R] (x y : R) :
    let L := schurLift3 x y
    let m01 : Matrix (Fin 2) (Fin 2) R := ![![L 0 0, L 0 1], ![L 1 0, L 1 1]]
    let m02 : Matrix (Fin 2) (Fin 2) R := ![![L 0 0, L 0 2], ![L 2 0, L 2 2]]
    m01.det = -x * y - 1 ∧ m02.det = x * y ∧ m01.det + m02.det = -1 := by
  intro L m01 m02
  have h1 : m01.det = -x * y - 1 := by
    dsimp only [m01, L, schurLift3]
    rw [Matrix.det_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h2 : m02.det = x * y := by
    dsimp only [m02, L, schurLift3]
    rw [Matrix.det_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact ⟨h1, h2, by rw [h1, h2]; ring⟩

/-! ## Section 2: Unconditional Separation `-1 ∈ T \ M` for `(x, y, -x y - 1)` (H2-QuadMod) -/

/-- Sum of squares of a finite list of multivariate polynomials. -/
noncomputable def mvSos {σ K : Type*} [CommRing K] (fs : List (MvPolynomial σ K)) :
    MvPolynomial σ K :=
  (fs.map fun f => f ^ 2).sum

private lemma mvSos_nil {σ K : Type*} [CommRing K] :
    mvSos ([] : List (MvPolynomial σ K)) = 0 := rfl

private lemma mvSos_cons {σ K : Type*} [CommRing K]
    (f : MvPolynomial σ K) (rest : List (MvPolynomial σ K)) :
    mvSos (f :: rest) = f ^ 2 + mvSos rest := rfl

private lemma map_mvSos {σ K R : Type*} [CommRing K] [CommRing R]
    (φ : MvPolynomial σ K →+* R) (fs : List (MvPolynomial σ K)) :
    φ (mvSos fs) = ((fs.map φ).map fun q => q ^ 2).sum := by
  induction fs with
  | nil => simp [mvSos_nil]
  | cons f rest ih => rw [mvSos_cons, map_add, map_pow, ih]; rfl

private lemma list_sum_sq_nonneg' {K α : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (ls : List α) (f : α → K) : 0 ≤ (ls.map fun a => (f a) ^ 2).sum := by
  induction ls with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons]; exact add_nonneg (sq_nonneg _) ih

private lemma list_sum_sq_eq_zero' {K α : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ls : List α) (f : α → K) (hsum : (ls.map fun a => (f a) ^ 2).sum = 0) :
    ∀ a ∈ ls, f a = 0 := by
  induction ls with
  | nil => intro a ha; cases ha
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    have hrest := list_sum_sq_nonneg' rest f
    have ha0 : (f a) ^ 2 = 0 := by nlinarith [sq_nonneg (f a)]
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hbm
    · exact sq_eq_zero_iff.mp ha0
    · exact ih (by linarith) b hbm

/-- Preordering membership: `-1 = 1^2 * (X * Y) + 1^2 * (-X * Y - 1) ∈ T(X, Y, -X Y - 1)`. -/
theorem neg_one_mem_preordering_xy {K : Type*} [CommRing K] :
    let X : MvPolynomial (Fin 2) K := MvPolynomial.X 0
    let Y : MvPolynomial (Fin 2) K := MvPolynomial.X 1
    (1 : MvPolynomial (Fin 2) K) ^ 2 * (X * Y) +
      (1 : MvPolynomial (Fin 2) K) ^ 2 * (-X * Y - 1) = -1 := by
  intro X Y
  ring

/-- Lexicographic order on `Fin 2 →₀ ℕ` comparing exponent 0 first, then exponent 1. -/
private def lex2 (e : Fin 2 →₀ ℕ) : ℕ ×ₗ ℕ := toLex (e 0, e 1)

private lemma lex2_inj {e1 e2 : Fin 2 →₀ ℕ} (h : lex2 e1 = lex2 e2) : e1 = e2 := by
  have hpair : (e1 0, e1 1) = (e2 0, e2 1) := ofLex.congr_arg h
  ext i
  fin_cases i
  · exact congrArg Prod.fst hpair
  · exact congrArg Prod.snd hpair

private lemma lex2_add (e1 e2 : Fin 2 →₀ ℕ) :
    lex2 (e1 + e2) = toLex (e1 0 + e2 0, e1 1 + e2 1) := by
  simp [lex2]

private lemma lex2_lt_add_left {a b c : Fin 2 →₀ ℕ} (h : lex2 a < lex2 b) :
    lex2 (a + c) < lex2 (b + c) := by
  unfold lex2 at h
  rw [lex2_add, lex2_add]
  simp only [Prod.Lex.lt_iff, ofLex_toLex] at h ⊢
  rcases h with h0 | ⟨h0, h1⟩
  · exact Or.inl (Nat.add_lt_add_right h0 _)
  · exact Or.inr ⟨by omega, Nat.add_lt_add_right h1 _⟩

private lemma lex2_le_add {a1 b1 a2 b2 : Fin 2 →₀ ℕ}
    (h1 : lex2 a1 ≤ lex2 b1) (h2 : lex2 a2 ≤ lex2 b2) :
    lex2 (a1 + a2) ≤ lex2 (b1 + b2) := by
  rcases lt_or_eq_of_le h1 with h1lt | h1eq
  · rcases lt_or_eq_of_le h2 with h2lt | h2eq
    · exact le_of_lt (lt_trans (lex2_lt_add_left h1lt)
        (by rw [add_comm b1 a2, add_comm b1 b2]; exact lex2_lt_add_left h2lt))
    · rw [lex2_inj h2eq]; exact le_of_lt (lex2_lt_add_left h1lt)
  · rw [lex2_inj h1eq]
    rcases lt_or_eq_of_le h2 with h2lt | h2eq
    · rw [add_comm b1 a2, add_comm b1 b2]; exact le_of_lt (lex2_lt_add_left h2lt)
    · rw [lex2_inj h2eq]

private lemma exists_lex_max {K : Type*} [CommRing K] {p : MvPolynomial (Fin 2) K}
    (hp : p ≠ 0) :
    ∃ m : Fin 2 →₀ ℕ, m ∈ p.support ∧ ∀ e ∈ p.support, lex2 e ≤ lex2 m := by
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image p.support lex2 hne
  exact ⟨m, hm, hmax⟩

private lemma sq_lex_max {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : MvPolynomial (Fin 2) K} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ p.support) (hmax : ∀ e ∈ p.support, lex2 e ≤ lex2 m) :
    (p ^ 2).coeff (m + m) = (p.coeff m) ^ 2 ∧
    0 < (p ^ 2).coeff (m + m) ∧
    ∀ e ∈ (p ^ 2).support, lex2 e ≤ lex2 (m + m) := by
  have hcoeff : (p ^ 2).coeff (m + m) = (p.coeff m) ^ 2 := by
    rw [sq, MvPolynomial.coeff_mul, Finset.sum_eq_single (m, m)]
    · ring
    · intro ab hab hne
      rcases ab with ⟨a, b⟩
      rw [Finset.mem_antidiagonal] at hab
      by_cases ha : a ∈ p.support
      · by_cases hb : b ∈ p.support
        · have hla := hmax a ha
          have hlb := hmax b hb
          exfalso
          rcases lt_or_eq_of_le hla with halt | haeq
          · have hlt : lex2 (a + b) < lex2 (m + m) :=
              lt_of_lt_of_le (lex2_lt_add_left (c := b) halt) (lex2_le_add le_rfl hlb)
            rw [hab] at hlt
            exact lt_irrefl _ hlt
          · have ha_eq : a = m := lex2_inj haeq
            have hb_eq : b = m := by rw [ha_eq] at hab; exact add_left_cancel hab
            exact hne (Prod.ext ha_eq hb_eq)
        · rw [MvPolynomial.notMem_support_iff.mp hb, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp ha, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
  have hpos : 0 < (p ^ 2).coeff (m + m) := by
    rw [hcoeff]
    exact sq_pos_of_ne_zero (MvPolynomial.mem_support_iff.mp hm)
  have hbound : ∀ e ∈ (p ^ 2).support, lex2 e ≤ lex2 (m + m) := by
    intro e he
    rw [sq] at he
    rcases Finset.mem_add.mp (MvPolynomial.support_mul p p he) with ⟨a, ha, b, hb, rfl⟩
    exact lex2_le_add (hmax a ha) (hmax b hb)
  exact ⟨hcoeff, hpos, hbound⟩

private lemma mvSos_lex_max_even {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (fs : List (MvPolynomial (Fin 2) K)) (hne : mvSos fs ≠ 0) :
    ∃ m : Fin 2 →₀ ℕ,
      Even (m 0) ∧ Even (m 1) ∧
      0 < (mvSos fs).coeff m ∧
      ∀ e ∈ (mvSos fs).support, lex2 e ≤ lex2 m := by
  induction fs with
  | nil => simp [mvSos_nil] at hne
  | cons f rest ih =>
    by_cases hf : f = 0
    · subst hf
      have hrest : mvSos rest ≠ 0 := by simpa [mvSos_cons] using hne
      simpa [mvSos_cons] using ih hrest
    · obtain ⟨mf, hmf, hmaxf⟩ := exists_lex_max hf
      obtain ⟨_, hposf, hboundf⟩ := sq_lex_max hmf hmaxf
      by_cases hrest : mvSos rest = 0
      · refine ⟨mf + mf, ⟨mf 0, by simp⟩, ⟨mf 1, by simp⟩, ?_, ?_⟩
        · simpa [mvSos_cons, hrest] using hposf
        · intro e he
          have : e ∈ (f ^ 2).support := by simpa [mvSos_cons, hrest] using he
          exact hboundf e this
      · obtain ⟨mr, hmr0, hmr1, hposr, hboundr⟩ := ih hrest
        rcases lt_trichotomy (lex2 (mf + mf)) (lex2 mr) with hlt | heq | hgt
        · refine ⟨mr, hmr0, hmr1, ?_, ?_⟩
          · have hcf : (f ^ 2).coeff mr = 0 := by
              by_contra hne0
              exact not_lt_of_ge (hboundf mr (MvPolynomial.mem_support_iff.mpr hne0)) hlt
            rw [mvSos_cons, MvPolynomial.coeff_add, hcf, zero_add]
            exact hposr
          · intro e he
            rw [mvSos_cons] at he
            rcases Finset.mem_union.mp (MvPolynomial.support_add he) with hef | her
            · exact le_of_lt (lt_of_le_of_lt (hboundf e hef) hlt)
            · exact hboundr e her
        · have hmeq : mf + mf = mr := lex2_inj heq
          refine ⟨mr, hmr0, hmr1, ?_, ?_⟩
          · rw [mvSos_cons, MvPolynomial.coeff_add, ← hmeq]
            rw [← hmeq] at hposr
            linarith
          · intro e he
            rw [mvSos_cons] at he
            rcases Finset.mem_union.mp (MvPolynomial.support_add he) with hef | her
            · rw [← hmeq]; exact hboundf e hef
            · exact hboundr e her
        · refine ⟨mf + mf, ⟨mf 0, by simp⟩, ⟨mf 1, by simp⟩, ?_, ?_⟩
          · have hcr : (mvSos rest).coeff (mf + mf) = 0 := by
              by_contra hne0
              exact not_lt_of_ge (hboundr (mf + mf) (MvPolynomial.mem_support_iff.mpr hne0)) hgt
            rw [mvSos_cons, MvPolynomial.coeff_add, hcr, add_zero]
            exact hposf
          · intro e he
            rw [mvSos_cons] at he
            rcases Finset.mem_union.mp (MvPolynomial.support_add he) with hef | her
            · exact hboundf e hef
            · exact le_of_lt (lt_of_le_of_lt (hboundr e her) hgt)

private lemma mul_X_lex_max {K : Type*} [CommRing K] [Nontrivial K] (i : Fin 2)
    {p : MvPolynomial (Fin 2) K} {m : Fin 2 →₀ ℕ}
    (_hm_ne : p.coeff m ≠ 0) (hmax : ∀ e ∈ p.support, lex2 e ≤ lex2 m) :
    let m' := m + Finsupp.single i 1
    (MvPolynomial.X i * p).coeff m' = p.coeff m ∧
    ∀ e ∈ (MvPolynomial.X i * p).support, lex2 e ≤ lex2 m' := by
  intro m'
  constructor
  · rw [mul_comm, MvPolynomial.coeff_mul_X]
  · intro e he
    rcases Finset.mem_add.mp (MvPolynomial.support_mul (MvPolynomial.X i) p he) with ⟨a, ha, b, hb, rfl⟩
    have ha_eq : a = Finsupp.single i 1 := by
      rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
      exact ha
    rw [ha_eq, add_comm]
    exact lex2_le_add (hmax b hb) le_rfl

private lemma mul_neg_XY_sub_one_lex_max {K : Type*} [CommRing K] [Nontrivial K]
    {p : MvPolynomial (Fin 2) K} {m : Fin 2 →₀ ℕ}
    (hm_ne : p.coeff m ≠ 0) (hmax : ∀ e ∈ p.support, lex2 e ≤ lex2 m) :
    let X : MvPolynomial (Fin 2) K := MvPolynomial.X 0
    let Y : MvPolynomial (Fin 2) K := MvPolynomial.X 1
    let g := (-X * Y - 1) * p
    let m' := m + Finsupp.single 0 1 + Finsupp.single 1 1
    g.coeff m' = -(p.coeff m) ∧
    ∀ e ∈ g.support, lex2 e ≤ lex2 m' := by
  intro X Y g m'
  have h1 : lex2 m < lex2 m' := by
    dsimp only [lex2, m']
    apply Prod.Lex.lt_iff.mpr
    left
    simp
  have hpm' : p.coeff m' = 0 := by
    by_contra hne0
    exact not_lt_of_ge (hmax m' (MvPolynomial.mem_support_iff.mpr hne0)) h1
  have hg_eq : g = -(X * (Y * p)) - p := by dsimp only [g]; ring
  have hYp_bound := (mul_X_lex_max 1 hm_ne hmax).2
  have hYp_coeff := (mul_X_lex_max 1 hm_ne hmax).1
  have hmeq : m + Finsupp.single 1 1 + Finsupp.single 0 1 = m' := by dsimp only [m']; abel
  have hXYp_coeff : (X * (Y * p)).coeff m' = p.coeff m := by
    have h := (mul_X_lex_max 0 (by rw [hYp_coeff]; exact hm_ne) hYp_bound).1
    rw [← hmeq, h, hYp_coeff]
  have hXYp_bound : ∀ e ∈ (X * (Y * p)).support, lex2 e ≤ lex2 m' := by
    intro e he
    have h := (mul_X_lex_max 0 (by rw [hYp_coeff]; exact hm_ne) hYp_bound).2 e he
    rwa [hmeq] at h
  constructor
  · rw [hg_eq, MvPolynomial.coeff_sub, MvPolynomial.coeff_neg, hXYp_coeff, hpm', sub_zero]
  · intro e he
    rw [hg_eq, sub_eq_add_neg] at he
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with hL | hR
    · rw [MvPolynomial.support_neg] at hL; exact hXYp_bound e hL
    · rw [MvPolynomial.support_neg] at hR; exact le_of_lt (lt_of_le_of_lt (hmax e hR) h1)

private lemma parity_pair_inj (i j : Fin 4)
    (h0 : (if i = 1 ∨ i = 3 then 1 else 0) = (if j = 1 ∨ j = 3 then 1 else 0))
    (h1 : (if i = 2 ∨ i = 3 then 1 else 0) = (if j = 2 ∨ j = 3 then 1 else 0)) :
    i = j := by
  fin_cases i <;> fin_cases j <;> simp at h0 h1 <;> rfl

/-- **H2-QuadMod Refuted Unconditionally Over Every Linearly Ordered Field `K`:**
NO finite SOS lists `s0, s1, s2, s3` over `K[X, Y]` satisfy
`mvSos s0 + X * mvSos s1 + Y * mvSos s2 + (-X * Y - 1) * mvSos s3 = -1`. -/
theorem neg_one_not_mem_quad_module_xy
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s0 s1 s2 s3 : List (MvPolynomial (Fin 2) K)) :
    let X : MvPolynomial (Fin 2) K := MvPolynomial.X 0
    let Y : MvPolynomial (Fin 2) K := MvPolynomial.X 1
    mvSos s0 + X * mvSos s1 + Y * mvSos s2 + (-X * Y - 1) * mvSos s3 ≠ -1 := by
  intro X Y hEq
  set t0 := mvSos s0
  set t1 := X * mvSos s1
  set t2 := Y * mvSos s2
  set t3 := (-X * Y - 1) * mvSos s3
  have hbound0 : ∀ (hne : t0 ≠ 0), ∃ m, m 0 % 2 = 0 ∧ m 1 % 2 = 0 ∧
      t0.coeff m ≠ 0 ∧ ∀ e ∈ t0.support, lex2 e ≤ lex2 m := by
    intro hne
    obtain ⟨m, ⟨a, ha⟩, ⟨b, hb⟩, hpos, hmax⟩ := mvSos_lex_max_even s0 hne
    exact ⟨m, by omega, by omega, ne_of_gt hpos, hmax⟩
  have hbound1 : ∀ (hne : t1 ≠ 0), ∃ m, m 0 % 2 = 1 ∧ m 1 % 2 = 0 ∧
      t1.coeff m ≠ 0 ∧ ∀ e ∈ t1.support, lex2 e ≤ lex2 m := by
    intro hne
    have hs1 : mvSos s1 ≠ 0 := fun h => hne (by simp [t1, h])
    obtain ⟨m, ⟨a, ha⟩, ⟨b, hb⟩, hpos, hmax⟩ := mvSos_lex_max_even s1 hs1
    obtain ⟨hc, hmax'⟩ := mul_X_lex_max 0 (ne_of_gt hpos) hmax
    refine ⟨m + Finsupp.single 0 1, ?_, ?_, by rw [hc]; exact ne_of_gt hpos, hmax'⟩
    · simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
    · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]; omega
  have hbound2 : ∀ (hne : t2 ≠ 0), ∃ m, m 0 % 2 = 0 ∧ m 1 % 2 = 1 ∧
      t2.coeff m ≠ 0 ∧ ∀ e ∈ t2.support, lex2 e ≤ lex2 m := by
    intro hne
    have hs2 : mvSos s2 ≠ 0 := fun h => hne (by simp [t2, h])
    obtain ⟨m, ⟨a, ha⟩, ⟨b, hb⟩, hpos, hmax⟩ := mvSos_lex_max_even s2 hs2
    obtain ⟨hc, hmax'⟩ := mul_X_lex_max 1 (ne_of_gt hpos) hmax
    refine ⟨m + Finsupp.single 1 1, ?_, ?_, by rw [hc]; exact ne_of_gt hpos, hmax'⟩
    · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]; omega
    · simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
  have hbound3 : ∀ (hne : t3 ≠ 0), ∃ m, m 0 % 2 = 1 ∧ m 1 % 2 = 1 ∧
      t3.coeff m ≠ 0 ∧ ∀ e ∈ t3.support, lex2 e ≤ lex2 m := by
    intro hne
    have hs3 : mvSos s3 ≠ 0 := fun h => hne (by simp [t3, h])
    obtain ⟨m, ⟨a, ha⟩, ⟨b, hb⟩, hpos, hmax⟩ := mvSos_lex_max_even s3 hs3
    obtain ⟨hc, hmax'⟩ := mul_neg_XY_sub_one_lex_max (ne_of_gt hpos) hmax
    refine ⟨m + Finsupp.single 0 1 + Finsupp.single 1 1, ?_, ?_,
      by rw [hc]; exact neg_ne_zero.mpr (ne_of_gt hpos), hmax'⟩
    · simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]; omega
    · simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]; omega
  by_cases hall0 : t1 = 0 ∧ t2 = 0 ∧ t3 = 0
  · rcases hall0 with ⟨h1, h2, h3⟩
    have h0eq : t0 = -1 := by simpa [t0, t1, t2, t3, h1, h2, h3] using hEq
    have heval := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : K))) h0eq
    have hnn : 0 ≤ MvPolynomial.eval (fun _ : Fin 2 => (0 : K)) (mvSos s0) := by
      rw [map_mvSos, List.map_map]
      exact list_sum_sq_nonneg' s0 (fun f => MvPolynomial.eval (fun _ : Fin 2 => (0 : K)) f)
    simp only [map_neg, map_one] at heval
    linarith
  · let ts : Fin 4 → MvPolynomial (Fin 2) K := ![t0, t1, t2, t3]
    have hpar : ∀ i : Fin 4, ts i ≠ 0 →
        ∃ m : Fin 2 →₀ ℕ,
          m 0 % 2 = (if i = 1 ∨ i = 3 then 1 else 0) ∧
          m 1 % 2 = (if i = 2 ∨ i = 3 then 1 else 0) ∧
          (ts i).coeff m ≠ 0 ∧ ∀ e ∈ (ts i).support, lex2 e ≤ lex2 m := by
      intro i hi
      fin_cases i
      · simpa [ts] using hbound0 hi
      · simpa [ts] using hbound1 hi
      · simpa [ts] using hbound2 hi
      · simpa [ts] using hbound3 hi
    have hex123 : ∃ j : Fin 4, ts j ≠ 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3) := by
      by_cases h1 : t1 ≠ 0
      · exact ⟨1, h1, Or.inl rfl⟩
      · by_cases h2 : t2 ≠ 0
        · exact ⟨2, h2, Or.inr (Or.inl rfl)⟩
        · by_cases h3 : t3 ≠ 0
          · exact ⟨3, h3, Or.inr (Or.inr rfl)⟩
          · push Not at h1 h2 h3; exact False.elim (hall0 ⟨h1, h2, h3⟩)
    let mOf : Fin 4 → Fin 2 →₀ ℕ := fun i =>
      if h : ts i ≠ 0 then (hpar i h).choose else 0
    have hmOf_spec : ∀ (i : Fin 4) (h : ts i ≠ 0),
        (mOf i) 0 % 2 = (if i = 1 ∨ i = 3 then 1 else 0) ∧
        (mOf i) 1 % 2 = (if i = 2 ∨ i = 3 then 1 else 0) ∧
        (ts i).coeff (mOf i) ≠ 0 ∧ ∀ e ∈ (ts i).support, lex2 e ≤ lex2 (mOf i) := by
      intro i h; simp only [mOf, dif_pos h]; exact (hpar i h).choose_spec
    let active : Finset (Fin 4) := Finset.univ.filter fun i => ts i ≠ 0
    obtain ⟨j0, hj0_nz, hj0_123⟩ := hex123
    have hj0_mem : j0 ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hj0_nz⟩
    obtain ⟨istar, histar_mem, histar_max⟩ :=
      Finset.exists_max_image active (fun i => lex2 (mOf i)) ⟨j0, hj0_mem⟩
    have histar_nz : ts istar ≠ 0 := (Finset.mem_filter.mp histar_mem).2
    have hmstar_ne0 : mOf istar ≠ 0 := by
      have hj_spec := hmOf_spec j0 hj0_nz
      have hne_j : mOf j0 ≠ 0 := by
        intro h0
        rcases hj0_123 with rfl | rfl | rfl
        · have := hj_spec.1; rw [h0] at this; simp at this
        · have := hj_spec.2.1; rw [h0] at this; simp at this
        · have := hj_spec.1; rw [h0] at this; simp at this
      have hpos_j : lex2 (0 : Fin 2 →₀ ℕ) < lex2 (mOf j0) := by
        have hle0 : lex2 (0 : Fin 2 →₀ ℕ) ≤ lex2 (mOf j0) := by
          unfold lex2
          by_cases h0 : (mOf j0) 0 = 0
          · by_cases h1 : (mOf j0) 1 = 0
            · exact le_of_eq (by simp [h0, h1])
            · exact le_of_lt (Prod.Lex.lt_iff.mpr (Or.inr ⟨by simp [h0], by simp; omega⟩))
          · exact le_of_lt (Prod.Lex.lt_iff.mpr (Or.inl (by simp; omega)))
        exact lt_of_le_of_ne hle0 fun heq => hne_j (lex2_inj heq.symm)
      have hle_star : lex2 (mOf j0) ≤ lex2 (mOf istar) := histar_max j0 hj0_mem
      intro h0
      rw [h0] at hle_star
      exact not_lt_of_ge hle_star hpos_j
    have hother_zero : ∀ j : Fin 4, j ≠ istar → (ts j).coeff (mOf istar) = 0 := by
      intro j hne_j
      by_cases hj_nz : ts j = 0
      · rw [hj_nz, MvPolynomial.coeff_zero]
      · have hj_mem : j ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_nz⟩
        have hle : lex2 (mOf j) ≤ lex2 (mOf istar) := histar_max j hj_mem
        have hlt : lex2 (mOf j) < lex2 (mOf istar) := by
          refine lt_of_le_of_ne hle fun heq => ?_
          have hmeq : mOf j = mOf istar := lex2_inj heq
          have hj_s := hmOf_spec j hj_nz
          have hs_s := hmOf_spec istar histar_nz
          have hp0 : (if j = 1 ∨ j = 3 then 1 else 0) = (if istar = 1 ∨ istar = 3 then 1 else 0) := by
            rw [← hj_s.1, hmeq, hs_s.1]
          have hp1 : (if j = 2 ∨ j = 3 then 1 else 0) = (if istar = 2 ∨ istar = 3 then 1 else 0) := by
            rw [← hj_s.2.1, hmeq, hs_s.2.1]
          exact hne_j (parity_pair_inj j istar hp0 hp1)
        by_contra hcoeff_ne
        exact not_lt_of_ge ((hmOf_spec j hj_nz).2.2.2 (mOf istar) (MvPolynomial.mem_support_iff.mpr hcoeff_ne)) hlt
    have hsum_coeff : (t0 + t1 + t2 + t3).coeff (mOf istar) = (ts istar).coeff (mOf istar) := by
      have hsum_eq : t0 + t1 + t2 + t3 = ∑ j : Fin 4, ts j := by
        simp [Fin.sum_univ_four, ts, add_assoc]
      rw [hsum_eq, MvPolynomial.coeff_sum, Finset.sum_eq_single istar]
      · intro j _ hne_j; exact hother_zero j hne_j
      · intro hnot; exact False.elim (hnot (Finset.mem_univ istar))
    have hcoeff_ne := (hmOf_spec istar histar_nz).2.2.1
    rw [← hsum_coeff, show t0 + t1 + t2 + t3 = -1 from hEq] at hcoeff_ne
    have hzero : (-1 : MvPolynomial (Fin 2) K).coeff (mOf istar) = 0 := by
      rw [MvPolynomial.coeff_neg, MvPolynomial.coeff_one, if_neg hmstar_ne0.symm, neg_zero]
    exact hcoeff_ne hzero

/-! ## Section 3: Noncontainment `M_G ⊈ M(a, c, a c - b^2)` Witnessed by `a + 2 b + c` (H3-Generic2x2) -/

/-- The polynomial `a + 2 b + c` lies in the matrix LMI module `M_G` for `G = [[a, b], [b, c]]`
using the constant vector `(1, 1)`. -/
theorem generic_2x2_linear_mem_matrix_module {R : Type*} [CommRing R] (a b c : R) :
    (1 : R) * (a * 1 + b * 1) + 1 * (b * 1 + c * 1) = a + 2 * b + c := by
  ring

private lemma poly1_eq_zero_of_interval
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : Polynomial K) (lo hi : K) (hlt : lo < hi)
    (hq : ∀ t : K, lo ≤ t → t ≤ hi → q.eval t = 0) : q = 0 := by
  by_contra hne
  let pts : Fin (q.natDegree + 1) → K := fun i =>
    lo + ((i.val : K) / ((q.natDegree + 1 : ℕ) : K)) * (hi - lo)
  have hden_pos : (0 : K) < ((q.natDegree + 1 : ℕ) : K) := by positivity
  have hinj : Function.Injective pts := by
    intro i j hij
    dsimp only [pts] at hij
    have h1 : ((i.val : K) / ((q.natDegree + 1 : ℕ) : K)) * (hi - lo) =
        ((j.val : K) / ((q.natDegree + 1 : ℕ) : K)) * (hi - lo) := by linarith
    have h2 : (i.val : K) / ((q.natDegree + 1 : ℕ) : K) =
        (j.val : K) / ((q.natDegree + 1 : ℕ) : K) :=
      mul_right_cancel₀ (sub_ne_zero.mpr (ne_of_gt hlt)) h1
    have h3 : (i.val : K) = (j.val : K) := by
      field_simp [ne_of_gt hden_pos] at h2
      exact h2
    exact Fin.ext (Nat.cast_injective h3)
  have hroots : ∀ i : Fin (q.natDegree + 1), pts i ∈ q.roots := by
    intro i
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    apply hq
    · have hnn : 0 ≤ ((i.val : K) / ((q.natDegree + 1 : ℕ) : K)) * (hi - lo) :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hden_pos)) (sub_nonneg.mpr (le_of_lt hlt))
      linarith
    · have hle1 : (i.val : K) / ((q.natDegree + 1 : ℕ) : K) ≤ 1 := by
        rw [div_le_one hden_pos]
        exact_mod_cast le_of_lt i.isLt
      have hmul : ((i.val : K) / ((q.natDegree + 1 : ℕ) : K)) * (hi - lo) ≤ hi - lo := by nlinarith
      linarith
  have hcard : q.natDegree + 1 ≤ q.roots.card := by
    have hsub : (Finset.univ.image pts).val ⊆ q.roots := fun x hx => by
      rcases Finset.mem_image.mp (Finset.mem_val.mp hx) with ⟨i, _, rfl⟩
      exact hroots i
    have hle := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ.image pts).nodup).mpr hsub)
    rw [Finset.card_val, Finset.card_image_of_injective _ hinj, Finset.card_fin] at hle
    exact hle
  have := Polynomial.card_roots' q
  omega

private lemma mvPoly3_eq_zero_of_eval_zero_on_pd_cube
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : MvPolynomial (Fin 3) K)
    (hvan : ∀ x0 x1 x2 : K,
      1 ≤ x0 → x0 ≤ 2 → 0 ≤ x1 → x1 ≤ 1 / 2 → 1 ≤ x2 → x2 ≤ 2 →
      MvPolynomial.eval ![x0, x1, x2] p = 0) :
    p = 0 := by
  have h1 : MvPolynomial.finSuccEquiv K 2 p = 0 := by
    apply Polynomial.ext; intro d; rw [Polynomial.coeff_zero]
    have hzero_on_2 : ∀ x1 x2 : K, 0 ≤ x1 → x1 ≤ 1 / 2 → 1 ≤ x2 → x2 ≤ 2 →
        MvPolynomial.eval ![x1, x2] ((MvPolynomial.finSuccEquiv K 2 p).coeff d) = 0 := by
      intro x1 x2 hx1a hx1b hx2a hx2b
      let q0 : Polynomial K := (MvPolynomial.finSuccEquiv K 2 p).map (MvPolynomial.eval ![x1, x2])
      have hq0_zero : q0 = 0 := poly1_eq_zero_of_interval q0 1 2 (by norm_num) fun x0 hx0a hx0b => by
        have hev : q0.eval x0 = MvPolynomial.eval ![x0, x1, x2] p := by
          dsimp only [q0]
          rw [← MvPolynomial.eval_eq_eval_mv_eval']
          rfl
        rw [hev]; exact hvan x0 x1 x2 hx0a hx0b hx1a hx1b hx2a hx2b
      have hc := congrArg (fun r => r.coeff d) hq0_zero
      simpa [q0, Polynomial.coeff_map] using hc
    set p2 := (MvPolynomial.finSuccEquiv K 2 p).coeff d
    have h2 : MvPolynomial.finSuccEquiv K 1 p2 = 0 := by
      apply Polynomial.ext; intro d1; rw [Polynomial.coeff_zero]
      have hzero_on_1 : ∀ x2 : K, 1 ≤ x2 → x2 ≤ 2 →
          MvPolynomial.eval ![x2] ((MvPolynomial.finSuccEquiv K 1 p2).coeff d1) = 0 := by
        intro x2 hx2a hx2b
        let q1 : Polynomial K := (MvPolynomial.finSuccEquiv K 1 p2).map (MvPolynomial.eval ![x2])
        have hq1_zero : q1 = 0 := poly1_eq_zero_of_interval q1 0 (1 / 2) (by norm_num) fun x1 hx1a hx1b => by
          have hev : q1.eval x1 = MvPolynomial.eval ![x1, x2] p2 := by
            dsimp only [q1]
            rw [← MvPolynomial.eval_eq_eval_mv_eval']
            rfl
          rw [hev]; exact hzero_on_2 x1 x2 hx1a hx1b hx2a hx2b
        have hc := congrArg (fun r => r.coeff d1) hq1_zero
        simpa [q1, Polynomial.coeff_map] using hc
      set p1 := (MvPolynomial.finSuccEquiv K 1 p2).coeff d1
      have h3 : MvPolynomial.finSuccEquiv K 0 p1 = 0 := by
        apply Polynomial.ext; intro d2; rw [Polynomial.coeff_zero]
        let q2 : Polynomial K := (MvPolynomial.finSuccEquiv K 0 p1).map (MvPolynomial.eval Fin.elim0)
        have hq2_zero : q2 = 0 := poly1_eq_zero_of_interval q2 1 2 (by norm_num) fun x2 hx2a hx2b => by
          have hev : q2.eval x2 = MvPolynomial.eval ![x2] p1 := by
            dsimp only [q2]
            rw [← MvPolynomial.eval_eq_eval_mv_eval']
            rfl
          rw [hev]; exact hzero_on_1 x2 hx2a hx2b
        have hc := congrArg (fun r => r.coeff d2) hq2_zero
        simp only [q2, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
        have hC : ∀ r : MvPolynomial (Fin 0) K, r = MvPolynomial.C (MvPolynomial.eval Fin.elim0 r) := by
          intro r; induction r using MvPolynomial.induction_on with
          | C a => simp
          | add a b iha ihb => rw [map_add, map_add, ← iha, ← ihb]
          | mul_X a j _ => exact Fin.elim0 j
        rw [hC ((MvPolynomial.finSuccEquiv K 0 p1).coeff d2), hc, map_zero]
      exact (MvPolynomial.finSuccEquiv K 0).injective (by rw [h3, map_zero])
    exact (MvPolynomial.finSuccEquiv K 1).injective (by rw [h2, map_zero])
  exact (MvPolynomial.finSuccEquiv K 2).injective (by rw [h1, map_zero])

private lemma sum_sq_poly_deg_le {K : Type*} [CommRing K]
    (qs : List (Polynomial K)) (m : ℕ) (hdeg : ∀ q ∈ qs, ∀ d > m, q.coeff d = 0) :
    ((qs.map fun q => q ^ 2).sum).coeff (2 * m) = (qs.map fun q => (q.coeff m) ^ 2).sum ∧
    (∀ d > 2 * m, ((qs.map fun q => q ^ 2).sum).coeff d = 0) := by
  induction qs with
  | nil => simp
  | cons q rest ih =>
    have hq := hdeg q (by simp)
    have hr := ih fun r hrm => hdeg r (List.mem_cons_of_mem _ hrm)
    have hq2_top : (q ^ 2).coeff (2 * m) = (q.coeff m) ^ 2 := by
      rw [sq, Polynomial.coeff_mul, Finset.sum_eq_single (m, m)]
      · ring
      · intro ab hab hne
        rcases ab with ⟨u, v⟩
        rw [Finset.mem_antidiagonal] at hab
        by_cases hu : u > m
        · rw [hq u hu, zero_mul]
        · have hne' : u ≠ m ∨ v ≠ m := by
            by_contra h
            push Not at h
            exact hne (Prod.ext h.1 h.2)
          have hv : v > m := by omega
          rw [hq v hv, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))
    have hq2_hi : ∀ d > 2 * m, (q ^ 2).coeff d = 0 := by
      intro d hd
      rw [sq, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      rcases ab with ⟨u, v⟩
      rw [Finset.mem_antidiagonal] at hab
      by_cases hu : u > m
      · rw [hq u hu, zero_mul]
      · have hv : v > m := by omega
        rw [hq v hv, mul_zero]
    exact ⟨by simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, hq2_top, hr.1],
      fun d hd => by simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add, hq2_hi d hd, hr.2 d hd, add_zero]⟩

private lemma uni_radial_kill
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x0 x1 x2 : K} (hx0 : 0 < x0) (hx2 : 0 < x2) (hdet : 0 < x0 * x2 - x1 ^ 2)
    (q0 q1 q2 q3 : List (Polynomial K))
    (heq :
      ((q0.map fun q => q ^ 2).sum) +
      Polynomial.C x0 * Polynomial.X * ((q1.map fun q => q ^ 2).sum) +
      Polynomial.C x2 * Polynomial.X * ((q2.map fun q => q ^ 2).sum) +
      Polynomial.C (x0 * x2 - x1 ^ 2) * Polynomial.X ^ 2 * ((q3.map fun q => q ^ 2).sum) =
        Polynomial.C (x0 + 2 * x1 + x2) * Polynomial.X) :
    (∀ q ∈ q0, ∀ d ≥ 1, q.coeff d = 0) ∧
    (∀ q ∈ q1, ∀ d ≥ 1, q.coeff d = 0) ∧
    (∀ q ∈ q2, ∀ d ≥ 1, q.coeff d = 0) ∧
    (∀ q ∈ q3, ∀ d : ℕ, q.coeff d = 0) := by
  have hdesc : ∀ N : ℕ,
      (∀ q ∈ q0, ∀ d > N, q.coeff d = 0) →
      (∀ q ∈ q1, ∀ d > N, q.coeff d = 0) →
      (∀ q ∈ q2, ∀ d > N, q.coeff d = 0) →
      (∀ q ∈ q3, ∀ d > N, q.coeff d = 0) →
      (∀ q ∈ q0, ∀ d ≥ 1, q.coeff d = 0) ∧
      (∀ q ∈ q1, ∀ d ≥ 1, q.coeff d = 0) ∧
      (∀ q ∈ q2, ∀ d ≥ 1, q.coeff d = 0) ∧
      (∀ q ∈ q3, ∀ d : ℕ, q.coeff d = 0) := by
    intro N
    induction N with
    | zero =>
      intro h0 h1 h2 h3
      have h0c := sum_sq_poly_deg_le q0 0 h0
      have h1c := sum_sq_poly_deg_le q1 0 h1
      have h2c := sum_sq_poly_deg_le q2 0 h2
      have h3c := sum_sq_poly_deg_le q3 0 h3
      have hc2 := congrArg (fun r : Polynomial K => r.coeff 2) heq
      have hrhs2 : (Polynomial.C (x0 + 2 * x1 + x2) * Polynomial.X).coeff 2 = 0 := by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]; simp
      have hq0_2 : ((q0.map fun q => q ^ 2).sum).coeff 2 = 0 := h0c.2 2 (by omega)
      have hq1_2 : (Polynomial.C x0 * Polynomial.X * (q1.map fun q => q ^ 2).sum).coeff 2 = 0 := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, h1c.2 1 (by omega), mul_zero]
      have hq2_2 : (Polynomial.C x2 * Polynomial.X * (q2.map fun q => q ^ 2).sum).coeff 2 = 0 := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, h2c.2 1 (by omega), mul_zero]
      have hq3_2 :
          (Polynomial.C (x0 * x2 - x1 ^ 2) * Polynomial.X ^ 2 * (q3.map fun q => q ^ 2).sum).coeff 2 =
            (x0 * x2 - x1 ^ 2) * (q3.map fun q => (q.coeff 0) ^ 2).sum := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul, h3c.1]
      simp only [Polynomial.coeff_add, hq0_2, hq1_2, hq2_2, hq3_2, hrhs2, zero_add] at hc2
      have hq3_0 := list_sum_sq_eq_zero' q3 (fun q => q.coeff 0)
        ((mul_eq_zero.mp hc2).resolve_left (ne_of_gt hdet))
      refine ⟨fun q hq d hd => h0 q hq d (by omega),
        fun q hq d hd => h1 q hq d (by omega),
        fun q hq d hd => h2 q hq d (by omega),
        fun q hq d => ?_⟩
      by_cases hd0 : d = 0
      · rw [hd0]; exact hq3_0 q hq
      · exact h3 q hq d (by omega)
    | succ m ih =>
      intro h0 h1 h2 h3
      have h0c := sum_sq_poly_deg_le q0 (m + 1) h0
      have h1c := sum_sq_poly_deg_le q1 (m + 1) h1
      have h2c := sum_sq_poly_deg_le q2 (m + 1) h2
      have h3c := sum_sq_poly_deg_le q3 (m + 1) h3
      have h3_m1 : ∀ q ∈ q3, q.coeff (m + 1) = 0 := by
        have hc := congrArg (fun r : Polynomial K => r.coeff (2 * m + 4)) heq
        have hrhs : (Polynomial.C (x0 + 2 * x1 + x2) * Polynomial.X).coeff (2 * m + 4) = 0 := by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X, if_neg (by omega), mul_zero]
        have hq0_hi : ((q0.map fun q => q ^ 2).sum).coeff (2 * m + 4) = 0 := h0c.2 _ (by omega)
        have hq1_hi : (Polynomial.C x0 * Polynomial.X * (q1.map fun q => q ^ 2).sum).coeff (2 * m + 4) = 0 := by
          rw [mul_assoc, Polynomial.coeff_C_mul, show 2 * m + 4 = (2 * m + 3) + 1 by omega,
            Polynomial.coeff_X_mul, h1c.2 _ (by omega), mul_zero]
        have hq2_hi : (Polynomial.C x2 * Polynomial.X * (q2.map fun q => q ^ 2).sum).coeff (2 * m + 4) = 0 := by
          rw [mul_assoc, Polynomial.coeff_C_mul, show 2 * m + 4 = (2 * m + 3) + 1 by omega,
            Polynomial.coeff_X_mul, h2c.2 _ (by omega), mul_zero]
        have hq3_hi :
            (Polynomial.C (x0 * x2 - x1 ^ 2) * Polynomial.X ^ 2 * (q3.map fun q => q ^ 2).sum).coeff (2 * m + 4) =
              (x0 * x2 - x1 ^ 2) * (q3.map fun q => (q.coeff (m + 1)) ^ 2).sum := by
          rw [mul_assoc, Polynomial.coeff_C_mul, show 2 * m + 4 = (2 * (m + 1)) + 2 by omega,
            Polynomial.coeff_X_pow_mul, h3c.1]
        simp only [Polynomial.coeff_add, hq0_hi, hq1_hi, hq2_hi, hq3_hi, hrhs, zero_add] at hc
        exact list_sum_sq_eq_zero' q3 (fun q => q.coeff (m + 1))
          ((mul_eq_zero.mp hc).resolve_left (ne_of_gt hdet))
      have h3' : ∀ q ∈ q3, ∀ d > m, q.coeff d = 0 := fun q hq d hd => by
        by_cases hdeq : d = m + 1
        · rw [hdeq]; exact h3_m1 q hq
        · exact h3 q hq d (by omega)
      have h3c' := sum_sq_poly_deg_le q3 m h3'
      have h12_m1 : (∀ q ∈ q1, q.coeff (m + 1) = 0) ∧ (∀ q ∈ q2, q.coeff (m + 1) = 0) := by
        have hc := congrArg (fun r : Polynomial K => r.coeff (2 * m + 3)) heq
        have hrhs : (Polynomial.C (x0 + 2 * x1 + x2) * Polynomial.X).coeff (2 * m + 3) = 0 := by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X, if_neg (by omega), mul_zero]
        have hq0_hi : ((q0.map fun q => q ^ 2).sum).coeff (2 * m + 3) = 0 := h0c.2 _ (by omega)
        have hq1_hi :
            (Polynomial.C x0 * Polynomial.X * (q1.map fun q => q ^ 2).sum).coeff (2 * m + 3) =
              x0 * (q1.map fun q => (q.coeff (m + 1)) ^ 2).sum := by
          rw [mul_assoc, Polynomial.coeff_C_mul, show 2 * m + 3 = (2 * (m + 1)) + 1 by omega,
            Polynomial.coeff_X_mul, h1c.1]
        have hq2_hi :
            (Polynomial.C x2 * Polynomial.X * (q2.map fun q => q ^ 2).sum).coeff (2 * m + 3) =
              x2 * (q2.map fun q => (q.coeff (m + 1)) ^ 2).sum := by
          rw [mul_assoc, Polynomial.coeff_C_mul, show 2 * m + 3 = (2 * (m + 1)) + 1 by omega,
            Polynomial.coeff_X_mul, h2c.1]
        have hq3_hi :
            (Polynomial.C (x0 * x2 - x1 ^ 2) * Polynomial.X ^ 2 * (q3.map fun q => q ^ 2).sum).coeff (2 * m + 3) = 0 := by
          rw [mul_assoc, Polynomial.coeff_C_mul, show 2 * m + 3 = (2 * m + 1) + 2 by omega,
            Polynomial.coeff_X_pow_mul, h3c'.2 _ (by omega), mul_zero]
        simp only [Polynomial.coeff_add, hq0_hi, hq1_hi, hq2_hi, hq3_hi, hrhs, zero_add, add_zero] at hc
        have h1nn := list_sum_sq_nonneg' q1 (fun q => q.coeff (m + 1))
        have h2nn := list_sum_sq_nonneg' q2 (fun q => q.coeff (m + 1))
        have hs1_0 : (q1.map fun q => (q.coeff (m + 1)) ^ 2).sum = 0 := by nlinarith
        have hs2_0 : (q2.map fun q => (q.coeff (m + 1)) ^ 2).sum = 0 := by nlinarith
        exact ⟨list_sum_sq_eq_zero' q1 _ hs1_0, list_sum_sq_eq_zero' q2 _ hs2_0⟩
      have h1' : ∀ q ∈ q1, ∀ d > m, q.coeff d = 0 := fun q hq d hd => by
        by_cases hdeq : d = m + 1
        · rw [hdeq]; exact h12_m1.1 q hq
        · exact h1 q hq d (by omega)
      have h2' : ∀ q ∈ q2, ∀ d > m, q.coeff d = 0 := fun q hq d hd => by
        by_cases hdeq : d = m + 1
        · rw [hdeq]; exact h12_m1.2 q hq
        · exact h2 q hq d (by omega)
      have h1c' := sum_sq_poly_deg_le q1 m h1'
      have h2c' := sum_sq_poly_deg_le q2 m h2'
      have h0_m1 : ∀ q ∈ q0, q.coeff (m + 1) = 0 := by
        have hc := congrArg (fun r : Polynomial K => r.coeff (2 * m + 2)) heq
        have hrhs : (Polynomial.C (x0 + 2 * x1 + x2) * Polynomial.X).coeff (2 * m + 2) = 0 := by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X, if_neg (by omega), mul_zero]
        have hq0_hi : ((q0.map fun q => q ^ 2).sum).coeff (2 * m + 2) =
            (q0.map fun q => (q.coeff (m + 1)) ^ 2).sum := h0c.1
        have hq1_hi : (Polynomial.C x0 * Polynomial.X * (q1.map fun q => q ^ 2).sum).coeff (2 * m + 2) = 0 := by
          rw [mul_assoc, Polynomial.coeff_C_mul, show 2 * m + 2 = (2 * m + 1) + 1 by omega,
            Polynomial.coeff_X_mul, h1c'.2 _ (by omega), mul_zero]
        have hq2_hi : (Polynomial.C x2 * Polynomial.X * (q2.map fun q => q ^ 2).sum).coeff (2 * m + 2) = 0 := by
          rw [mul_assoc, Polynomial.coeff_C_mul, show 2 * m + 2 = (2 * m + 1) + 1 by omega,
            Polynomial.coeff_X_mul, h2c'.2 _ (by omega), mul_zero]
        have hq3_hi :
            (Polynomial.C (x0 * x2 - x1 ^ 2) * Polynomial.X ^ 2 * (q3.map fun q => q ^ 2).sum).coeff (2 * m + 2) =
              (x0 * x2 - x1 ^ 2) * (q3.map fun q => (q.coeff m) ^ 2).sum := by
          rw [mul_assoc, Polynomial.coeff_C_mul, show 2 * m + 2 = (2 * m) + 2 by omega,
            Polynomial.coeff_X_pow_mul, h3c'.1]
        simp only [Polynomial.coeff_add, hq0_hi, hq1_hi, hq2_hi, hq3_hi, hrhs, add_zero] at hc
        have h0nn := list_sum_sq_nonneg' q0 (fun q => q.coeff (m + 1))
        have h3nn := list_sum_sq_nonneg' q3 (fun q => q.coeff m)
        have hs0_0 : (q0.map fun q => (q.coeff (m + 1)) ^ 2).sum = 0 := by nlinarith
        exact list_sum_sq_eq_zero' q0 _ hs0_0
      have h0' : ∀ q ∈ q0, ∀ d > m, q.coeff d = 0 := fun q hq d hd => by
        by_cases hdeq : d = m + 1
        · rw [hdeq]; exact h0_m1 q hq
        · exact h0 q hq d (by omega)
      exact ih h0' h1' h2' h3'
  let maxDeg : List (Polynomial K) → ℕ := fun qs => qs.foldr (fun q acc => max q.natDegree acc) 0
  have hmaxDeg : ∀ qs : List (Polynomial K), ∀ q ∈ qs, ∀ d > maxDeg qs, q.coeff d = 0 := by
    intro qs; induction qs with
    | nil => intro q hq; cases hq
    | cons r rest ih =>
      intro q hq d hd
      simp only [maxDeg, List.foldr_cons] at hd
      rcases List.mem_cons.mp hq with rfl | hrm
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hd)
      · exact ih q hrm d (lt_of_le_of_lt (le_max_right _ _) hd)
  let N := max (max (maxDeg q0) (maxDeg q1)) (max (maxDeg q2) (maxDeg q3))
  exact hdesc N
    (fun q hq d hd => hmaxDeg q0 q hq d (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hd))
    (fun q hq d hd => hmaxDeg q1 q hq d (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hd))
    (fun q hq d hd => hmaxDeg q2 q hq d (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hd))
    (fun q hq d hd => hmaxDeg q3 q hq d (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hd))

private lemma finsupp_degree_fin3 (e : Fin 3 →₀ ℕ) :
    Finsupp.degree e = e 0 + e 1 + e 2 := by
  rw [Finsupp.degree_apply]
  have hsub : ∑ i ∈ e.support, e i = ∑ i : Fin 3, e i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
  rw [hsub, Fin.sum_univ_three]

private lemma homogeneousComponent_monomial_eq' {σ K : Type*} [DecidableEq σ] [CommRing K]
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

private lemma mvSos_const_of_all_const {K : Type*} [CommRing K]
    (fs : List (MvPolynomial (Fin 3) K))
    (hfs : ∀ f ∈ fs, f = MvPolynomial.C (f.coeff 0)) :
    ∃ r : K, mvSos fs = MvPolynomial.C r := by
  induction fs with
  | nil => exact ⟨0, by simp [mvSos_nil]⟩
  | cons f rest ih =>
    obtain ⟨r, hr⟩ := ih fun g hg => hfs g (List.mem_cons_of_mem _ hg)
    refine ⟨(f.coeff 0) ^ 2 + r, ?_⟩
    rw [mvSos_cons, hr, map_add, map_pow]
    congr 1
    exact congrArg (· ^ 2) (hfs f (by simp))

private lemma mvSos_zero_of_all_zero {K : Type*} [CommRing K]
    (fs : List (MvPolynomial (Fin 3) K)) (hfs : ∀ f ∈ fs, f = 0) :
    mvSos fs = 0 := by
  induction fs with
  | nil => simp [mvSos_nil]
  | cons f rest ih =>
    rw [mvSos_cons, hfs f (by simp), ih fun g hg => hfs g (List.mem_cons_of_mem _ hg)]
    ring

/-- **H3-Generic2x2 Refuted Unconditionally Over Every Linearly Ordered Field `K`:**
NO finite SOS lists `s0, s1, s2, s3` over `K[a, b, c]` satisfy
`mvSos s0 + a * mvSos s1 + c * mvSos s2 + (a * c - b^2) * mvSos s3 = a + 2 * b + c`.
Together with `generic_2x2_linear_mem_matrix_module`, the polynomial `a + 2 b + c`
witnesses noncontainment `M_G ⊈ M(a, c, a c - b^2)` of the matrix LMI module
in the scalar principal-minor quadratic module. -/
theorem generic_2x2_linear_not_mem_minor_quad_module
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s0 s1 s2 s3 : List (MvPolynomial (Fin 3) K)) :
    let a : MvPolynomial (Fin 3) K := MvPolynomial.X 0
    let b : MvPolynomial (Fin 3) K := MvPolynomial.X 1
    let c : MvPolynomial (Fin 3) K := MvPolynomial.X 2
    mvSos s0 + a * mvSos s1 + c * mvSos s2 + (a * c - b ^ 2) * mvSos s3 ≠ a + 2 * b + c := by
  intro a b c hEq
  have hrad_deg_zero : ∀ x0 x1 x2 : K,
      1 ≤ x0 → x0 ≤ 2 → 0 ≤ x1 → x1 ≤ 1 / 2 → 1 ≤ x2 → x2 ≤ 2 →
      (∀ f ∈ s0, ∀ d ≥ 1, MvPolynomial.eval ![x0, x1, x2] (MvPolynomial.homogeneousComponent d f) = 0) ∧
      (∀ f ∈ s1, ∀ d ≥ 1, MvPolynomial.eval ![x0, x1, x2] (MvPolynomial.homogeneousComponent d f) = 0) ∧
      (∀ f ∈ s2, ∀ d ≥ 1, MvPolynomial.eval ![x0, x1, x2] (MvPolynomial.homogeneousComponent d f) = 0) ∧
      (∀ f ∈ s3, ∀ d : ℕ, MvPolynomial.eval ![x0, x1, x2] (MvPolynomial.homogeneousComponent d f) = 0) := by
    intro x0 x1 x2 hx0a hx0b hx1a hx1b hx2a hx2b
    let rad : MvPolynomial (Fin 3) K →+* Polynomial K :=
      MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C ((![x0, x1, x2] : Fin 3 → K) i) * Polynomial.X)
    have hrad_hom : ∀ (p : MvPolynomial (Fin 3) K) (d : ℕ),
        (rad p).coeff d = MvPolynomial.eval ![x0, x1, x2] (MvPolynomial.homogeneousComponent d p) := by
      intro p d
      induction p using MvPolynomial.induction_on' with
      | monomial e r =>
        have hrad_m : rad (MvPolynomial.monomial e r) =
            Polynomial.C (r * (x0 ^ e 0 * x1 ^ e 1 * x2 ^ e 2)) * Polynomial.X ^ (e 0 + e 1 + e 2) := by
          have h1 : rad (MvPolynomial.monomial e r) =
              Polynomial.C r * ∏ i : Fin 3,
                (Polynomial.C ((![x0, x1, x2] : Fin 3 → K) i) * Polynomial.X) ^ e i := by
            change MvPolynomial.eval₂ Polynomial.C
              (fun i => Polynomial.C ((![x0, x1, x2] : Fin 3 → K) i) * Polynomial.X)
              (MvPolynomial.monomial e r) = _
            rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype]
            intro i; simp
          rw [h1, Fin.prod_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            mul_pow, map_mul, map_pow]
          rw [pow_add, pow_add]
          ring
        have hsum_e : Finsupp.degree e = e 0 + e 1 + e 2 := finsupp_degree_fin3 e
        rw [hrad_m, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          homogeneousComponent_monomial_eq', hsum_e]
        by_cases h : e 0 + e 1 + e 2 = d
        · rw [if_pos h.symm, if_pos h, mul_one,
            MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        · rw [if_neg (Ne.symm h), if_neg h, mul_zero, map_zero]
      | add p q ihp ihq =>
        rw [map_add, Polynomial.coeff_add, map_add, map_add, ihp, ihq]
    have hrad_eq := congrArg rad hEq
    have hrad_rhs : rad (a + 2 * b + c) = Polynomial.C (x0 + 2 * x1 + x2) * Polynomial.X := by
      simp only [rad, a, b, c, map_add, map_mul, map_ofNat, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hrad_a : rad a = Polynomial.C x0 * Polynomial.X := by simp [rad, a]
    have hrad_c : rad c = Polynomial.C x2 * Polynomial.X := by simp [rad, c]
    have hrad_det : rad (a * c - b ^ 2) = Polynomial.C (x0 * x2 - x1 ^ 2) * Polynomial.X ^ 2 := by
      simp only [rad, a, b, c, map_sub, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have heq_uni :
        (((s0.map rad).map fun q => q ^ 2).sum) +
        Polynomial.C x0 * Polynomial.X * (((s1.map rad).map fun q => q ^ 2).sum) +
        Polynomial.C x2 * Polynomial.X * (((s2.map rad).map fun q => q ^ 2).sum) +
        Polynomial.C (x0 * x2 - x1 ^ 2) * Polynomial.X ^ 2 * (((s3.map rad).map fun q => q ^ 2).sum) =
          Polynomial.C (x0 + 2 * x1 + x2) * Polynomial.X := by
      simpa only [map_add, map_mul, map_mvSos, hrad_a, hrad_c, hrad_det, hrad_rhs] using hrad_eq
    have hres := uni_radial_kill (by linarith) (by linarith) (by nlinarith)
      (s0.map rad) (s1.map rad) (s2.map rad) (s3.map rad) heq_uni
    refine ⟨fun f hf d hd => ?_, fun f hf d hd => ?_, fun f hf d hd => ?_, fun f hf d => ?_⟩
    · rw [← hrad_hom]; exact hres.1 (rad f) (List.mem_map_of_mem hf) d hd
    · rw [← hrad_hom]; exact hres.2.1 (rad f) (List.mem_map_of_mem hf) d hd
    · rw [← hrad_hom]; exact hres.2.2.1 (rad f) (List.mem_map_of_mem hf) d hd
    · rw [← hrad_hom]; exact hres.2.2.2 (rad f) (List.mem_map_of_mem hf) d
  have hconst_of_hom : ∀ p : MvPolynomial (Fin 3) K,
      (∀ d ≥ 1, MvPolynomial.homogeneousComponent d p = 0) →
      p = MvPolynomial.C (p.coeff 0) := by
    intro p hp
    ext e
    by_cases he : e = 0
    · subst he; simp
    · rw [MvPolynomial.coeff_C, if_neg (Ne.symm he)]
      have hdeg_pos : 1 ≤ Finsupp.degree e := by
        have hne : e 0 ≠ 0 ∨ e 1 ≠ 0 ∨ e 2 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply he
          ext i; fin_cases i <;> simp [hall]
        rw [finsupp_degree_fin3]
        omega
      have hc := congrArg (fun r => r.coeff e) (hp (Finsupp.degree e) hdeg_pos)
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero] at hc
      exact hc
  have hzero_of_hom : ∀ p : MvPolynomial (Fin 3) K,
      (∀ d : ℕ, MvPolynomial.homogeneousComponent d p = 0) → p = 0 := by
    intro p hp
    ext e
    have hc := congrArg (fun r => r.coeff e) (hp (Finsupp.degree e))
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero] at hc
    simpa using hc
  have hs0_const : ∀ f ∈ s0, f = MvPolynomial.C (f.coeff 0) := fun f hf =>
    hconst_of_hom f fun d hd => mvPoly3_eq_zero_of_eval_zero_on_pd_cube _ fun x0 x1 x2 h1 h2 h3 h4 h5 h6 =>
      (hrad_deg_zero x0 x1 x2 h1 h2 h3 h4 h5 h6).1 f hf d hd
  have hs1_const : ∀ f ∈ s1, f = MvPolynomial.C (f.coeff 0) := fun f hf =>
    hconst_of_hom f fun d hd => mvPoly3_eq_zero_of_eval_zero_on_pd_cube _ fun x0 x1 x2 h1 h2 h3 h4 h5 h6 =>
      (hrad_deg_zero x0 x1 x2 h1 h2 h3 h4 h5 h6).2.1 f hf d hd
  have hs2_const : ∀ f ∈ s2, f = MvPolynomial.C (f.coeff 0) := fun f hf =>
    hconst_of_hom f fun d hd => mvPoly3_eq_zero_of_eval_zero_on_pd_cube _ fun x0 x1 x2 h1 h2 h3 h4 h5 h6 =>
      (hrad_deg_zero x0 x1 x2 h1 h2 h3 h4 h5 h6).2.2.1 f hf d hd
  have hs3_zero : ∀ f ∈ s3, f = 0 := fun f hf =>
    hzero_of_hom f fun d => mvPoly3_eq_zero_of_eval_zero_on_pd_cube _ fun x0 x1 x2 h1 h2 h3 h4 h5 h6 =>
      (hrad_deg_zero x0 x1 x2 h1 h2 h3 h4 h5 h6).2.2.2 f hf d
  obtain ⟨r0, hr0⟩ := mvSos_const_of_all_const s0 hs0_const
  obtain ⟨r1, hr1⟩ := mvSos_const_of_all_const s1 hs1_const
  obtain ⟨r2, hr2⟩ := mvSos_const_of_all_const s2 hs2_const
  rw [hr0, hr1, hr2, mvSos_zero_of_all_zero s3 hs3_zero, mul_zero, add_zero] at hEq
  -- Evaluate at `(0, 1, 0)` vs `(0, 0, 0)`: LHS is constant `r0` at both points, RHS is `2` vs `0`!
  have hev0 := congrArg (MvPolynomial.eval ![0, 0, 0]) hEq
  have hev1 := congrArg (MvPolynomial.eval ![0, 1, 0]) hEq
  simp [a, b, c] at hev0 hev1
  linarith

/-! ## Section 4: Non-Squarefree Root & Unpermuted Bareiss Obstructions (H4 & H5) -/

/-- **H4-NonSquarefreeBracket Refuted:**
For the modulus `m(T) = (T - 1)^2` over ANY linearly ordered field `K`,
`m(1) = 0`, yet NO rational bracket `[lo, hi]` satisfies `m(lo) * m(hi) < 0`.
This proves that strict sign-change isolation (Format A) cannot certify an
even-multiplicity root of the supplied modulus (requiring squarefree reduction
or Format B Tarski query at such roots). -/
theorem non_squarefree_even_root_no_sign_change_bracket
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ((1 : K) - 1) ^ 2 = 0 ∧ ∀ lo hi : K, ¬ (((lo - 1) ^ 2) * ((hi - 1) ^ 2) < 0) := by
  refine ⟨by ring, fun lo hi hlt => ?_⟩
  have hnn : 0 ≤ (lo - 1) ^ 2 * (hi - 1) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-- **H5-UnpermutedBareiss Refuted:**
The diagonal matrix `diag(0, 1, 1, 1)` is PSD over every linearly ordered field `K`
yet has zero leading `(0, 0)` pivot, so unpermuted leading-pivot Bareiss fails at
index 0 while symmetric permutation `[1, 2, 3, 0]` places the zero row last. -/
theorem diag_0111_psd_with_zero_leading_pivot
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    let B : Matrix (Fin 4) (Fin 4) K :=
      ![![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
    B 0 0 = 0 ∧ ∀ v : Fin 4 → K, 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, v i * B i j * v j := by
  intro B
  refine ⟨rfl, fun v => ?_⟩
  have h : ∑ i : Fin 4, ∑ j : Fin 4, v i * B i j * v j = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    simp only [B, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [h]
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

end Max.Hypotheses.Lmi.AllMinorPreorderingAndSchurLift
