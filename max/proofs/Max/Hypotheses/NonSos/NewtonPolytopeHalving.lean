import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complex-Free Newton-Polytope Halving for Multivariate Sums of Squares

Establishes the general `n`-variable Newton-polytope halving theorem for sums of
squares in `MvPolynomial (Fin n) ℝ` (zero `Complex`, zero spectral theorems, zero
real algebraic geometry), together with concrete exponent constructors (`exp2`,
`exp3`, `exp4`) and diagonal-uniqueness coefficient extractors reused by the
all-degree non-SOS obstruction modules:

1. `mvSos_eq_zero_iff`: `∑ p_k^2 = 0 ↔ ∀ k, p_k = 0` in `MvPolynomial (Fin n) ℝ`.
2. `newton_polytope_sos_half`: if every exponent `β` in `supp(∑ p_k^2)`
   satisfies `expWeight w β ≤ M`, then every exponent `α` in `supp(p_k)`
   satisfies `2 * expWeight w α ≤ M` for every summand `p_k`.
-/

namespace Max.Hypotheses.NonSos.NewtonPolytopeHalving

open scoped BigOperators

set_option autoImplicit false

/-! ## Section 1: Lexicographic Extremality and Newton-Polytope Halving -/

/-- Sum of squares of a finite list of `n`-variable real polynomials. -/
noncomputable def mvSos {n : ℕ} (ps : List (MvPolynomial (Fin n) ℝ)) :
    MvPolynomial (Fin n) ℝ :=
  (ps.map (fun p => p ^ 2)).sum

/-- Linear weight `∑ i, w i * α i` of an exponent vector `α : Fin n →₀ ℕ`. -/
def expWeight {n : ℕ} (w : Fin n → ℤ) (α : Fin n →₀ ℕ) : ℤ :=
  ∑ i : Fin n, w i * (α i : ℤ)

lemma expWeight_add {n : ℕ} (w : Fin n → ℤ) (α β : Fin n →₀ ℕ) :
    expWeight w (α + β) = expWeight w α + expWeight w β := by
  unfold expWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finsupp.add_apply, Nat.cast_add]
  ring

/-- Strict lexicographic order on exponent vectors `Fin n →₀ ℕ`. -/
def expLt {n : ℕ} (α β : Fin n →₀ ℕ) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j < i → α j = β j) ∧ α i < β i

/-- Weak lexicographic order on exponent vectors `Fin n →₀ ℕ`. -/
def expLe {n : ℕ} (α β : Fin n →₀ ℕ) : Prop :=
  α = β ∨ expLt α β

private lemma expLt_trans {n : ℕ} {α β γ : Fin n →₀ ℕ}
    (h1 : expLt α β) (h2 : expLt β γ) : expLt α γ := by
  rcases h1 with ⟨i, hi_eq, hi_lt⟩
  rcases h2 with ⟨k, hk_eq, hk_lt⟩
  rcases lt_trichotomy i k with hik | rfl | hki
  · refine ⟨i, fun j hj => (hi_eq j hj).trans (hk_eq j (lt_trans hj hik)), ?_⟩
    rw [← hk_eq i hik]
    exact hi_lt
  · exact ⟨i, fun j hj => (hi_eq j hj).trans (hk_eq j hj), lt_trans hi_lt hk_lt⟩
  · refine ⟨k, fun j hj => (hi_eq j (lt_trans hj hki)).trans (hk_eq j hj), ?_⟩
    rw [hi_eq k hki]
    exact hk_lt

private lemma expLt_trichotomy {n : ℕ} (α β : Fin n →₀ ℕ) :
    expLt α β ∨ α = β ∨ expLt β α := by
  by_cases heq : α = β
  · exact Or.inr (Or.inl heq)
  · have hne : ∃ i : Fin n, α i ≠ β i := by
      by_contra hall
      push Not at hall
      exact heq (Finsupp.ext hall)
    let S : Finset (Fin n) := Finset.univ.filter (fun i => α i ≠ β i)
    have hS : S.Nonempty := by
      rcases hne with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i := S.min' hS
    have hi_mem : i ∈ S := Finset.min'_mem S hS
    have hi_ne : α i ≠ β i := (Finset.mem_filter.mp hi_mem).2
    have hprev : ∀ j : Fin n, j < i → α j = β j := by
      intro j hj
      by_contra hne_j
      have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩
      exact not_le_of_gt hj (Finset.min'_le S j hj_mem)
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · exact Or.inl ⟨i, hprev, hlt⟩
    · exact Or.inr (Or.inr ⟨i, fun j hj => (hprev j hj).symm, hgt⟩)

private lemma expLe_add_eq_self {n : ℕ} {α β γ : Fin n →₀ ℕ}
    (hα : expLe α γ) (hβ : expLe β γ) (hsum : α + β = γ + γ) :
    α = γ ∧ β = γ := by
  have hnot : ∀ u v : Fin n →₀ ℕ, expLt u γ → expLe v γ → u + v ≠ γ + γ := by
    intro u v hu hv heq
    rcases hu with ⟨i, hi_eq, hi_lt⟩
    rcases hv with rfl | ⟨k, hk_eq, hk_lt⟩
    · have := congrFun (congrArg DFunLike.coe heq) i
      simp only [Finsupp.add_apply] at this
      omega
    · rcases lt_trichotomy i k with hik | rfl | hki
      · have hk' : v i = γ i := hk_eq i hik
        have := congrFun (congrArg DFunLike.coe heq) i
        simp only [Finsupp.add_apply] at this
        omega
      · have := congrFun (congrArg DFunLike.coe heq) i
        simp only [Finsupp.add_apply] at this
        omega
      · have hi' : u k = γ k := hi_eq k hki
        have := congrFun (congrArg DFunLike.coe heq) k
        simp only [Finsupp.add_apply] at this
        omega
  rcases hα with hαeq | hαlt
  · subst hαeq
    rcases hβ with hβeq | hβlt
    · exact ⟨rfl, hβeq⟩
    · exact False.elim (hnot β α hβlt (Or.inl rfl) (by rw [add_comm]; exact hsum))
  · exact False.elim (hnot α β hαlt hβ hsum)

/-- Combined weight-then-lexicographic weak order. -/
private def wLexLe {n : ℕ} (w : Fin n → ℤ) (α β : Fin n →₀ ℕ) : Prop :=
  expWeight w α < expWeight w β ∨ (expWeight w α = expWeight w β ∧ expLe α β)

private lemma wLexLe_refl {n : ℕ} (w : Fin n → ℤ) (α : Fin n →₀ ℕ) :
    wLexLe w α α :=
  Or.inr ⟨rfl, Or.inl rfl⟩

private lemma wLexLe_trans {n : ℕ} {w : Fin n → ℤ} {α β γ : Fin n →₀ ℕ}
    (h1 : wLexLe w α β) (h2 : wLexLe w β γ) : wLexLe w α γ := by
  rcases h1 with h1lt | ⟨h1eq, h1le⟩
  · rcases h2 with h2lt | ⟨h2eq, _⟩
    · exact Or.inl (lt_trans h1lt h2lt)
    · exact Or.inl (h2eq ▸ h1lt)
  · rcases h2 with h2lt | ⟨h2eq, h2le⟩
    · exact Or.inl (h1eq.symm ▸ h2lt)
    · refine Or.inr ⟨h1eq.trans h2eq, ?_⟩
      rcases h1le with rfl | h1lt
      · exact h2le
      · rcases h2le with rfl | h2lt
        · exact Or.inr h1lt
        · exact Or.inr (expLt_trans h1lt h2lt)

private lemma wLexLe_total {n : ℕ} (w : Fin n → ℤ) (α β : Fin n →₀ ℕ) :
    wLexLe w α β ∨ wLexLe w β α := by
  rcases lt_trichotomy (expWeight w α) (expWeight w β) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases expLt_trichotomy α β with h | rfl | h
    · exact Or.inl (Or.inr ⟨heq, Or.inr h⟩)
    · exact Or.inl (Or.inr ⟨heq, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, Or.inr h⟩)
  · exact Or.inr (Or.inl hgt)

private lemma exists_max_wLex {n : ℕ} (w : Fin n → ℤ) (S : Finset (Fin n →₀ ℕ))
    (hS : S.Nonempty) :
    ∃ α ∈ S, ∀ β ∈ S, wLexLe w β α := by
  classical
  induction S using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm_mem, hm_max⟩ := ih hs
      rcases wLexLe_total w a m with ham | hma
      · refine ⟨m, Finset.mem_insert_of_mem hm_mem, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact ham
        · exact hm_max b hbs
      · refine ⟨a, Finset.mem_insert_self a s, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with hba | hbs
        · rw [hba]; exact wLexLe_refl w a
        · exact wLexLe_trans (hm_max b hbs) hma
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun b hb => by
        rw [Finset.mem_singleton.mp hb]; exact wLexLe_refl w a⟩

/-- Sum of squares of a finite list of real numbers is nonnegative. -/
lemma list_sum_sq_nonneg (xs : List ℝ) : 0 ≤ (xs.map (fun x => x ^ 2)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (sq_nonneg a) ih

private lemma list_sum_sq_pos_of_mem_ne_zero {xs : List ℝ} {a : ℝ}
    (ha : a ∈ xs) (hne : a ≠ 0) :
    0 < (xs.map (fun x => x ^ 2)).sum := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne) (list_sum_sq_nonneg xs)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg b) (ih hmem)

/-- Sum of squares of a list of real numbers vanishes iff every entry vanishes. -/
lemma list_sum_sq_eq_zero_iff (xs : List ℝ) :
    (xs.map (fun x => x ^ 2)).sum = 0 ↔ ∀ x ∈ xs, x = 0 := by
  constructor
  · intro h x hx
    by_contra hne
    have hpos := list_sum_sq_pos_of_mem_ne_zero hx hne
    linarith
  · intro h
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, h a (by simp), zero_pow (by norm_num : 2 ≠ 0),
        zero_add]
      exact ih (fun y hy => h y (by simp [hy]))

/-- Coefficient of `mvSos ps` at exponent `γ`. -/
lemma mvSos_coeff {n : ℕ} (ps : List (MvPolynomial (Fin n) ℝ)) (γ : Fin n →₀ ℕ) :
    MvPolynomial.coeff γ (mvSos ps) = (ps.map (fun p => MvPolynomial.coeff γ (p ^ 2))).sum := by
  induction ps with
  | nil => simp [mvSos]
  | cons p ps ih =>
    have hcons : mvSos (p :: ps) = p ^ 2 + mvSos ps := by simp [mvSos]
    rw [hcons, MvPolynomial.coeff_add, ih]
    simp

/-- If `γ` has a unique representation `δ + δ` among pairs of support exponents of every `p ∈ ps`,
then `coeff γ (mvSos ps) = ∑ (coeff δ p)^2`. -/
lemma mvSos_coeff_unique_diag {n : ℕ} (ps : List (MvPolynomial (Fin n) ℝ))
    (γ δ : Fin n →₀ ℕ) (hγ : δ + δ = γ)
    (huniq : ∀ p ∈ ps, ∀ α β : Fin n →₀ ℕ,
      α ∈ p.support → β ∈ p.support → α + β = γ → α = δ ∧ β = δ) :
    MvPolynomial.coeff γ (mvSos ps) = (ps.map (fun p => (MvPolynomial.coeff δ p) ^ 2)).sum := by
  rw [mvSos_coeff]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    have hp : MvPolynomial.coeff γ (p ^ 2) = (MvPolynomial.coeff δ p) ^ 2 := by
      rw [sq, MvPolynomial.coeff_mul]
      have hmem : (δ, δ) ∈ Finset.antidiagonal γ := Finset.mem_antidiagonal.mpr hγ
      rw [Finset.sum_eq_single (δ, δ)]
      · ring
      · intro x hx hne
        have hsum : x.1 + x.2 = γ := Finset.mem_antidiagonal.mp hx
        by_cases h1 : x.1 ∈ p.support
        · by_cases h2 : x.2 ∈ p.support
          · obtain ⟨hx1, hx2⟩ := huniq p (by simp) x.1 x.2 h1 h2 hsum
            exact False.elim (hne (Prod.ext hx1 hx2))
          · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
        · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
      · intro habs; exact False.elim (habs hmem)
    rw [hp, ih (fun q hq => huniq q (by simp [hq]))]

private lemma mem_foldr_support {n : ℕ} (ps : List (MvPolynomial (Fin n) ℝ)) (β : Fin n →₀ ℕ) :
    β ∈ ps.foldr (fun p acc => p.support ∪ acc) ∅ ↔ ∃ p ∈ ps, β ∈ p.support := by
  classical
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons]
    constructor
    · intro h
      rcases h with hp | hrest
      · exact ⟨p, Or.inl rfl, hp⟩
      · obtain ⟨q, hq, hβ⟩ := ih.mp hrest
        exact ⟨q, Or.inr hq, hβ⟩
    · rintro ⟨q, rfl | hq, hβ⟩
      · exact Or.inl hβ
      · exact Or.inr (ih.mpr ⟨q, hq, hβ⟩)

/-- Key extremal theorem: if `S = ⋃_{p ∈ ps} p.support` is nonempty and `α* ∈ S` is
maximum under `wLexLe w`, then `α* + α* ∈ (mvSos ps).support`. -/
private lemma mvSos_max_wLex_mem_support {n : ℕ} (w : Fin n → ℤ)
    (ps : List (MvPolynomial (Fin n) ℝ))
    (hnonempty : ∃ p ∈ ps, p.support.Nonempty) :
    ∃ α : Fin n →₀ ℕ,
      (∀ p ∈ ps, ∀ β ∈ p.support, wLexLe w β α) ∧
      (α + α) ∈ (mvSos ps).support := by
  classical
  let S : Finset (Fin n →₀ ℕ) := ps.foldr (fun p acc => p.support ∪ acc) ∅
  have hmemS : ∀ β, β ∈ S ↔ ∃ p ∈ ps, β ∈ p.support := mem_foldr_support ps
  have hS_ne : S.Nonempty := by
    obtain ⟨p, hp, α, hα⟩ := hnonempty
    exact ⟨α, (hmemS α).mpr ⟨p, hp, hα⟩⟩
  obtain ⟨α, hαS, hα_max⟩ := exists_max_wLex w S hS_ne
  obtain ⟨p0, hp0_mem, hp0_supp⟩ := (hmemS α).mp hαS
  have hall : ∀ p ∈ ps, ∀ β ∈ p.support, wLexLe w β α := fun p hp β hβ =>
    hα_max β ((hmemS β).mpr ⟨p, hp, hβ⟩)
  have huniq : ∀ p ∈ ps, ∀ u v : Fin n →₀ ℕ,
      u ∈ p.support → v ∈ p.support → u + v = α + α → u = α ∧ v = α := by
    intro p hp u v hu hv huv
    have hu_le := hall p hp u hu
    have hv_le := hall p hp v hv
    have hweq : expWeight w u + expWeight w v = expWeight w α + expWeight w α := by
      rw [← expWeight_add, huv, expWeight_add]
    have hu_w : expWeight w u ≤ expWeight w α := by
      rcases hu_le with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
    have hv_w : expWeight w v ≤ expWeight w α := by
      rcases hv_le with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
    have hu_weq : expWeight w u = expWeight w α := by omega
    have hv_weq : expWeight w v = expWeight w α := by omega
    have hu_lex : expLe u α := by
      rcases hu_le with hlt | ⟨_, hlex⟩
      · omega
      · exact hlex
    have hv_lex : expLe v α := by
      rcases hv_le with hlt | ⟨_, hlex⟩
      · omega
      · exact hlex
    exact expLe_add_eq_self hu_lex hv_lex huv
  have hcoeff := mvSos_coeff_unique_diag ps (α + α) α rfl huniq
  have hpos : 0 < MvPolynomial.coeff (α + α) (mvSos ps) := by
    rw [hcoeff]
    have hmap :
        (ps.map (fun p => (MvPolynomial.coeff α p) ^ 2)) =
        ((ps.map (fun p => MvPolynomial.coeff α p)).map (fun x => x ^ 2)) := by
      simp [List.map_map]
    rw [hmap]
    exact list_sum_sq_pos_of_mem_ne_zero (List.mem_map_of_mem hp0_mem)
      (MvPolynomial.mem_support_iff.mp hp0_supp)
  exact ⟨α, hall, MvPolynomial.mem_support_iff.mpr (ne_of_gt hpos)⟩

/-- **Zero-SOS Rigidity:** in `MvPolynomial (Fin n) ℝ`, `∑ p_k^2 = 0` iff every `p_k = 0`. -/
theorem mvSos_eq_zero_iff {n : ℕ} (ps : List (MvPolynomial (Fin n) ℝ)) :
    mvSos ps = 0 ↔ ∀ p ∈ ps, p = 0 := by
  constructor
  · intro h0 p hp
    by_contra hpne
    have hne : p.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hpne (MvPolynomial.support_eq_empty.mp hemp)
    obtain ⟨α, _, hmem⟩ := mvSos_max_wLex_mem_support (fun _ => 0) ps ⟨p, hp, hne⟩
    rw [h0, MvPolynomial.support_zero] at hmem
    simp at hmem
  · intro hall
    induction ps with
    | nil => simp [mvSos]
    | cons p ps ih =>
      have hcons : mvSos (p :: ps) = p ^ 2 + mvSos ps := by simp [mvSos]
      rw [hcons, hall p (by simp), zero_pow (by norm_num : 2 ≠ 0), zero_add]
      exact ih (fun q hq => hall q (by simp [hq]))

/-- **General `n`-Variable Newton-Polytope Halving Theorem for SOS:**
If every exponent `β` in the support of `f = ∑ p_k^2` satisfies `∑ w_i β_i ≤ M`,
then every exponent `α` in the support of every summand `p_k` satisfies `2 * ∑ w_i α_i ≤ M`. -/
theorem newton_polytope_sos_half {n : ℕ} {ps : List (MvPolynomial (Fin n) ℝ)}
    (w : Fin n → ℤ) (M : ℤ)
    (hbound : ∀ β ∈ (mvSos ps).support, expWeight w β ≤ M) :
    ∀ p ∈ ps, ∀ α ∈ p.support, 2 * expWeight w α ≤ M := by
  intro p hp α hα
  obtain ⟨αmax, hmax, hmem⟩ := mvSos_max_wLex_mem_support w ps ⟨p, hp, ⟨α, hα⟩⟩
  have h2le : expWeight w (αmax + αmax) ≤ M := hbound _ hmem
  rw [expWeight_add] at h2le
  have hle : expWeight w α ≤ expWeight w αmax := by
    rcases hmax p hp α hα with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  omega

/-! ## Section 2: Helper Constructors for Concrete Multivariate Exponents -/

/-- If no pair of support exponents of any `p ∈ ps` sums to `γ`, then `coeff γ (mvSos ps) = 0`. -/
lemma coeff_mvSos_eq_zero_of_no_pair {n : ℕ} (ps : List (MvPolynomial (Fin n) ℝ))
    (γ : Fin n →₀ ℕ)
    (hno : ∀ p ∈ ps, ∀ α β : Fin n →₀ ℕ, α ∈ p.support → β ∈ p.support → α + β ≠ γ) :
    MvPolynomial.coeff γ (mvSos ps) = 0 := by
  rw [mvSos_coeff]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    have hp : MvPolynomial.coeff γ (p ^ 2) = 0 := by
      rw [sq, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hsum : x.1 + x.2 = γ := Finset.mem_antidiagonal.mp hx
      by_cases h1 : x.1 ∈ p.support
      · by_cases h2 : x.2 ∈ p.support
        · exact False.elim (hno p (by simp) x.1 x.2 h1 h2 hsum)
        · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
    rw [hp, zero_add]
    exact ih (fun q hq => hno q (by simp [hq]))

/-- Exponent `Finsupp` constructor on `Fin 2`. -/
noncomputable def exp2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b]

/-- Exponent `Finsupp` constructor on `Fin 3`. -/
noncomputable def exp3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b, c]

/-- Exponent `Finsupp` constructor on `Fin 4`. -/
noncomputable def exp4 (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b, c, d]

@[simp] lemma exp2_apply_0 (a b : ℕ) : exp2 a b 0 = a := rfl
@[simp] lemma exp2_apply_1 (a b : ℕ) : exp2 a b 1 = b := rfl
@[simp] lemma exp3_apply_0 (a b c : ℕ) : exp3 a b c 0 = a := rfl
@[simp] lemma exp3_apply_1 (a b c : ℕ) : exp3 a b c 1 = b := rfl
@[simp] lemma exp3_apply_2 (a b c : ℕ) : exp3 a b c 2 = c := rfl
@[simp] lemma exp4_apply_0 (a b c d : ℕ) : exp4 a b c d 0 = a := rfl
@[simp] lemma exp4_apply_1 (a b c d : ℕ) : exp4 a b c d 1 = b := rfl
@[simp] lemma exp4_apply_2 (a b c d : ℕ) : exp4 a b c d 2 = c := rfl
@[simp] lemma exp4_apply_3 (a b c d : ℕ) : exp4 a b c d 3 = d := rfl

lemma exp2_ext {α : Fin 2 →₀ ℕ} {a b : ℕ} (h0 : α 0 = a) (h1 : α 1 = b) :
    α = exp2 a b := by
  ext i; fin_cases i <;> assumption

lemma exp3_ext {α : Fin 3 →₀ ℕ} {a b c : ℕ} (h0 : α 0 = a) (h1 : α 1 = b) (h2 : α 2 = c) :
    α = exp3 a b c := by
  ext i; fin_cases i <;> assumption

lemma exp4_ext {α : Fin 4 →₀ ℕ} {a b c d : ℕ}
    (h0 : α 0 = a) (h1 : α 1 = b) (h2 : α 2 = c) (h3 : α 3 = d) :
    α = exp4 a b c d := by
  ext i; fin_cases i <;> assumption

lemma exp3_eq_iff (a1 b1 c1 a2 b2 c2 : ℕ) :
    exp3 a1 b1 c1 = exp3 a2 b2 c2 ↔ a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun (congrArg DFunLike.coe h) 0,
           by simpa using congrFun (congrArg DFunLike.coe h) 1,
           by simpa using congrFun (congrArg DFunLike.coe h) 2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

lemma eval_monomial_exp2 (a b : ℕ) (c x y : ℝ) :
    MvPolynomial.eval ![x, y] (MvPolynomial.monomial (exp2 a b) c) = c * (x ^ a * y ^ b) := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp

lemma eval_monomial_exp3 (a b c : ℕ) (coeff x y z : ℝ) :
    MvPolynomial.eval ![x, y, z] (MvPolynomial.monomial (exp3 a b c) coeff) =
      coeff * (x ^ a * y ^ b * z ^ c) := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three]
  simp

lemma eval_monomial_exp4 (a b c d : ℕ) (coeff : ℝ) (u : Fin 4 → ℝ) :
    MvPolynomial.eval u (MvPolynomial.monomial (exp4 a b c d) coeff) =
      coeff * (u 0 ^ a * u 1 ^ b * u 2 ^ c * u 3 ^ d) := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_four]
  simp [mul_assoc]

end Max.Hypotheses.NonSos.NewtonPolytopeHalving
