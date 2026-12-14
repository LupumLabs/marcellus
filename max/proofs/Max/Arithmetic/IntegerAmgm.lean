import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Canonical
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Root-free integer-weight Cauchy AM-GM and SONC circuit nonnegativity

Proves the cleared integer-exponent weighted AM-GM inequality
`(∏ j, a j ^ w j) * (W : K) ^ W ≤ (∑ j, (w j : K) * a j) ^ W`
over an arbitrary strictly ordered field `K` (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`)
using Cauchy's forward-backward induction on `List K`, with zero `Real.rpow`, zero
`Real.exp`, zero `Real.log`, zero `Complex`!

Provides both:
- `amgm_circuit_nonneg`: cleared integer-exponent circuit inequality over any
  strictly ordered field `K`.
- `amgm_atom_eval_nonneg`: unconditional nonnegativity theorem over any strictly
  ordered field `K` for any decoded atom satisfying the sufficient mathematical
  predicate `AmgmAtomAccepted` (covering zero tail, positive even tail, and
  cleared integer-exponent AM-GM threshold over unbounded naturals with shared
  denominator `den > 0`).
  The fixed-stack Rust kernel `max_arith::amgm_sonc::verify_amgm_atom` additionally
  enforces bounded dimensions, canonical zero padding, and checked `u128` arithmetic
  (returning `Overflow` when intermediate powers exceed `u128`); because the
  `max-arith-direct` capture is `check_only = true` in `proofs/capture.toml`,
  connecting Rust `Accept` to `AmgmAtomAccepted` via generated Lean is left to a
  dedicated extraction bridge.
-/

namespace Max.Arithmetic.IntegerAmgm

open scoped BigOperators

set_option autoImplicit false

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma list_prod_eq_zero {l : List K} {x : K} (hx : x ∈ l) (h0 : x = 0) :
    l.prod = 0 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · simp [h0]
    · simp [ih ht]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma list_sum_flatMap {α : Type*} (f : α → List K) (l : List α) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.sum_append, ih]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma list_prod_flatMap {α : Type*} (f : α → List K) (l : List α) :
    (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.prod_append, ih]
private lemma list_prod_nonneg {l : List K} (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons]
    exact mul_nonneg (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

/-- Two-term AM-GM in cleared power form: `a * b ≤ ((a + b) / 2) ^ 2`. -/
private lemma amgm_two (a b : K) : a * b ≤ ((a + b) / 2) ^ 2 := by
  have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  nlinarith

/-- Forward step (`n → 2 n`): if AM-GM holds for every nonnegative list of length `n`,
then it holds for every nonnegative list of length `2 * n`. -/
private lemma amgm_list_double {n : ℕ} (hn : 0 < n)
    (ih : ∀ l : List K, l.length = n → (∀ x ∈ l, 0 ≤ x) →
      l.prod ≤ (l.sum / (n : K)) ^ n) :
    ∀ l : List K, l.length = 2 * n → (∀ x ∈ l, 0 ≤ x) →
      l.prod ≤ (l.sum / ((2 * n : ℕ) : K)) ^ (2 * n) := by
  intro l hlen hnn
  have hsplit : l = l.take n ++ l.drop n := (List.take_append_drop n l).symm
  set l1 := l.take n
  set l2 := l.drop n
  have hlen1 : l1.length = n := by
    simp [l1, hlen]; omega
  have hlen2 : l2.length = n := by
    simp [l2, hlen]; omega
  have hnn1 : ∀ x ∈ l1, 0 ≤ x := fun x hx => hnn x (List.mem_of_mem_take hx)
  have hnn2 : ∀ x ∈ l2, 0 ≤ x := fun x hx => hnn x (List.mem_of_mem_drop hx)
  have h1 := ih l1 hlen1 hnn1
  have h2 := ih l2 hlen2 hnn2
  set A := l1.sum / (n : K)
  set B := l2.sum / (n : K)
  have hn_pos : (0 : K) < (n : K) := Nat.cast_pos.mpr hn
  have hA_nn : 0 ≤ A := div_nonneg (List.sum_nonneg hnn1) (le_of_lt hn_pos)
  have hB_nn : 0 ≤ B := div_nonneg (List.sum_nonneg hnn2) (le_of_lt hn_pos)
  have hp1_nn : 0 ≤ l1.prod := list_prod_nonneg hnn1
  have hp2_nn : 0 ≤ l2.prod := list_prod_nonneg hnn2
  have hprod : l.prod = l1.prod * l2.prod := by
    conv_lhs => rw [hsplit]
    exact List.prod_append
  have hsum : l.sum = l1.sum + l2.sum := by
    conv_lhs => rw [hsplit]
    exact List.sum_append
  have havg : l.sum / ((2 * n : ℕ) : K) = (A + B) / 2 := by
    rw [hsum]
    dsimp only [A, B]
    have h2n : ((2 * n : ℕ) : K) = 2 * (n : K) := by push_cast; ring
    rw [h2n]
    have hn_ne : (n : K) ≠ 0 := ne_of_gt hn_pos
    field_simp [hn_ne]
  rw [hprod, havg]
  have hmul : l1.prod * l2.prod ≤ A ^ n * B ^ n :=
    mul_le_mul h1 h2 hp2_nn (pow_nonneg hA_nn n)
  have hAB : A * B ≤ ((A + B) / 2) ^ 2 := amgm_two A B
  have hAB_pow : (A * B) ^ n ≤ (((A + B) / 2) ^ 2) ^ n :=
    pow_le_pow_left₀ (mul_nonneg hA_nn hB_nn) hAB n
  calc
    l1.prod * l2.prod ≤ A ^ n * B ^ n := hmul
    _ = (A * B) ^ n := (mul_pow A B n).symm
    _ ≤ (((A + B) / 2) ^ 2) ^ n := hAB_pow
    _ = ((A + B) / 2) ^ (2 * n) := by rw [← pow_mul]

/-- Forward induction: AM-GM holds for every power-of-two length `2 ^ k`. -/
private lemma amgm_list_pow_two :
    ∀ (k : ℕ) (l : List K), l.length = 2 ^ k → (∀ x ∈ l, 0 ≤ x) →
      l.prod ≤ (l.sum / ((2 ^ k : ℕ) : K)) ^ (2 ^ k) := by
  intro k
  induction k with
  | zero =>
    intro l hlen _
    cases l with
    | nil => simp at hlen
    | cons a t =>
      cases t with
      | nil => simp
      | cons _ _ => simp at hlen
  | succ k ih =>
    intro l hlen hnn
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    rw [hpow] at hlen ⊢
    exact amgm_list_double (Nat.two_pow_pos k) ih l hlen hnn

/-- Backward step (`n + 1 → n` for `n ≥ 1`): padding by the mean `m = l.sum / n`
reduces length `n + 1` to length `n`. -/
private lemma amgm_list_pred {n : ℕ} (hn : 0 < n)
    (hnext : ∀ l : List K, l.length = n + 1 → (∀ x ∈ l, 0 ≤ x) →
      l.prod ≤ (l.sum / ((n + 1 : ℕ) : K)) ^ (n + 1)) :
    ∀ l : List K, l.length = n → (∀ x ∈ l, 0 ≤ x) →
      l.prod ≤ (l.sum / (n : K)) ^ n := by
  intro l hlen hnn
  have hn_pos : (0 : K) < (n : K) := Nat.cast_pos.mpr hn
  have hn_ne : (n : K) ≠ 0 := ne_of_gt hn_pos
  set m := l.sum / (n : K)
  have hm_nn : 0 ≤ m := div_nonneg (List.sum_nonneg hnn) (le_of_lt hn_pos)
  rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
  · have hsum0 : l.sum = 0 := by
      have : l.sum / (n : K) = 0 := hm0.symm
      rwa [div_eq_zero_iff, or_iff_left hn_ne] at this
    have hmem : ∃ x ∈ l, x = 0 := by
      cases l with
      | nil => simp at hlen; omega
      | cons a t =>
        have ha : 0 ≤ a := hnn a List.mem_cons_self
        have ht : 0 ≤ t.sum := List.sum_nonneg fun x hx => hnn x (List.mem_cons_of_mem a hx)
        simp only [List.sum_cons] at hsum0
        exact ⟨a, List.mem_cons_self, by linarith⟩
    rcases hmem with ⟨x, hx, rfl⟩
    rw [list_prod_eq_zero hx rfl]
    exact pow_nonneg hm_nn n
  · have hstep := hnext (m :: l) (by simp [hlen]) (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxl
      · exact hm_nn
      · exact hnn x hxl)
    have havg : (m :: l).sum / ((n + 1 : ℕ) : K) = m := by
      simp only [List.sum_cons]
      have hn1_ne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : ((n + 1 : ℕ) : K) = (n : K) + 1 := by push_cast; ring
      rw [hcast]
      dsimp only [m]
      have hcast_ne : (n : K) + 1 ≠ 0 := by rwa [← hcast]
      field_simp [hn_ne, hcast_ne]
      ring
    rw [List.prod_cons, havg, pow_succ'] at hstep
    exact le_of_mul_le_mul_left hstep hm_pos

/-- **Cauchy Forward-Backward AM-GM on Lists** (over any ordered field `K`,
zero roots, zero `exp`/`log`). -/
theorem cauchy_amgm_list {l : List K} (hne : l ≠ []) (hnn : ∀ x ∈ l, 0 ≤ x) :
    l.prod * (l.length : K) ^ l.length ≤ l.sum ^ l.length := by
  have hlen_pos : 0 < l.length := List.length_pos_of_ne_nil hne
  have hmain : ∀ d : ℕ, ∀ n : ℕ, 0 < n → n + d = 2 ^ l.length →
      ∀ xs : List K, xs.length = n → (∀ x ∈ xs, 0 ≤ x) →
        xs.prod ≤ (xs.sum / (n : K)) ^ n := by
    intro d
    induction d with
    | zero =>
      intro n _ hnd xs hxs hxs_nn
      have hn_eq : n = 2 ^ l.length := by omega
      subst hn_eq
      exact amgm_list_pow_two l.length xs hxs hxs_nn
    | succ d ih =>
      intro n hn hnd xs hxs hxs_nn
      exact amgm_list_pred hn (ih (n + 1) (by omega) (by omega)) xs hxs hxs_nn
  have hle_pow : l.length ≤ 2 ^ l.length := le_of_lt Nat.lt_two_pow_self
  have hdiv := hmain (2 ^ l.length - l.length) l.length hlen_pos (by omega) l rfl hnn
  have hpow_pos : (0 : K) < (l.length : K) ^ l.length :=
    pow_pos (Nat.cast_pos.mpr hlen_pos) l.length
  rw [div_pow] at hdiv
  exact (le_div_iff₀ hpow_pos).mp hdiv

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- Helper lemmas for `List.flatMap (fun j => List.replicate (w j) (a j)) (List.finRange m)`. -/
private lemma replicate_flatMap_length {m : ℕ} (w : Fin m → ℕ) (a : Fin m → K) :
    ((List.finRange m).flatMap fun j => List.replicate (w j) (a j)).length = ∑ j : Fin m, w j := by
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  exact (Fin.sum_univ_def w).symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma replicate_flatMap_sum {m : ℕ} (w : Fin m → ℕ) (a : Fin m → K) :
    ((List.finRange m).flatMap fun j => List.replicate (w j) (a j)).sum =
      ∑ j : Fin m, (w j : K) * a j := by
  rw [list_sum_flatMap]
  have hrep : ∀ j : Fin m, (List.replicate (w j) (a j)).sum = (w j : K) * a j := by
    intro j
    rw [List.sum_replicate, nsmul_eq_mul]
  simp only [hrep]
  exact (Fin.sum_univ_def fun j => (w j : K) * a j).symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma replicate_flatMap_prod {m : ℕ} (w : Fin m → ℕ) (a : Fin m → K) :
    ((List.finRange m).flatMap fun j => List.replicate (w j) (a j)).prod =
      ∏ j : Fin m, a j ^ w j := by
  rw [list_prod_flatMap]
  have hrep : ∀ j : Fin m, (List.replicate (w j) (a j)).prod = a j ^ w j := fun j =>
    List.prod_replicate (w j) (a j)
  simp only [hrep]
  exact (Fin.prod_univ_def fun j => a j ^ w j).symm

/-- **Integer-Weight AM-GM in Cleared Power Form** over any ordered field `K`:
`(∏ j, a j ^ w j) * W ^ W ≤ (∑ j, w j * a j) ^ W` for `W = ∑ j, w j ≥ 1`. -/
theorem weighted_amgm_pow {m : ℕ} {w : Fin m → ℕ} {a : Fin m → K}
    (hW : 0 < ∑ j : Fin m, w j)
    (ha : ∀ j : Fin m, 0 ≤ a j) :
    (∏ j : Fin m, a j ^ w j) * ((∑ j : Fin m, w j : ℕ) : K) ^ (∑ j : Fin m, w j) ≤
      (∑ j : Fin m, (w j : K) * a j) ^ (∑ j : Fin m, w j) := by
  set l := (List.finRange m).flatMap fun j => List.replicate (w j) (a j)
  have hlen : l.length = ∑ j : Fin m, w j := replicate_flatMap_length w a
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hnn : ∀ x ∈ l, 0 ≤ x := by
    intro x hx
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨j, _, hrep⟩
    rw [List.mem_replicate] at hrep
    rw [hrep.2]
    exact ha j
  have h := cauchy_amgm_list hne hnn
  rwa [hlen, replicate_flatMap_prod, replicate_flatMap_sum] at h

/-- **Soundness of Cleared Integer-Exponent AM-GM / SONC Circuit Atoms:**
If `c j > 0`, `w j > 0`, `W = ∑ w j`, every outer monomial `u j ≥ 0` satisfies
`|v| ^ W = ∏ j, u j ^ w j` (the barycenter condition `W * β = ∑ w j * α_j` evaluated
at any point `x`), and the cleared threshold holds:
`B ^ W * (∏ j, (w j : K) ^ w j) ≤ (W : K) ^ W * (∏ j, c j ^ w j)`,
then `0 ≤ ∑ j, c j * u j - B * |v|` (hence `0 ≤ ∑ j, c j * u j ± B * v`). -/
theorem amgm_circuit_nonneg {m : ℕ} {w : Fin m → ℕ} {c u : Fin m → K} {B v : K}
    (hw_pos : ∀ j : Fin m, 0 < w j)
    (hW : 0 < ∑ j : Fin m, w j)
    (hc_nn : ∀ j : Fin m, 0 ≤ c j)
    (hu_nn : ∀ j : Fin m, 0 ≤ u j)
    (hB_nn : 0 ≤ B)
    (hbary : |v| ^ (∑ j : Fin m, w j) = ∏ j : Fin m, u j ^ w j)
    (hthresh :
      B ^ (∑ j : Fin m, w j) * (∏ j : Fin m, (w j : K) ^ w j) ≤
      ((∑ j : Fin m, w j : ℕ) : K) ^ (∑ j : Fin m, w j) * (∏ j : Fin m, c j ^ w j)) :
    0 ≤ (∑ j : Fin m, c j * u j) - B * |v| := by
  set W := ∑ j : Fin m, w j
  let a : Fin m → K := fun j => c j * u j / (w j : K)
  have ha_nn : ∀ j : Fin m, 0 ≤ a j := fun j =>
    div_nonneg (mul_nonneg (hc_nn j) (hu_nn j)) (le_of_lt (Nat.cast_pos.mpr (hw_pos j)))
  have hamgm := weighted_amgm_pow hW ha_nn
  have hsum_eq : ∑ j : Fin m, (w j : K) * a j = ∑ j : Fin m, c j * u j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [a]
    have hw_ne : (w j : K) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hw_pos j))
    field_simp [hw_ne]
  have hprod_w_pos : (0 : K) < ∏ j : Fin m, (w j : K) ^ w j :=
    Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.mpr (hw_pos j)) (w j)
  have hprod_eq :
      (∏ j : Fin m, a j ^ w j) * (∏ j : Fin m, (w j : K) ^ w j) =
      (∏ j : Fin m, c j ^ w j) * (∏ j : Fin m, u j ^ w j) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [a]
    have hw_ne : (w j : K) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hw_pos j))
    rw [div_pow, mul_pow, div_mul_cancel₀ _ (pow_ne_zero (w j) hw_ne)]
  have hpow_le : (B * |v|) ^ W ≤ (∑ j : Fin m, c j * u j) ^ W := by
    have hmul1 :
        (B * |v|) ^ W * (∏ j : Fin m, (w j : K) ^ w j) ≤
        ((W : K) ^ W * (∏ j : Fin m, c j ^ w j)) * (∏ j : Fin m, u j ^ w j) := by
      rw [mul_pow, hbary]
      have hu_prod_nn : 0 ≤ ∏ j : Fin m, u j ^ w j :=
        Finset.prod_nonneg fun j _ => pow_nonneg (hu_nn j) (w j)
      calc
        B ^ W * (∏ j : Fin m, u j ^ w j) * (∏ j : Fin m, (w j : K) ^ w j)
            = (B ^ W * (∏ j : Fin m, (w j : K) ^ w j)) * (∏ j : Fin m, u j ^ w j) := by ring
        _ ≤ ((W : K) ^ W * (∏ j : Fin m, c j ^ w j)) * (∏ j : Fin m, u j ^ w j) :=
            mul_le_mul_of_nonneg_right hthresh hu_prod_nn
    have hmul2 :
        ((W : K) ^ W * (∏ j : Fin m, c j ^ w j)) * (∏ j : Fin m, u j ^ w j) ≤
        (∑ j : Fin m, c j * u j) ^ W * (∏ j : Fin m, (w j : K) ^ w j) := by
      have hamgm' :
          (∏ j : Fin m, a j ^ w j) * (W : K) ^ W * (∏ j : Fin m, (w j : K) ^ w j) ≤
          (∑ j : Fin m, c j * u j) ^ W * (∏ j : Fin m, (w j : K) ^ w j) := by
        rw [hsum_eq] at hamgm
        exact mul_le_mul_of_nonneg_right hamgm (le_of_lt hprod_w_pos)
      calc
        ((W : K) ^ W * (∏ j : Fin m, c j ^ w j)) * (∏ j : Fin m, u j ^ w j)
            = (W : K) ^ W * ((∏ j : Fin m, c j ^ w j) * (∏ j : Fin m, u j ^ w j)) := by ring
        _ = (W : K) ^ W * ((∏ j : Fin m, a j ^ w j) * (∏ j : Fin m, (w j : K) ^ w j)) := by
            rw [← hprod_eq]
        _ = (∏ j : Fin m, a j ^ w j) * (W : K) ^ W * (∏ j : Fin m, (w j : K) ^ w j) := by ring
        _ ≤ (∑ j : Fin m, c j * u j) ^ W * (∏ j : Fin m, (w j : K) ^ w j) := hamgm'
    exact le_of_mul_le_mul_right (le_trans hmul1 hmul2) hprod_w_pos
  have hsum_nn : 0 ≤ ∑ j : Fin m, c j * u j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hc_nn j) (hu_nn j)
  have hBv_nn : 0 ≤ B * |v| := mul_nonneg hB_nn (abs_nonneg v)
  have hle : B * |v| ≤ ∑ j : Fin m, c j * u j := by
    by_contra hlt
    push Not at hlt
    have hstrict : (∑ j : Fin m, c j * u j) ^ W < (B * |v|) ^ W :=
      pow_lt_pow_left₀ hlt hsum_nn (ne_of_gt hW)
    exact not_le_of_gt hstrict hpow_le
  linarith

/-- Decoded representation of a fixed-stack `max_arith::amgm_sonc::AmgmAtom` with `m` active
outer monomials in `k` variables and shared positive integer denominator `den`. -/
structure DecodedAmgmAtom (m k : ℕ) where
  /-- Shared positive denominator `den > 0`. -/
  den : ℕ
  /-- Strictly positive scaled outer numerators `c_j = outerNum j / den`. -/
  outerNum : Fin m → ℕ
  /-- Outer monomial exponent vectors `α_j ∈ ℕ^k` (each coordinate must be even). -/
  outerExps : Fin m → Fin k → ℕ
  /-- Nonnegative scaled tail magnitude `B = tailNum / den`. -/
  tailNum : ℕ
  /-- Inner monomial exponent vector `β ∈ ℕ^k`. -/
  tailExp : Fin k → ℕ
  /-- `true` when the tail term is `-B * x^β`, `false` when `+B * x^β`. -/
  tailNeg : Bool
  /-- Integer barycentric weights `w_j` (must be positive in the AM-GM threshold branch). -/
  weights : Fin m → ℕ

/-- Evaluate a monomial `x^e = ∏ i, (x i) ^ (e i)` over any ordered field `K`. -/
def monomEval {k : ℕ} (e : Fin k → ℕ) (x : Fin k → K) : K :=
  ∏ i : Fin k, x i ^ e i

/-- Evaluate a decoded `AmgmAtom` at `x : Fin k → K`. -/
def atomEval {m k : ℕ} (a : DecodedAmgmAtom m k) (x : Fin k → K) : K :=
  (∑ j : Fin m, ((a.outerNum j : K) / (a.den : K)) * monomEval (a.outerExps j) x) +
    (if a.tailNeg then -((a.tailNum : K) / (a.den : K))
     else ((a.tailNum : K) / (a.den : K))) * monomEval a.tailExp x

/-- Sufficient mathematical acceptance predicate over unbounded naturals for a decoded
`AmgmAtom`:
- `den > 0`, every active `outerNum j > 0`, and every outer exponent `outerExps j i` is even;
- and one of the three branches holds:
  1. `tailNum = 0` (zero-tail fast path; weights may be zero and no barycenter check is needed),
  2. `tailNeg = false ∧ ∀ i, Even (tailExp i)` (positive even-monomial tail fast path; weights
     need not be positive and no barycenter check is needed), or
  3. positive weights `(∀ j, 0 < weights j) ∧ 0 < W`, exact coordinatewise barycenter
     `∀ i, W * tailExp i = ∑ j, weights j * outerExps j i`, and cleared integer-exponent
     AM-GM threshold `tailNum^W * ∏ w_j^(w_j) ≤ W^W * ∏ outerNum_j^(w_j)`.

Note: this predicate models the unbounded-integer mathematical conditions only; it does not
encode the fixed-stack shape, padding, or checked `u128` capacity limits of the Rust verifier. -/
def AmgmAtomAccepted {m k : ℕ} (a : DecodedAmgmAtom m k) : Prop :=
  0 < a.den ∧
  (∀ j : Fin m, 0 < a.outerNum j) ∧
  (∀ (j : Fin m) (i : Fin k), Even (a.outerExps j i)) ∧
  (a.tailNum = 0 ∨
    (a.tailNeg = false ∧ ∀ i : Fin k, Even (a.tailExp i)) ∨
    ((∀ j : Fin m, 0 < a.weights j) ∧
      0 < ∑ j : Fin m, a.weights j ∧
      (∀ i : Fin k, (∑ j : Fin m, a.weights j) * a.tailExp i =
        ∑ j : Fin m, a.weights j * a.outerExps j i) ∧
      a.tailNum ^ (∑ j : Fin m, a.weights j) * (∏ j : Fin m, a.weights j ^ a.weights j) ≤
        (∑ j : Fin m, a.weights j) ^ (∑ j : Fin m, a.weights j) *
          (∏ j : Fin m, a.outerNum j ^ a.weights j)))

private lemma pow_even_nonneg {x : K} {n : ℕ} (hn : Even n) : 0 ≤ x ^ n := by
  rcases hn with ⟨r, rfl⟩
  rw [← two_mul, pow_mul]
  exact pow_nonneg (sq_nonneg x) r

omit [IsStrictOrderedRing K] in
private lemma abs_pow_even {x : K} {n : ℕ} (hn : Even n) : |x| ^ n = x ^ n := by
  rcases hn with ⟨r, rfl⟩
  rw [← two_mul, pow_mul, pow_mul, sq_abs]

private lemma monomEval_nonneg_of_even {k : ℕ} {e : Fin k → ℕ}
    (he : ∀ i : Fin k, Even (e i)) (x : Fin k → K) :
    0 ≤ monomEval e x :=
  Finset.prod_nonneg fun i _ => pow_even_nonneg (he i)

private lemma monomEval_barycenter {m k : ℕ} {w : Fin m → ℕ}
    {outerExps : Fin m → Fin k → ℕ} {tailExp : Fin k → ℕ}
    (heven : ∀ (j : Fin m) (i : Fin k), Even (outerExps j i))
    (hbary : ∀ i : Fin k, (∑ j : Fin m, w j) * tailExp i = ∑ j : Fin m, w j * outerExps j i)
    (x : Fin k → K) :
    |monomEval tailExp x| ^ (∑ j : Fin m, w j) =
      ∏ j : Fin m, (monomEval (outerExps j) x) ^ w j := by
  set W := ∑ j : Fin m, w j
  calc
    |monomEval tailExp x| ^ W
        = (∏ i : Fin k, |x i ^ tailExp i|) ^ W := by
          unfold monomEval
          rw [Finset.abs_prod]
    _ = ∏ i : Fin k, |x i| ^ (W * tailExp i) := by
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [abs_pow, ← pow_mul, mul_comm]
    _ = ∏ i : Fin k, ∏ j : Fin m, (|x i| ^ outerExps j i) ^ w j := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hbary i, ← Finset.prod_pow_eq_pow_sum]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← pow_mul, mul_comm]
    _ = ∏ j : Fin m, ∏ i : Fin k, (x i ^ outerExps j i) ^ w j := by
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
          rw [abs_pow_even (heven j i)]
    _ = ∏ j : Fin m, (monomEval (outerExps j) x) ^ w j := by
          refine Finset.prod_congr rfl fun j _ => ?_
          unfold monomEval
          rw [Finset.prod_pow]

/-- **Decoded-Atom Nonnegativity Theorem (Mathematical Specification):**
Every `DecodedAmgmAtom` satisfying the sufficient predicate `AmgmAtomAccepted a` evaluates
nonnegatively at EVERY `x : Fin k → K` over any strictly ordered field `K`, deriving outer
nonnegativity, even-tail nonnegativity, and the monomial barycenter identity directly from
`AmgmAtomAccepted a` across all three branches (zero tail, positive even tail, and cleared
AM-GM threshold) with shared denominator `den > 0`. -/
theorem amgm_atom_eval_nonneg {m k : ℕ} {a : DecodedAmgmAtom m k}
    (hacc : AmgmAtomAccepted a) (x : Fin k → K) :
    0 ≤ atomEval a x := by
  rcases hacc with ⟨hden, _houter, houter_even, hbranch⟩
  have hden_pos : (0 : K) < (a.den : K) := Nat.cast_pos.mpr hden
  have hu_nn : ∀ j : Fin m, 0 ≤ monomEval (a.outerExps j) x := fun j =>
    monomEval_nonneg_of_even (houter_even j) x
  have hsum_nn :
      0 ≤ ∑ j : Fin m, ((a.outerNum j : K) / (a.den : K)) * monomEval (a.outerExps j) x := by
    refine Finset.sum_nonneg fun j _ => ?_
    have hc : 0 ≤ (a.outerNum j : K) / (a.den : K) :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hden_pos)
    exact mul_nonneg hc (hu_nn j)
  unfold atomEval
  rcases hbranch with hzero | ⟨hneg_false, htail_even⟩ | ⟨hw_pos, hW, hbary_exp, hthresh_nat⟩
  · -- Branch 1: zero-tail fast path (`tailNum = 0`), regardless of weights or barycenter
    rw [hzero]
    simp only [Nat.cast_zero, zero_div, neg_zero, ite_self, zero_mul, add_zero]
    exact hsum_nn
  · -- Branch 2: positive even-tail fast path (`!tailNeg && all tailExp even`), no barycenter needed
    rw [hneg_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcoeff : 0 ≤ (a.tailNum : K) / (a.den : K) :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hden_pos)
    exact add_nonneg hsum_nn (mul_nonneg hcoeff (monomEval_nonneg_of_even htail_even x))
  · -- Branch 3: cleared integer-exponent AM-GM threshold (shared denominator cancels)
    set W := ∑ j : Fin m, a.weights j
    have hbary :
        |monomEval a.tailExp x| ^ W =
          ∏ j : Fin m, (monomEval (a.outerExps j) x) ^ a.weights j :=
      monomEval_barycenter houter_even hbary_exp x
    have hthresh_K :
        ((a.tailNum : K) / (a.den : K)) ^ W * (∏ j : Fin m, (a.weights j : K) ^ a.weights j) ≤
          (W : K) ^ W * (∏ j : Fin m, ((a.outerNum j : K) / (a.den : K)) ^ a.weights j) := by
      have hcast :
          ((a.tailNum : K) ^ W * (∏ j : Fin m, (a.weights j : K) ^ a.weights j)) ≤
            ((W : K) ^ W * (∏ j : Fin m, (a.outerNum j : K) ^ a.weights j)) := by
        exact_mod_cast hthresh_nat
      have hdenW_pos : (0 : K) < (a.den : K) ^ W := pow_pos hden_pos W
      have hprod_div :
          (∏ j : Fin m, ((a.outerNum j : K) / (a.den : K)) ^ a.weights j) =
            (∏ j : Fin m, (a.outerNum j : K) ^ a.weights j) / (a.den : K) ^ W := by
        have hstep :
            (∏ j : Fin m, ((a.outerNum j : K) / (a.den : K)) ^ a.weights j) =
              (∏ j : Fin m, (a.outerNum j : K) ^ a.weights j) /
                (∏ j : Fin m, (a.den : K) ^ a.weights j) := by
          rw [← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun j _ => div_pow _ _ _
        rw [hstep, Finset.prod_pow_eq_pow_sum]
      rw [div_pow, hprod_div, div_mul_eq_mul_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hcast (le_of_lt hdenW_pos)
    have hcirc := amgm_circuit_nonneg
      (w := a.weights)
      (c := fun j => (a.outerNum j : K) / (a.den : K))
      (u := fun j => monomEval (a.outerExps j) x)
      (B := (a.tailNum : K) / (a.den : K))
      (v := monomEval a.tailExp x)
      hw_pos
      hW
      (fun j => div_nonneg (Nat.cast_nonneg _) (le_of_lt hden_pos))
      hu_nn
      (div_nonneg (Nat.cast_nonneg _) (le_of_lt hden_pos))
      hbary
      hthresh_K
    have hB_nn : 0 ≤ (a.tailNum : K) / (a.den : K) :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hden_pos)
    cases hneg : a.tailNeg
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnegv : -|monomEval a.tailExp x| ≤ monomEval a.tailExp x := neg_abs_le _
      have hmul :
          -(((a.tailNum : K) / (a.den : K)) * |monomEval a.tailExp x|) ≤
            ((a.tailNum : K) / (a.den : K)) * monomEval a.tailExp x := by
        have := mul_le_mul_of_nonneg_left hnegv hB_nn
        linarith
      linarith
    · simp only [↓reduceIte]
      have hvle : monomEval a.tailExp x ≤ |monomEval a.tailExp x| := le_abs_self _
      have hmul :
          ((a.tailNum : K) / (a.den : K)) * monomEval a.tailExp x ≤
            ((a.tailNum : K) / (a.den : K)) * |monomEval a.tailExp x| :=
        mul_le_mul_of_nonneg_left hvle hB_nn
      linarith

/-- Regression example (fast path 1): zero-tail atom with all weights equal to `0` and an
odd tail exponent is accepted and certified nonnegative unconditionally. -/
example (x : Fin 1 → K) :
    let a : DecodedAmgmAtom 2 1 :=
      { den := 1, outerNum := ![3, 5], outerExps := ![![2], ![4]],
        tailNum := 0, tailExp := ![1], tailNeg := true, weights := ![0, 0] }
    0 ≤ atomEval a x := by
  intro a
  refine amgm_atom_eval_nonneg (a := a)
    ⟨by norm_num,
     fun j => by fin_cases j <;> simp [a],
     fun j i => by fin_cases j <;> (fin_cases i; dsimp only [a]; decide),
     Or.inl rfl⟩ x

/-- Regression example (fast path 2): positive even-tail atom with a mismatched barycenter
(`outerExps = [0, 0]` vs `tailExp = [2]`) is accepted and certified nonnegative unconditionally. -/
example (x : Fin 1 → K) :
    let a : DecodedAmgmAtom 2 1 :=
      { den := 1, outerNum := ![1, 1], outerExps := ![![0], ![0]],
        tailNum := 10, tailExp := ![2], tailNeg := false, weights := ![1, 1] }
    0 ≤ atomEval a x := by
  intro a
  refine amgm_atom_eval_nonneg (a := a)
    ⟨by norm_num,
     fun j => by fin_cases j <;> simp [a],
     fun j i => by fin_cases j <;> (fin_cases i; dsimp only [a]; decide),
     Or.inr (Or.inl ⟨rfl, fun i => by fin_cases i; dsimp only [a]; decide⟩)⟩ x

end OrderedField

end Max.Arithmetic.IntegerAmgm
