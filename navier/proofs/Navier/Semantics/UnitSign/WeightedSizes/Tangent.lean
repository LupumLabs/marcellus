import Navier.Semantics.UnitSign.WeightedSizes.Basic
import Navier.Semantics.UnitSign.WeightedBridge

/-! The tangent identity for the dip family `X^n + (a X - 1)^2`.


With `Y = a X - 1` the geometric sum gives
`(a X)^n = 1 + n Y + Y² ∑_{j ≤ n - 2} (n - 1 - j) (a X)^j` (`geom_tangent`), hence

`2 a^n (X^n + Y²) = 1 + (1 + n Y)² + (2 a^n - n²) Y² + ∑_{j ≤ n - 2} 2 (n - 1 - j) a^j X^j Y²`

(`tangent_identity`), all weights `≥ 0` once `n² ≤ 2 a^n` (`sq_le_two_mul_pow`, `a ≥ 2`).
Parity form (`tangentCertificate`, valid for `n ≥ 2`, `a ≥ 2`): the term `j = 2i` is the square
`X^i Y`; the term `j = 2i + 1` keeps the multiplier `X`. In even core degree
`X (X^i Y)² = (X^(i+1) Y)² + X (1 - X) (X^i Y)²`; in odd core degree an unmultiplied square
`F²` becomes `X F² + (1 - X) F²`. Scale `2 a^n`, offset `1`, square `1`, `3n/2` terms for even
`n`, `(3n + 5)/2` for odd `n`, every square polynomial `c₀ X^i + c₁ X^(i+1)` and every
certificate integer of absolute value `≤ 2 a^n`. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial

set_option autoImplicit false

noncomputable section

namespace WeightedSizes

/-- `y^n = 1 + n (y - 1) + (y - 1)² ∑_{j < n} (n - 1 - j) y^j`; the term `j = n - 1` is zero. -/
theorem geom_tangent {R : Type*} [CommRing R] (y : R) (n : ℕ) :
    y ^ n = 1 + n * (y - 1) + (y - 1) ^ 2 * ∑ j ∈ range n, ((n : R) - 1 - j) * y ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hg : (∑ j ∈ range n, y ^ j) * (y - 1) = y ^ n - 1 := geom_sum_mul y n
    have hs : ∑ j ∈ range (n + 1), (((n + 1 : ℕ) : R) - 1 - j) * y ^ j =
        ∑ j ∈ range n, ((n : R) - 1 - j) * y ^ j + ∑ j ∈ range n, y ^ j := by
      rw [sum_range_succ, ← sum_add_distrib]
      push_cast
      rw [show ((n : R) + 1 - 1 - n) * y ^ n = 0 by ring, add_zero]
      exact sum_congr rfl fun j _ => by ring
    rw [hs]
    push_cast
    linear_combination ih - (y - 1) * hg

theorem sum_range_tangent {R : Type*} [CommRing R] (y : R) (n : ℕ) :
    ∑ j ∈ range n, ((n : R) - 1 - j) * y ^ j = ∑ j ∈ range (n - 1), ((n : R) - 1 - j) * y ^ j := by
  cases n with
  | zero => simp
  | succ n => simp [sum_range_succ]

/-- `a X - 1`. -/
abbrev tangentX (a : ℕ) : ℤ[X] := C (a : ℤ) * X - 1

/-- The summand `2 (n - 1 - j) a^j X^j (a X - 1)²` of the tangent identity. -/
def tangentTerm (n a j : ℕ) : ℤ[X] :=
  C (2 * ((n : ℤ) - 1 - j) * (a : ℤ) ^ j) * X ^ j * tangentX a ^ 2

end WeightedSizes

open WeightedSizes Weighted

/-- The tangent identity in `ℤ[X]`, every `n` and `a`: with `Y = a X - 1`,
`2 a^n (X^n + Y²) = 1 + (1 + n Y)² + (2 a^n - n²) Y² + ∑_{j < n - 1} 2 (n - 1 - j) a^j X^j Y²`. -/
theorem tangent_identity (n a : ℕ) :
    C (2 * (a : ℤ) ^ n) * (X ^ n + (C (a : ℤ) * X - 1) ^ 2) =
      1 + (1 + C (n : ℤ) * (C (a : ℤ) * X - 1)) ^ 2 +
        C (2 * (a : ℤ) ^ n - (n : ℤ) ^ 2) * (C (a : ℤ) * X - 1) ^ 2 +
        ∑ j ∈ range (n - 1),
          C (2 * ((n : ℤ) - 1 - j) * (a : ℤ) ^ j) * X ^ j * (C (a : ℤ) * X - 1) ^ 2 := by
  have key := geom_tangent (C (a : ℤ) * X) n
  rw [sum_range_tangent] at key
  have hs : ∑ j ∈ range (n - 1),
      C (2 * ((n : ℤ) - 1 - j) * (a : ℤ) ^ j) * X ^ j * (C (a : ℤ) * X - 1) ^ 2 =
      2 * (C (a : ℤ) * X - 1) ^ 2 *
        ∑ j ∈ range (n - 1), ((n : ℤ[X]) - 1 - (j : ℤ[X])) * (C (a : ℤ) * X) ^ j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [map_mul, map_sub, map_natCast, map_one, map_pow, map_ofNat, mul_pow]
    ring
  rw [hs]
  simp only [map_mul, map_sub, map_pow, map_natCast, map_ofNat, mul_pow] at key ⊢
  linear_combination 2 * key

namespace WeightedSizes

/-- `n² ≤ 2 · 2^n`, so `n² ≤ 2 a^n` for `a ≥ 2`. -/
theorem sq_le_two_mul_two_pow (n : ℕ) : n ^ 2 ≤ 2 * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases (by omega : n ≤ 2 ∨ 3 ≤ n) with h | h
    · interval_cases n <;> norm_num
    · have h1 : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
      have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
      omega

theorem sq_le_two_mul_pow (n : ℕ) {a : ℕ} (ha : 2 ≤ a) : (n : ℤ) ^ 2 ≤ 2 * (a : ℤ) ^ n := by
  have h := sq_le_two_mul_two_pow n
  have h2 : 2 ^ n ≤ a ^ n := Nat.pow_le_pow_left ha n
  exact_mod_cast h.trans (by omega)

/-- `(n - 1 - j) a^j ≤ a^n` for `j < n`, `a ≥ 2`. -/
theorem tangent_weight_le {n a j : ℕ} (ha : 2 ≤ a) (hj : j < n) :
    ((n : ℤ) - 1 - j) * (a : ℤ) ^ j ≤ (a : ℤ) ^ n := by
  obtain ⟨t, rfl⟩ : ∃ t, n = j + t := ⟨n - j, by omega⟩
  have ht : (t : ℤ) - 1 ≤ (a : ℤ) ^ t := by
    have h1 : t < 2 ^ t := Nat.lt_two_pow_self
    have h2 : 2 ^ t ≤ a ^ t := Nat.pow_le_pow_left ha t
    have : (t : ℤ) ≤ ((a ^ t : ℕ) : ℤ) := by exact_mod_cast (h1.trans_le h2).le
    push_cast at this
    linarith
  have hpos : (0 : ℤ) ≤ (a : ℤ) ^ j := by positivity
  push_cast
  rw [pow_add]
  nlinarith

/-- The two unshifted squares: `1 + n Y` with weight `1`, `Y` with weight `2 a^n - n²`. -/
def tangentBase (n a : ℕ) : List (ℤ × ℤ[X]) :=
  [(1, 1 + C (n : ℤ) * tangentX a), (2 * (a : ℤ) ^ n - (n : ℤ) ^ 2, tangentX a)]

/-- Exponents `j = 2i`, `i < m`: weight `2 (n - 1 - 2i) a^(2i)`, square `X^i Y`. -/
def tangentEven (n a m : ℕ) : List (ℤ × ℤ[X]) :=
  (List.range m).map fun i : ℕ =>
    (2 * ((n : ℤ) - 1 - 2 * (i : ℤ)) * (a : ℤ) ^ (2 * i), X ^ i * tangentX a)

/-- Exponents `j = 2i + 1`, `i < m`: weight `2 (n - 2 - 2i) a^(2i+1)`, square `X^(i + s) Y`. -/
def tangentOdd (n a m s : ℕ) : List (ℤ × ℤ[X]) :=
  (List.range m).map fun i : ℕ =>
    (2 * ((n : ℤ) - 2 - 2 * (i : ℤ)) * (a : ℤ) ^ (2 * i + 1), X ^ (i + s) * tangentX a)

/-- First group: multiplier `1` (even `n`) or `X` (odd `n`). -/
def tangentFirst (n a : ℕ) : List (ℤ × ℤ[X]) :=
  if n % 2 = 0 then tangentBase n a ++ tangentEven n a (n / 2) ++ tangentOdd n a (n / 2 - 1) 1
  else tangentBase n a ++ tangentEven n a (n / 2) ++ tangentOdd n a (n / 2) 0

/-- Second group: multiplier `X (1 - X)` (even `n`) or `1 - X` (odd `n`). -/
def tangentSecond (n a : ℕ) : List (ℤ × ℤ[X]) :=
  if n % 2 = 0 then tangentOdd n a (n / 2 - 1) 0 else tangentBase n a ++ tangentEven n a (n / 2)

/-- The tangent certificate: scale `2 a^n`, no endpoint powers, square `1`, offset `1`; valid
for `X^n + (a X - 1)^2` when `n ≥ 2`, `a ≥ 2` (`tangentCertificate_valid`). -/
def tangentCertificate (n a : ℕ) : IntWeightedCertificate where
  scale := 2 * (a : ℤ) ^ n
  alpha := 0
  beta := 0
  square := 1
  offset := 1
  first := tangentFirst n a
  second := tangentSecond n a

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ range (2 * m), f j = ∑ i ∈ range m, f (2 * i) + ∑ i ∈ range m, f (2 * i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    abel

theorem sumSq_range_map {α : Type*} (l : List α) (g : α → ℤ × ℤ[X]) :
    sumSq (l.map g) = (l.map fun x => C (g x).1 * (g x).2 ^ 2).sum := by
  simp [sumSq, Function.comp_def]

theorem sumSq_tangentEven (n a m : ℕ) :
    sumSq (tangentEven n a m) = ∑ i ∈ range m, tangentTerm n a (2 * i) := by
  rw [tangentEven, sumSq_range_map, list_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp only [tangentTerm]
  push_cast
  ring

theorem tangentOdd_succ (n a m s : ℕ) :
    tangentOdd n a m (s + 1) = mulList X (tangentOdd n a m s) := by
  simp only [tangentOdd, mulList, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  ring

theorem sumSq_tangentOdd (n a m : ℕ) :
    X * sumSq (tangentOdd n a m 0) = ∑ i ∈ range m, tangentTerm n a (2 * i + 1) := by
  rw [tangentOdd, sumSq_range_map, list_sum_range, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hw : (n : ℤ) - 1 - ((2 * i + 1 : ℕ) : ℤ) = (n : ℤ) - 2 - 2 * i := by push_cast; ring
  simp only [tangentTerm, hw]
  ring

theorem sumSq_tangentBase (n a : ℕ) :
    sumSq (tangentBase n a) = (1 + C (n : ℤ) * tangentX a) ^ 2 +
      C (2 * (a : ℤ) ^ n - (n : ℤ) ^ 2) * tangentX a ^ 2 := by
  simp [tangentBase]

/-- The core of the tangent certificate is `2 a^n` times the dip, for `n ≥ 2`. -/
theorem tangent_core {n : ℕ} (hn : 2 ≤ n) (a : ℕ) :
    core n 1 (tangentFirst n a) (tangentSecond n a) =
      C (2 * (a : ℤ) ^ n) * (X ^ n + (C (a : ℤ) * X - 1) ^ 2) := by
  rw [tangent_identity]
  have hT : ∀ j : ℕ, C (2 * ((n : ℤ) - 1 - j) * (a : ℤ) ^ j) * X ^ j * (C (a : ℤ) * X - 1) ^ 2 =
      tangentTerm n a j := fun j => rfl
  simp only [hT]
  have hB := sumSq_tangentBase n a
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h1 : 2 * (k + 1) / 2 = k + 1 := by omega
    have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hsplit : ∑ j ∈ range (2 * k + 1), tangentTerm (2 * (k + 1)) a j =
        ∑ i ∈ range (k + 1), tangentTerm (2 * (k + 1)) a (2 * i) +
          ∑ i ∈ range k, tangentTerm (2 * (k + 1)) a (2 * i + 1) := by
      rw [sum_range_succ, sum_range_two_mul, sum_range_succ (fun i => tangentTerm _ a (2 * i))]
      abel
    have hO := sumSq_tangentOdd (2 * (k + 1)) a k
    have hO1 : sumSq (tangentOdd (2 * (k + 1)) a k 1) =
        X ^ 2 * sumSq (tangentOdd (2 * (k + 1)) a k 0) := by
      rw [tangentOdd_succ, sumSq_mulList]
    simp only [tangentFirst, tangentSecond, Nat.mul_mod_right, if_true, h1,
      Nat.add_sub_cancel, core_even, sumSq_append, hB, sumSq_tangentEven, hO1, h2, hsplit,
      map_one, ← hO]
    ring
  · have hm : 1 ≤ m := by omega
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    have h3 : 2 * m + 1 - 1 = 2 * m := by omega
    have hO := sumSq_tangentOdd (2 * m + 1) a m
    simp only [tangentFirst, tangentSecond, h1, h2, h3, one_ne_zero, if_false, core_odd,
      sumSq_append, hB, sumSq_tangentEven, sum_range_two_mul, map_one, ← hO]
    ring

theorem natDegree_tangentX_le (a : ℕ) : (tangentX a).natDegree ≤ 1 := by
  unfold tangentX
  compute_degree

theorem natDegree_tangentBase {n a : ℕ} : ∀ e ∈ tangentBase n a, e.2.natDegree ≤ 1 := by
  intro e he
  simp only [tangentBase, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · simp only [tangentX]
    compute_degree
  · exact natDegree_tangentX_le a

theorem natDegree_X_pow_mul_tangentX (i a : ℕ) : (X ^ i * tangentX a).natDegree ≤ i + 1 :=
  natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le i) (natDegree_tangentX_le a))

theorem natDegree_tangentEven {n a m : ℕ} : ∀ e ∈ tangentEven n a m, e.2.natDegree ≤ m := by
  intro e he
  rw [tangentEven] at he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  have := List.mem_range.mp hi
  exact (natDegree_X_pow_mul_tangentX i a).trans (by omega)

theorem natDegree_tangentOdd {n a m s : ℕ} :
    ∀ e ∈ tangentOdd n a m s, e.2.natDegree + 1 ≤ m + s + 1 := by
  intro e he
  rw [tangentOdd] at he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  have := List.mem_range.mp hi
  have := natDegree_X_pow_mul_tangentX (i + s) a
  simp only
  omega

theorem tangent_caps {n : ℕ} (hn : 2 ≤ n) (a : ℕ) :
    Caps n (tangentFirst n a) (tangentSecond n a) := by
  have hmem {l₁ l₂ l₃ : List (ℤ × ℤ[X])} {e : ℤ × ℤ[X]} (he : e ∈ l₁ ++ l₂ ++ l₃) :
      e ∈ l₁ ∨ e ∈ l₂ ∨ e ∈ l₃ := by
    simpa [or_assoc] using he
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h1 : 2 * (k + 1) / 2 = k + 1 := by omega
    rw [caps_even]
    simp only [tangentFirst, tangentSecond, Nat.mul_mod_right, if_true, h1, Nat.add_sub_cancel]
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rcases hmem he with he | he | he
      · exact (natDegree_tangentBase e he).trans (by omega)
      · exact natDegree_tangentEven e he
      · have := natDegree_tangentOdd e he
        omega
    · have := natDegree_tangentOdd e he
      omega
  · have hm : 1 ≤ m := by omega
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    rw [caps_odd]
    simp only [tangentFirst, tangentSecond, h1, h2, one_ne_zero, if_false]
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rcases hmem he with he | he | he
      · exact (natDegree_tangentBase e he).trans hm
      · exact natDegree_tangentEven e he
      · have := natDegree_tangentOdd e he
        omega
    · rcases List.mem_append.mp he with he | he
      · exact (natDegree_tangentBase e he).trans hm
      · exact natDegree_tangentEven e he

/-- Every weight lies in `[0, 2 a^n]`. -/
theorem tangent_weights {n a : ℕ} (hn : 2 ≤ n) (ha : 2 ≤ a) :
    ∀ e ∈ tangentFirst n a ++ tangentSecond n a, 0 ≤ e.1 ∧ e.1 ≤ 2 * (a : ℤ) ^ n := by
  have hsq := sq_le_two_mul_pow n ha
  have hpow : (1 : ℤ) ≤ (a : ℤ) ^ n := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ a))
  have hb : ∀ e ∈ tangentBase n a, 0 ≤ e.1 ∧ e.1 ≤ 2 * (a : ℤ) ^ n := by
    intro e he
    simp only [tangentBase, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · constructor <;> simp only <;> linarith
    · constructor <;> simp only <;> nlinarith
  have hw {j : ℕ} (hj : j < n) :
      0 ≤ 2 * ((n : ℤ) - 1 - j) * (a : ℤ) ^ j ∧ 2 * ((n : ℤ) - 1 - j) * (a : ℤ) ^ j ≤
        2 * (a : ℤ) ^ n := by
    have := tangent_weight_le ha hj
    have h0 : (0 : ℤ) ≤ (n : ℤ) - 1 - j := by
      have : (j : ℤ) + 1 ≤ n := by exact_mod_cast hj
      linarith
    exact ⟨by positivity, by linarith⟩
  have he : ∀ m, 2 * m ≤ n → ∀ e ∈ tangentEven n a m, 0 ≤ e.1 ∧ e.1 ≤ 2 * (a : ℤ) ^ n := by
    intro m hm e he
    rw [tangentEven] at he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    have := List.mem_range.mp hi
    simpa using hw (j := 2 * i) (by omega)
  have ho : ∀ m s, 2 * m + 1 ≤ n → ∀ e ∈ tangentOdd n a m s,
      0 ≤ e.1 ∧ e.1 ≤ 2 * (a : ℤ) ^ n := by
    intro m s hm e he
    rw [tangentOdd] at he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    have := List.mem_range.mp hi
    have h := hw (j := 2 * i + 1) (by omega)
    push_cast at h
    simp only
    constructor <;> linarith [h.1, h.2]
  intro e hmem
  simp only [tangentFirst, tangentSecond] at hmem
  split_ifs at hmem with hpar
  · simp only [List.mem_append] at hmem
    rcases hmem with ((h | h) | h) | h
    · exact hb e h
    · exact he _ (by omega) e h
    · exact ho _ _ (by omega) e h
    · exact ho _ _ (by omega) e h
  · simp only [List.mem_append] at hmem
    rcases hmem with ((h | h) | h) | (h | h)
    · exact hb e h
    · exact he _ (by omega) e h
    · exact ho _ _ (by omega) e h
    · exact hb e h
    · exact he _ (by omega) e h

/-- Every square polynomial has two adjacent monomials `c₀ X^i + c₁ X^(i+1)`, with
`|c₀|, |c₁| ≤ 2 a^n`. -/
theorem tangent_squares {n a : ℕ} (hn : 2 ≤ n) (ha : 2 ≤ a) :
    ∀ e ∈ tangentFirst n a ++ tangentSecond n a, ∃ i : ℕ, ∃ c₀ c₁ : ℤ,
      e.2 = C c₀ * X ^ i + C c₁ * X ^ (i + 1) ∧ |c₀| ≤ 2 * (a : ℤ) ^ n ∧
        |c₁| ≤ 2 * (a : ℤ) ^ n := by
  have hapow : (a : ℤ) ≤ (a : ℤ) ^ n := by
    have := Nat.pow_le_pow_right (n := a) (by omega) (by omega : 1 ≤ n)
    exact_mod_cast (by simpa using this)
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have hY : ∀ i, ∃ c₀ c₁ : ℤ, X ^ i * tangentX a = C c₀ * X ^ i + C c₁ * X ^ (i + 1) ∧
      |c₀| ≤ 2 * (a : ℤ) ^ n ∧ |c₁| ≤ 2 * (a : ℤ) ^ n := by
    intro i
    refine ⟨-1, a, by simp only [tangentX, map_neg, map_one]; ring, ?_, ?_⟩
    · rw [abs_neg, abs_one]
      linarith
    · rw [abs_of_nonneg ha0]
      linarith
  have hb : ∀ e ∈ tangentBase n a, ∃ i : ℕ, ∃ c₀ c₁ : ℤ,
      e.2 = C c₀ * X ^ i + C c₁ * X ^ (i + 1) ∧ |c₀| ≤ 2 * (a : ℤ) ^ n ∧
        |c₁| ≤ 2 * (a : ℤ) ^ n := by
    intro e he
    simp only [tangentBase, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · have hn2 : (n : ℤ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
      have h2a : (2 : ℤ) ^ n ≤ (a : ℤ) ^ n := pow_le_pow_left₀ (by norm_num)
        (by exact_mod_cast ha) n
      have hna : (n : ℤ) * a ≤ 2 * (a : ℤ) ^ n := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have h1 : ((k + 1 : ℕ) : ℤ) ≤ 2 * 2 ^ k := by
          have := Nat.lt_two_pow_self (n := k + 1)
          rw [pow_succ] at this
          exact_mod_cast (by omega : k + 1 ≤ 2 * 2 ^ k)
        have h2 : (2 : ℤ) ^ k ≤ (a : ℤ) ^ k := pow_le_pow_left₀ (by norm_num)
          (by exact_mod_cast ha) k
        rw [pow_succ]
        nlinarith
      have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      refine ⟨0, 1 - n, n * a, ?_, ?_, ?_⟩
      · simp only [tangentX, pow_zero, zero_add, pow_one, mul_one, map_sub, map_one, map_mul,
          map_natCast]
        ring
      · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonneg (by positivity)]
        exact hna
    · refine ⟨0, -1, a, ?_, ?_, ?_⟩
      · simp only [tangentX, pow_zero, zero_add, pow_one, mul_one, map_neg, map_one]
        ring
      · rw [abs_neg, abs_one]
        linarith
      · rw [abs_of_nonneg ha0]
        linarith
  intro e hmem
  simp only [tangentFirst, tangentSecond] at hmem
  have hev : ∀ m, ∀ e ∈ tangentEven n a m, ∃ i : ℕ, ∃ c₀ c₁ : ℤ,
      e.2 = C c₀ * X ^ i + C c₁ * X ^ (i + 1) ∧ |c₀| ≤ 2 * (a : ℤ) ^ n ∧
        |c₁| ≤ 2 * (a : ℤ) ^ n := by
    intro m e he
    rw [tangentEven] at he
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
    obtain ⟨c₀, c₁, h⟩ := hY i
    exact ⟨i, c₀, c₁, h⟩
  have hod : ∀ m s, ∀ e ∈ tangentOdd n a m s, ∃ i : ℕ, ∃ c₀ c₁ : ℤ,
      e.2 = C c₀ * X ^ i + C c₁ * X ^ (i + 1) ∧ |c₀| ≤ 2 * (a : ℤ) ^ n ∧
        |c₁| ≤ 2 * (a : ℤ) ^ n := by
    intro m s e he
    rw [tangentOdd] at he
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
    obtain ⟨c₀, c₁, h⟩ := hY (i + s)
    exact ⟨i + s, c₀, c₁, h⟩
  split_ifs at hmem
  · simp only [List.mem_append] at hmem
    rcases hmem with ((h | h) | h) | h
    exacts [hb e h, hev _ e h, hod _ _ e h, hod _ _ e h]
  · simp only [List.mem_append] at hmem
    rcases hmem with ((h | h) | h) | (h | h)
    exacts [hb e h, hev _ e h, hod _ _ e h, hb e h, hev _ e h]

theorem tangent_length (n a : ℕ) (hn : 2 ≤ n) :
    2 * ((tangentFirst n a).length + (tangentSecond n a).length) = 3 * n + 5 * (n % 2) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h1 : 2 * m / 2 = m := by omega
    simp [tangentFirst, tangentSecond, tangentBase, tangentEven, tangentOdd, h1]
    omega
  · have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    simp [tangentFirst, tangentSecond, tangentBase, tangentEven, tangentOdd, h1, h2]
    omega

theorem dip_natDegree {n : ℕ} (hn : 2 ≤ n) (a : ℕ) :
    (X ^ n + (C (a : ℤ) * X - 1) ^ 2 : ℤ[X]).natDegree = n := by
  have e : (C (a : ℤ) * X - 1) ^ 2 = C ((a : ℤ) ^ 2) * X ^ 2 - C (2 * (a : ℤ)) * X + 1 := by
    rw [C_mul, C_pow, show (C (2 : ℤ)) = 2 from map_ofNat C 2]
    ring
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · have h2 : ((C (a : ℤ) * X - 1) ^ 2).natDegree ≤ 2 := by compute_degree
    exact natDegree_add_le_of_degree_le (natDegree_X_pow_le n) (h2.trans hn)
  · rw [e, coeff_add, coeff_X_pow_self, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X,
      coeff_one, if_neg (by omega : n ≠ 1), if_neg (by omega : n ≠ 0)]
    split_ifs <;> simp only [sub_zero, add_zero] <;> positivity

/-- Validity of the tangent certificate, `n ≥ 2`, `a ≥ 2`. -/
theorem tangentCertificate_valid {n a : ℕ} (hn : 2 ≤ n) (ha : 2 ≤ a) :
    (tangentCertificate n a).Valid (X ^ n + (C (a : ℤ) * X - 1) ^ 2) := by
  have hd := dip_natDegree hn a
  have hcd : (tangentCertificate n a).coreDegree (X ^ n + (C (a : ℤ) * X - 1) ^ 2) = n := by
    simp only [IntWeightedCertificate.coreDegree, tangentCertificate, hd, natDegree_one]
    omega
  have hw := tangent_weights hn ha
  refine ⟨?_, one_ne_zero, zero_le_one, fun e he => (hw e (List.mem_append_left _ he)).1,
    fun e he => (hw e (List.mem_append_right _ he)).1, by simp [tangentCertificate], ?_, ?_⟩
  · have : (0 : ℤ) < (a : ℤ) ^ n := by positivity
    simp only [tangentCertificate]
    linarith
  · rw [hcd]
    exact tangent_caps hn a
  · rw [hcd]
    simp only [tangentCertificate, pow_zero, one_pow, one_mul]
    exact (tangent_core hn a).symm

theorem tangentCertificate_height {n a : ℕ} (hn : 2 ≤ n) (ha : 2 ≤ a) :
    (tangentCertificate n a).height = 2 * a ^ n := by
  have hpos : (1 : ℤ) ≤ (a : ℤ) ^ n := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ a))
  have hnat {z : ℤ} (h : |z| ≤ 2 * (a : ℤ) ^ n) : z.natAbs ≤ 2 * a ^ n := by
    rw [← Int.ofNat_le, Int.natCast_natAbs]
    push_cast
    exact h
  refine le_antisymm (IntWeightedCertificate.height_le_iff.mpr ⟨?_, ?_, ?_, ?_⟩) ?_
  · exact hnat (show |2 * (a : ℤ) ^ n| ≤ _ by rw [abs_of_nonneg (by positivity)])
  · exact hnat (by simp only [tangentCertificate, abs_one]; linarith)
  · intro i
    exact hnat (by
      simp only [tangentCertificate, coeff_one]
      split_ifs <;> simp only [abs_one, abs_zero] <;> linarith)
  · intro e he
    obtain ⟨w0, w1⟩ := tangent_weights hn ha e he
    obtain ⟨i, c₀, c₁, hF, h₀, h₁⟩ := tangent_squares hn ha e he
    refine ⟨hnat (by rw [abs_of_nonneg w0]; exact w1), fun k => hnat ?_⟩
    rw [hF, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs <;> first | omega | (simp only [add_zero, zero_add, abs_zero]; linarith)
  · have := (tangentCertificate n a).scale_le_height
    have h : (tangentCertificate n a).scale.natAbs = 2 * a ^ n := by
      simp only [tangentCertificate]
      rw [← Int.ofNat_inj, Int.natCast_natAbs, abs_of_nonneg (by positivity)]
      push_cast
      rfl
    omega

end WeightedSizes

open WeightedSizes

/-- S1, the dip family `X^n + (a X - 1)^2`, `n ≥ 2`, `a ≥ 2`, has an integral weighted
certificate with scale `2 a^n`, `α = β = 0`, square `1`, offset `1`, exactly `3n/2` (even `n`)
or `(3n + 5)/2` (odd `n`) weighted squares, each square polynomial of the form
`c₀ X^i + c₁ X^(i+1)`, and every certificate integer of absolute value at most `2 a^n`. Its
rational image is a valid `Positive` certificate in the landed parity form. -/
theorem weighted_dip_tangent {n a : ℕ} (hn : 2 ≤ n) (ha : 2 ≤ a) :
    ∃ c : IntWeightedCertificate, c.Valid (X ^ n + (C (a : ℤ) * X - 1) ^ 2) ∧
      c.scale = 2 * (a : ℤ) ^ n ∧ c.alpha = 0 ∧ c.beta = 0 ∧ c.square = 1 ∧ c.offset = 1 ∧
      2 * (c.first.length + c.second.length) = 3 * n + 5 * (n % 2) ∧
      (∀ e ∈ c.first ++ c.second, ∃ i : ℕ, ∃ c₀ c₁ : ℤ, e.2 = C c₀ * X ^ i + C c₁ * X ^ (i + 1)) ∧
      c.height = 2 * a ^ n ∧
      c.toRat.Valid (X ^ n + (C (a : ℚ) * X - 1) ^ 2) ∧ c.toRat.PositiveShape := by
  have hv := tangentCertificate_valid hn ha
  have hq := hv.toRat
  have hmap : (X ^ n + (C (a : ℤ) * X - 1) ^ 2 : ℤ[X]).map (Int.castRingHom ℚ) =
      X ^ n + (C (a : ℚ) * X - 1) ^ 2 := by simp
  rw [hmap] at hq
  refine ⟨tangentCertificate n a, hv, rfl, rfl, rfl, rfl, rfl, tangent_length n a hn,
    fun e he => ?_, tangentCertificate_height hn ha, hq, ?_⟩
  · obtain ⟨i, c₀, c₁, h, -⟩ := tangent_squares hn ha e he
    exact ⟨i, c₀, c₁, h⟩
  · refine ⟨by simp [IntWeightedCertificate.toRat, tangentCertificate], rfl, rfl, ?_⟩
    simp [IntWeightedCertificate.toRat, tangentCertificate]

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.tangent_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.tangent_identity

/-- info: 'Navier.Semantics.UnitSign.weighted_dip_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_dip_tangent
