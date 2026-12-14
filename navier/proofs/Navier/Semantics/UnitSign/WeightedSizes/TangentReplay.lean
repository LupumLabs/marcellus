import Navier.Semantics.UnitSign.WeightedSizes.Tangent
import Navier.Semantics.UnitSign.WeightedSizes.Replay

/-! Replay capacity of the tangent identity.

For `n ≥ 2`, `a ≥ 2`: the squares of `tangentCertificate n a` have `normSq = a² + 1`, except
`1 + n (a X - 1)` with `(n - 1)² + n² a²`. With `S = ∑_{j ≤ n - 2} (n - 1 - j) a^j`, the
geometric identity `a^n = 1 + n (a - 1) + (a - 1)² S` gives `S ≤ a^n`. The weights are `1`,
`2 a^n - n²` and the `2 (n - 1 - j) a^j`, the last summing to `2 S`, and each weight is counted
at most three times in `trace first + 2 trace second`. Hence
`trace first + 2 trace second ≤ 12 a^n (a² + 1)` and every
partial sum of the schoolbook replay of the core, in any order, is at most
`1 + 12 a^n (a² + 1)` in absolute value (`weighted_dip_replay`). The left side forms
`2 a^n (a² + 1)` (coefficient `2`, `n = 2`) or `2 a^(n+2)` (`n ≥ 3`), so the identity stage
needs at most about three bits beyond the compulsory left-side width. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial Weighted

set_option autoImplicit false

noncomputable section

namespace WeightedSizes

theorem normSq_two_term (c₀ c₁ : ℤ) (i : ℕ) :
    normSq (C c₀ * X ^ i + C c₁ * X ^ (i + 1)) = c₀ ^ 2 + c₁ ^ 2 := by
  have hd : (C c₀ * X ^ i + C c₁ * X ^ (i + 1)).natDegree < i + 2 := by
    have : (C c₀ * X ^ i + C c₁ * X ^ (i + 1)).natDegree ≤ i + 1 := by compute_degree
    omega
  rw [normSq_eq_sum_range hd, sum_range_succ, sum_range_succ]
  have h0 : ∑ t ∈ range i, (C c₀ * X ^ i + C c₁ * X ^ (i + 1)).coeff t ^ 2 = 0 := by
    refine sum_eq_zero fun t ht => ?_
    have := mem_range.mp ht
    rw [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, if_neg (by omega), if_neg (by omega)]
    simp
  rw [h0, coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
    coeff_C_mul_X_pow]
  simp

theorem normSq_X_pow_mul_tangentX (i a : ℕ) : normSq (X ^ i * tangentX a) = (a : ℤ) ^ 2 + 1 := by
  rw [show X ^ i * tangentX a = C (-1) * X ^ i + C (a : ℤ) * X ^ (i + 1) by
    simp only [tangentX, map_neg, map_one]; ring, normSq_two_term]
  ring

/-- The tangent weights `w j = 2 (n - 1 - j) a^j`. -/
def tangentWeight (n a j : ℕ) : ℤ := 2 * ((n : ℤ) - 1 - j) * (a : ℤ) ^ j

theorem trace_tangentEven (n a m : ℕ) :
    trace (tangentEven n a m) = ((a : ℤ) ^ 2 + 1) * ∑ i ∈ range m, tangentWeight n a (2 * i) := by
  rw [tangentEven, trace, List.map_map, list_sum_range, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, normSq_X_pow_mul_tangentX, tangentWeight]
  push_cast
  ring

theorem trace_tangentOdd (n a m s : ℕ) :
    trace (tangentOdd n a m s) =
      ((a : ℤ) ^ 2 + 1) * ∑ i ∈ range m, tangentWeight n a (2 * i + 1) := by
  rw [tangentOdd, trace, List.map_map, list_sum_range, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, normSq_X_pow_mul_tangentX, tangentWeight]
  push_cast
  ring

theorem trace_tangentBase {n a : ℕ} (hn : 1 ≤ n) :
    trace (tangentBase n a) ≤ 2 * (a : ℤ) ^ n * ((a : ℤ) ^ 2 + 1) := by
  have hb : normSq (1 + C (n : ℤ) * tangentX a) = (1 - (n : ℤ)) ^ 2 + ((n : ℤ) * a) ^ 2 := by
    rw [show 1 + C (n : ℤ) * tangentX a = C (1 - (n : ℤ)) * X ^ 0 + C ((n : ℤ) * a) * X ^ (0 + 1)
      by simp only [tangentX, map_sub, map_one, map_mul, map_natCast]; ring, normSq_two_term]
  have hY : normSq (tangentX a) = (a : ℤ) ^ 2 + 1 := by
    simpa using normSq_X_pow_mul_tangentX 0 a
  simp only [tangentBase, trace_cons, trace_nil, hb, hY, add_zero]
  have : (1 : ℤ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem tangentWeight_nonneg {n a j : ℕ} (hj : j + 1 ≤ n) : 0 ≤ tangentWeight n a j := by
  have : (j : ℤ) + 1 ≤ n := by exact_mod_cast hj
  unfold tangentWeight
  have : (0 : ℤ) ≤ (n : ℤ) - 1 - j := by linarith
  positivity

/-- `∑_{j ≤ n - 2} w j ≤ 2 a^n` for `a ≥ 2`. -/
theorem sum_tangentWeight_le (n : ℕ) {a : ℕ} (ha : 2 ≤ a) :
    ∑ j ∈ range (n - 1), tangentWeight n a j ≤ 2 * (a : ℤ) ^ n := by
  have key := geom_tangent (a : ℤ) n
  rw [sum_range_tangent] at key
  set S := ∑ j ∈ range (n - 1), ((n : ℤ) - 1 - j) * (a : ℤ) ^ j
  have hS0 : 0 ≤ S := by
    refine sum_nonneg fun j hj => ?_
    have hj' : j + 1 ≤ n := by have := mem_range.mp hj; omega
    have : (j : ℤ) + 1 ≤ n := by exact_mod_cast hj'
    have h1 : (0 : ℤ) ≤ (n : ℤ) - 1 - j := by linarith
    positivity
  have ha' : (2 : ℤ) ≤ a := by exact_mod_cast ha
  have hsq : (1 : ℤ) ≤ ((a : ℤ) - 1) ^ 2 := by nlinarith
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hSle : S ≤ (a : ℤ) ^ n := by nlinarith
  have hW : ∑ j ∈ range (n - 1), tangentWeight n a j = 2 * S := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by unfold tangentWeight; ring
  rw [hW]
  linarith

theorem tangent_trace_le {n a : ℕ} (hn : 2 ≤ n) (ha : 2 ≤ a) :
    trace (tangentFirst n a) + 2 * trace (tangentSecond n a) ≤
      12 * (a : ℤ) ^ n * ((a : ℤ) ^ 2 + 1) := by
  have hW := sum_tangentWeight_le n ha
  have hb := trace_tangentBase (n := n) (a := a) (by omega)
  have hpos : (0 : ℤ) ≤ (a : ℤ) ^ 2 + 1 := by positivity
  have hapos : (0 : ℤ) ≤ (a : ℤ) ^ n := by positivity
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h1 : 2 * (k + 1) / 2 = k + 1 := by omega
    have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [h2, sum_range_succ, sum_range_two_mul] at hW
    have hE0 : 0 ≤ ∑ i ∈ range (k + 1), tangentWeight (2 * (k + 1)) a (2 * i) :=
      sum_nonneg fun i hi => tangentWeight_nonneg (by have := mem_range.mp hi; omega)
    have hO0 : 0 ≤ ∑ i ∈ range k, tangentWeight (2 * (k + 1)) a (2 * i + 1) :=
      sum_nonneg fun i hi => tangentWeight_nonneg (by have := mem_range.mp hi; omega)
    have hW' : ∑ i ∈ range (k + 1), tangentWeight (2 * (k + 1)) a (2 * i) +
        ∑ i ∈ range k, tangentWeight (2 * (k + 1)) a (2 * i + 1) ≤ 2 * (a : ℤ) ^ (2 * (k + 1)) := by
      rw [sum_range_succ]
      linarith
    simp only [tangentFirst, tangentSecond, Nat.mul_mod_right, if_true, h1, Nat.add_sub_cancel,
      trace_append, trace_tangentEven, trace_tangentOdd]
    nlinarith
  · have hm1 : 2 * m + 1 - 1 = 2 * m := by omega
    have hpar : (2 * m + 1) % 2 = 1 := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hm1, sum_range_two_mul] at hW
    have hE0 : 0 ≤ ∑ i ∈ range m, tangentWeight (2 * m + 1) a (2 * i) :=
      sum_nonneg fun i hi => tangentWeight_nonneg (by have := mem_range.mp hi; omega)
    have hO0 : 0 ≤ ∑ i ∈ range m, tangentWeight (2 * m + 1) a (2 * i + 1) :=
      sum_nonneg fun i hi => tangentWeight_nonneg (by have := mem_range.mp hi; omega)
    simp only [tangentFirst, tangentSecond, hpar, hdiv, one_ne_zero, if_false, trace_append,
      trace_tangentEven, trace_tangentOdd]
    nlinarith

end WeightedSizes

open WeightedSizes

/-- S1 with S4: every sub-multiset of the schoolbook products of the core of the tangent
certificate, at every index (any accumulation order), has absolute sum at most
`1 + 12 a^n (a² + 1)`, for `n ≥ 2`, `a ≥ 2`. -/
theorem weighted_dip_replay {n a : ℕ} (hn : 2 ≤ n) (ha : 2 ≤ a) (k : ℕ) (l : List ℤ)
    (hl : l.Subperm (replayTerms n 1 (tangentFirst n a) (tangentSecond n a) k)) :
    |l.sum| ≤ 1 + 12 * (a : ℤ) ^ n * ((a : ℤ) ^ 2 + 1) := by
  have hw := tangent_weights hn ha
  have h := (weighted_replay_bound n zero_le_one
    (fun e he => (hw e (List.mem_append_left _ he)).1)
    (fun e he => (hw e (List.mem_append_right _ he)).1) k).2 l hl
  have := tangent_trace_le hn ha
  linarith

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.weighted_dip_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_dip_replay
