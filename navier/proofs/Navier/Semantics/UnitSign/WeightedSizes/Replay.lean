import Navier.Semantics.UnitSign.WeightedSizes.Basic
import Navier.Semantics.UnitSign.WeightedBridge

/-! Replay of the identity stage is bounded by the trace.

Schoolbook replay of the core `R = E + m₁ ∑ C F² + m₂ ∑ D G²` (multipliers `m₁, m₂` the parity
pair `1, X (1 - X)` or `X, 1 - X`) forms, for each output index `k`, the products
`σ C F_i F_(j - i)` with `j = k - s` for each monomial `σ X^s` of the multiplier, and the offset
at `k = 0`. `replayTerms n E first second k` lists them in one fixed order; their sum is the
coefficient (`replayTerms_sum`). Any accumulation order forms prefix sums of a permutation, and
any summation tree forms sums of disjoint sub-multisets: all are sums of a `List.Subperm` of the
list, so the bound on the absolute sum covers them all.

* `sq_antidiagonal_bound`: every sub-multiset sum of the antidiagonal `F_i F_(j - i)` of
  `F Fᵀ` is at most `‖F‖² = normSq F` in absolute value (`2 |x y| ≤ x² + y²`).
* `weighted_replay_bound`: with `E ≥ 0` and nonnegative weights, every such sum at every index is
  at most `E + trace first + 2 trace second`: the first multiplier (`1` or `X`) has one monomial,
  the second (`X (1 - X)` or `1 - X`) two. Hence at most `E + 2 V`, `V` the total trace. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial Weighted

set_option autoImplicit false

noncomputable section

namespace WeightedSizes

/-- The products `F_i F_(j - i)`, `i ≤ j`, whose sum is the coefficient `j` of `F²`. -/
def sqTerms (F : ℤ[X]) (j : ℕ) : List ℤ :=
  (List.range (j + 1)).map fun i => F.coeff i * F.coeff (j - i)

/-- A multiplier `∑ σ X^s` as its list of (shift `s`, sign `σ`). -/
abbrev Mult := List (ℕ × ℤ)

/-- The multiplier polynomial. -/
def multPoly (m : Mult) : ℤ[X] := (m.map fun t => C t.2 * X ^ t.1).sum

def multOne : Mult := [(0, 1)]
def multX : Mult := [(1, 1)]
def multOneSubX : Mult := [(0, 1), (1, -1)]
def multXOneSubX : Mult := [(1, 1), (2, -1)]

/-- The products of one weighted square `C F²` times the multiplier, at output index `k`. -/
def entryTerms (m : Mult) (e : ℤ × ℤ[X]) (k : ℕ) : List ℤ :=
  m.flatMap fun t => if t.1 ≤ k then (sqTerms e.2 (k - t.1)).map fun x => t.2 * e.1 * x else []

/-- The products of a group. -/
def groupTerms (m : Mult) (l : List (ℤ × ℤ[X])) (k : ℕ) : List ℤ :=
  l.flatMap fun e => entryTerms m e k

/-- Every product of the expanded core at index `k`: the offset at `k = 0`, then each group. -/
def replayTerms (n : ℕ) (E : ℤ) (first second : List (ℤ × ℤ[X])) (k : ℕ) : List ℤ :=
  (if k = 0 then [E] else []) ++
    if n % 2 = 0 then groupTerms multOne first k ++ groupTerms multXOneSubX second k
    else groupTerms multX first k ++ groupTerms multOneSubX second k

theorem abs_sum_le_sum_abs (l : List ℤ) : |l.sum| ≤ (l.map abs).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (abs_add_le _ _).trans (by linarith)

/-- A sub-multiset sum is bounded by the sum of absolute values of the whole list. -/
theorem abs_sum_le_of_subperm {l t : List ℤ} (h : l.Subperm t) : |l.sum| ≤ (t.map abs).sum := by
  obtain ⟨l', hp, hs⟩ := h
  rw [← hp.sum_eq]
  refine (abs_sum_le_sum_abs l').trans ?_
  exact (hs.map abs).sum_le_sum fun a ha => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    exact abs_nonneg b

theorem sum_map_const_mul (c : ℤ) (l : List ℤ) : (l.map fun x => c * x).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, mul_add]

theorem sum_sqTerms (F : ℤ[X]) (j : ℕ) : (sqTerms F j).sum = (F ^ 2).coeff j := by
  rw [sqTerms, list_sum_range, sq, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem sum_abs_sqTerms (F : ℤ[X]) (j : ℕ) : ((sqTerms F j).map abs).sum ≤ normSq F := by
  rw [sqTerms, List.map_map, list_sum_range]
  have h2 : ∀ i ∈ range (j + 1), 2 * |F.coeff i * F.coeff (j - i)| ≤
      F.coeff i ^ 2 + F.coeff (j - i) ^ 2 := by
    intro i _
    rw [abs_mul, ← sq_abs (F.coeff i), ← sq_abs (F.coeff (j - i))]
    nlinarith [sq_nonneg (|F.coeff i| - |F.coeff (j - i)|)]
  have hsum := sum_le_sum h2
  rw [← mul_sum, sum_add_distrib] at hsum
  have hr : ∑ i ∈ range (j + 1), F.coeff (j - i) ^ 2 = ∑ i ∈ range (j + 1), F.coeff i ^ 2 := by
    rw [← sum_range_reflect]
    exact sum_congr rfl fun i hi => by
      rw [show j - (j + 1 - 1 - i) = i by have := mem_range.mp hi; omega]
  rw [hr] at hsum
  have := sum_range_sq_le_normSq F (j + 1)
  simp only [Function.comp_def] at hsum ⊢
  linarith

theorem sum_entryTerms (m : Mult) (e : ℤ × ℤ[X]) (k : ℕ) :
    (entryTerms m e k).sum = (multPoly m * (C e.1 * e.2 ^ 2)).coeff k := by
  induction m with
  | nil => simp [entryTerms, multPoly]
  | cons t m ih =>
    simp only [entryTerms, List.flatMap_cons, List.sum_append] at ih ⊢
    rw [ih]
    simp only [multPoly, List.map_cons, List.sum_cons, add_mul, coeff_add]
    congr 1
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_C_mul]
    split_ifs
    · rw [sum_map_const_mul, sum_sqTerms]
      ring
    · simp

theorem sum_abs_entryTerms (m : Mult) {e : ℤ × ℤ[X]} (he : 0 ≤ e.1) (k : ℕ) :
    ((entryTerms m e k).map abs).sum ≤ (m.map fun t => |t.2|).sum * (e.1 * normSq e.2) := by
  have hN := normSq_nonneg e.2
  induction m with
  | nil => simp [entryTerms]
  | cons t m ih =>
    simp only [entryTerms, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at ih ⊢
    have h1 : ((if t.1 ≤ k then (sqTerms e.2 (k - t.1)).map fun x => t.2 * e.1 * x else []).map
        abs).sum ≤ |t.2| * (e.1 * normSq e.2) := by
      split_ifs
      · rw [List.map_map]
        have : ∀ x : ℤ, (abs ∘ fun x => t.2 * e.1 * x) x = (|t.2| * e.1) * |x| := by
          intro x
          simp only [Function.comp_apply, abs_mul, abs_of_nonneg he]
        rw [List.map_congr_left fun x _ => this x, List.sum_map_mul_left]
        have := sum_abs_sqTerms e.2 (k - t.1)
        have h0 : 0 ≤ |t.2| * e.1 := mul_nonneg (abs_nonneg _) he
        nlinarith
      · simp only [List.map_nil, List.sum_nil]
        exact mul_nonneg (abs_nonneg _) (mul_nonneg he hN)
    linarith

theorem sum_groupTerms (m : Mult) (l : List (ℤ × ℤ[X])) (k : ℕ) :
    (groupTerms m l k).sum = (multPoly m * sumSq l).coeff k := by
  induction l with
  | nil => simp [groupTerms]
  | cons e l ih =>
    simp only [groupTerms, List.flatMap_cons, List.sum_append] at ih ⊢
    rw [ih, sum_entryTerms, sumSq_cons, mul_add, coeff_add]

theorem sum_abs_groupTerms (m : Mult) {l : List (ℤ × ℤ[X])} (hl : Weights l) (k : ℕ) :
    ((groupTerms m l k).map abs).sum ≤ (m.map fun t => |t.2|).sum * trace l := by
  induction l with
  | nil => simp [groupTerms, trace]
  | cons e l ih =>
    simp only [groupTerms, List.flatMap_cons, List.map_append, List.sum_append] at ih ⊢
    have h1 := sum_abs_entryTerms m (hl e (List.mem_cons_self ..)) k
    have h2 := ih fun e' h => hl e' (List.mem_cons_of_mem _ h)
    rw [trace_cons, mul_add]
    linarith

theorem multPoly_one : multPoly multOne = 1 := by simp [multPoly, multOne]
theorem multPoly_X : multPoly multX = X := by simp [multPoly, multX]
theorem multPoly_oneSubX : multPoly multOneSubX = 1 - X := by
  simp [multPoly, multOneSubX]
  ring
theorem multPoly_XOneSubX : multPoly multXOneSubX = X * (1 - X) := by
  simp [multPoly, multXOneSubX]
  ring

theorem replayTerms_sum (n : ℕ) (E : ℤ) (first second : List (ℤ × ℤ[X])) (k : ℕ) :
    (replayTerms n E first second k).sum = (core n E first second).coeff k := by
  unfold replayTerms core
  have hE : ((if k = 0 then [E] else []) : List ℤ).sum = (C E).coeff k := by
    rw [coeff_C]
    split_ifs <;> simp
  split_ifs with h0 hn hn
  all_goals simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, sum_groupTerms,
    multPoly_one, multPoly_X, multPoly_oneSubX, multPoly_XOneSubX, one_mul, coeff_add, coeff_C,
    h0, if_true, if_false]
  all_goals ring

end WeightedSizes

open WeightedSizes

/-- The products of `F²` themselves: every sub-multiset sum of the antidiagonal at `j` has
absolute value at most `normSq F`. -/
theorem sq_antidiagonal_bound (F : ℤ[X]) (j : ℕ) :
    (sqTerms F j).sum = (F ^ 2).coeff j ∧
      ∀ l : List ℤ, l.Subperm (sqTerms F j) → |l.sum| ≤ normSq F :=
  ⟨sum_sqTerms F j, fun _ h => (abs_sum_le_of_subperm h).trans (sum_abs_sqTerms F j)⟩

/-- S4, the replay majorant. For `E ≥ 0` and nonnegative weights, at every index `k` the listed
products sum to the coefficient `k` of the core, and every sub-multiset of them (any prefix of
any accumulation order, any partial sum of any summation tree) has absolute sum at most
`E + trace first + 2 trace second`. -/
theorem weighted_replay_bound (n : ℕ) {E : ℤ} {first second : List (ℤ × ℤ[X])} (hE : 0 ≤ E)
    (h₁ : Weights first) (h₂ : Weights second) (k : ℕ) :
    (replayTerms n E first second k).sum = (core n E first second).coeff k ∧
      ∀ l : List ℤ, l.Subperm (replayTerms n E first second k) →
        |l.sum| ≤ E + trace first + 2 * trace second := by
  refine ⟨replayTerms_sum n E first second k, fun l hl => (abs_sum_le_of_subperm hl).trans ?_⟩
  have hT₁ := trace_nonneg h₁
  have hT₂ := trace_nonneg h₂
  have hEk : ((if k = 0 then [E] else []).map abs).sum ≤ E := by
    split_ifs <;> simp [abs_of_nonneg hE, hE]
  have c1 : (multOne.map fun t => |t.2|).sum = 1 := by simp [multOne]
  have c1' : (multX.map fun t => |t.2|).sum = 1 := by simp [multX]
  have c2 : (multXOneSubX.map fun t => |t.2|).sum = 2 := by
    simp [multXOneSubX]
  have c2' : (multOneSubX.map fun t => |t.2|).sum = 2 := by
    simp [multOneSubX]
  unfold replayTerms
  rw [List.map_append, List.sum_append]
  by_cases hn : n % 2 = 0
  · rw [if_pos hn, List.map_append, List.sum_append]
    have a := sum_abs_groupTerms multOne h₁ k
    have b := sum_abs_groupTerms multXOneSubX h₂ k
    rw [c1] at a
    rw [c2] at b
    linarith
  · rw [if_neg hn, List.map_append, List.sum_append]
    have a := sum_abs_groupTerms multX h₁ k
    have b := sum_abs_groupTerms multOneSubX h₂ k
    rw [c1'] at a
    rw [c2'] at b
    linarith

/-- S4 for an integral certificate: at every index of the core, every sub-multiset of the
schoolbook products has absolute sum at most `E + trace first + 2 trace second ≤ E + 2 V`,
`V = c.trace`. -/
theorem IntWeightedCertificate.Valid.replay_bound {c : IntWeightedCertificate} {p : ℤ[X]}
    (hc : c.Valid p) (k : ℕ) (l : List ℤ)
    (hl : l.Subperm (replayTerms (c.coreDegree p) c.offset c.first c.second k)) :
    |l.sum| ≤ c.offset + WeightedSizes.trace c.first + 2 * WeightedSizes.trace c.second ∧
      |l.sum| ≤ c.offset + 2 * c.trace := by
  have h := (weighted_replay_bound (c.coreDegree p) hc.offset_nonneg hc.first_nonneg
    hc.second_nonneg k).2 l hl
  have := trace_nonneg hc.first_nonneg
  refine ⟨h, ?_⟩
  unfold IntWeightedCertificate.trace
  linarith

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.weighted_replay_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_replay_bound
