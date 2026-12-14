import Navier.Semantics.UnitSign.Weighted

/-! Size notions for integral weighted-square certificates (`IntWeightedCertificate`).

All are read off the power-basis coefficient vectors, as an integer verifier stores them:

* `normSq F = ∑_{i ≤ deg F} F_i²`, the squared Euclidean norm of the coefficient vector; any
  dense vector covering the support gives the same sum (`normSq_eq_sum_range`).
* `trace l = ∑ C ‖F‖²` over a list of (weight, polynomial): the trace of the Gram matrix of the
  weighted squares in the monomial basis. A certificate has one trace per group.
* `height`: the largest absolute value among the scale, the offset, the coefficients of the
  outer square, the weights and the coefficients of the square polynomials. Its bit length is
  the report's magnitude height. The endpoint exponents are not counted. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial

set_option autoImplicit false

namespace WeightedSizes

/-- Squared Euclidean norm of the power-basis coefficient vector. -/
def normSq (F : ℤ[X]) : ℤ := ∑ i ∈ range (F.natDegree + 1), F.coeff i ^ 2

/-- `∑ C ‖F‖²` over a list of (weight, polynomial). -/
def trace (l : List (ℤ × ℤ[X])) : ℤ := (l.map fun e => e.1 * normSq e.2).sum

/-- Largest absolute coefficient of a polynomial. -/
def polyHeight (F : ℤ[X]) : ℕ := (range (F.natDegree + 1)).sup fun i => (F.coeff i).natAbs

/-- Height of one list entry: its weight and its coefficients. -/
def entryHeight (e : ℤ × ℤ[X]) : ℕ := max e.1.natAbs (polyHeight e.2)

/-- Height of a list. -/
def listHeight (l : List (ℤ × ℤ[X])) : ℕ := (l.map entryHeight).foldr max 0

theorem normSq_nonneg (F : ℤ[X]) : 0 ≤ normSq F := sum_nonneg fun _ _ => sq_nonneg _

/-- Any range covering the support gives `normSq`. -/
theorem normSq_eq_sum_range {F : ℤ[X]} {N : ℕ} (hN : F.natDegree < N) :
    normSq F = ∑ i ∈ range N, F.coeff i ^ 2 := by
  unfold normSq
  refine sum_subset (range_subset_range.mpr hN) fun i hi hi' => ?_
  rw [mem_range, not_lt] at hi'
  rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_pow two_ne_zero]

/-- Every partial sum of squares of coefficients from index `0` is at most `normSq`. -/
theorem sum_range_sq_le_normSq (F : ℤ[X]) (N : ℕ) :
    ∑ i ∈ range N, F.coeff i ^ 2 ≤ normSq F := by
  rw [normSq_eq_sum_range (N := max N (F.natDegree + 1)) (by omega)]
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (le_max_left _ _))
    fun _ _ _ => sq_nonneg _

theorem coeff_sq_le_normSq (F : ℤ[X]) (i : ℕ) : F.coeff i ^ 2 ≤ normSq F := by
  refine le_trans ?_ (sum_range_sq_le_normSq F (i + 1))
  exact single_le_sum (f := fun j => F.coeff j ^ 2) (fun _ _ => sq_nonneg _)
    (mem_range.mpr (Nat.lt_succ_self i))

theorem trace_nil : trace [] = 0 := rfl

theorem trace_cons (e : ℤ × ℤ[X]) (l : List (ℤ × ℤ[X])) :
    trace (e :: l) = e.1 * normSq e.2 + trace l := by
  simp [trace]

theorem trace_append (l₁ l₂ : List (ℤ × ℤ[X])) : trace (l₁ ++ l₂) = trace l₁ + trace l₂ := by
  simp [trace]

theorem trace_nonneg {l : List (ℤ × ℤ[X])} (hl : Weighted.Weights l) : 0 ≤ trace l := by
  induction l with
  | nil => simp [trace]
  | cons e l ih =>
    rw [trace_cons]
    have := ih fun e' h => hl e' (List.mem_cons_of_mem _ h)
    have := mul_nonneg (hl e (List.mem_cons_self ..)) (normSq_nonneg e.2)
    linarith

/-- One entry's share of the trace. -/
theorem le_trace {l : List (ℤ × ℤ[X])} (hl : Weighted.Weights l) {e : ℤ × ℤ[X]} (he : e ∈ l) :
    e.1 * normSq e.2 ≤ trace l := by
  induction l with
  | nil => exact absurd he List.not_mem_nil
  | cons e' l ih =>
    have hl' : Weighted.Weights l := fun e'' h => hl e'' (List.mem_cons_of_mem _ h)
    rw [trace_cons]
    rcases List.mem_cons.mp he with rfl | he
    · linarith [trace_nonneg hl']
    · linarith [ih hl' he, mul_nonneg (hl e' (List.mem_cons_self ..)) (normSq_nonneg e'.2)]

theorem polyHeight_le_iff {F : ℤ[X]} {B : ℕ} :
    polyHeight F ≤ B ↔ ∀ i, (F.coeff i).natAbs ≤ B := by
  rw [polyHeight, Finset.sup_le_iff]
  refine ⟨fun h i => ?_, fun h i _ => h i⟩
  by_cases hi : i ≤ F.natDegree
  · exact h i (mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem listHeight_le_iff {l : List (ℤ × ℤ[X])} {B : ℕ} :
    listHeight l ≤ B ↔ ∀ e ∈ l, e.1.natAbs ≤ B ∧ ∀ i, (e.2.coeff i).natAbs ≤ B := by
  induction l with
  | nil => simp [listHeight]
  | cons e l ih =>
    simp only [listHeight, List.map_cons, List.foldr_cons] at ih ⊢
    rw [max_le_iff, ih, entryHeight, max_le_iff, polyHeight_le_iff]
    simp

end WeightedSizes

open WeightedSizes

/-- The height of an integral certificate: the largest absolute value among its scale, offset,
outer-square coefficients, weights and square-polynomial coefficients. -/
def IntWeightedCertificate.height (c : IntWeightedCertificate) : ℕ :=
  max (max c.scale.natAbs c.offset.natAbs)
    (max (polyHeight c.square) (max (listHeight c.first) (listHeight c.second)))

/-- The two group traces. -/
def IntWeightedCertificate.trace (c : IntWeightedCertificate) : ℤ :=
  WeightedSizes.trace c.first + WeightedSizes.trace c.second

theorem IntWeightedCertificate.height_le_iff {c : IntWeightedCertificate} {B : ℕ} :
    c.height ≤ B ↔ c.scale.natAbs ≤ B ∧ c.offset.natAbs ≤ B ∧
      (∀ i, (c.square.coeff i).natAbs ≤ B) ∧
      ∀ e ∈ c.first ++ c.second, e.1.natAbs ≤ B ∧ ∀ i, (e.2.coeff i).natAbs ≤ B := by
  simp only [IntWeightedCertificate.height, max_le_iff, polyHeight_le_iff, listHeight_le_iff,
    List.mem_append]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    exact ⟨h1, h2, h3, fun e he => he.elim (h4 e) (h5 e)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, h3, fun e he => h4 e (Or.inl he), fun e he => h4 e (Or.inr he)⟩

/-- Validity of an explicit integral certificate with no endpoint powers and square `1`. -/
theorem IntWeightedCertificate.valid_of {p : ℤ[X]} {K E : ℤ} {first second : List (ℤ × ℤ[X])}
    (hK : 0 < K) (hE : 0 ≤ E) (h₁ : Weighted.Weights first) (h₂ : Weighted.Weights second)
    (hcaps : Weighted.Caps p.natDegree first second)
    (hid : C K * p = Weighted.core p.natDegree E first second) :
    (⟨K, 0, 0, 1, E, first, second⟩ : IntWeightedCertificate).Valid p := by
  have hn : IntWeightedCertificate.coreDegree ⟨K, 0, 0, 1, E, first, second⟩ p = p.natDegree := by
    simp [IntWeightedCertificate.coreDegree]
  refine ⟨hK, one_ne_zero, hE, h₁, h₂, by simp, by rw [hn]; exact hcaps, ?_⟩
  rw [hn]
  simpa using hid

theorem IntWeightedCertificate.scale_le_height (c : IntWeightedCertificate) :
    c.scale.natAbs ≤ c.height :=
  (IntWeightedCertificate.height_le_iff.mp le_rfl).1

theorem IntWeightedCertificate.entry_le_height (c : IntWeightedCertificate)
    {e : ℤ × ℤ[X]} (he : e ∈ c.first ++ c.second) :
    e.1.natAbs ≤ c.height ∧ ∀ i, (e.2.coeff i).natAbs ≤ c.height :=
  (IntWeightedCertificate.height_le_iff.mp le_rfl).2.2.2 e he

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.IntWeightedCertificate.height_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.IntWeightedCertificate.height_le_iff

/-- info: 'Navier.Semantics.UnitSign.WeightedSizes.normSq_eq_sum_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.WeightedSizes.normSq_eq_sum_range
