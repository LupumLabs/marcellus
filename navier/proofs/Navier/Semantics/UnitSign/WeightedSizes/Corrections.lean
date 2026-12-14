import Navier.Semantics.UnitSign.WeightedBridge

/-! Three controls on the expressiveness and size of weighted-square certificates.

* `weighted_w1_square`: with a nonconstant outer square, `(3X - 1)^2 (1 + X^2)` has a certificate
  with one square, `S = 3X - 1`, `E = 1`, `F = X`. The landed `weighted_w1_refuted` assumes
  `α = 0`, `β = 0` and `square = 1`; this is its complement.
* `weighted_square_degree_necessary`: dropping the constant-square guard from `PositiveShape` or
  `FirstContactShape`, with no other check on `S`, is unsound. `K = E = 1`, `S = 2X - 1` certify
  `(2X - 1)^2` (with `β = 1`, `(1 - X)(2X - 1)^2`), which vanish at `1/2`.
* `weighted_bernstein_reserve`: a natural-degree Bernstein vector with every coefficient `≥ c > 0`
  gives a flat `Positive` certificate with offset `e` for every `0 < e ≤ c`: subtract `e` from each
  coefficient, since the Bernstein basis sums to `1`. The landed `bernstein_leaf_weighted_pos`
  has offset `min(h 0, h 1) (1/2)^(2N - 1)` (natural subtraction), fixed by the end values
  alone.
  `weighted_bernstein_zero_reserve`: `(1 - X)^2 + X^2` has degree-2 vector `(1, 0, 1)`; for every
  `e > 0` the vector of `(1 - X)^2 + X^2 - e` has middle entry `-e < 0`, while the weighted
  language carries the whole minimum `1/2` in `E` with the one square `1 - 2X`. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial Weighted

set_option autoImplicit false

noncomputable section

/-- S6 (i): `(3X - 1)^2 (1 + X^2)` has the one-square certificate `K = 1`, `α = β = 0`,
`S = 3X - 1`, `E = 1`, first `[(1, X)]`, second empty. -/
theorem weighted_w1_square :
    ({ scale := 1, alpha := 0, beta := 0, square := 3 * X - 1, offset := 1,
        first := [(1, X)], second := [] } : WeightedCertificate).Valid
      ((3 * X - 1) ^ 2 * (1 + X ^ 2)) := by
  have h4 : ((3 * X - 1) ^ 2 * (1 + X ^ 2) : ℚ[X]).natDegree = 4 := w1Q_natDegree
  have hd : (3 * X - 1 : ℚ[X]).natDegree = 1 := by compute_degree!
  have hcd : WeightedCertificate.coreDegree ⟨1, 0, 0, 3 * X - 1, 1, [(1, X)], []⟩
      ((3 * X - 1) ^ 2 * (1 + X ^ 2)) = 2 * 1 := by
    simp only [WeightedCertificate.coreDegree, h4, hd]
  have hS : (3 * X - 1 : ℚ[X]) ≠ 0 := fun h => by
    rw [h, natDegree_zero] at hd
    exact zero_ne_one hd
  refine ⟨one_pos, hS, zero_le_one, ?_, weights_nil, ?_, ?_, ?_⟩
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact zero_le_one
  · simp only [h4, hd]
    norm_num
  · rw [hcd, caps_even]
    refine ⟨fun e he => ?_, fun e he => absurd he List.not_mem_nil⟩
    simp only [List.mem_singleton] at he
    subst he
    exact natDegree_X_le
  · rw [WeightedCertificate.core, hcd, core_even]
    simp only [sumSq_cons, sumSq_nil, map_one, pow_zero, one_mul, mul_zero, add_zero]

/-- S6 (ii): the constant-square guard is necessary. `K = E = 1`, `S = 2X - 1`, empty lists is
valid for `(2X - 1)^2` with `α = β = 0` and, with `β = 1`, for `(1 - X)(2X - 1)^2`; both vanish
at `1/2`. So neither strict soundness theorem survives dropping `S` constant with no other
check on `S`. -/
theorem weighted_square_degree_necessary :
    ({ scale := 1, alpha := 0, beta := 0, square := 2 * X - 1, offset := 1, first := [],
        second := [] } : WeightedCertificate).Valid ((2 * X - 1) ^ 2) ∧
    ({ scale := 1, alpha := 0, beta := 1, square := 2 * X - 1, offset := 1, first := [],
        second := [] } : WeightedCertificate).Valid ((1 - X) * (2 * X - 1) ^ 2) ∧
    aeval (1 / 2 : ℝ) ((2 * X - 1) ^ 2 : ℚ[X]) = 0 ∧
    aeval (1 / 2 : ℝ) ((1 - X) * (2 * X - 1) ^ 2 : ℚ[X]) = 0 ∧
    ¬ (∀ (c : WeightedCertificate) (p : ℚ[X]), c.Valid p → 0 < c.offset → c.alpha = 0 →
        c.beta = 0 → ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) ∧
    ¬ (∀ (c : WeightedCertificate) (p : ℚ[X]), c.Valid p → 0 < c.offset → c.alpha = 0 →
        1 ≤ c.beta → ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p) := by
  have hd : (2 * X - 1 : ℚ[X]).natDegree = 1 := by compute_degree!
  have hS : (2 * X - 1 : ℚ[X]) ≠ 0 := fun h => by
    rw [h, natDegree_zero] at hd
    exact zero_ne_one hd
  have h1X : (1 - X : ℚ[X]) ≠ 0 := fun h => by
    have := natDegree_one_sub_X (K := ℚ)
    rw [h, natDegree_zero] at this
    exact zero_ne_one this
  have h2 : ((2 * X - 1) ^ 2 : ℚ[X]).natDegree = 2 := by
    rw [natDegree_pow, hd]
  have h3 : ((1 - X) * (2 * X - 1) ^ 2 : ℚ[X]).natDegree = 3 := by
    rw [natDegree_mul h1X (pow_ne_zero 2 hS), natDegree_one_sub_X, h2]
  have hv1 : (⟨1, 0, 0, 2 * X - 1, 1, [], []⟩ : WeightedCertificate).Valid ((2 * X - 1) ^ 2) := by
    have hcd : WeightedCertificate.coreDegree ⟨1, 0, 0, 2 * X - 1, 1, [], []⟩
        ((2 * X - 1) ^ 2) = 2 * 0 := by
      simp only [WeightedCertificate.coreDegree, h2, hd]
    refine ⟨one_pos, hS, zero_le_one, weights_nil, weights_nil,
      by simp only [h2, hd]; norm_num, ?_, ?_⟩
    · rw [hcd, caps_even]
      simp
    · rw [WeightedCertificate.core, hcd, core_even]
      simp
  have hv2 : (⟨1, 0, 1, 2 * X - 1, 1, [], []⟩ : WeightedCertificate).Valid
      ((1 - X) * (2 * X - 1) ^ 2) := by
    have hcd : WeightedCertificate.coreDegree ⟨1, 0, 1, 2 * X - 1, 1, [], []⟩
        ((1 - X) * (2 * X - 1) ^ 2) = 2 * 0 := by
      simp only [WeightedCertificate.coreDegree, h3, hd]
    refine ⟨one_pos, hS, zero_le_one, weights_nil, weights_nil,
      by simp only [h3, hd]; norm_num, ?_, ?_⟩
    · rw [hcd, caps_even]
      simp
    · rw [WeightedCertificate.core, hcd, core_even]
      simp
  have hz1 : aeval (1 / 2 : ℝ) ((2 * X - 1) ^ 2 : ℚ[X]) = 0 := by
    simp only [map_pow, map_sub, map_mul, aeval_X, map_one, map_ofNat]
    norm_num
  have hz2 : aeval (1 / 2 : ℝ) ((1 - X) * (2 * X - 1) ^ 2 : ℚ[X]) = 0 := by
    simp only [map_pow, map_sub, map_mul, aeval_X, map_one, map_ofNat]
    norm_num
  refine ⟨hv1, hv2, hz1, hz2, fun h => ?_, fun h => ?_⟩
  · have := h _ _ hv1 one_pos rfl rfl (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hz1] at this
    exact lt_irrefl 0 this
  · have := h _ _ hv2 one_pos rfl le_rfl (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hz2] at this
    exact lt_irrefl 0 this

/-- S6 (iii): if every Bernstein coefficient of `h` on `[0, 1]` at its natural degree is at least
`c`, then for every `0 < e ≤ c` there is a flat `Positive` certificate with offset `e`: the
Bernstein certificate of `h - e`, weights `(b_k - e) C(N, k)`. -/
theorem weighted_bernstein_reserve (h : ℚ[X]) {c e : ℚ} (he : 0 < e) (hec : e ≤ c)
    (hb : ∀ k, (c : ℝ) ≤ restricted h.natDegree (h.map (algebraMap ℚ ℝ)) 0 1 k) :
    ∃ w : WeightedCertificate, w.Valid h ∧ w.PositiveShape ∧ w.scale = 1 ∧ w.alpha = 0 ∧
      w.beta = 0 ∧ w.square = 1 ∧ w.offset = e := by
  set N := h.natDegree with hN
  set b := ratBernstein N h with hbdef
  have hb' : ∀ k ≤ N, 0 ≤ b k - e := by
    intro k hk
    have := hb ⟨k, Nat.lt_succ_of_le hk⟩
    rw [← ratBernstein_cast] at this
    have : c ≤ b k := by exact_mod_cast this
    linarith
  obtain ⟨h₁, h₂⟩ := weights_bernstein hb'
  have hone : ∑ k ∈ range (N + 1), C (e * N.choose k) * (X ^ k * (1 - X) ^ (N - k)) =
      (C e : ℚ[X]) := by
    have hp := add_pow (X : ℚ[X]) (1 - X) N
    rw [add_sub_cancel, one_pow] at hp
    calc _ = C e * ∑ m ∈ range (N + 1), X ^ m * (1 - X) ^ (N - m) * (N.choose m : ℚ[X]) := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          simp only [map_mul, map_natCast]
          ring
      _ = C e := by rw [← hp, mul_one]
  have hsum : ∑ k ∈ range (N + 1), C ((b k - e) * N.choose k) * (X ^ k * (1 - X) ^ (N - k)) =
      h - C e := by
    have h1 : h = ∑ k ∈ range (N + 1), C (b k * N.choose k) * (X ^ k * (1 - X) ^ (N - k)) :=
      bernstein_expansion le_rfl
    calc _ = ∑ k ∈ range (N + 1), C (b k * N.choose k) * (X ^ k * (1 - X) ^ (N - k)) -
          ∑ k ∈ range (N + 1), C (e * N.choose k) * (X ^ k * (1 - X) ^ (N - k)) := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun k _ => ?_
          rw [sub_mul, map_sub, sub_mul]
      _ = h - C e := by rw [← h1, hone]
  refine ⟨WeightedCertificate.flat e (bernsteinFirst N fun k => b k - e)
      (bernsteinSecond N fun k => b k - e),
    WeightedCertificate.flat_valid he.le h₁ h₂ (caps_bernstein _ _) ?_,
    WeightedCertificate.flat_positiveShape he _ _, rfl, rfl, rfl, rfl, rfl⟩
  rw [core_offset, core_bernstein, hsum]
  ring

/-- S6 (iii), a zero coefficient: `(1 - X)^2 + X^2` has degree-2 Bernstein vector `(1, 0, 1)`;
for every `e > 0` the middle coefficient of `(1 - X)^2 + X^2 - e` is `-e < 0`, so no positive
reserve can be subtracted from that vector. The weighted certificate `E = 1/2`, one square
`1 - 2X` of weight `1/2`, carries the exact minimum `1/2`. -/
theorem weighted_bernstein_zero_reserve :
    restricted 2 (((1 - X) ^ 2 + X ^ 2 : ℚ[X]).map (algebraMap ℚ ℝ)) 0 1 1 = 0 ∧
    (∀ e : ℚ, 0 < e →
      restricted 2 (((1 - X) ^ 2 + X ^ 2 - C e : ℚ[X]).map (algebraMap ℚ ℝ)) 0 1 1 = -e) ∧
    ({ scale := 1, alpha := 0, beta := 0, square := 1, offset := 1 / 2,
        first := [(1 / 2, 1 - 2 * X)], second := [] } : WeightedCertificate).Valid
      ((1 - X) ^ 2 + X ^ 2) := by
  have hmid (e : ℚ) :
      restricted 2 (((1 - X) ^ 2 + X ^ 2 - C e : ℚ[X]).map (algebraMap ℚ ℝ)) 0 1 1 = -e := by
    have he : ((1 - X) ^ 2 + X ^ 2 - C e : ℚ[X]) = C 2 * X ^ 2 + C (-2) * X + C (1 - e) := by
      simp only [map_ofNat, map_neg, map_sub, map_one]
      ring
    have := ratBernstein_cast 2 ((1 - X) ^ 2 + X ^ 2 - C e) 1
    rw [← this, he, ratBernstein]
    simp [Fin.sum_univ_three, coeff_X, coeff_C, coeff_one, Nat.choose]
    ring
  have h2 : ((1 - X) ^ 2 + X ^ 2 : ℚ[X]).natDegree = 2 := by
    have : ((1 - X) ^ 2 + X ^ 2 : ℚ[X]) = C 2 * X ^ 2 - C 2 * X + 1 := by
      simp only [map_ofNat]
      ring
    rw [this]
    compute_degree!
  refine ⟨by simpa using hmid 0, fun e _ => hmid e, ?_⟩
  refine WeightedCertificate.flat_valid (by norm_num) ?_ weights_nil ?_ ?_
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    norm_num
  · rw [h2, show (2 : ℕ) = 2 * 1 from rfl, caps_even]
    refine ⟨fun e he => ?_, fun e he => absurd he List.not_mem_nil⟩
    simp only [List.mem_singleton] at he
    subst he
    simp only
    compute_degree
  · rw [h2, show (2 : ℕ) = 2 * 1 from rfl, core_even]
    simp only [sumSq_cons, sumSq_nil, add_zero, mul_zero]
    have hc : C (1 / 2 : ℚ) * 2 = 1 := by
      rw [show (2 : ℚ[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul]
      norm_num
    linear_combination (-(1 - 2 * X + 2 * X ^ 2)) * hc

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.weighted_w1_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_w1_square

/-- info: 'Navier.Semantics.UnitSign.weighted_square_degree_necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_square_degree_necessary

/-- info: 'Navier.Semantics.UnitSign.weighted_bernstein_reserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_bernstein_reserve

/-- info: 'Navier.Semantics.UnitSign.weighted_bernstein_zero_reserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_bernstein_zero_reserve
