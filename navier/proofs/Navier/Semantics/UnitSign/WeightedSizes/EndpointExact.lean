import Navier.Semantics.UnitSign.WeightedSizes.Endpoint
import Navier.Semantics.UnitSign.WeightedBridge

/-! The endpoint law is exact for strict claims.

For `h_A = (A X - 1)^2 + 1` and `h_A + X^n`, `A ≥ 1`, `n ≥ 3`, strict certificates (`E > 0`,
constant square) need a square of positive weight whose coefficient of `X` has absolute value
at least `A / 2 + 1` (even core degree) or `(A + 1) / 2` (odd core degree), natural division
(`weighted_endpoint_obstruction`, strict part). These values are attained, with every square
coefficient bounded by them:

* even core, `B = A / 2 + 1`: `B h_A = (2B - A) + A (B X - 1)^2 + A B (A - B) X^2`, plus
  `B (X^(n/2))²` for `h_A + X^n`;
* odd core, `A` odd, `B = (A + 1) / 2`: the same squares, those of `h_A` placed in both groups
  (`1 = X + (1 - X)`) and `B X^n = X · B (X^((n-1)/2))²`;
* odd core, `A = 2b` even: scale `2b + 1`, offset `2`,
  first group (multiplier `X`) `(8b³ - 4b², X)`, `(2b + 1, X^((n-1)/2))`, second group
  (multiplier `1 - X`) `(4b, 1 - b X)`, `(4b² (b - 1), X)`. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial Weighted

set_option autoImplicit false

noncomputable section

namespace WeightedSizes

theorem abs_coeff_lin_le {B : ℕ} (hB : 1 ≤ B) (i : ℕ) :
    |(C (B : ℤ) * X - 1).coeff i| ≤ (B : ℤ) := by
  rw [coeff_sub, coeff_C_mul_X, coeff_one]
  have : (1 : ℤ) ≤ B := by exact_mod_cast hB
  split_ifs <;> simp <;> omega

theorem abs_coeff_one_sub_le {b : ℕ} (hb : 1 ≤ b) (i : ℕ) :
    |(1 - C (b : ℤ) * X).coeff i| ≤ (b : ℤ) := by
  rw [coeff_sub, coeff_C_mul_X, coeff_one]
  have : (1 : ℤ) ≤ b := by exact_mod_cast hb
  split_ifs <;> simp <;> omega

theorem abs_coeff_X_pow_le {B : ℕ} (hB : 1 ≤ B) (m i : ℕ) :
    |((X : ℤ[X]) ^ m).coeff i| ≤ (B : ℤ) := by
  rw [coeff_X_pow]
  have : (1 : ℤ) ≤ B := by exact_mod_cast hB
  split_ifs
  · rw [abs_one]
    exact this
  · rw [abs_zero]
    positivity

theorem natDegree_lin_le (B : ℕ) : (C (B : ℤ) * X - 1).natDegree ≤ 1 := by compute_degree

theorem natDegree_one_sub_le (b : ℕ) : (1 - C (b : ℤ) * X).natDegree ≤ 1 := by compute_degree

/-- The even-core squares `(A, B X - 1)`, `(A B (A - B), X)`. -/
def evenSquares (A B : ℕ) : List (ℤ × ℤ[X]) :=
  [((A : ℤ), C (B : ℤ) * X - 1), ((A : ℤ) * B * ((A : ℤ) - B), X)]

theorem evenSquares_weights {A B : ℕ} (h2 : B ≤ A) : Weights (evenSquares A B) := by
  intro e he
  simp only [evenSquares, List.mem_cons, List.not_mem_nil, or_false] at he
  have : (0 : ℤ) ≤ (A : ℤ) - B := by
    have : (B : ℤ) ≤ A := by exact_mod_cast h2
    linarith
  rcases he with rfl | rfl
  · exact Nat.cast_nonneg A
  · exact mul_nonneg (by positivity) this

theorem evenSquares_natDegree {A B : ℕ} : ∀ e ∈ evenSquares A B, e.2.natDegree ≤ 1 := by
  intro e he
  simp only [evenSquares, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact natDegree_lin_le B
  · exact natDegree_X_le

theorem evenSquares_coeff {A B : ℕ} (hB : 1 ≤ B) :
    ∀ e ∈ evenSquares A B, ∀ i, |e.2.coeff i| ≤ (B : ℤ) := by
  intro e he i
  simp only [evenSquares, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact abs_coeff_lin_le hB i
  · simpa using abs_coeff_X_pow_le hB 1 i

theorem sumSq_evenSquares (A B : ℕ) :
    C (B : ℤ) * ((C (A : ℤ) * X - 1) ^ 2 + 1) = C (2 * (B : ℤ) - A) + sumSq (evenSquares A B) := by
  simp only [evenSquares, sumSq_cons, sumSq_nil, map_sub, map_mul, map_natCast, map_ofNat]
  ring

end WeightedSizes

open WeightedSizes

/-- S5 exact, even core `h_A = (A X - 1)^2 + 1`, `A ≥ 1`: every strict integral certificate
(`E > 0`, constant square) has a first-group square of positive weight with coefficient `1` of
absolute value at least `A / 2 + 1`, and some strict certificate has every square coefficient of
absolute value at most `A / 2 + 1`. -/
theorem weighted_endpoint_exact {A : ℕ} (hA : 1 ≤ A) :
    (∀ c : IntWeightedCertificate, c.Valid ((C (A : ℤ) * X - 1) ^ 2 + 1) →
      c.square.natDegree = 0 → 0 < c.offset →
      ∃ e ∈ c.first, 0 < e.1 ∧ ((A / 2 + 1 : ℕ) : ℤ) ≤ |e.2.coeff 1|) ∧
    (∃ c : IntWeightedCertificate, c.Valid ((C (A : ℤ) * X - 1) ^ 2 + 1) ∧ 0 < c.offset ∧
      c.alpha = 0 ∧ c.beta = 0 ∧ c.square = 1 ∧
      ∀ e ∈ c.first ++ c.second, ∀ i, |e.2.coeff i| ≤ ((A / 2 + 1 : ℕ) : ℤ)) := by
  refine ⟨fun c hc hS hE => ?_, ?_⟩
  · obtain ⟨e, he, hw, hb⟩ := ((weighted_endpoint_obstruction hA).1 c hc hS).2 hE
    exact ⟨e, he, hw, by push_cast; omega⟩
  · set B := A / 2 + 1 with hBdef
    have hB : 1 ≤ B := by omega
    have h1 : A < 2 * B := by omega
    have h2 : B ≤ A := by omega
    have hE : (0 : ℤ) < 2 * (B : ℤ) - A := by
      have : ((A : ℕ) : ℤ) < 2 * (B : ℤ) := by exact_mod_cast h1
      linarith
    refine ⟨⟨B, 0, 0, 1, 2 * (B : ℤ) - A, evenSquares A B, []⟩, ?_, hE, rfl, rfl, rfl, ?_⟩
    · refine IntWeightedCertificate.valid_of (by positivity) hE.le (evenSquares_weights h2)
        weights_nil ?_ ?_
      · rw [endpointH_natDegree hA, show (2 : ℕ) = 2 * 1 from rfl, caps_even]
        exact ⟨evenSquares_natDegree, fun e he => absurd he List.not_mem_nil⟩
      · rw [endpointH_natDegree hA, show (2 : ℕ) = 2 * 1 from rfl, core_even, sumSq_nil, mul_zero,
          add_zero]
        exact sumSq_evenSquares A B
    · intro e he
      rw [List.append_nil] at he
      exact evenSquares_coeff hB e he

/-- S5 exact, even core `h_A + X^n`, `n ≥ 4` even, `A ≥ 1`: least square-coefficient bound
`A / 2 + 1`, as for `h_A`. -/
theorem weighted_endpoint_exact_even {A n : ℕ} (hA : 1 ≤ A) (hn : 4 ≤ n) (hpar : n % 2 = 0) :
    (∀ c : IntWeightedCertificate, c.Valid ((C (A : ℤ) * X - 1) ^ 2 + 1 + X ^ n) →
      c.square.natDegree = 0 → 0 < c.offset →
      ∃ e ∈ c.first, 0 < e.1 ∧ ((A / 2 + 1 : ℕ) : ℤ) ≤ |e.2.coeff 1|) ∧
    (∃ c : IntWeightedCertificate, c.Valid ((C (A : ℤ) * X - 1) ^ 2 + 1 + X ^ n) ∧
      0 < c.offset ∧ c.alpha = 0 ∧ c.beta = 0 ∧ c.square = 1 ∧
      ∀ e ∈ c.first ++ c.second, ∀ i, |e.2.coeff i| ≤ ((A / 2 + 1 : ℕ) : ℤ)) := by
  refine ⟨fun c hc hS hE => ?_, ?_⟩
  · obtain ⟨e, he, hw, hb⟩ := (((weighted_endpoint_obstruction hA).2 n (by omega) c hc hS).1
      hpar).2 hE
    exact ⟨e, he, hw, by push_cast; omega⟩
  · set B := A / 2 + 1 with hBdef
    have hB : 1 ≤ B := by omega
    have h1 : A < 2 * B := by omega
    have h2 : B ≤ A := by omega
    have hE : (0 : ℤ) < 2 * (B : ℤ) - A := by
      have : ((A : ℕ) : ℤ) < 2 * (B : ℤ) := by exact_mod_cast h1
      linarith
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have hd : ((C (A : ℤ) * X - 1) ^ 2 + 1 + X ^ (2 * m)).natDegree = 2 * m :=
      endpointH_pow_natDegree A (by omega)
    refine ⟨⟨B, 0, 0, 1, 2 * (B : ℤ) - A, evenSquares A B ++ [((B : ℤ), X ^ m)], []⟩, ?_, hE,
      rfl, rfl, rfl, ?_⟩
    · refine IntWeightedCertificate.valid_of (by positivity) hE.le
        (weights_append (evenSquares_weights h2) ?_) weights_nil ?_ ?_
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        positivity
      · rw [hd, caps_even]
        refine ⟨fun e he => ?_, fun e he => absurd he List.not_mem_nil⟩
        rcases List.mem_append.mp he with he | he
        · exact (evenSquares_natDegree e he).trans (by omega)
        · simp only [List.mem_singleton] at he
          subst he
          exact natDegree_X_pow_le m
      · rw [hd, core_even, sumSq_nil, mul_zero, add_zero, sumSq_append]
        have h := sumSq_evenSquares A B
        simp only [sumSq_cons, sumSq_nil, add_zero]
        rw [show (X : ℤ[X]) ^ (2 * m) = (X ^ m) ^ 2 by ring]
        linear_combination h
    · intro e he i
      rw [List.append_nil] at he
      rcases List.mem_append.mp he with he | he
      · exact evenSquares_coeff hB e he i
      · simp only [List.mem_singleton] at he
        subst he
        exact abs_coeff_X_pow_le hB m i

/-- S5 exact, odd core `h_A + X^n`, `n ≥ 3` odd, `A ≥ 1`: every strict integral certificate has a
second-group (`1 - X`) square of positive weight with coefficient `1` of absolute value at least
`(A + 1) / 2`, and some strict certificate has every square coefficient of absolute value at most
`(A + 1) / 2`. -/
theorem weighted_endpoint_exact_odd {A n : ℕ} (hA : 1 ≤ A) (hn : 3 ≤ n) (hpar : n % 2 = 1) :
    (∀ c : IntWeightedCertificate, c.Valid ((C (A : ℤ) * X - 1) ^ 2 + 1 + X ^ n) →
      c.square.natDegree = 0 → 0 < c.offset →
      ∃ e ∈ c.second, 0 < e.1 ∧ (((A + 1) / 2 : ℕ) : ℤ) ≤ |e.2.coeff 1|) ∧
    (∃ c : IntWeightedCertificate, c.Valid ((C (A : ℤ) * X - 1) ^ 2 + 1 + X ^ n) ∧
      0 < c.offset ∧ c.alpha = 0 ∧ c.beta = 0 ∧ c.square = 1 ∧
      ∀ e ∈ c.first ++ c.second, ∀ i, |e.2.coeff i| ≤ (((A + 1) / 2 : ℕ) : ℤ)) := by
  refine ⟨fun c hc hS hE => ?_, ?_⟩
  · obtain ⟨e, he, hw, hb⟩ := (((weighted_endpoint_obstruction hA).2 n hn c hc hS).2
      hpar).2 hE
    exact ⟨e, he, hw, by push_cast; omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  have hd : ((C (A : ℤ) * X - 1) ^ 2 + 1 + X ^ (2 * m + 1)).natDegree = 2 * m + 1 :=
    endpointH_pow_natDegree A (by omega)
  have hm : 1 ≤ m := by omega
  rcases Nat.even_or_odd A with ⟨b, hb⟩ | hodd
  · -- `A = 2b`: scale `2b + 1`, offset `2`.
    have hb1 : 1 ≤ b := by omega
    have hbound : (A + 1) / 2 = b := by omega
    rw [hbound]
    set first : List (ℤ × ℤ[X]) :=
      [(8 * (b : ℤ) ^ 3 - 4 * (b : ℤ) ^ 2, X), (2 * (b : ℤ) + 1, X ^ m)]
    set second : List (ℤ × ℤ[X]) :=
      [(4 * (b : ℤ), 1 - C (b : ℤ) * X), (4 * (b : ℤ) ^ 2 * ((b : ℤ) - 1), X)]
    have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb1
    refine ⟨⟨2 * (b : ℤ) + 1, 0, 0, 1, 2, first, second⟩, ?_, by norm_num, rfl, rfl, rfl, ?_⟩
    · refine IntWeightedCertificate.valid_of (by positivity) (by norm_num) ?_ ?_ ?_ ?_
      · intro e he
        simp only [first, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp only <;> nlinarith
      · intro e he
        simp only [second, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp only <;> nlinarith
      · rw [hd, caps_odd]
        refine ⟨fun e he => ?_, fun e he => ?_⟩
        · simp only [first, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact natDegree_X_le.trans hm
          · exact natDegree_X_pow_le m
        · simp only [second, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact (natDegree_one_sub_le b).trans hm
          · exact natDegree_X_le.trans hm
      · rw [hd, core_odd]
        simp only [first, second, sumSq_cons, sumSq_nil, add_zero, map_sub, map_mul, map_add,
          map_pow, map_natCast, map_ofNat, map_one, hb]
        push_cast
        ring
    · intro e he i
      simp only [first, second, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with (rfl | rfl) | (rfl | rfl)
      · simpa using abs_coeff_X_pow_le hb1 1 i
      · exact abs_coeff_X_pow_le hb1 m i
      · exact abs_coeff_one_sub_le hb1 i
      · simpa using abs_coeff_X_pow_le hb1 1 i
  · -- `A` odd: `B = (A + 1) / 2`, offset `2B - A = 1`.
    set B := (A + 1) / 2 with hBdef
    have hB : 1 ≤ B := by omega
    have h1 : 2 * B = A + 1 := by obtain ⟨k, hk⟩ := hodd; omega
    have h2 : B ≤ A := by omega
    have hE : 2 * (B : ℤ) - A = 1 := by
      have : ((2 * B : ℕ) : ℤ) = ((A + 1 : ℕ) : ℤ) := by rw [h1]
      push_cast at this
      linarith
    refine ⟨⟨B, 0, 0, 1, 2 * (B : ℤ) - A, evenSquares A B ++ [((B : ℤ), X ^ m)],
      evenSquares A B⟩, ?_, by rw [hE]; norm_num, rfl, rfl, rfl, ?_⟩
    · have hw : Weights [((B : ℤ), (X : ℤ[X]) ^ m)] := by
        intro e he
        simp only [List.mem_singleton] at he
        subst he
        positivity
      refine IntWeightedCertificate.valid_of (by positivity) (by rw [hE]; norm_num)
        (weights_append (evenSquares_weights h2) hw) (evenSquares_weights h2) ?_ ?_
      · rw [hd, caps_odd]
        refine ⟨fun e he => ?_, fun e he => (evenSquares_natDegree e he).trans hm⟩
        rcases List.mem_append.mp he with he | he
        · exact (evenSquares_natDegree e he).trans hm
        · simp only [List.mem_singleton] at he
          subst he
          exact natDegree_X_pow_le m
      · rw [hd, core_odd, sumSq_append]
        have h := sumSq_evenSquares A B
        simp only [sumSq_cons, sumSq_nil, add_zero]
        rw [show (X : ℤ[X]) ^ (2 * m + 1) = X * (X ^ m) ^ 2 by ring]
        linear_combination h
    · intro e he i
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · exact evenSquares_coeff hB e he i
        · simp only [List.mem_singleton] at he
          subst he
          exact abs_coeff_X_pow_le hB m i
      · exact evenSquares_coeff hB e he i

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.weighted_endpoint_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_endpoint_exact

/-- info: 'Navier.Semantics.UnitSign.weighted_endpoint_exact_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_endpoint_exact_even

/-- info: 'Navier.Semantics.UnitSign.weighted_endpoint_exact_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_endpoint_exact_odd
