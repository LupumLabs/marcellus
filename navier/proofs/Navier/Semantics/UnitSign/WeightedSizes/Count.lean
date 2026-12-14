import Navier.Semantics.UnitSign.WeightedSizes.Endpoint
import Navier.Semantics.UnitSign.WeightedBridge

/-! The family `p_k = 1 + 8^k X^2` shows how fewer squares force more height.

Every valid integral certificate for `p_k` has `α = β = 0` (`p_k(0) = 1`, `p_k(1) = 1 + 8^k`) and
a constant square (a linear square would have a real root, where `p_k ≥ 1`), so its core has
degree `2`, first-group squares of degree `≤ 1` and constant second-group squares. With square
`s`, coefficient `0` gives `K = s² R(0) ≥ s²`, coefficient `2` gives
`K 8^k = s² (∑ C F₁² - ∑ D G₀²)`; hence `8^k ≤ ∑ C F₁² ≤ r H³` when at most `r` first-group
squares have positive weight and every certificate integer is at most `H`
(`weighted_count_bound`). So one square per group needs height `≥ 2^k`, attained by
`(2^k, 2^k X)`; with no count limit `8^k` copies of `(1, X)` have height `1`
(`weighted_count_height`). Both witnesses have trace `8^k`: the replay majorant does not see the
difference. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial Weighted

set_option autoImplicit false

noncomputable section

namespace WeightedSizes

/-- `p_k = 1 + 8^k X^2`. -/
abbrev countP (k : ℕ) : ℤ[X] := 1 + C ((8 : ℤ) ^ k) * X ^ 2

theorem countP_natDegree (k : ℕ) : (countP k).natDegree = 2 := by
  have : ((8 : ℤ) ^ k) ≠ 0 := by positivity
  unfold countP
  compute_degree!

theorem coeff_two_sq {F : ℤ[X]} (hF : F.natDegree ≤ 1) : (F ^ 2).coeff 2 = F.coeff 1 ^ 2 := by
  have h2 : F.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [sq, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_succ,
    sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl, h2]
  ring

theorem coeff_two_sumSq {l : List (ℤ × ℤ[X])} (hl : ∀ e ∈ l, e.2.natDegree ≤ 1) :
    (sumSq l).coeff 2 = (l.map fun e => e.1 * e.2.coeff 1 ^ 2).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [sumSq_cons, coeff_add, ih fun e' h => hl e' (List.mem_cons_of_mem _ h), List.map_cons,
      List.sum_cons, coeff_C_mul, coeff_two_sq (hl e (List.mem_cons_self ..))]

theorem active_sum_le {l : List (ℤ × ℤ[X])} (hl : Weights l) {H : ℤ}
    (hb : ∀ e ∈ l, e.1 ≤ H ∧ |e.2.coeff 1| ≤ H) :
    (l.map fun e => e.1 * e.2.coeff 1 ^ 2).sum ≤
      (l.filter fun e => decide (0 < e.1)).length * H ^ 3 := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have ih' := ih (fun e' h => hl e' (List.mem_cons_of_mem _ h))
      (fun e' h => hb e' (List.mem_cons_of_mem _ h))
    have hw := hl e (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := hb e (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hp : 0 < e.1
    · simp only [hp, decide_true, if_true, List.length_cons]
      have hsq : e.2.coeff 1 ^ 2 ≤ H ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have : e.1 * e.2.coeff 1 ^ 2 ≤ H * H ^ 2 :=
        mul_le_mul h1 hsq (sq_nonneg _) (hw.trans h1)
      push_cast
      nlinarith
    · have : e.1 = 0 := le_antisymm (not_lt.mp hp) hw
      simp only [this, zero_mul, zero_add]
      exact ih'

/-- The square of a valid certificate for `p_k` is constant. -/
theorem countP_square {k : ℕ} {c : IntWeightedCertificate} (hc : c.Valid (countP k)) :
    c.square.natDegree = 0 := by
  have hd := hc.budget
  rw [countP_natDegree] at hd
  by_contra h0
  have h1 : c.square.natDegree = 1 := by omega
  set s1 := c.square.coeff 1
  set s0 := c.square.coeff 0
  have hs1 : s1 ≠ 0 := by
    have := leadingCoeff_ne_zero.mpr hc.square_ne
    rwa [leadingCoeff, h1] at this
  have hS : c.square = C s1 * X + C s0 := eq_X_add_C_of_natDegree_le_one h1.le
  set x : ℝ := -(s0 : ℝ) / s1
  have hx : aeval x c.square = 0 := by
    rw [hS]
    simp only [map_add, map_mul, aeval_X, eq_intCast, map_intCast, x]
    field_simp
    ring
  have h := congrArg (aeval x) hc.identity
  simp only [map_mul, map_pow, hx, zero_pow two_ne_zero, mul_zero, zero_mul] at h
  have hK : (0 : ℝ) < c.scale := by exact_mod_cast hc.scale_pos
  have hp : (0 : ℝ) < aeval x (countP k) := by
    simp only [countP, map_add, map_one, map_mul, map_pow, aeval_X, eq_intCast, map_intCast]
    push_cast
    positivity
  rw [aeval_C, algebraMap_int_eq, eq_intCast] at h
  exact (mul_pos hK hp).ne' h

/-- `8^k ≤ ∑ C F₁²` over the first group, for every valid certificate. -/
theorem countP_first {k : ℕ} {c : IntWeightedCertificate} (hc : c.Valid (countP k)) :
    (∀ e ∈ c.first, e.2.natDegree ≤ 1) ∧
      (8 : ℤ) ^ k ≤ (c.first.map fun e => e.1 * e.2.coeff 1 ^ 2).sum := by
  have hS := countP_square hc
  have hcd := coreDegree_of_const hc hS (by simp) (by simp; positivity)
  rw [countP_natDegree] at hcd
  have hcaps := hc.caps
  rw [hcd, show (2 : ℕ) = 2 * 1 from rfl, caps_even] at hcaps
  have hK := hc.scale_pos
  have hid := hc.identity
  have hα : c.alpha = 0 := by
    have := hcd
    simp only [IntWeightedCertificate.coreDegree, countP_natDegree, hS] at this
    omega
  have hβ : c.beta = 0 := by
    have := hcd
    simp only [IntWeightedCertificate.coreDegree, countP_natDegree, hS] at this
    omega
  set s := c.square.coeff 0
  have hs : s ≠ 0 := by
    intro h0'
    apply hc.square_ne
    rw [eq_C_of_natDegree_eq_zero hS]
    simp [s, h0']
  rw [eq_C_of_natDegree_eq_zero hS, hα, hβ, pow_zero, pow_zero, one_mul, one_mul, ← C_pow, hcd]
    at hid
  have e0 := congrArg (coeff · 0) hid
  have e2 := congrArg (coeff · 2) hid
  simp only [coeff_C_mul] at e0 e2
  obtain ⟨c0, -⟩ := core_coeff_even (n := 2) rfl c.offset c.first c.second
  have c2 : (core 2 c.offset c.first c.second).coeff 2 =
      (c.first.map fun e => e.1 * e.2.coeff 1 ^ 2).sum - (sumSq c.second).coeff 0 := by
    rw [core_even (m := 1), coeff_add, coeff_add, coeff_C, if_neg (by norm_num),
      coeff_two_sumSq hcaps.1]
    have hX : (X * (1 - X) * sumSq c.second).coeff 2 =
        (sumSq c.second).coeff 1 - (sumSq c.second).coeff 0 := by
      rw [show X * (1 - X) * sumSq c.second = X * sumSq c.second - X ^ 2 * sumSq c.second by
        ring, coeff_sub, show (2 : ℕ) = 1 + 1 from rfl, coeff_X_mul, coeff_X_pow_mul']
      simp
    have hQ1 : (sumSq c.second).coeff 1 = 0 := by
      rw [coeff_one_sumSq]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      have : e.2.natDegree = 0 := by have := hcaps.2 e he; omega
      rw [coeff_eq_zero_of_natDegree_lt (by omega : e.2.natDegree < 1)]
      ring
    rw [hX, hQ1]
    ring
  rw [c0] at e0
  rw [c2] at e2
  have hQ := coeff_zero_sumSq_nonneg hc.second_nonneg
  have hP0 := coeff_zero_sumSq_nonneg hc.first_nonneg
  have hs2 : 0 < s ^ 2 := by positivity
  simp only [countP, coeff_add, coeff_one, coeff_C_mul, coeff_X_pow] at e0 e2
  norm_num at e0 e2
  -- `K = s² R(0)`, `R(0) ≥ 1`
  have hR0 : 1 ≤ c.offset + (sumSq c.first).coeff 0 := by
    have : 0 < s ^ 2 * (c.offset + (sumSq c.first).coeff 0) := by rw [← e0]; exact hK
    have := pos_of_mul_pos_right this hs2.le
    omega
  refine ⟨hcaps.1, ?_⟩
  set P := (c.first.map fun e => e.1 * e.2.coeff 1 ^ 2).sum
  have hKs : s ^ 2 ≤ c.scale := by rw [e0]; nlinarith
  have h8 : (0 : ℤ) < 8 ^ k := by positivity
  have : s ^ 2 * 8 ^ k ≤ s ^ 2 * P := by nlinarith
  exact le_of_mul_le_mul_left this hs2

end WeightedSizes

open WeightedSizes

/-- S7, the count-height bound on `p_k = 1 + 8^k X^2`: every valid integral certificate with at
most `r` first-group squares of positive weight has `8^k ≤ r H³`, `H` its height. -/
theorem weighted_count_bound {k r : ℕ} {c : IntWeightedCertificate}
    (hc : c.Valid (1 + C ((8 : ℤ) ^ k) * X ^ 2))
    (hr : (c.first.filter fun e => decide (0 < e.1)).length ≤ r) :
    8 ^ k ≤ r * c.height ^ 3 := by
  obtain ⟨hdeg, h8⟩ := countP_first hc
  have hb : ∀ e ∈ c.first, e.1 ≤ (c.height : ℤ) ∧ |e.2.coeff 1| ≤ (c.height : ℤ) := by
    intro e he
    obtain ⟨h1, h2⟩ := c.entry_le_height (List.mem_append_left _ he)
    refine ⟨le_trans (le_abs_self _) ?_, ?_⟩
    · rw [← Int.natCast_natAbs]
      exact_mod_cast h1
    · rw [← Int.natCast_natAbs]
      exact_mod_cast h2 1
  have hr' : ((c.first.filter fun e => decide (0 < e.1)).length : ℤ) ≤ r := by exact_mod_cast hr
  have h3 : (0 : ℤ) ≤ (c.height : ℤ) ^ 3 := by positivity
  have := (h8.trans (active_sum_le hc.first_nonneg hb)).trans (mul_le_mul_of_nonneg_right hr' h3)
  exact_mod_cast this

namespace WeightedSizes

/-- One square: `K = E = 1`, `(2^k, 2^k X)`. -/
def countOne (k : ℕ) : IntWeightedCertificate :=
  ⟨1, 0, 0, 1, 1, [((2 : ℤ) ^ k, C ((2 : ℤ) ^ k) * X)], []⟩

/-- `8^k` unit squares: `K = E = 1`, `8^k` copies of `(1, X)`. -/
def countMany (k : ℕ) : IntWeightedCertificate :=
  ⟨1, 0, 0, 1, 1, List.replicate (8 ^ k) (1, X), []⟩

theorem sumSq_replicate (N : ℕ) (e : ℤ × ℤ[X]) :
    sumSq (List.replicate N e) = (N : ℤ[X]) * (C e.1 * e.2 ^ 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.replicate_succ, sumSq_cons, ih]
    push_cast
    ring

theorem countOne_valid (k : ℕ) : (countOne k).Valid (countP k) := by
  refine IntWeightedCertificate.valid_of one_pos zero_le_one ?_ weights_nil ?_ ?_
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    positivity
  · rw [countP_natDegree, show (2 : ℕ) = 2 * 1 from rfl, caps_even]
    refine ⟨fun e he => ?_, fun e he => absurd he List.not_mem_nil⟩
    simp only [List.mem_singleton] at he
    subst he
    exact (natDegree_C_mul_le _ X).trans natDegree_X_le
  · rw [countP_natDegree, show (2 : ℕ) = 2 * 1 from rfl, core_even]
    simp only [sumSq_cons, sumSq_nil, map_one, one_mul, mul_zero, add_zero, countP]
    rw [show (8 : ℤ) ^ k = ((2 : ℤ) ^ k) ^ 3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    simp only [map_pow, map_ofNat]
    ring

theorem countMany_valid (k : ℕ) : (countMany k).Valid (countP k) := by
  refine IntWeightedCertificate.valid_of one_pos zero_le_one ?_ weights_nil ?_ ?_
  · intro e he
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp he
    exact zero_le_one
  · rw [countP_natDegree, show (2 : ℕ) = 2 * 1 from rfl, caps_even]
    refine ⟨fun e he => ?_, fun e he => absurd he List.not_mem_nil⟩
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp he
    exact natDegree_X_le
  · rw [countP_natDegree, show (2 : ℕ) = 2 * 1 from rfl, core_even]
    simp only [sumSq_replicate, sumSq_nil, map_one, one_mul, mul_zero, add_zero, countP,
      map_pow, map_ofNat]
    push_cast
    ring

theorem abs_coeff_C_mul_X_le (a : ℤ) (i : ℕ) : |(C a * X).coeff i| ≤ |a| := by
  rw [coeff_C_mul_X]
  split_ifs
  · exact le_rfl
  · rw [abs_zero]
    exact abs_nonneg a

theorem countOne_height (k : ℕ) : (countOne k).height = 2 ^ k := by
  have hp : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
  have habs : ((2 : ℤ) ^ k).natAbs = 2 ^ k := by
    rw [← Int.ofNat_inj, Int.natCast_natAbs, abs_of_nonneg (by positivity)]
    push_cast
    rfl
  refine le_antisymm (IntWeightedCertificate.height_le_iff.mpr ⟨?_, ?_, fun i => ?_, ?_⟩) ?_
  · simpa [countOne] using hp
  · simpa [countOne] using hp
  · simp only [countOne, coeff_one]
    split_ifs <;> simp [hp]
  · intro e he
    simp only [countOne, List.append_nil, List.mem_singleton] at he
    subst he
    refine ⟨habs.le, fun i => ?_⟩
    rw [← Int.ofNat_le, Int.natCast_natAbs]
    have := abs_coeff_C_mul_X_le ((2 : ℤ) ^ k) i
    rw [abs_of_nonneg (show (0 : ℤ) ≤ 2 ^ k by positivity)] at this
    push_cast
    exact this
  · have := (countOne k).entry_le_height (e := ((2 : ℤ) ^ k, C ((2 : ℤ) ^ k) * X))
      (by simp [countOne])
    rw [habs] at this
    exact this.1

theorem countMany_height (k : ℕ) : (countMany k).height = 1 := by
  refine le_antisymm (IntWeightedCertificate.height_le_iff.mpr ⟨by simp [countMany],
    by simp [countMany], fun i => ?_, ?_⟩) ?_
  · simp only [countMany, coeff_one]
    split_ifs <;> simp
  · intro e he
    simp only [countMany, List.append_nil] at he
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp he
    refine ⟨by simp, fun i => ?_⟩
    rw [coeff_X]
    split_ifs <;> simp
  · have := (countMany k).scale_le_height
    simpa [countMany] using this

theorem one_le_height {c : IntWeightedCertificate} {p : ℤ[X]} (hc : c.Valid p) :
    1 ≤ c.height := by
  have := c.scale_le_height
  have := hc.scale_pos
  omega

theorem normSq_C_mul_X (a : ℤ) : normSq (C a * X) = a ^ 2 := by
  rw [normSq_eq_sum_range (N := 2) (((natDegree_C_mul_le a X).trans natDegree_X_le).trans_lt
      (by norm_num)),
    sum_range_succ, sum_range_one, coeff_C_mul_X, coeff_C_mul_X]
  simp

end WeightedSizes

open WeightedSizes

/-- S7 decided on `p_k = 1 + 8^k X^2`: the least height of a valid integral certificate with at
most one square of positive weight in each group is `2^k`; with no count limit it is `1`. -/
theorem weighted_count_height (k : ℕ) :
    IsLeast {H : ℕ | ∃ c : IntWeightedCertificate, c.Valid (1 + C ((8 : ℤ) ^ k) * X ^ 2) ∧
        (c.first.filter fun e => decide (0 < e.1)).length ≤ 1 ∧
        (c.second.filter fun e => decide (0 < e.1)).length ≤ 1 ∧ c.height = H} (2 ^ k) ∧
    IsLeast {H : ℕ | ∃ c : IntWeightedCertificate, c.Valid (1 + C ((8 : ℤ) ^ k) * X ^ 2) ∧
        c.height = H} 1 := by
  refine ⟨⟨⟨countOne k, countOne_valid k, ?_, by simp [countOne], countOne_height k⟩, ?_⟩,
    ⟨⟨countMany k, countMany_valid k, countMany_height k⟩, ?_⟩⟩
  · simp only [countOne, List.filter_cons, List.filter_nil]
    split_ifs <;> simp
  · rintro H ⟨c, hc, h1, -, rfl⟩
    have h := weighted_count_bound hc h1
    rw [one_mul, show 8 ^ k = (2 ^ k) ^ 3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num] at h
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h
  · rintro H ⟨c, hc, rfl⟩
    exact one_le_height hc

/-- The instance `k = 1`: `1 + 8 X^2` has least height `2` with one square per group and `1` with
no count limit. Both witnesses have trace `8` (`weighted_count_trace`). -/
theorem weighted_count_height_eight :
    IsLeast {H : ℕ | ∃ c : IntWeightedCertificate, c.Valid (1 + C (8 : ℤ) * X ^ 2) ∧
        (c.first.filter fun e => decide (0 < e.1)).length ≤ 1 ∧
        (c.second.filter fun e => decide (0 < e.1)).length ≤ 1 ∧ c.height = H} 2 ∧
    IsLeast {H : ℕ | ∃ c : IntWeightedCertificate, c.Valid (1 + C (8 : ℤ) * X ^ 2) ∧
        c.height = H} 1 := by
  simpa using weighted_count_height 1

/-- Both witnesses of `weighted_count_height` have trace `8^k`. -/
theorem weighted_count_trace (k : ℕ) :
    (countOne k).trace = 8 ^ k ∧ (countMany k).trace = 8 ^ k := by
  constructor
  · simp only [IntWeightedCertificate.trace, countOne, WeightedSizes.trace_cons,
      WeightedSizes.trace_nil, normSq_C_mul_X, add_zero]
    rw [show (8 : ℤ) ^ k = ((2 : ℤ) ^ k) ^ 3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    ring
  · have hX : normSq (X : ℤ[X]) = 1 := by simpa using normSq_C_mul_X 1
    have h (N : ℕ) : WeightedSizes.trace (List.replicate N ((1 : ℤ), (X : ℤ[X]))) = N := by
      induction N with
      | zero => rfl
      | succ N ih =>
        rw [List.replicate_succ, WeightedSizes.trace_cons, ih, hX]
        push_cast
        ring
    simp only [IntWeightedCertificate.trace, countMany, h, WeightedSizes.trace_nil, add_zero]
    push_cast
    rfl

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.weighted_count_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_count_bound

/-- info: 'Navier.Semantics.UnitSign.weighted_count_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_count_height

/-- info: 'Navier.Semantics.UnitSign.weighted_count_height_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_count_height_eight

/-- info: 'Navier.Semantics.UnitSign.weighted_count_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_count_trace
