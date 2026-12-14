import Navier.Semantics.UnitSign.WeightedSizes.Tangent

/-! Scale lower bounds for the dip family `X^n + (a X - 1)^2`.

An integral certificate of `Positive` shape has `1 ≤ s² E ≤ K p(u)` for every `u ∈ [0, 1]`
(`one_le_scale_mul_eval`): the core is at least its integer offset `E ≥ 1` and the constant
square `s` is a nonzero integer. So `K ≥ ⌈1 / min p⌉` (`weighted_scale_ceil`, any `p : ℤ[X]`).
The least scale is `11` at `(n, a) = (3, 2)` and `20` at `(4, 2)`, by explicit certificates
(`weighted_dip_scale_three_two`, `weighted_dip_scale_four_two`); the lower bounds come from one
rational point each, where `10 h < 1` and `19 h < 1`.

* `n = 2`: `p(a / (a² + 1)) = 1 / (a² + 1)`, the minimum, so `K ≥ a² + 1` (stated for `a ≥ 2`),
  attained for every `a` by
  `(a² + 1) p = ((a² + 1) X - a)² + 1`.
* `n ≥ 3`, `a ≥ 2`: with `x = a^(-n)` and `u = (1 - x) / a`,
  `(a^n + 1) p(u) = (1 + x)(1 - x)^n + x + x² ≤ 1 - x + 2x² < 1`, so `K ≥ a^n + 2`: the scale
  `a^n + 1` is refuted for every such `(n, a)`.

Hence `K > a^n` for all `n ≥ 2`, `a ≥ 2`, and the tangent scale `2 a^n` is below twice the least
integral scale. -/

namespace Navier.Semantics.UnitSign

open Polynomial Weighted

set_option autoImplicit false

noncomputable section

namespace WeightedSizes

/-- `Positive` shape over the integers: `1 ≤ K p(u)` on `[0, 1]`. -/
theorem one_le_scale_mul_eval {p : ℤ[X]} {c : IntWeightedCertificate} (hc : c.Valid p)
    (hs : 0 < c.offset ∧ c.alpha = 0 ∧ c.beta = 0 ∧ c.square.natDegree = 0) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : 1 ≤ (c.scale : ℝ) * aeval u p := by
  obtain ⟨hE, ha, hb, hd⟩ := hs
  have hcore : (c.offset : ℝ) ≤
      aeval u (Weighted.core (c.coreDegree p) c.offset c.first c.second) := by
    have h := offset_le_core (n := c.coreDegree p) (E := Int.castRingHom ℚ c.offset)
      (weights_mapInt hc.first_nonneg) (weights_mapInt hc.second_nonneg) hu
    rw [← core_map, aeval_mapInt] at h
    simpa using h
  have hs0 : c.square.coeff 0 ≠ 0 := by
    intro h0
    apply hc.square_ne
    rw [eq_C_of_natDegree_eq_zero hd, h0, C_0]
  have hs1 : (1 : ℝ) ≤ (c.square.coeff 0 : ℝ) ^ 2 := by
    have h := pow_pos (abs_pos.mpr hs0) 2
    rw [sq_abs] at h
    exact_mod_cast (show (1 : ℤ) ≤ c.square.coeff 0 ^ 2 by omega)
  have hE1 : (1 : ℝ) ≤ c.offset := by exact_mod_cast (show (1 : ℤ) ≤ c.offset by omega)
  have hid := congrArg (aeval u) hc.identity
  rw [eq_C_of_natDegree_eq_zero hd, ha, hb] at hid
  simp only [map_mul, map_pow, pow_zero, one_mul, eq_intCast, map_intCast] at hid
  rw [hid]
  nlinarith

theorem aeval_dip (n a : ℕ) (u : ℝ) :
    aeval u (X ^ n + (C (a : ℤ) * X - 1) ^ 2 : ℤ[X]) = u ^ n + (a * u - 1) ^ 2 := by
  simp

/-- At `u = (1 - x) / a`, `x = a^(-n)`, `n ≥ 3`, `a ≥ 2`: `(a^n + 1) p(u) < 1`. -/
theorem dip_below {n a : ℕ} (hn : 3 ≤ n) (ha : 2 ≤ a) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, ((a : ℝ) ^ n + 1) * (u ^ n + (a * u - 1) ^ 2) < 1 := by
  set A : ℝ := (a : ℝ) ^ n with hA
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hA8 : (8 : ℝ) ≤ A := by
    have : (2 : ℝ) ^ 3 ≤ (a : ℝ) ^ n :=
      (pow_le_pow_left₀ (by norm_num) ha' 3).trans (pow_le_pow_right₀ (by linarith) hn)
    norm_num at this
    exact this
  set x : ℝ := A⁻¹ with hx
  have hAx : A * x = 1 := mul_inv_cancel₀ (by positivity)
  have hx0 : 0 < x := by positivity
  have hx8 : x ≤ 1 / 8 := by
    rw [hx, one_div]
    exact inv_anti₀ (by norm_num) hA8
  refine ⟨(1 - x) / a, ⟨by apply div_nonneg <;> linarith, ?_⟩, ?_⟩
  · rw [div_le_one (by linarith)]
    linarith
  · have hp : ((1 - x) / a) ^ n + (a * ((1 - x) / a) - 1) ^ 2 = (1 - x) ^ n * x + x ^ 2 := by
      have hane : (a : ℝ) ≠ 0 := by positivity
      rw [div_pow, mul_div_cancel₀ _ hane, hx, hA]
      ring
    rw [hp]
    have h1 : (A + 1) * ((1 - x) ^ n * x + x ^ 2) = (1 + x) * (1 - x) ^ n + x + x ^ 2 := by
      linear_combination ((1 - x) ^ n + x) * hAx
    have hpow : (1 - x) ^ n ≤ (1 - x) ^ 3 :=
      pow_le_pow_of_le_one (by linarith) (by linarith) hn
    rw [h1]
    nlinarith

/-- `K = a² + 1`, `E = 1`, one square `(a² + 1) X - a`. -/
def twoCertificate (a : ℕ) : IntWeightedCertificate :=
  ⟨(a : ℤ) ^ 2 + 1, 0, 0, 1, 1, [(1, C ((a : ℤ) ^ 2 + 1) * X - C (a : ℤ))], []⟩

end WeightedSizes

open WeightedSizes

/-- S2, `K = a^n + 1` refuted for `n ≥ 3`, `a ≥ 2`: every integral certificate of `Positive`
shape for `X^n + (a X - 1)^2` has scale `K ≥ a^n + 2`. -/
theorem weighted_dip_scale_refuted {n a : ℕ} (hn : 3 ≤ n) (ha : 2 ≤ a)
    {c : IntWeightedCertificate} (hc : c.Valid (X ^ n + (C (a : ℤ) * X - 1) ^ 2))
    (hs : 0 < c.offset ∧ c.alpha = 0 ∧ c.beta = 0 ∧ c.square.natDegree = 0) :
    (a : ℤ) ^ n + 2 ≤ c.scale := by
  obtain ⟨u, hu, hlt⟩ := dip_below hn ha
  have h := one_le_scale_mul_eval hc hs hu
  rw [aeval_dip] at h
  have hp : 0 ≤ u ^ n + (a * u - 1) ^ 2 := by
    have := pow_nonneg hu.1 n
    positivity
  have : ((a : ℤ) ^ n + 1 : ℝ) < c.scale := by
    by_contra hle
    push Not at hle
    have := mul_le_mul_of_nonneg_right hle hp
    push_cast at this
    linarith
  have : (a : ℤ) ^ n + 1 < c.scale := by exact_mod_cast this
  omega

/-- S2, lower bound: for `n ≥ 2`, `a ≥ 2`, every integral certificate of `Positive` shape
(`E > 0`, `α = β = 0`, constant square) for `X^n + (a X - 1)^2` has scale `K > a^n`. -/
theorem weighted_dip_scale_lower {n a : ℕ} (hn : 2 ≤ n) (ha : 2 ≤ a)
    {c : IntWeightedCertificate} (hc : c.Valid (X ^ n + (C (a : ℤ) * X - 1) ^ 2))
    (hs : 0 < c.offset ∧ c.alpha = 0 ∧ c.beta = 0 ∧ c.square.natDegree = 0) :
    (a : ℤ) ^ n < c.scale := by
  rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | h3
  · have ha' : (0 : ℝ) < (a : ℝ) ^ 2 + 1 := by positivity
    have hu : (a : ℝ) / (a ^ 2 + 1) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one ha']
      nlinarith
    have h := one_le_scale_mul_eval hc hs hu
    rw [aeval_dip] at h
    have hp : ((a : ℝ) / (a ^ 2 + 1)) ^ 2 + (a * (a / (a ^ 2 + 1)) - 1) ^ 2 =
        1 / (a ^ 2 + 1) := by
      field_simp
      ring
    rw [hp, mul_one_div, le_div_iff₀ ha', one_mul] at h
    have : ((a : ℤ) ^ 2 + 1 : ℤ) ≤ c.scale := by exact_mod_cast h
    linarith
  · have := weighted_dip_scale_refuted h3 ha hc hs
    linarith

/-- S2, `K = a^n + 1` for `n = 2`: attained for every `a`, by
`(a² + 1)(X² + (a X - 1)²) = ((a² + 1) X - a)² + 1`. -/
theorem weighted_dip_scale_two (a : ℕ) :
    ({ scale := (a : ℤ) ^ 2 + 1, alpha := 0, beta := 0, square := 1, offset := 1,
        first := [(1, C ((a : ℤ) ^ 2 + 1) * X - C (a : ℤ))], second := [] } :
        IntWeightedCertificate).Valid (X ^ 2 + (C (a : ℤ) * X - 1) ^ 2) := by
  show (twoCertificate a).Valid _
  have hd := dip_natDegree (le_refl 2) a
  have hcd : (twoCertificate a).coreDegree (X ^ 2 + (C (a : ℤ) * X - 1) ^ 2) = 2 * 1 := by
    simp only [IntWeightedCertificate.coreDegree, twoCertificate, hd, natDegree_one]
  refine ⟨by simp only [twoCertificate]; positivity, one_ne_zero, zero_le_one, ?_,
    fun _ h => absurd h List.not_mem_nil, by simp [twoCertificate], ?_, ?_⟩
  · intro e he
    simp only [twoCertificate, List.mem_singleton] at he
    subst he
    exact zero_le_one
  · rw [hcd, caps_even]
    refine ⟨fun e he => ?_, fun e he => absurd he List.not_mem_nil⟩
    simp only [twoCertificate, List.mem_singleton] at he
    subst he
    simp only
    compute_degree
  · rw [hcd, core_even]
    simp only [twoCertificate, sumSq_cons, sumSq_nil, map_one, pow_zero, one_pow, one_mul,
      mul_zero, add_zero, map_add, map_pow, map_natCast]
    ring

/-- S2, the scale bound in its exact form: an integral certificate of `Positive` shape for any
`p : ℤ[X]` has `⌈1 / p(u)⌉ ≤ K` at every `u ∈ [0, 1]`, so `K ≥ ⌈1 / min p⌉`. -/
theorem weighted_scale_ceil {p : ℤ[X]} {c : IntWeightedCertificate} (hc : c.Valid p)
    (hs : 0 < c.offset ∧ c.alpha = 0 ∧ c.beta = 0 ∧ c.square.natDegree = 0) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : ⌈1 / aeval u p⌉ ≤ c.scale := by
  have h := one_le_scale_mul_eval hc hs hu
  have hK : (0 : ℝ) < c.scale := by exact_mod_cast hc.scale_pos
  have hp : 0 < aeval u p := by
    by_contra hle
    push Not at hle
    nlinarith
  rw [Int.ceil_le, div_le_iff₀ hp]
  exact h

/-- S2 at `(n, a) = (3, 2)`: the least scale of an integral certificate of `Positive` shape for
`X^3 + (2X - 1)^2` is `11`, attained by `E = 1`, first group (multiplier `X`)
`(1, 3 - 7X)`, `(5, 1 - 2X)`, second group (multiplier `1 - X`) `(1, 3 - 7X)`, `(1, 1 - 3X)`. -/
theorem weighted_dip_scale_three_two :
    IsLeast {K : ℤ | ∃ c : IntWeightedCertificate,
      c.Valid (X ^ 3 + (C (2 : ℤ) * X - 1) ^ 2) ∧ 0 < c.offset ∧ c.alpha = 0 ∧ c.beta = 0 ∧
        c.square.natDegree = 0 ∧ c.scale = K} 11 := by
  have hd : (X ^ 3 + (C (2 : ℤ) * X - 1) ^ 2).natDegree = 3 := by
    simpa using dip_natDegree (n := 3) (by norm_num) 2
  refine ⟨⟨⟨11, 0, 0, 1, 1, [(1, 3 - 7 * X), (5, 1 - 2 * X)], [(1, 3 - 7 * X), (1, 1 - 3 * X)]⟩,
    ?_, one_pos, rfl, rfl, natDegree_one, rfl⟩, ?_⟩
  · refine IntWeightedCertificate.valid_of (by norm_num) zero_le_one ?_ ?_ ?_ ?_
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> norm_num
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> norm_num
    · rw [hd, show (3 : ℕ) = 2 * 1 + 1 from rfl, caps_odd]
      refine ⟨fun e he => ?_, fun e he => ?_⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
        rcases he with rfl | rfl <;> simp only <;> compute_degree
    · rw [hd, show (3 : ℕ) = 2 * 1 + 1 from rfl, core_odd]
      simp only [sumSq_cons, sumSq_nil, add_zero, map_one, map_ofNat, one_mul]
      ring
  · rintro K ⟨c, hc, hE, hα, hβ, hS, rfl⟩
    have h := one_le_scale_mul_eval hc ⟨hE, hα, hβ, hS⟩ (u := 43 / 100) ⟨by norm_num, by norm_num⟩
    have hv : aeval (43 / 100 : ℝ) (X ^ 3 + (C (2 : ℤ) * X - 1) ^ 2) = 99107 / 1000000 := by
      simp only [map_add, map_pow, map_sub, map_mul, aeval_X, map_one, map_ofNat]
      norm_num
    rw [hv] at h
    by_contra hlt
    push Not at hlt
    have : (c.scale : ℝ) ≤ 10 := by exact_mod_cast (show c.scale ≤ 10 by omega)
    linarith

/-- S2 at `(n, a) = (4, 2)`: the least scale for `X^4 + (2X - 1)^2` is `20`, attained
by `E = 1`, first group `(4, 2 - 4X - X²)`, `(3, 1 - 4X + 4X²)`, second group (multiplier
`X (1 - X)`) `(2, 2 - 4X)`. -/
theorem weighted_dip_scale_four_two :
    IsLeast {K : ℤ | ∃ c : IntWeightedCertificate,
      c.Valid (X ^ 4 + (C (2 : ℤ) * X - 1) ^ 2) ∧ 0 < c.offset ∧ c.alpha = 0 ∧ c.beta = 0 ∧
        c.square.natDegree = 0 ∧ c.scale = K} 20 := by
  have hd : (X ^ 4 + (C (2 : ℤ) * X - 1) ^ 2).natDegree = 4 := by
    simpa using dip_natDegree (n := 4) (by norm_num) 2
  refine ⟨⟨⟨20, 0, 0, 1, 1, [(4, 2 - 4 * X - X ^ 2), (3, 1 - 4 * X + 4 * X ^ 2)],
    [(2, 2 - 4 * X)]⟩, ?_, one_pos, rfl, rfl, natDegree_one, rfl⟩, ?_⟩
  · refine IntWeightedCertificate.valid_of (by norm_num) zero_le_one ?_ ?_ ?_ ?_
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> norm_num
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      norm_num
    · rw [hd, show (4 : ℕ) = 2 * 2 from rfl, caps_even]
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp only <;> compute_degree
      · simp only [List.mem_singleton] at he
        subst he
        have : (2 - 4 * X : ℤ[X]).natDegree ≤ 1 := by compute_degree
        simp only
        omega
    · rw [hd, show (4 : ℕ) = 2 * 2 from rfl, core_even]
      simp only [sumSq_cons, sumSq_nil, add_zero, map_one, map_ofNat]
      ring
  · rintro K ⟨c, hc, hE, hα, hβ, hS, rfl⟩
    have h := one_le_scale_mul_eval hc ⟨hE, hα, hβ, hS⟩ (u := 9 / 20) ⟨by norm_num, by norm_num⟩
    have hv : aeval (9 / 20 : ℝ) (X ^ 4 + (C (2 : ℤ) * X - 1) ^ 2) = 8161 / 160000 := by
      simp only [map_add, map_pow, map_sub, map_mul, aeval_X, map_one, map_ofNat]
      norm_num
    rw [hv] at h
    by_contra hlt
    push Not at hlt
    have : (c.scale : ℝ) ≤ 19 := by exact_mod_cast (show c.scale ≤ 19 by omega)
    linarith

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.weighted_dip_scale_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_dip_scale_lower

/-- info: 'Navier.Semantics.UnitSign.weighted_dip_scale_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_dip_scale_two

/-- info: 'Navier.Semantics.UnitSign.weighted_dip_scale_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_dip_scale_refuted

/-- info: 'Navier.Semantics.UnitSign.weighted_scale_ceil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_scale_ceil

/-- info: 'Navier.Semantics.UnitSign.weighted_dip_scale_three_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_dip_scale_three_two

/-- info: 'Navier.Semantics.UnitSign.weighted_dip_scale_four_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_dip_scale_four_two
