import Navier.Semantics.UnitSign.WeightedObstruction.Curve
import Navier.Semantics.UnitSign.WeightedObstruction.FourMultiplier
import Navier.Semantics.UnitSign.WeightedObstruction.Translates

/-! One weighted square per parity group is not enough for a strictly positive rational cubic,
by the rational points of `Y^2 = X^3 + 1`.

`p = 32 X^3 - 80 X^2 + 42 X + 7` has minimum `1` on `[0, 1]`, attained only at `1`, and is
squarefree (`weighted_obstruction_cubic`). It has a `Positive` certificate with two squares in
the group of `1 - X` and one in the group of `X` (`weighted_obstruction_two_squares`). Every valid
certificate whose two groups each sum to one weighted square, under any claim, any scale, any
`α`, `β`, `S`, offset `E ≥ 0`, gives a rational point `(V, y)`, `V > 0`, of the plane curve
`4 V y^2 + 4 V (V - 1/2) y = V^2 - V/4 + 1` with `32 V y^2 ≤ 7`
(`weighted_obstruction_curve_point`); the curve is birational to `Y^2 = X^3 + 1`
(`weighted_obstruction_birational`). The statements ending in `_of_mordell` take its rational
points as a hypothesis; given them, no such certificate exists (`weighted_obstruction_of_mordell`),
in particular none with at most one square of positive weight per group
(`weighted_w1_cubic_of_mordell`). With rational weights and
any `K > 0` already in the language, neither integrality nor the scale is the cause
(`weighted_obstruction_rational_of_mordell`). Through degree `2` one square per group suffices,
so given those points the threshold degree is three (`weighted_one_square_threshold_of_mordell`).

The points are determined by Fermat's descent in `WeightedObstruction/MordellPoints.lean`
(`mordell_points`), so the obstruction is unconditional (`weighted_obstruction`,
`weighted_w1_cubic`, `weighted_obstruction_rational`) and the threshold degree is exactly three
(`weighted_one_square_threshold`). With four tagged multipliers one square each suffices for
`p` (`weighted_four_multipliers`); the vertical translates are decided in `Translates.lean`. -/

namespace Navier.Semantics.UnitSign

open Polynomial Weighted WeightedObstruction

set_option autoImplicit false

noncomputable section

namespace WeightedObstruction

theorem cubic_seven : cubic 7 = 32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7 := by
  rw [cubic, show (C 7 : ℚ[X]) = 7 from map_ofNat C 7]

theorem oneSquare_iff (l : List (ℚ × ℚ[X])) :
    OneSquare l ↔ ∃ a : ℚ, ∃ f : ℚ[X], 0 ≤ a ∧ sumSq l = C a * f ^ 2 := Iff.rfl

/-- A list of length at most one has at most one square of positive weight. -/
theorem oneActive_of_length {l : List (ℚ × ℚ[X])} (h : l.length ≤ 1) : OneActive l :=
  (List.length_filter_le _ _).trans h

/-- Positive polynomials of degree `≤ 1` have a flat `Positive` certificate with lists of length
at most one. -/
theorem linear_one_square {p : ℚ[X]} (hd : p.natDegree ≤ 1)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) :
    ∃ c : WeightedCertificate, c.Valid p ∧ c.PositiveShape ∧ c.first.length ≤ 1 ∧
      c.second.length ≤ 1 := by
  set α := p.coeff 1
  set γ := p.coeff 0
  have hp : p = C α * X + C γ := eq_X_add_C_of_natDegree_le_one hd
  have h0 : (0 : ℝ) < aeval (0 : ℝ) p := hpos 0 ⟨le_rfl, zero_le_one⟩
  have h1 : (0 : ℝ) < aeval (1 : ℝ) p := hpos 1 ⟨zero_le_one, le_rfl⟩
  rw [hp] at h0 h1
  simp only [map_add, map_mul, aeval_C, aeval_X, eq_ratCast, mul_zero, zero_add, mul_one] at h0 h1
  have hγ : 0 < γ := by exact_mod_cast h0
  have hαγ : 0 < α + γ := by exact_mod_cast (by push_cast; linarith : (0 : ℝ) < ((α + γ : ℚ) : ℝ))
  rcases (by omega : p.natDegree = 0 ∨ p.natDegree = 1) with hd0 | hd1
  · have hα : α = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    refine ⟨WeightedCertificate.flat γ [] [], WeightedCertificate.flat_valid hγ.le weights_nil
      weights_nil ?_ ?_, WeightedCertificate.flat_positiveShape hγ _ _,
      by simp [WeightedCertificate.flat], by simp [WeightedCertificate.flat]⟩
    · rw [hd0, show (0 : ℕ) = 2 * 0 from rfl, caps_even]
      simp
    · rw [hd0, show (0 : ℕ) = 2 * 0 from rfl, core_even, hp, hα]
      simp
  · set E := min γ (α + γ) / 2 with hEdef
    have hE : 0 < E := by positivity
    have hE1 : E ≤ γ := by
      have := min_le_left γ (α + γ)
      linarith
    have hE2 : E ≤ α + γ := by
      have := min_le_right γ (α + γ)
      linarith
    refine ⟨WeightedCertificate.flat E [(α + γ - E, 1)] [(γ - E, 1)],
      WeightedCertificate.flat_valid hE.le ?_ ?_ ?_ ?_,
      WeightedCertificate.flat_positiveShape hE _ _, by simp [WeightedCertificate.flat],
      by simp [WeightedCertificate.flat]⟩
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      simp only
      linarith
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      simp only
      linarith
    · rw [hd1, show (1 : ℕ) = 2 * 0 + 1 from rfl, caps_odd]
      simp
    · rw [hd1, show (1 : ℕ) = 2 * 0 + 1 from rfl, core_odd, hp]
      simp only [sumSq_cons, sumSq_nil, one_pow, mul_one, add_zero, C_sub, C_add]
      ring

end WeightedObstruction

/-- O1. The cubic `32 X^3 - 80 X^2 + 42 X + 7`: `p - 1 = 2 (1 - X) (3 + 24 X - 16 X^2)`, so
`p ≥ 1` on `[0, 1]` with equality only at `1`; it is squarefree over `ℚ`. -/
theorem weighted_obstruction_cubic :
    (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7 : ℚ[X]) - 1 = 2 * (1 - X) * (3 + 24 * X - 16 * X ^ 2) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, 1 ≤ aeval u (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7 : ℚ[X]) ∧
      (aeval u (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7 : ℚ[X]) = 1 ↔ u = 1)) ∧
    Squarefree (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7 : ℚ[X]) := by
  rw [← cubic_seven]
  refine ⟨?_, fun u hu => ?_, squarefree_cubic 7⟩
  · have := cubic_sub_min 7
    rw [show (C (7 - 6) : ℚ[X]) = 1 by norm_num] at this
    exact this
  · have := cubic_min 7 hu
    norm_num at this
    exact this

/-- O2. Two squares in one group suffice: `p = 1 + X * 48 (1 - X)^2 + (1 - X) (6 + 16 X^2)`. -/
theorem weighted_obstruction_two_squares :
    ({ scale := 1, alpha := 0, beta := 0, square := 1, offset := 1,
        first := [(48, 1 - X)], second := [(6, 1), (16, X)] } : WeightedCertificate).Valid
      (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7) ∧
    ({ scale := 1, alpha := 0, beta := 0, square := 1, offset := 1,
        first := [(48, 1 - X)], second := [(6, 1), (16, X)] } :
        WeightedCertificate).PositiveShape := by
  refine ⟨?_, WeightedCertificate.flat_positiveShape one_pos _ _⟩
  change (WeightedCertificate.flat 1 [(48, 1 - X)] [(6, 1), (16, X)]).Valid _
  rw [← cubic_seven]
  refine WeightedCertificate.flat_valid zero_le_one ?_ ?_ ?_ ?_
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    norm_num
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> norm_num
  · rw [cubic_natDegree, show (3 : ℕ) = 2 * 1 + 1 from rfl, caps_odd]
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · simp only [List.mem_singleton] at he
      subst he
      exact natDegree_one_sub_X_le
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp
  · rw [cubic_natDegree, show (3 : ℕ) = 2 * 1 + 1 from rfl, core_odd, cubic]
    simp only [sumSq_cons, sumSq_nil, add_zero, one_pow, mul_one]
    rw [show (C 7 : ℚ[X]) = 7 from map_ofNat C 7, show (C 48 : ℚ[X]) = 48 from map_ofNat C 48,
      show (C 6 : ℚ[X]) = 6 from map_ofNat C 6, show (C 16 : ℚ[X]) = 16 from map_ofNat C 16,
      C_1]
    ring

/-- O3 and O6. A valid certificate of `p` whose two groups each sum to one weighted square
(any claim, scale, `α`, `β`, `S`, `E ≥ 0`) has `α = β = 0`, a constant square `s`, and yields a
rational point `(V, y)` with `V > 0` of `4 V y^2 + 4 V (V - 1/2) y = V^2 - V/4 + 1`, with offset
`E = (K / s^2) (7 - 32 V y^2)`; hence `32 V y^2 ≤ 7`. -/
theorem weighted_obstruction_curve_point {c : WeightedCertificate}
    (hc : c.Valid (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7))
    (h₁ : ∃ a : ℚ, ∃ f : ℚ[X], 0 ≤ a ∧ sumSq c.first = C a * f ^ 2)
    (h₂ : ∃ b : ℚ, ∃ g : ℚ[X], 0 ≤ b ∧ sumSq c.second = C b * g ^ 2) :
    c.alpha = 0 ∧ c.beta = 0 ∧ c.square.natDegree = 0 ∧
      ∃ V y : ℚ, 0 < V ∧ 4 * V * y ^ 2 + 4 * V * (V - 1 / 2) * y = V ^ 2 - V / 4 + 1 ∧
        c.offset = c.scale / c.square.coeff 0 ^ 2 * (7 - 32 * V * y ^ 2) ∧
        32 * V * y ^ 2 ≤ 7 := by
  rw [← cubic_seven] at hc
  have h0 : (7 : ℚ) ≠ 0 := by norm_num
  have h6 : (7 : ℚ) ≠ 6 := by norm_num
  refine ⟨(shape h0 h6 hc).1, (shape h0 h6 hc).2.1, (shape h0 h6 hc).2.2, ?_⟩
  obtain ⟨hlam, hid, hd₁, hd₂⟩ := flat_identity h0 h6 hc
  set lam := c.scale / c.square.coeff 0 ^ 2
  obtain ⟨a, F, -, hF, hsF⟩ := OneSquare.linear hd₁ h₁
  obtain ⟨b, G, hb, hG, hsG⟩ := OneSquare.linear hd₂ h₂
  rw [hsF, hsG] at hid
  have hoff := hc.offset_nonneg
  rcases coeff_reduction hlam hb hF hG hid with h | ⟨V, y, hV, hcurve, h⟩
  · exfalso
    rw [h] at hoff
    nlinarith
  · refine ⟨V, y, hV, hcurve, h, ?_⟩
    rw [h] at hoff
    by_contra hlt
    push Not at hlt
    nlinarith

/-- O4. The plane curve is birational over `ℚ` to `Y^2 = X^3 + 1`:
`(V, y) ↦ (1 / V, (2 V y + V^2 - V/2) / V^2)` off `V = 0`, inverse
`(X, Y) ↦ (1 / X, (Y - 1) / (2 X) + 1/4)` off `X = 0`. -/
theorem weighted_obstruction_birational :
    (∀ V y : ℚ, V ≠ 0 →
      (4 * V * y ^ 2 + 4 * V * (V - 1 / 2) * y = V ^ 2 - V / 4 + 1 ↔
        ((2 * V * y + V ^ 2 - V / 2) / V ^ 2) ^ 2 = (1 / V) ^ 3 + 1)) ∧
    (∀ x Y : ℚ, x ≠ 0 →
      (Y ^ 2 = x ^ 3 + 1 ↔
        4 * (1 / x) * ((Y - 1) / (2 * x) + 1 / 4) ^ 2 +
            4 * (1 / x) * (1 / x - 1 / 2) * ((Y - 1) / (2 * x) + 1 / 4) =
          (1 / x) ^ 2 - 1 / x / 4 + 1)) ∧
    (∀ V y : ℚ, V ≠ 0 →
      1 / (1 / V) = V ∧ ((2 * V * y + V ^ 2 - V / 2) / V ^ 2 - 1) / (2 * (1 / V)) + 1 / 4 = y) ∧
    (∀ x Y : ℚ, x ≠ 0 →
      1 / (1 / x) = x ∧
        (2 * (1 / x) * ((Y - 1) / (2 * x) + 1 / 4) + (1 / x) ^ 2 - 1 / x / 2) / (1 / x) ^ 2 =
          Y) :=
  ⟨fun _ _ hV => curve_iff_mordell hV, fun _ _ hx => mordell_iff_curve hx,
    fun _ y hV => Prod.mk.inj (ofMordell_toMordell (y := y) hV),
    fun _ Y hx => Prod.mk.inj (toMordell_ofMordell (Y := Y) hx)⟩

/-- O4a and O6. Given the rational points of `Y^2 = X^3 + 1`, `p` has no valid certificate whose
two groups each sum to one weighted square: no claim, scale, `α`, `β`, `S` or offset `E ≥ 0`
helps (`E = 0` included). -/
theorem weighted_obstruction_of_mordell
    (hE : ∀ x y : ℚ, y ^ 2 = x ^ 3 + 1 →
      (x = -1 ∧ y = 0) ∨ (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (x = 2 ∧ (y = 3 ∨ y = -3)))
    (c : WeightedCertificate) (hc : c.Valid (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7))
    (h₁ : ∃ a : ℚ, ∃ f : ℚ[X], 0 ≤ a ∧ sumSq c.first = C a * f ^ 2)
    (h₂ : ∃ b : ℚ, ∃ g : ℚ[X], 0 ≤ b ∧ sumSq c.second = C b * g ^ 2) : False := by
  obtain ⟨-, -, -, V, y, hV, hcurve, -, hle⟩ := weighted_obstruction_curve_point hc h₁ h₂
  obtain ⟨rfl, hy⟩ := curve_points hE hV hcurve
  rcases hy with rfl | rfl <;> norm_num at hle

/-- O4a in the form of the landed W1 refutation: given the rational points of `Y^2 = X^3 + 1`,
the strictly positive cubic `p` has a `Positive` certificate with two squares in one group and
one in the other, and no valid certificate with at most one square of positive weight in each
group. -/
theorem weighted_w1_cubic_of_mordell
    (hE : ∀ x y : ℚ, y ^ 2 = x ^ 3 + 1 →
      (x = -1 ∧ y = 0) ∨ (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (x = 2 ∧ (y = 3 ∨ y = -3))) :
    (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7 : ℚ[X])) ∧
    ({ scale := 1, alpha := 0, beta := 0, square := 1, offset := 1,
        first := [(48, 1 - X)], second := [(6, 1), (16, X)] } : WeightedCertificate).Valid
      (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7) ∧
    ∀ c : WeightedCertificate, c.Valid (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7) →
      (c.first.filter fun e => decide (0 < e.1)).length ≤ 1 →
      (c.second.filter fun e => decide (0 < e.1)).length ≤ 1 → False := by
  refine ⟨fun u hu => ?_, weighted_obstruction_two_squares.1, fun c hc h₁ h₂ => ?_⟩
  · have := (weighted_obstruction_cubic.2.1 u hu).1
    linarith
  · exact weighted_obstruction_of_mordell hE c hc (oneSquare_of_oneActive hc.first_nonneg h₁)
      (oneSquare_of_oneActive hc.second_nonneg h₂)

/-- O8. Rational weights and any scale `K > 0` do not remove the obstruction: given the rational
points of `Y^2 = X^3 + 1`, there is no identity
`K p = E + X a F^2 + (1 - X) b G^2` with rationals `K > 0`, `E, a, b ≥ 0` and `deg F, deg G ≤ 1`,
and no integer-scaled certificate whose groups each sum to one weighted integer square. -/
theorem weighted_obstruction_rational_of_mordell
    (hE : ∀ x y : ℚ, y ^ 2 = x ^ 3 + 1 →
      (x = -1 ∧ y = 0) ∨ (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (x = 2 ∧ (y = 3 ∨ y = -3))) :
    (¬ ∃ (K E a b : ℚ) (F G : ℚ[X]), 0 < K ∧ 0 ≤ E ∧ 0 ≤ a ∧ 0 ≤ b ∧ F.natDegree ≤ 1 ∧
      G.natDegree ≤ 1 ∧
      C K * (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7) = C E + X * (C a * F ^ 2) +
        (1 - X) * (C b * G ^ 2)) ∧
    ¬ ∃ c : IntWeightedCertificate, c.Valid (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7) ∧
      (∃ a : ℤ, ∃ f : ℤ[X], 0 ≤ a ∧ sumSq c.first = C a * f ^ 2) ∧
      (∃ b : ℤ, ∃ g : ℤ[X], 0 ≤ b ∧ sumSq c.second = C b * g ^ 2) := by
  constructor
  · rintro ⟨K, E, a, b, F, G, hK, hE0, ha, hb, hF, hG, hid⟩
    rw [← cubic_seven] at hid
    rcases coeff_reduction hK hb hF hG hid with h | ⟨V, y, hV, hcurve, h⟩
    · rw [h] at hE0
      nlinarith
    · obtain ⟨rfl, hy⟩ := curve_points hE hV hcurve
      have hy2 : y ^ 2 = 9 / 16 := by rcases hy with rfl | rfl <;> norm_num
      rw [h, hy2] at hE0
      nlinarith
  · rintro ⟨c, hc, ⟨a, f, ha, hf⟩, ⟨b, g, hb, hg⟩⟩
    have hq := hc.toRat
    have hmap : (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7 : ℤ[X]).map (Int.castRingHom ℚ) =
        32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7 := by
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        map_X, Polynomial.map_ofNat]
    rw [hmap] at hq
    refine weighted_obstruction_of_mordell hE _ hq ⟨a, f.map (Int.castRingHom ℚ), by
      exact_mod_cast ha, ?_⟩ ⟨b, g.map (Int.castRingHom ℚ), by exact_mod_cast hb, ?_⟩
    · change sumSq (mapList (Int.castRingHom ℚ) c.first) = _
      rw [← sumSq_map, hf]
      simp
    · change sumSq (mapList (Int.castRingHom ℚ) c.second) = _
      rw [← sumSq_map, hg]
      simp

/-- Conditional O5. Through degree `2` every rational polynomial positive on `[0, 1]` has a
`Positive` certificate with at most one square of positive weight per group; given the rational
points of `Y^2 = X^3 + 1`, the strictly positive cubic `p` has no valid certificate of that
kind. -/
theorem weighted_one_square_threshold_of_mordell
    (hE : ∀ x y : ℚ, y ^ 2 = x ^ 3 + 1 →
      (x = -1 ∧ y = 0) ∨ (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (x = 2 ∧ (y = 3 ∨ y = -3))) :
    (∀ p : ℚ[X], p.natDegree ≤ 2 → (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) →
      ∃ c : WeightedCertificate, c.Valid p ∧ c.PositiveShape ∧
        (c.first.filter fun e => decide (0 < e.1)).length ≤ 1 ∧
        (c.second.filter fun e => decide (0 < e.1)).length ≤ 1) ∧
    (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7 : ℚ[X]).natDegree = 3 ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7 : ℚ[X])) ∧
    ∀ c : WeightedCertificate, c.Valid (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7) →
      (c.first.filter fun e => decide (0 < e.1)).length ≤ 1 →
      (c.second.filter fun e => decide (0 < e.1)).length ≤ 1 → False := by
  obtain ⟨hpos, -, hno⟩ := weighted_w1_cubic_of_mordell hE
  refine ⟨fun p hd hp => ?_, by rw [← cubic_seven]; exact cubic_natDegree 7, hpos, hno⟩
  rcases (by omega : p.natDegree ≤ 1 ∨ p.natDegree = 2) with h1 | h2
  · obtain ⟨c, hc, hs, l1, l2⟩ := linear_one_square h1 hp
    exact ⟨c, hc, hs, oneActive_of_length l1, oneActive_of_length l2⟩
  · obtain ⟨E, a, b, F, hE0, hc⟩ := weighted_w1_quadratic p h2 hp
    exact ⟨_, hc, WeightedCertificate.flat_positiveShape hE0 _ _, oneActive_of_length (by simp),
      oneActive_of_length (by simp)⟩

/-- O4b. The rational points of `Y^2 = X^3 + 1` are `(-1, 0)`, `(0, ±1)`, `(2, ±3)`, by Fermat's
descent between the two quartic coverings of a 2-isogeny descent (no Mordell-Weil theorem,
height or L-function). -/
theorem mordell_points :
    ∀ x y : ℚ, y ^ 2 = x ^ 3 + 1 →
      (x = -1 ∧ y = 0) ∨ (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (x = 2 ∧ (y = 3 ∨ y = -3)) :=
  mordellPoints

/-- O4a and O6, unconditional. `p = 32 X^3 - 80 X^2 + 42 X + 7` has no valid certificate whose two
groups each sum to one weighted square: no claim, scale, `α`, `β`, `S` or offset `E ≥ 0` helps. -/
theorem weighted_obstruction (c : WeightedCertificate)
    (hc : c.Valid (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7))
    (h₁ : ∃ a : ℚ, ∃ f : ℚ[X], 0 ≤ a ∧ sumSq c.first = C a * f ^ 2)
    (h₂ : ∃ b : ℚ, ∃ g : ℚ[X], 0 ≤ b ∧ sumSq c.second = C b * g ^ 2) : False :=
  weighted_obstruction_of_mordell mordell_points c hc h₁ h₂

/-- W1 for a strictly positive cubic, unconditional: `p` is positive on `[0, 1]`, has a valid
`Positive` certificate with two squares in one group, and none with at most one square of
positive weight per group. -/
theorem weighted_w1_cubic :
    (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7 : ℚ[X])) ∧
    ({ scale := 1, alpha := 0, beta := 0, square := 1, offset := 1,
        first := [(48, 1 - X)], second := [(6, 1), (16, X)] } : WeightedCertificate).Valid
      (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7) ∧
    ∀ c : WeightedCertificate, c.Valid (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7) →
      (c.first.filter fun e => decide (0 < e.1)).length ≤ 1 →
      (c.second.filter fun e => decide (0 < e.1)).length ≤ 1 → False :=
  weighted_w1_cubic_of_mordell mordell_points

/-- O8, unconditional: no identity `K p = E + X a F^2 + (1 - X) b G^2` with rationals `K > 0`,
`E, a, b ≥ 0`, `deg F, deg G ≤ 1`, and no integer certificate with one weighted integer square
per group. -/
theorem weighted_obstruction_rational :
    (¬ ∃ (K E a b : ℚ) (F G : ℚ[X]), 0 < K ∧ 0 ≤ E ∧ 0 ≤ a ∧ 0 ≤ b ∧ F.natDegree ≤ 1 ∧
      G.natDegree ≤ 1 ∧
      C K * (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7) = C E + X * (C a * F ^ 2) +
        (1 - X) * (C b * G ^ 2)) ∧
    ¬ ∃ c : IntWeightedCertificate, c.Valid (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7) ∧
      (∃ a : ℤ, ∃ f : ℤ[X], 0 ≤ a ∧ sumSq c.first = C a * f ^ 2) ∧
      (∃ b : ℤ, ∃ g : ℤ[X], 0 ≤ b ∧ sumSq c.second = C b * g ^ 2) :=
  weighted_obstruction_rational_of_mordell mordell_points

/-- O5. One square per group suffices exactly through degree `2`: every rational polynomial of
degree `≤ 2` positive on `[0, 1]` has a `Positive` certificate with at most one square of positive
weight per group, and the strictly positive cubic `p` has no valid certificate of that kind. -/
theorem weighted_one_square_threshold :
    (∀ p : ℚ[X], p.natDegree ≤ 2 → (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p) →
      ∃ c : WeightedCertificate, c.Valid p ∧ c.PositiveShape ∧
        (c.first.filter fun e => decide (0 < e.1)).length ≤ 1 ∧
        (c.second.filter fun e => decide (0 < e.1)).length ≤ 1) ∧
    (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7 : ℚ[X]).natDegree = 3 ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7 : ℚ[X])) ∧
    ∀ c : WeightedCertificate, c.Valid (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7) →
      (c.first.filter fun e => decide (0 < e.1)).length ≤ 1 →
      (c.second.filter fun e => decide (0 < e.1)).length ≤ 1 → False :=
  weighted_one_square_threshold_of_mordell mordell_points

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.weighted_obstruction_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_obstruction_cubic

/-- info: 'Navier.Semantics.UnitSign.weighted_obstruction_two_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_obstruction_two_squares

/-- info: 'Navier.Semantics.UnitSign.weighted_obstruction_curve_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_obstruction_curve_point

/-- info: 'Navier.Semantics.UnitSign.weighted_obstruction_birational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_obstruction_birational

/-- info: 'Navier.Semantics.UnitSign.weighted_obstruction_of_mordell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_obstruction_of_mordell

/-- info: 'Navier.Semantics.UnitSign.weighted_w1_cubic_of_mordell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_w1_cubic_of_mordell

/-- info: 'Navier.Semantics.UnitSign.weighted_obstruction_rational_of_mordell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_obstruction_rational_of_mordell

/-- info: 'Navier.Semantics.UnitSign.weighted_one_square_threshold_of_mordell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_one_square_threshold_of_mordell

/-- info: 'Navier.Semantics.UnitSign.mordell_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.mordell_points

/-- info: 'Navier.Semantics.UnitSign.weighted_one_square_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_one_square_threshold
