import Navier.Semantics.UnitSign.WeightedObstruction.MordellPoints

/-! One square per group along the vertical translates `cubic d = 32 X^3 - 80 X^2 + 42 X + d`.

The reduction curve does not depend on `d`, so the rational points of `Y^2 = X^3 + 1`
(`mordellPoints`) decide the whole line. The minimum of `cubic d` on `[0, 1]` is `d - 6` (at `1`).
For `d ≠ 0, 6` one square per group leaves `E / λ ≤ d - 8`, `λ = K / s^2`
(`WeightedObstruction.offset_le`), attained for `d ≥ 8`; in the normalized units `E / λ` the
deficit is the fixed `2`. By cases:

* `d ≥ 8`: `cubic d = (d - 8) + X * 2 (4X - 5)^2 + (1 - X) * 8`, flat, offset `d - 8`
  (`Positive` for `d > 8`);
* `d = 6`: `cubic 6 = (1 - X) (6 + 16 X^2 + 48 X (1 - X))`, the endpoint power `β = 1` and an
  even core with one square per group, `FirstContact`;
* `6 < d < 8`: strictly positive, no certificate with one square per group;
* `d < 6`: negative at `1`, no certificate at all.

So the obstruction is not special to `d = 7`: it holds on an open interval of translates, for
instance `d = 13/2`, a translate that is not a multiple of `p`. -/

namespace Navier.Semantics.UnitSign

open Polynomial Weighted WeightedObstruction

set_option autoImplicit false

noncomputable section

namespace WeightedObstruction

/-- The flat one-square-per-group certificate of `cubic d`, offset `d - 8`. -/
def translateCert (d : ℚ) : WeightedCertificate :=
  WeightedCertificate.flat (d - 8) [(2, 4 * X - 5)] [(8, 1)]

theorem translateCert_valid {d : ℚ} (hd : 8 ≤ d) : (translateCert d).Valid (cubic d) := by
  refine WeightedCertificate.flat_valid (by linarith) ?_ ?_ ?_ ?_
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    norm_num
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    norm_num
  · rw [cubic_natDegree, show (3 : ℕ) = 2 * 1 + 1 from rfl, caps_odd]
    refine ⟨fun e he => ?_, fun e he => ?_⟩ <;> simp only [List.mem_singleton] at he <;>
      subst he <;> simp only
    · compute_degree!
    · simp
  · rw [cubic_natDegree, show (3 : ℕ) = 2 * 1 + 1 from rfl, core_odd, cubic]
    simp only [sumSq_cons, sumSq_nil, add_zero, one_pow, mul_one, C_sub]
    rw [show (C 8 : ℚ[X]) = 8 from map_ofNat C 8, show (C 2 : ℚ[X]) = 2 from map_ofNat C 2]
    ring

theorem oneActive_singleton (e : ℚ × ℚ[X]) : OneActive [e] :=
  (List.length_filter_le _ _).trans (by simp)

theorem translateCert_oneActive (d : ℚ) :
    OneActive (translateCert d).first ∧ OneActive (translateCert d).second :=
  ⟨oneActive_singleton _, oneActive_singleton _⟩

/-- The `FirstContact` certificate of `cubic 6` with `β = 1` and one square per group. -/
def contactCert : WeightedCertificate :=
  ⟨1, 0, 1, 1, 6, [(16, X)], [(48, 1)]⟩

theorem contactCert_valid : contactCert.Valid (cubic 6) := by
  have hn : contactCert.coreDegree (cubic 6) = 2 * 1 := by
    simp [WeightedCertificate.coreDegree, contactCert, cubic_natDegree]
  refine ⟨one_pos, one_ne_zero, by norm_num [contactCert], ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [contactCert, List.mem_singleton] at he
    subst he
    norm_num
  · intro e he
    simp only [contactCert, List.mem_singleton] at he
    subst he
    norm_num
  · simp [contactCert, cubic_natDegree]
  · rw [hn, caps_even]
    refine ⟨fun e he => ?_, fun e he => ?_⟩ <;>
      simp only [contactCert, List.mem_singleton] at he <;> subst he <;> simp
  · rw [WeightedCertificate.core, hn, core_even]
    simp only [contactCert, sumSq_cons, sumSq_nil, add_zero, one_pow, mul_one, pow_zero,
      pow_one, one_mul, C_1, cubic]
    rw [show (C 6 : ℚ[X]) = 6 from map_ofNat C 6, show (C 16 : ℚ[X]) = 16 from map_ofNat C 16,
      show (C 48 : ℚ[X]) = 48 from map_ofNat C 48]
    ring

end WeightedObstruction

/-- O9. The translates `32 X^3 - 80 X^2 + 42 X + d`, `d : ℚ`: positive on `[0, 1]` iff `d > 6`;
a valid certificate whose groups each sum to one weighted square exists iff `d = 6` or `d ≥ 8`,
and one with `PositiveShape` iff `d > 8`. -/
theorem weighted_translates (d : ℚ) :
    ((∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + C d)) ↔
      6 < d) ∧
    ((∃ c : WeightedCertificate, c.Valid (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + C d) ∧
      (∃ a : ℚ, ∃ f : ℚ[X], 0 ≤ a ∧ sumSq c.first = C a * f ^ 2) ∧
      (∃ b : ℚ, ∃ g : ℚ[X], 0 ≤ b ∧ sumSq c.second = C b * g ^ 2)) ↔ d = 6 ∨ 8 ≤ d) ∧
    ((∃ c : WeightedCertificate, c.Valid (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + C d) ∧
      c.PositiveShape ∧
      (∃ a : ℚ, ∃ f : ℚ[X], 0 ≤ a ∧ sumSq c.first = C a * f ^ 2) ∧
      (∃ b : ℚ, ∃ g : ℚ[X], 0 ≤ b ∧ sumSq c.second = C b * g ^ 2)) ↔ 8 < d) := by
  have hE := mordellPoints
  change ((∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u (cubic d)) ↔ 6 < d) ∧
    ((∃ c : WeightedCertificate, c.Valid (cubic d) ∧ OneSquare c.first ∧ OneSquare c.second) ↔
      d = 6 ∨ 8 ≤ d) ∧
    ((∃ c : WeightedCertificate, c.Valid (cubic d) ∧ c.PositiveShape ∧ OneSquare c.first ∧
      OneSquare c.second) ↔ 8 < d)
  -- positivity of the translate
  have hpos_iff : (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u (cubic d)) ↔ 6 < d := by
    constructor
    · intro h
      have h1 := h 1 ⟨zero_le_one, le_rfl⟩
      rw [aeval_cubic] at h1
      have : (6 : ℝ) < d := by norm_num at h1; linarith
      exact_mod_cast this
    · intro hd u hu
      have := (cubic_min d hu).1
      have hd' : (6 : ℝ) < d := by exact_mod_cast hd
      linarith
  -- the necessary side, given the points
  have hneed : ∀ c : WeightedCertificate, c.Valid (cubic d) → OneSquare c.first →
      OneSquare c.second → d = 6 ∨ (8 ≤ d ∧ (0 < c.offset → 8 < d)) := by
    intro c hc h₁ h₂
    have h1 := hc.nonneg 1 ⟨zero_le_one, le_rfl⟩
    rw [aeval_cubic] at h1
    have hd6 : (6 : ℚ) ≤ d := by
      have : (6 : ℝ) ≤ d := by norm_num at h1; linarith
      exact_mod_cast this
    rcases eq_or_lt_of_le hd6 with h6 | h6
    · exact Or.inl h6.symm
    · right
      have hle := offset_le hE (by linarith) h6.ne' hc h₁ h₂
      have hlam := (flat_identity (by linarith) h6.ne' hc).1
      set lam := c.scale / c.square.coeff 0 ^ 2
      have hoff := hc.offset_nonneg
      refine ⟨?_, fun hpos => ?_⟩
      · by_contra hlt
        push Not at hlt
        nlinarith
      · by_contra hle'
        push Not at hle'
        nlinarith
  refine ⟨hpos_iff, ⟨fun ⟨c, hc, h₁, h₂⟩ => ?_, fun h => ?_⟩, ⟨fun ⟨c, hc, hs, h₁, h₂⟩ => ?_,
    fun h => ?_⟩⟩
  · rcases hneed c hc h₁ h₂ with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  · rcases h with rfl | h
    · exact ⟨contactCert, contactCert_valid,
        oneSquare_of_oneActive contactCert_valid.first_nonneg
          (oneActive_singleton _),
        oneSquare_of_oneActive contactCert_valid.second_nonneg
          (oneActive_singleton _)⟩
    · exact ⟨translateCert d, translateCert_valid h,
        oneSquare_of_oneActive (translateCert_valid h).first_nonneg
          (translateCert_oneActive d).1,
        oneSquare_of_oneActive (translateCert_valid h).second_nonneg
          (translateCert_oneActive d).2⟩
  · rcases hneed c hc h₁ h₂ with h | h
    · exfalso
      subst h
      have := hc.pos hs 1 ⟨zero_le_one, le_rfl⟩
      rw [aeval_cubic] at this
      norm_num at this
    · exact h.2 hs.1
  · refine ⟨translateCert d, translateCert_valid h.le,
      WeightedCertificate.flat_positiveShape (by linarith) _ _,
      oneSquare_of_oneActive (translateCert_valid h.le).first_nonneg
        (translateCert_oneActive d).1,
      oneSquare_of_oneActive (translateCert_valid h.le).second_nonneg
        (translateCert_oneActive d).2⟩

/-- O9, the certificates. `p + 2 = 32 X^3 - 80 X^2 + 42 X + 9` has a `Positive` certificate
with one square in each group, `1 + X * 2 (4X - 5)^2 + (1 - X) * 8`, so the property is not
empty in degree three; `p - 1` has a `FirstContact` certificate with `β = 1` and one square per
group, `(1 - X) (6 + 16 X^2 + 48 X (1 - X))`. -/
theorem weighted_translate_certificates :
    (WeightedCertificate.flat 1 [(2, 4 * X - 5)] [(8, 1)]).Valid
        (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 9) ∧
      (WeightedCertificate.flat 1 [(2, 4 * X - 5)] [(8, 1)]).PositiveShape ∧
    ({ scale := 1, alpha := 0, beta := 1, square := 1, offset := 6, first := [(16, X)],
        second := [(48, 1)] } : WeightedCertificate).Valid
        (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 6) ∧
      ({ scale := 1, alpha := 0, beta := 1, square := 1, offset := 6, first := [(16, X)],
          second := [(48, 1)] } : WeightedCertificate).FirstContactShape := by
  have h9 : cubic 9 = 32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 9 := by
    rw [cubic, show (C 9 : ℚ[X]) = 9 from map_ofNat C 9]
  have h6 : cubic 6 = 32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 6 := by
    rw [cubic, show (C 6 : ℚ[X]) = 6 from map_ofNat C 6]
  have hv := translateCert_valid (d := 9) (by norm_num)
  rw [h9] at hv
  have hc := contactCert_valid
  rw [h6] at hc
  refine ⟨?_, WeightedCertificate.flat_positiveShape one_pos _ _, hc,
    ⟨by norm_num, rfl, le_rfl, natDegree_one⟩⟩
  convert hv using 1
  simp only [translateCert]
  norm_num

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.weighted_translates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_translates

/-- info: 'Navier.Semantics.UnitSign.weighted_translate_certificates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_translate_certificates
