import Navier.Semantics.UnitSign.WeightedObstruction.Curve

/-! The four-multiplier form beside the landed two-group form.

The landed core has two lists by parity: multipliers `1, X (1 - X)` at even core degree and
`X, 1 - X` at odd core degree. `FourCertificate` tags each square with one of the four multipliers
`1, X, 1 - X, X (1 - X)` and caps each term at the core degree: `2 deg F ≤ n`,
`2 deg F + 1 ≤ n`, `2 deg F + 1 ≤ n`, `2 deg F + 2 ≤ n`. Everything else (scale, endpoint powers,
square, offset, claims) is as in `WeightedCertificate`.

* Soundness for the three claims (`FourCertificate.Valid.nonneg`, `.pos`, `.firstContact`): the
  four-term core equals a landed odd core by `F^2 = X F^2 + (1 - X) F^2` and
  `X (1 - X) G^2 = X ((1 - X) G)^2 + (1 - X) (X G)^2` (`fourCore_eq_core`), and the landed
  identity-level soundness ignores caps and parity.
* The landed form embeds (`WeightedCertificate.Valid.toFour`): at even core degree the two lists
  go to `1` and `X (1 - X)`, at odd core degree to `X` and `1 - X`; validity, the claim shapes
  and the lists are kept.
* At odd core degree `n = 2m + 1` the landed lists carry only the multipliers `X` and `1 - X`; a
  term with multiplier `1` or `X (1 - X)` becomes two entries, one per group (`plain_split`,
  `both_split`), within the caps: `2 deg F ≤ n` gives `deg F ≤ m`, and `2 deg G + 2 ≤ n` gives
  `deg (X G), deg ((1 - X) G) ≤ m`.

For `p = 32 X^3 - 80 X^2 + 42 X + 7`:
`p = 1 + (1 - X)^2 + 37 X (1 - X)^2 + 5 (1 - X) (1 + X)^2 + 2 X (1 - X)`, one square per
multiplier, positive integer weights and offset (`weighted_four_multipliers`). -/

namespace Navier.Semantics.UnitSign

open Polynomial Weighted

set_option autoImplicit false

noncomputable section

namespace WeightedObstruction

/-- The four-multiplier core `E + ∑ F² + X ∑ F² + (1 - X) ∑ F² + X (1 - X) ∑ F²`. -/
def fourCore (E : ℚ) (plain left right both : List (ℚ × ℚ[X])) : ℚ[X] :=
  C E + sumSq plain + X * sumSq left + (1 - X) * sumSq right + X * (1 - X) * sumSq both

/-- Each term within the core degree `n`. -/
def FourCaps (n : ℕ) (plain left right both : List (ℚ × ℚ[X])) : Prop :=
  (∀ e ∈ plain, 2 * e.2.natDegree ≤ n) ∧ (∀ e ∈ left, 2 * e.2.natDegree + 1 ≤ n) ∧
    (∀ e ∈ right, 2 * e.2.natDegree + 1 ≤ n) ∧ ∀ e ∈ both, 2 * e.2.natDegree + 2 ≤ n

/-- A multiplier-`1` term is one entry in each odd group. -/
theorem plain_split (l : List (ℚ × ℚ[X])) :
    sumSq l = X * sumSq l + (1 - X) * sumSq l := by
  ring

/-- A multiplier-`X (1 - X)` term is one entry in each odd group. -/
theorem both_split (l : List (ℚ × ℚ[X])) :
    X * (1 - X) * sumSq l = X * sumSq (Weighted.mulList (1 - X) l) +
      (1 - X) * sumSq (Weighted.mulList X l) := by
  rw [sumSq_mulList, sumSq_mulList]
  ring

/-- The four-term core is a landed core at every odd index. -/
theorem fourCore_eq_core (m : ℕ) (E : ℚ) (plain left right both : List (ℚ × ℚ[X])) :
    fourCore E plain left right both =
      core (2 * m + 1) E (left ++ plain ++ Weighted.mulList (1 - X) both)
        (right ++ plain ++ Weighted.mulList X both) := by
  rw [core_odd, fourCore]
  simp only [sumSq_append, sumSq_mulList]
  ring

end WeightedObstruction

open WeightedObstruction

/-- Four-multiplier certificate data; `Valid` specifies the replayed checks. -/
structure FourCertificate where
  scale : ℚ
  alpha : ℕ
  beta : ℕ
  square : ℚ[X]
  offset : ℚ
  plain : List (ℚ × ℚ[X])
  left : List (ℚ × ℚ[X])
  right : List (ℚ × ℚ[X])
  both : List (ℚ × ℚ[X])

/-- The core degree `n = d - α - β - 2 deg S`. -/
def FourCertificate.coreDegree (c : FourCertificate) (p : ℚ[X]) : ℕ :=
  p.natDegree - c.alpha - c.beta - 2 * c.square.natDegree

/-- The four-multiplier core. -/
def FourCertificate.core (c : FourCertificate) : ℚ[X] :=
  fourCore c.offset c.plain c.left c.right c.both

/-- What a replay must establish for `p`: as `WeightedCertificate.Valid`, with four lists. -/
structure FourCertificate.Valid (c : FourCertificate) (p : ℚ[X]) : Prop where
  scale_pos : 0 < c.scale
  square_ne : c.square ≠ 0
  offset_nonneg : 0 ≤ c.offset
  plain_nonneg : Weights c.plain
  left_nonneg : Weights c.left
  right_nonneg : Weights c.right
  both_nonneg : Weights c.both
  budget : c.alpha + c.beta + 2 * c.square.natDegree ≤ p.natDegree
  caps : FourCaps (c.coreDegree p) c.plain c.left c.right c.both
  identity : C c.scale * p = X ^ c.alpha * (1 - X) ^ c.beta * c.square ^ 2 * c.core

/-- Extra scalar guards for `Positive`. -/
def FourCertificate.PositiveShape (c : FourCertificate) : Prop :=
  0 < c.offset ∧ c.alpha = 0 ∧ c.beta = 0 ∧ c.square.natDegree = 0

/-- Extra scalar guards for `FirstContact`. -/
def FourCertificate.FirstContactShape (c : FourCertificate) : Prop :=
  0 < c.offset ∧ c.alpha = 0 ∧ 1 ≤ c.beta ∧ c.square.natDegree = 0

namespace FourCertificate

variable {c : FourCertificate} {p : ℚ[X]}

theorem Valid.weights_odd (hc : c.Valid p) :
    Weights (c.left ++ c.plain ++ Weighted.mulList (1 - X) c.both) ∧
      Weights (c.right ++ c.plain ++ Weighted.mulList X c.both) :=
  ⟨weights_append (weights_append hc.left_nonneg hc.plain_nonneg)
      (weights_mulList hc.both_nonneg),
    weights_append (weights_append hc.right_nonneg hc.plain_nonneg)
      (weights_mulList hc.both_nonneg)⟩

theorem Valid.identity_odd (hc : c.Valid p) :
    C c.scale * p = X ^ c.alpha * (1 - X) ^ c.beta * c.square ^ 2 *
      Weighted.core (2 * 0 + 1) c.offset (c.left ++ c.plain ++ Weighted.mulList (1 - X) c.both)
        (c.right ++ c.plain ++ Weighted.mulList X c.both) := by
  rw [← fourCore_eq_core]
  exact hc.identity

/-- Soundness of `Nonnegative`. -/
theorem Valid.nonneg (hc : c.Valid p) : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ aeval u p :=
  nonneg_of_identity hc.scale_pos hc.offset_nonneg hc.weights_odd.1 hc.weights_odd.2
    hc.identity_odd

/-- Soundness of `Positive`. -/
theorem Valid.pos (hc : c.Valid p) (hs : c.PositiveShape) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < aeval u p := by
  obtain ⟨hE, ha, hb, hd⟩ := hs
  have hid := hc.identity_odd
  rw [ha, hb, pow_zero, pow_zero, one_mul, one_mul] at hid
  exact pos_of_identity hc.scale_pos hE hc.weights_odd.1 hc.weights_odd.2 hd hc.square_ne hid

/-- Soundness of `FirstContact`: positive on `[0, 1)` and zero at `1`. -/
theorem Valid.firstContact (hc : c.Valid p) (hs : c.FirstContactShape) :
    (∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < aeval u p) ∧ aeval (1 : ℝ) p = 0 := by
  obtain ⟨hE, ha, hb, hd⟩ := hs
  have hid := hc.identity_odd
  rw [ha, pow_zero, one_mul] at hid
  exact firstContact_of_identity hc.scale_pos hE hc.weights_odd.1 hc.weights_odd.2 hb hd
    hc.square_ne hid

end FourCertificate

/-- The landed certificate as a four-multiplier certificate: at even core degree the two lists go
to `1` and `X (1 - X)`, at odd core degree to `X` and `1 - X`. -/
def WeightedCertificate.toFour (c : WeightedCertificate) (p : ℚ[X]) : FourCertificate :=
  if c.coreDegree p % 2 = 0 then
    ⟨c.scale, c.alpha, c.beta, c.square, c.offset, c.first, [], [], c.second⟩
  else ⟨c.scale, c.alpha, c.beta, c.square, c.offset, [], c.first, c.second, []⟩

/-- The landed form embeds: a valid landed certificate is a valid four-multiplier certificate
with the same scalars, the same claim shape and the same lists. -/
theorem WeightedCertificate.Valid.toFour {c : WeightedCertificate} {p : ℚ[X]} (hc : c.Valid p) :
    (c.toFour p).Valid p ∧ (c.PositiveShape → (c.toFour p).PositiveShape) ∧
      (c.FirstContactShape → (c.toFour p).FirstContactShape) := by
  have hcaps := hc.caps
  have hid := hc.identity
  unfold WeightedCertificate.toFour
  have hn : ∀ q : FourCertificate, q.alpha = c.alpha → q.beta = c.beta →
      q.square = c.square → q.coreDegree p = c.coreDegree p := by
    intro q ha hb hs
    simp [FourCertificate.coreDegree, WeightedCertificate.coreDegree, ha, hb, hs]
  split_ifs with h
  · obtain ⟨m, hm⟩ : ∃ m, c.coreDegree p = 2 * m := ⟨c.coreDegree p / 2, by omega⟩
    rw [hm, caps_even] at hcaps
    refine ⟨⟨hc.scale_pos, hc.square_ne, hc.offset_nonneg, hc.first_nonneg, weights_nil,
      weights_nil, hc.second_nonneg, hc.budget, ?_, ?_⟩, id, id⟩
    · rw [hn _ rfl rfl rfl, hm]
      refine ⟨fun e he => ?_, fun e he => absurd he List.not_mem_nil,
        fun e he => absurd he List.not_mem_nil, fun e he => ?_⟩
      · have := hcaps.1 e he
        omega
      · have := hcaps.2 e he
        omega
    · rw [WeightedCertificate.core, hm, core_even] at hid
      rw [hid]
      simp only [FourCertificate.core, fourCore, sumSq_nil]
      ring
  · obtain ⟨m, hm⟩ : ∃ m, c.coreDegree p = 2 * m + 1 := ⟨c.coreDegree p / 2, by omega⟩
    rw [hm, caps_odd] at hcaps
    refine ⟨⟨hc.scale_pos, hc.square_ne, hc.offset_nonneg, weights_nil, hc.first_nonneg,
      hc.second_nonneg, weights_nil, hc.budget, ?_, ?_⟩, id, id⟩
    · rw [hn _ rfl rfl rfl, hm]
      refine ⟨fun e he => absurd he List.not_mem_nil, fun e he => ?_, fun e he => ?_,
        fun e he => absurd he List.not_mem_nil⟩
      · have := hcaps.1 e he
        omega
      · have := hcaps.2 e he
        omega
    · rw [WeightedCertificate.core, hm, core_odd] at hid
      rw [hid]
      simp only [FourCertificate.core, fourCore, sumSq_nil]
      ring

namespace WeightedObstruction

/-- The four-multiplier certificate of `p` in `weighted_four_multipliers`. -/
def fourCert : FourCertificate where
  scale := 1
  alpha := 0
  beta := 0
  square := 1
  offset := 1
  plain := [(1, 1 - X)]
  left := [(37, 1 - X)]
  right := [(5, 1 + X)]
  both := [(2, 1)]

theorem fourCert_valid : fourCert.Valid (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7) := by
  have hd : (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7 : ℚ[X]).natDegree = 3 := by
    compute_degree!
  have hw (w : ℚ) (f : ℚ[X]) (hw : 0 ≤ w) : Weights [(w, f)] := by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact hw
  have hn : fourCert.coreDegree (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7) = 3 := by
    simp [FourCertificate.coreDegree, fourCert, hd]
  refine ⟨one_pos, one_ne_zero, zero_le_one, hw _ _ zero_le_one, hw _ _ (by norm_num),
    hw _ _ (by norm_num), hw _ _ (by norm_num), by simp [fourCert, hd], ?_, ?_⟩
  · rw [hn]
    refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_⟩ <;>
      simp only [fourCert, List.mem_singleton] at he <;> subst he <;> simp only
    · have := natDegree_one_sub_X_le (R := ℚ)
      omega
    · have := natDegree_one_sub_X_le (R := ℚ)
      omega
    · have : (1 + X : ℚ[X]).natDegree ≤ 1 := by compute_degree!
      omega
    · simp
  · simp only [fourCert, FourCertificate.core, fourCore, sumSq_cons, sumSq_nil, add_zero,
      one_pow, mul_one, C_1, pow_zero, one_mul]
    rw [show (C 37 : ℚ[X]) = 37 from map_ofNat C 37, show (C 5 : ℚ[X]) = 5 from map_ofNat C 5,
      show (C 2 : ℚ[X]) = 2 from map_ofNat C 2]
    ring

end WeightedObstruction

/-- O7. One square per multiplier for `p`: offset `1`, squares `1 - X` (multiplier `1`),
`1 - X` (multiplier `X`, weight `37`), `1 + X` (multiplier `1 - X`, weight `5`), `1`
(multiplier `X (1 - X)`, weight `2`); each term of degree at most `3`. The certificate is valid
and `Positive`. -/
theorem weighted_four_multipliers :
    (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7 : ℚ[X]) =
      1 + (1 - X) ^ 2 + 37 * X * (1 - X) ^ 2 + 5 * (1 - X) * (1 + X) ^ 2 + 2 * X * (1 - X) ∧
    ({ scale := 1, alpha := 0, beta := 0, square := 1, offset := 1, plain := [(1, 1 - X)],
        left := [(37, 1 - X)], right := [(5, 1 + X)], both := [(2, 1)] } :
        FourCertificate).Valid (32 * X ^ 3 - 80 * X ^ 2 + 42 * X + 7) ∧
    ({ scale := 1, alpha := 0, beta := 0, square := 1, offset := 1, plain := [(1, 1 - X)],
        left := [(37, 1 - X)], right := [(5, 1 + X)], both := [(2, 1)] } :
        FourCertificate).PositiveShape :=
  ⟨by ring, fourCert_valid, one_pos, rfl, rfl, natDegree_one⟩

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.FourCertificate.Valid.pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.FourCertificate.Valid.pos

/-- info: 'Navier.Semantics.UnitSign.FourCertificate.Valid.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.FourCertificate.Valid.nonneg

/-- info: 'Navier.Semantics.UnitSign.FourCertificate.Valid.firstContact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.FourCertificate.Valid.firstContact

/-- info: 'Navier.Semantics.UnitSign.WeightedCertificate.Valid.toFour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.WeightedCertificate.Valid.toFour

/-- info: 'Navier.Semantics.UnitSign.weighted_four_multipliers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.weighted_four_multipliers
