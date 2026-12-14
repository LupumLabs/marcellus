import Navier.Arithmetic.RationalCancellation

/-! Transport between two integer scales for the same rational discrepancy. -/

namespace Navier.Arithmetic.ResidueSign.ScaleTransport

open Navier.Arithmetic.RationalCancellation

/-- An exact factorization of the two source-bound scales also factors their integers. -/
theorem scaled_integer_eq_mul {xs : List Term} {c : Term} (large small : ScaledDiscrepancy xs c)
    {h : ℕ} (factor : large.scale = h * small.scale) : large.integer = (h : ℤ) * small.integer := by
  apply (Int.cast_injective (α := ℚ))
  rw [Int.cast_mul, Int.cast_natCast, large.meaning, small.meaning, factor, Nat.cast_mul, mul_assoc]

/-- The modulus of the smaller-scale integer that survives multiplication by `h`. -/
def effectiveModulus (h m : ℕ) : ℕ := m / h.gcd m

theorem effectiveModulus_pos (h : ℕ) {m : ℕ} (hm : 0 < m) : 0 < effectiveModulus h m :=
  Nat.div_pos (Nat.gcd_le_right h hm) (Nat.gcd_pos_of_pos_right h hm)

theorem effectiveModulus_dvd (h m : ℕ) : effectiveModulus h m ∣ m :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_right h m)

private theorem cast_factor {g x : ℕ} (divides : g ∣ x) :
    (g : ℤ) * (↑(x / g) : ℤ) = (x : ℤ) := by
  exact_mod_cast Nat.mul_div_cancel' divides

/-- Equality of raw residues is exactly equality modulo the surviving modulus. -/
theorem scaled_modEq_iff (h : ℕ) {m : ℕ} (hm : 0 < m) (s t : ℤ) :
    (h : ℤ) * s ≡ (h : ℤ) * t [ZMOD m] ↔ s ≡ t [ZMOD effectiveModulus h m] := by
  constructor
  · intro raw
    simpa [effectiveModulus, Int.natCast_ediv, Int.gcd_def, Nat.gcd_comm] using
      raw.cancel_left_div_gcd (by exact_mod_cast hm)
  · intro reduced
    have lifted := (reduced.mul_left (↑(h / h.gcd m) : ℤ)).mul_left' (c := (h.gcd m : ℤ))
    simpa only [effectiveModulus, ← mul_assoc, cast_factor (Nat.gcd_dvd_left h m),
      cast_factor (Nat.gcd_dvd_right h m)] using lifted

/-- A checker can compute the surviving modulus from the canonical local residue of the scale. -/
theorem effectiveModulus_mod (h m : ℕ) : effectiveModulus (h % m) m = effectiveModulus h m := by
  unfold effectiveModulus
  rw [← Nat.gcd_rec m h, Nat.gcd_comm m h]

/-- A canonical input divided by the common gcd fits below the surviving modulus. -/
theorem quotient_lt_effectiveModulus {x m : ℕ} (a : ℕ) (canonical : x < m) :
    x / a.gcd m < effectiveModulus a m := by
  apply (Nat.div_lt_iff_lt_mul (Nat.gcd_pos_of_pos_right a (by omega : 0 < m))).mpr
  simpa only [effectiveModulus, Nat.div_mul_cancel (Nat.gcd_dvd_right a m)] using canonical

/-- Every positive local modulus admits a canonical inverse witness for the divided coefficient.
At effective modulus one, the canonical witness is zero and the congruence still holds. -/
theorem local_inverse_exists (a : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ b < effectiveModulus a m, (a / a.gcd m) * b ≡ 1 [MOD effectiveModulus a m] :=
  Nat.exists_mul_mod_eq_of_coprime 1
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right a hm)) (effectiveModulus_pos a hm).ne'

/-- Canonical projected residue using the local scale residue `a` and a checked inverse `b`. -/
def projectResidue (a m r b : ℕ) : ℕ := (b * (r / a.gcd m)) % effectiveModulus a m

theorem projectResidue_lt (a r b : ℕ) {m : ℕ} (hm : 0 < m) :
    projectResidue a m r b < effectiveModulus a m := Nat.mod_lt _ (effectiveModulus_pos a hm)

theorem projectResidue_of_effective_one {a m : ℕ} (one : effectiveModulus a m = 1) (r b : ℕ) :
    projectResidue a m r b = 0 := by simp [projectResidue, one, Nat.mod_one]

private theorem divide_raw_iff {a m r : ℕ} (hm : 0 < m) (exactR : a.gcd m ∣ r) (s : ℤ) :
    (a : ℤ) * s ≡ r [ZMOD m] ↔
      (↑(a / a.gcd m) : ℤ) * s ≡ (r / a.gcd m : ℕ) [ZMOD effectiveModulus a m] := by
  have hg : (a.gcd m : ℤ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_right a hm).ne'
  simpa only [effectiveModulus, ← mul_assoc, cast_factor (Nat.gcd_dvd_left a m),
    cast_factor (Nat.gcd_dvd_right a m), cast_factor exactR] using
    (Int.ModEq.mul_left_cancel_iff' (m := (effectiveModulus a m : ℤ))
      (a := (↑(a / a.gcd m) : ℤ) * s) (b := (↑(r / a.gcd m) : ℤ)) hg)

private theorem invert_modEq {u b q : ℤ} (inverse : u * b ≡ 1 [ZMOD q]) (s r : ℤ) :
    u * s ≡ r [ZMOD q] ↔ s ≡ b * r [ZMOD q] := by
  constructor
  · intro raw
    have cancel : b * (u * s) ≡ s [ZMOD q] := by
      simpa only [mul_comm u b, mul_assoc, one_mul] using inverse.mul_right s
    exact cancel.symm.trans (raw.mul_left b)
  · intro projected
    have cancel : u * (b * r) ≡ r [ZMOD q] := by
      simpa only [mul_assoc, one_mul] using inverse.mul_right r
    exact (projected.mul_left u).trans cancel

/-- Exact division and a checked inverse characterize all solutions of a local raw congruence.
A remainder indivisible by the gcd has no preimage. -/
theorem local_projection_iff {a m r b : ℕ} (hm : 0 < m) (s : ℤ)
    (inverse : (a / a.gcd m) * b ≡ 1 [MOD effectiveModulus a m]) :
    (a : ℤ) * s ≡ r [ZMOD m] ↔ a.gcd m ∣ r ∧
      s ≡ projectResidue a m r b [ZMOD effectiveModulus a m] := by
  have unit : (↑(a / a.gcd m) : ℤ) * b ≡ 1 [ZMOD effectiveModulus a m] := by
    simpa only [Nat.cast_mul, Nat.cast_one] using Int.natCast_modEq_iff.mpr inverse
  have representative : (projectResidue a m r b : ℤ) ≡
      (b : ℤ) * (↑(r / a.gcd m) : ℤ) [ZMOD effectiveModulus a m] := by
    simpa only [projectResidue, Nat.cast_mul] using
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq (b * (r / a.gcd m)) (effectiveModulus a m))
  constructor
  · intro raw
    have gm : (a.gcd m : ℤ) ∣ m := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a m)
    have ga : (a.gcd m : ℤ) ∣ a := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a m)
    have exactR := Int.natCast_dvd_natCast.mp ((raw.of_dvd gm).dvd_iff.mp (dvd_mul_of_dvd_left ga s))
    refine ⟨exactR, ?_⟩
    exact ((invert_modEq unit s _).mp ((divide_raw_iff hm exactR s).mp raw)).trans representative.symm
  · rintro ⟨exactR, projected⟩
    exact (divide_raw_iff hm exactR s).mpr ((invert_modEq unit s _).mpr (projected.trans representative))

/-- Transport uses only `h % m`, the raw remainder, the modulus and the local inverse witness. -/
theorem canonical_projection_iff {h m r b : ℕ} (hm : 0 < m) (s : ℤ)
    (inverse : ((h % m) / (h % m).gcd m) * b ≡ 1 [MOD effectiveModulus (h % m) m]) :
    (h : ℤ) * s ≡ r [ZMOD m] ↔ (h % m).gcd m ∣ r ∧
      s ≡ projectResidue (h % m) m r b [ZMOD effectiveModulus h m] := by
  have localScale := (Int.natCast_modEq_iff.mpr (Nat.mod_modEq h m)).mul_right s
  rw [← effectiveModulus_mod h m]
  exact (Iff.intro (localScale.trans ·) (localScale.symm.trans ·)).trans
    (local_projection_iff hm s inverse)

/-- Both local products, for inverse verification (`x = a`) and projection (`x = r`),
are smaller than the square of the effective modulus when the operands are canonical. -/
theorem local_product_lt_square {x a m b : ℕ} (canonical : x < m) (hb : b < effectiveModulus a m) :
    b * (x / a.gcd m) < effectiveModulus a m * effectiveModulus a m :=
  (Nat.mul_le_mul_left b (quotient_lt_effectiveModulus a canonical).le).trans_lt
    (Nat.mul_lt_mul_of_pos_right hb (effectiveModulus_pos a (by omega)))

/-- One finite refinement of the projection, consuming only canonical local inputs.
The inverse check is a congruence, so at effective modulus one it accepts the witness zero. -/
def checkedProjection? (a m r b : ℕ) : Option ℕ :=
  if a < m ∧ r < m ∧ b < effectiveModulus a m ∧ a.gcd m ∣ r ∧
      (a / a.gcd m) * b ≡ 1 [MOD effectiveModulus a m] then
    some (projectResidue a m r b)
  else none

/-- Every accepted row preserves precisely the set of compatible smaller-scale integers. -/
theorem checkedProjection_sound {h m r b p : ℕ} (s : ℤ)
    (accepted : checkedProjection? (h % m) m r b = some p) :
    (h : ℤ) * s ≡ r [ZMOD m] ↔ s ≡ p [ZMOD effectiveModulus h m] := by
  unfold checkedProjection? at accepted
  split at accepted
  · rename_i checks
    cases Option.some.inj accepted
    have hm := lt_of_le_of_lt (Nat.zero_le _) checks.1
    simpa only [checks.2.2.2.1, true_and] using canonical_projection_iff (r := r) hm s checks.2.2.2.2
  · contradiction

/-- Any genuine canonical raw remainder admits bounded witness and output values accepted by
`checkedProjection?`, even if the raw multiplier and the modulus have a common factor. -/
theorem checkedProjection_complete {h m r : ℕ} {s : ℤ} (canonical : r < m)
    (raw : (h : ℤ) * s ≡ r [ZMOD m]) :
    ∃ b < effectiveModulus h m, ∃ p < effectiveModulus h m,
      checkedProjection? (h % m) m r b = some p ∧ s ≡ p [ZMOD effectiveModulus h m] := by
  have hm : 0 < m := by omega
  obtain ⟨b, hb, inverse⟩ := local_inverse_exists (h % m) hm
  obtain ⟨divides, decoded⟩ := (canonical_projection_iff hm s inverse).mp raw
  refine ⟨b, by simpa only [effectiveModulus_mod] using hb, projectResidue (h % m) m r b,
    by simpa only [effectiveModulus_mod] using projectResidue_lt (h % m) r b hm, ?_, decoded⟩
  unfold checkedProjection?
  exact if_pos ⟨Nat.mod_lt h hm, canonical, hb, divides, inverse⟩

/-- Replacing each modulus by its surviving divisor preserves pairwise coprimality, including ones. -/
theorem effective_pairwise (h : ℕ) {mods : List ℕ} (pairwise : mods.Pairwise Nat.Coprime) :
    (mods.map (effectiveModulus h)).Pairwise Nat.Coprime :=
  pairwise.map _ fun m n => Nat.Coprime.of_dvd (effectiveModulus_dvd h m) (effectiveModulus_dvd h n)

/-- Strict coverage by the effective product certifies equality at the smaller scale. -/
theorem effective_signed_recovery {h U : ℕ} {mods : List ℕ} {s t : ℤ}
    (positive : ∀ m ∈ mods, 0 < m) (pairwise : mods.Pairwise Nat.Coprime)
    (raw : ∀ m ∈ mods, (h : ℤ) * s ≡ (h : ℤ) * t [ZMOD m])
    (hs : s.natAbs ≤ U) (ht : t.natAbs ≤ U)
    (covered : 2 * U < (mods.map (effectiveModulus h)).prod) : s = t := by
  apply signed_recovery (effective_pairwise h pairwise) _ hs ht covered
  intro q hq
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
  exact ((scaled_modEq_iff h (positive m hm) s t).mp (raw m hm)).symm.dvd

/-- A comparison witness can be replayed at the larger scale and bounded at the smaller scale. -/
theorem source_signed_recovery {xs : List Term} {c : Term} (large small : ScaledDiscrepancy xs c)
    {h U : ℕ} {mods : List ℕ} {s : ℤ} (factor : large.scale = h * small.scale)
    (positive : ∀ m ∈ mods, 0 < m) (pairwise : mods.Pairwise Nat.Coprime)
    (raw : ∀ m ∈ mods, large.integer ≡ (h : ℤ) * s [ZMOD m])
    (bound : small.integer.natAbs ≤ U) (hs : s.natAbs ≤ U)
    (covered : 2 * U < (mods.map (effectiveModulus h)).prod) : small.integer = s := by
  rw [scaled_integer_eq_mul large small factor] at raw
  exact effective_signed_recovery positive pairwise raw bound hs covered

/-- Replayed raw remainders and accepted local projections certify a witness at the smaller scale.
The caller compares the witness with the projected residues on the effective moduli. -/
theorem checked_rows_source_recovery {xs : List Term} {c : Term} (large small : ScaledDiscrepancy xs c)
    {h U : ℕ} {mods : List ℕ} {s : ℤ} (r b p : ℕ → ℕ) (factor : large.scale = h * small.scale)
    (positive : ∀ m ∈ mods, 0 < m) (pairwise : mods.Pairwise Nat.Coprime)
    (replay : ∀ m ∈ mods, large.integer ≡ r m [ZMOD m])
    (accepted : ∀ m ∈ mods, checkedProjection? (h % m) m (r m) (b m) = some (p m))
    (candidate : ∀ m ∈ mods, s ≡ p m [ZMOD effectiveModulus h m])
    (bound : small.integer.natAbs ≤ U) (hs : s.natAbs ≤ U)
    (covered : 2 * U < (mods.map (effectiveModulus h)).prod) : small.integer = s := by
  apply source_signed_recovery large small factor positive pairwise _ bound hs covered
  intro m hm
  exact (replay m hm).trans ((checkedProjection_sound s (accepted m hm)).mpr (candidate m hm)).symm

/-- Raw modular recurrence at product scale, combined with a magnitude proof at an exactly
factored common scale, certifies the common-scale integer and its rational comparison. -/
theorem raw_replay_common_scale {xs : List Term} {c : Term} {d h U : ℕ} {s : ℤ} {mods : List ℕ}
    (hd : 0 < d) (common : ∀ a ∈ signedTerms xs c, a.den ∣ d)
    (factor : c.den * denominator xs = h * d)
    (positive : ∀ m ∈ mods, 0 < m) (pairwise : mods.Pairwise Nat.Coprime)
    (raw : ∀ m ∈ mods, discrepancy (ZMod m) xs c = (h : ZMod m) * (s : ZMod m))
    (bound : (commonScale xs c d hd common).integer.natAbs ≤ U) (hs : s.natAbs ≤ U)
    (covered : 2 * U < (mods.map (effectiveModulus h)).prod) :
    (commonScale xs c d hd common).integer = s ∧ (total xs ≤ c.value ↔ s ≤ 0) := by
  let small := commonScale xs c d hd common
  have raw' (m : ℕ) (hm : m ∈ mods) : (productScale xs c).integer ≡ (h : ℤ) * s [ZMOD m] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
    change (discrepancy ℤ xs c : ZMod m) = (((h : ℤ) * s : ℤ) : ZMod m)
    rw [← discrepancy_mod, Int.cast_mul, Int.cast_natCast, raw m hm]
  have heq : small.integer = s := source_signed_recovery (productScale xs c) small factor
    positive pairwise raw' bound hs covered
  exact ⟨heq, by simpa only [heq] using small.nonpositive_iff.symm⟩

/-- Congruence modulo the effective product implies an identical raw transcript on every lane. -/
theorem raw_agreement_of_product {h : ℕ} {mods : List ℕ} {s t : ℤ}
    (positive : ∀ m ∈ mods, 0 < m) (same : s ≡ t [ZMOD (mods.map (effectiveModulus h)).prod]) :
    ∀ m ∈ mods, (h : ℤ) * s ≡ (h : ℤ) * t [ZMOD m] := by
  intro m hm
  apply (scaled_modEq_iff h (positive m hm) s t).mpr
  apply same.of_dvd
  exact Int.natCast_dvd_natCast.mpr (List.dvd_prod (List.mem_map.mpr ⟨m, hm, rfl⟩))

/-- The effective product describes the full indistinguishability class for a coprime schedule. -/
theorem raw_agreement_iff_product {h : ℕ} {mods : List ℕ} (s t : ℤ)
    (positive : ∀ m ∈ mods, 0 < m) (pairwise : mods.Pairwise Nat.Coprime) :
    (∀ m ∈ mods, (h : ℤ) * s ≡ (h : ℤ) * t [ZMOD m]) ↔
      s ≡ t [ZMOD (mods.map (effectiveModulus h)).prod] := by
  refine ⟨?_, raw_agreement_of_product positive⟩
  intro raw
  apply Int.modEq_iff_dvd.mpr
  apply Int.natCast_dvd.mpr
  apply product_dvd (effective_pairwise h pairwise)
  intro q hq
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
  exact ((scaled_modEq_iff h (positive m hm) s t).mp (raw m hm)).dvd

private theorem effective_product_pos (h : ℕ) {mods : List ℕ} (positive : ∀ m ∈ mods, 0 < m) :
    0 < (mods.map (effectiveModulus h)).prod := by
  apply List.prod_pos
  intro q hq
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
  exact effectiveModulus_pos h (positive m hm)

/-- When strict effective coverage fails, two bounded integers of opposite strict signs give the
same raw transcript. For an effective product of one, the two integers can be `-1` and `1`. -/
theorem opposite_sign_collision {h U : ℕ} {mods : List ℕ} (positive : ∀ m ∈ mods, 0 < m)
    (short : (mods.map (effectiveModulus h)).prod ≤ 2 * U) :
    ∃ n p : ℤ, n < 0 ∧ 0 < p ∧ n.natAbs ≤ U ∧ p.natAbs ≤ U ∧
      ∀ m ∈ mods, (h : ℤ) * n ≡ (h : ℤ) * p [ZMOD m] := by
  let P := (mods.map (effectiveModulus h)).prod
  have hp : 0 < P := effective_product_pos h positive
  change P ≤ 2 * U at short
  let gap := if P = 1 then 2 else P
  have wide : 2 ≤ gap := by dsimp [gap]; split <;> omega
  have fits : gap ≤ 2 * U := by dsimp [gap]; split <;> omega
  have divides : P ∣ gap := by
    dsimp [gap]
    split <;> simp_all
  let left := gap / 2
  let right := gap - left
  have lpos : 0 < left := by dsimp [left]; omega
  have rpos : 0 < right := by dsimp [right, left]; omega
  have lbound : left ≤ U := by dsimp [left]; omega
  have rbound : right ≤ U := by dsimp [right, left]; omega
  refine ⟨-(left : ℤ), (right : ℤ), by exact neg_lt_zero.mpr (by exact_mod_cast lpos),
    by exact_mod_cast rpos, by simpa using lbound, by simpa using rbound, ?_⟩
  apply raw_agreement_of_product positive
  apply Int.modEq_iff_dvd.mpr
  have diff : (right : ℤ) - -(left : ℤ) = (gap : ℤ) := by dsimp [right, left]; omega
  rw [diff]
  exact Int.natCast_dvd_natCast.mpr divides

/-- Uniform recovery of even the positivity predicate is equivalent to strict effective coverage. -/
theorem sign_recovery_iff_coverage {h U : ℕ} {mods : List ℕ}
    (positive : ∀ m ∈ mods, 0 < m) (pairwise : mods.Pairwise Nat.Coprime) :
    (∀ s t : ℤ, s.natAbs ≤ U → t.natAbs ≤ U →
      (∀ m ∈ mods, (h : ℤ) * s ≡ (h : ℤ) * t [ZMOD m]) → (0 < s ↔ 0 < t)) ↔
      2 * U < (mods.map (effectiveModulus h)).prod := by
  constructor
  · intro determines
    by_contra! short
    obtain ⟨n, p, hn, hp, nb, pb, same⟩ := opposite_sign_collision positive short
    exact (not_lt_of_ge hn.le) ((determines n p nb pb same).mpr hp)
  · intro covered s t hs ht same
    rw [effective_signed_recovery positive pairwise same hs ht covered]

/-- Both candidate signs give `[0,0]` although the original product passes `2 * 1 < 15`. -/
theorem scale225_collision :
    ([3, 5] : List ℕ).Pairwise Nat.Coprime ∧ 2 * 1 < ([3, 5] : List ℕ).prod ∧
    [3, 5].map (effectiveModulus 225) = [1, 1] ∧
    [3, 5].map (fun m : ℕ => ((225 : ℤ) * (-1)) % m) = [0, 0] ∧
    [3, 5].map (fun m : ℕ => ((225 : ℤ) * 1) % m) = [0, 0] := by decide

/-- Both raw lanes have nonunit multipliers. Their surviving moduli give signed coverage at ten. -/
theorem scale6_nonunit_coverage :
    ([15, 14] : List ℕ).Pairwise Nat.Coprime ∧ ¬Nat.Coprime 6 15 ∧ ¬Nat.Coprime 6 14 ∧
    [15, 14].map (effectiveModulus 6) = [5, 7] ∧
    2 * 10 < ([15, 14].map (effectiveModulus 6)).prod := by decide

theorem scale6_recovers_at_ten {s t : ℤ} (hs : s.natAbs ≤ 10) (ht : t.natAbs ≤ 10)
    (m15 : (6 : ℤ) * s ≡ 6 * t [ZMOD 15]) (m14 : (6 : ℤ) * s ≡ 6 * t [ZMOD 14]) : s = t := by
  apply effective_signed_recovery (h := 6) (mods := [15, 14]) (by decide)
    scale6_nonunit_coverage.1 _ hs ht scale6_nonunit_coverage.2.2.2.2
  simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Nat.cast_ofNat] using
    And.intro m15 m14

/-- The checked projection handles a neutral lane, decodes the two raw residues of `6 * (-8)`,
and rejects an inexact division or a false inverse. -/
theorem checked_projection_controls :
    checkedProjection? (225 % 3) 3 0 0 = some 0 ∧
    checkedProjection? (225 % 5) 5 0 0 = some 0 ∧
    ((6 : ℤ) * (-8)) % 15 = 12 ∧ checkedProjection? 6 15 12 3 = some 2 ∧
    ((6 : ℤ) * (-8)) % 14 = 8 ∧ checkedProjection? 6 14 8 5 = some 6 ∧
    checkedProjection? 6 15 13 3 = none ∧ checkedProjection? 6 15 12 1 = none := by decide

/-- Equality at the coverage threshold admits the two endpoints with identical raw residues. -/
theorem effective_endpoint_collision : effectiveModulus 6 4 = 2 * 1 ∧
    (6 : ℤ) * (-1) ≡ 6 * 1 [ZMOD 4] := by decide

end Navier.Arithmetic.ResidueSign.ScaleTransport
