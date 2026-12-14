import Max.Arithmetic.FourLogDescentRefinement

/-!. Total signed 384-bit arithmetic for the rational span tests. -/

namespace Max.Arithmetic.FourLogSpanWords

open Aeneas Aeneas.Std Result MaxArithClosureSource
open MaxArithClosureRefinement FourLogDescentRefinement

set_option autoImplicit false
set_option exponentiation.threshold 1024

theorem index (z : Array I128 4#usize) (i : Usize) (hi : i.val < 4) :
    Array.index_usize z i = ok (z.val[i.val]?.getD 0#i128) := by
  have hlen : i.val < z.val.length := by simpa [Array.length_eq] using hi
  simp [Array.index_usize, List.getElem?_eq_getElem hlen]

private lemma magnitude (x : wide_uint.S384) : |s384Val x| = (u384Val x.mag : ℤ) := by
  unfold s384Val
  cases x.neg <;> simp

theorem is_zero_spec (x : wide_uint.S384) :
    wide_uint.U384.is_zero x.mag = ok (decide (s384Val x = 0)) := by
  rw [u384_is_zero_spec]
  simp only [← abs_eq_zero (a := s384Val x), magnitude,
    Int.natCast_eq_zero]

private lemma product (x y : wide_uint.S384) (h : |s384Val x * s384Val y| < 2 ^ 384) :
    ∃ p, wide_uint.S384.checked_mul x y = ok (some p) ∧
      s384Val p = s384Val x * s384Val y := by
  rw [abs_mul, magnitude, magnitude] at h
  have hlt : u384Val x.mag * u384Val y.mag < 2 ^ 384 := by exact_mod_cast h
  obtain ⟨o, ho, hv, hn⟩ := u384_checked_mul_spec x.mag y.mag
  cases o with
  | none => exact ((not_le.mpr hlt) (hn.mp rfl)).elim
  | some m =>
    obtain ⟨p, hp, he, _⟩ := s384_new_spec m (x.neg != y.neg)
    refine ⟨p, by simp [wide_uint.S384.checked_mul, ho, hp], ?_⟩
    rw [he, hv m rfl]
    unfold s384Val
    cases x.neg <;> cases y.neg <;> simp

private lemma packed (m : wide_uint.U384) (neg : Bool) :
    (do let s ← wide_uint.S384.new m neg; ok (some s)) ≠ ok none := by
  obtain ⟨s, hs, _⟩ := s384_new_spec m neg
  simp [hs]

private lemma difference (a b : wide_uint.U384) (neg : Bool) (h : u384Val b ≤ u384Val a) :
    (do let o ← wide_uint.U384.checked_sub a b
        match o with
        | none => ok none
        | some d => do let s ← wide_uint.S384.new d neg; ok (some s)) ≠ ok none := by
  obtain ⟨o, ho, _, hn⟩ := u384_checked_sub_spec a b
  rw [ho, bind_tc_ok]
  cases o with
  | none => exact ((not_lt.mpr h) (hn.mp rfl)).elim
  | some m => exact packed m neg

/-- Equal signs use the magnitude sum. Opposite signs subtract the lesser
magnitude from the greater, including the case of a normalized zero. -/
private lemma add (x y : wide_uint.S384) (h : |s384Val x| + |s384Val y| < 2 ^ 384) :
    ∃ p, wide_uint.S384.checked_add x y = ok (some p) ∧
      s384Val p = s384Val x + s384Val y := by
  obtain ⟨o, ho, hv⟩ := s384_checked_add_spec x y
  cases o with
  | some p => exact ⟨p, ho, hv _ rfl⟩
  | none =>
    obtain ⟨a, ha, _, hva⟩ := s384_new_spec x.mag x.neg
    obtain ⟨b, hb, _, hvb⟩ := s384_new_spec y.mag y.neg
    rw [wide_uint.S384.checked_add, ha, bind_tc_ok, hb, bind_tc_ok] at ho
    by_cases hs : a.neg = b.neg
    · rw [if_pos hs] at ho
      obtain ⟨r, hr, _, hn⟩ := u384_checked_add_spec a.mag b.mag
      rw [hr, bind_tc_ok] at ho
      cases r with
      | none =>
        rw [magnitude, magnitude, ← hva, ← hvb] at h
        have hlt : u384Val a.mag + u384Val b.mag < 2 ^ 384 := by exact_mod_cast h
        exact ((not_le.mpr hlt) (hn.mp rfl)).elim
      | some m => exact (packed m a.neg ho).elim
    obtain ⟨ord, hord, _, _, _, _, hgt, _⟩ := u384_cmp_spec a.mag b.mag
    rw [if_neg hs, hord, bind_tc_ok] at ho
    by_cases hz : ord = 0#i8
    · rw [if_pos hz] at ho; cases ho
    rw [if_neg hz] at ho
    by_cases hp : ord > 0#i8
    · rw [if_pos hp] at ho
      exact (difference a.mag b.mag a.neg (hgt.mp hp).le ho).elim
    rw [if_neg hp] at ho
    exact (difference b.mag a.mag b.neg (not_lt.mp (mt hgt.mpr hp)) ho).elim

private lemma subtract (x y : wide_uint.S384) (h : |s384Val x| + |s384Val y| < 2 ^ 384) :
    ∃ d, wide_uint.S384.checked_sub x y = ok (some d) ∧
      s384Val d = s384Val x - s384Val y := by
  obtain ⟨z, hz, hv, _⟩ := s384_new_spec y.mag (decide (¬ y.neg))
  have hn : s384Val z = -s384Val y := by
    rw [hv]
    unfold s384Val
    cases y.neg <;> simp
  obtain ⟨d, hd, he⟩ := add x z (by rw [hn, abs_neg]; exact h)
  refine ⟨d, ?_, by rw [he, hn, sub_eq_add_neg]⟩
  rw [wide_uint.S384.checked_sub, wide_uint.S384.negate, hz, bind_tc_ok]
  exact hd

private lemma word_bound (x : I128) : |x.val| ≤ 2 ^ 127 :=
  abs_le.mpr ⟨x.hBounds.1, x.hBounds.2.le⟩

private lemma scale (a : wide_uint.S384) (x : I128) {B : ℤ}
    (ha : |s384Val a| ≤ B) (hb : B ≤ 2 ^ 255) :
    ∃ s p, wide_uint.S384.from_i128 x = ok s ∧
      wide_uint.S384.checked_mul a s = ok (some p) ∧
      s384Val p = s384Val a * x.val ∧ |s384Val p| ≤ B * 2 ^ 127 := by
  obtain ⟨s, hs, he⟩ := s384_from_i128_spec x
  have hm : |s384Val a * s384Val s| ≤ B * 2 ^ 127 := by
    rw [he, abs_mul]
    exact mul_le_mul ha (word_bound x) (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hlt : B * 2 ^ 127 < 2 ^ 384 :=
    (mul_le_mul_of_nonneg_right hb (by positivity)).trans_lt (by decide)
  obtain ⟨p, hp, hv⟩ := product a s (hm.trans_lt hlt)
  exact ⟨s, p, hs, hp, by rw [hv, he], by rw [hv]; exact hm⟩

private lemma pair (x y : I128) :
    ∃ a b p, wide_uint.S384.from_i128 x = ok a ∧ wide_uint.S384.from_i128 y = ok b ∧
      wide_uint.S384.checked_mul a b = ok (some p) ∧
      s384Val p = x.val * y.val ∧ |s384Val p| ≤ 2 ^ 254 := by
  obtain ⟨a, ha, he⟩ := s384_from_i128_spec x
  obtain ⟨b, p, hb, hp, hv, hm⟩ :=
    scale a y (show |s384Val a| ≤ 2 ^ 127 by rw [he]; exact word_bound x) (by decide)
  exact ⟨a, b, p, ha, hb, hp, by rw [hv, he], hm⟩

/-- Each product has magnitude at most 2^254.
The signed difference fits even at the negative endpoint of I128. -/
theorem minor_spec (p q : Array I128 4#usize) (i j : Usize) (hi : i.val < 4) (hj : j.val < 4) :
    ∃ a, four_log_span.minor p q i j = ok (some a) ∧
      s384Val a = FourLogMinors.minor (vector p) (vector q) ⟨i.val, hi⟩ ⟨j.val, hj⟩ ∧
      |s384Val a| ≤ 2 ^ 255 := by
  obtain ⟨_, _, a, hpi, hqj, ha, hva, hma⟩ :=
    pair (p.val[i.val]?.getD 0#i128) (q.val[j.val]?.getD 0#i128)
  obtain ⟨_, _, b, hpj, hqi, hb, hvb, hmb⟩ :=
    pair (p.val[j.val]?.getD 0#i128) (q.val[i.val]?.getD 0#i128)
  obtain ⟨d, hd, he⟩ := subtract a b (by omega)
  refine ⟨d, ?_, ?_, ?_⟩
  · simp only [four_log_span.minor, index _ i hi, index _ j hj, hpi, hqj, hpj, hqi,
      ha, hb, bind_tc_ok, hd]
  · rw [he, hva, hvb]; rfl
  · rw [he, sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; omega)

/-- Each term has magnitude at most 2^382. Even the sum of three such
magnitudes is strictly below the exclusive 2^384 limit. -/
theorem vanishes_spec (a b c : wide_uint.S384) (x y z : I128)
    (ha : |s384Val a| ≤ 2 ^ 255) (hb : |s384Val b| ≤ 2 ^ 255) (hc : |s384Val c| ≤ 2 ^ 255) :
    four_log_span.vanishes a b c x y z =
      ok (some (decide (s384Val a * x.val + s384Val b * y.val + s384Val c * z.val = 0))) := by
  obtain ⟨_, ax, hx, hax, hvx, hmx⟩ := scale a x ha le_rfl
  obtain ⟨_, by', hy, hby, hvy, hmy⟩ := scale b y hb le_rfl
  obtain ⟨_, cz, hz, hcz, hvz, hmz⟩ := scale c z hc le_rfl
  obtain ⟨p, hp, hvp⟩ := add ax by' (by omega)
  have hmp : |s384Val p| ≤ |s384Val ax| + |s384Val by'| := by rw [hvp]; exact abs_add_le _ _
  obtain ⟨t, ht, hvt⟩ := add p cz (by omega)
  simp only [four_log_span.vanishes, hx, hy, hz, hax, hby, hcz, hp, ht, bind_tc_ok,
    wide_uint.S384.impl.mag, is_zero_spec, hvt, hvp, hvx, hvy, hvz]

end Max.Arithmetic.FourLogSpanWords
