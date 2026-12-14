import Max.Arithmetic.DyadicJetConvolution
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!, H1 and H2. A carry estimate for the entire convolution and
the exact valuation on the diagonal. All cancellations are in ℕ. -/

namespace Max.Arithmetic.DyadicJetEndpoint

set_option autoImplicit false

lemma valuation_eq {x e : ℕ} (h : 2 ^ e ∣ x) (h' : ¬ 2 ^ (e + 1) ∣ x) :
    padicValNat 2 x = e := by
  have hx : x ≠ 0 := by rintro rfl; exact h' (dvd_zero _)
  rw [padicValNat_dvd_iff_le hx] at h h'
  omega

lemma factorial_bits (n : ℕ) :
    padicValNat 2 n.factorial + (Nat.digits 2 n).sum = n := by
  have h := sub_one_mul_padicValNat_factorial (p := 2) n
  rw [show 2 - 1 = 1 by decide, one_mul] at h
  exact h ▸ Nat.sub_add_cancel (Nat.digit_sum_le _ _)

lemma choose_bits (a b : ℕ) :
    padicValNat 2 ((a + b).choose b) + (Nat.digits 2 (a + b)).sum =
      (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  have hc := (Nat.choose_pos (Nat.le_add_left b a)).ne'
  have h := congrArg (padicValNat 2) (Nat.add_choose_mul_factorial_mul_factorial a b)
  rw [padicValNat.mul (mul_ne_zero hc (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    padicValNat.mul hc (Nat.factorial_ne_zero _)] at h
  have := factorial_bits a
  have := factorial_bits b
  have := factorial_bits (a + b)
  omega

lemma bits_add (a b : ℕ) :
    (Nat.digits 2 (a + b)).sum ≤ (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  rw [← choose_bits]
  exact Nat.le_add_left _ _

lemma bits_double (a : ℕ) :
    (Nat.digits 2 (2 * a)).sum = (Nat.digits 2 a).sum := by
  by_cases ha : a = 0
  · simp [ha]
  rw [Nat.digits_base_mul (by decide) (Nat.pos_of_ne_zero ha), List.sum_cons, zero_add]

private lemma mixedTerm_valuation (m b j r : ℕ) :
    padicValNat 2 (mixedTerm m b j r) = padicValNat 2 ((m + (j - r)).choose (j - r)) +
      padicValNat 2 ((b + r).choose r) + r := by
  have ha := (Nat.choose_pos (Nat.le_add_left (j - r) m)).ne'
  have hb := (Nat.choose_pos (Nat.le_add_left r b)).ne'
  have ht : padicValNat 2 10 = 1 := valuation_eq (by decide) (by decide)
  have hn : padicValNat 2 9 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  rw [mixedTerm, padicValNat.mul (mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero _ (by decide)))
    (pow_ne_zero _ (by decide)), padicValNat.mul (mul_ne_zero ha hb) (pow_ne_zero _ (by decide)),
    padicValNat.mul ha hb, padicValNat.pow, padicValNat.pow, ht, hn, mul_one, mul_zero, add_zero]

lemma summand_valuation (m j r : ℕ) :
    padicValNat 2 (summand m j r) = padicValNat 2 ((m + (j - r)).choose (j - r)) +
      padicValNat 2 ((m + r).choose r) + r :=
  mixedTerm_valuation m m j r

/-- The loss at reverse distance `m - j` is at most its digit sum.
The extra factorial valuation makes the bound stronger in the tail. -/
theorem mixedTerm_carry_bound (m b j r : ℕ) (hj : j ≤ m) (hr : r ≤ j) :
    (Nat.digits 2 m).sum + padicValNat 2 r.factorial ≤
      padicValNat 2 (mixedTerm m b j r) + (Nat.digits 2 (m - j)).sum := by
  have h := bits_add (2 * (j - r)) (m - j + r)
  rw [show 2 * (j - r) + (m - j + r) = m + (j - r) by omega, bits_double] at h
  rw [mixedTerm_valuation]
  have := bits_add (m - j) r
  have := choose_bits m (j - r)
  have := factorial_bits r
  omega

theorem summand_carry_bound (m j r : ℕ) (hj : j ≤ m) (hr : r ≤ j) :
    (Nat.digits 2 m).sum + padicValNat 2 r.factorial ≤
      padicValNat 2 (summand m j r) + (Nat.digits 2 (m - j)).sum :=
  mixedTerm_carry_bound m m j r hj hr

theorem carry_bound (m j : ℕ) (hj : j ≤ m) :
    (Nat.digits 2 m).sum ≤ padicValNat 2 (numerator m j) + (Nat.digits 2 (m - j)).sum := by
  rw [← Nat.sub_le_iff_le_add, ← padicValNat_dvd_iff_le (numerator_pos m j).ne']
  apply Finset.dvd_sum
  intro r hr
  rw [padicValNat_dvd_iff_le (summand_pos m j r).ne']
  have := summand_carry_bound m j r hj (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  omega

private lemma central_valuation (m b : ℕ) :
    padicValNat 2 (mixedTerm m b m 0) = (Nat.digits 2 m).sum := by
  have h := choose_bits m m
  rw [← two_mul, bits_double, two_mul] at h
  simp [mixedTerm_valuation]
  omega

private lemma diagonal_step (m b r : ℕ) (hr : r < m) :
    mixedTerm m b m (r + 1) * ((m + (m - r)) * (r + 1) * 9) =
      mixedTerm m b m r * ((m - r) * (b + r + 1) * 10) := by
  let k := m - (r + 1)
  have hk : m - r = k + 1 := by omega
  have ha : (m + (k + 1)) * (m + k).choose k =
      (m + (k + 1)).choose (k + 1) * (k + 1) := Nat.add_one_mul_choose_eq _ _
  have hb : (b + (r + 1)) * (b + r).choose r =
      (b + (r + 1)).choose (r + 1) * (r + 1) := Nat.add_one_mul_choose_eq _ _
  rw [mixedTerm, mixedTerm, hk, pow_succ, pow_succ]
  calc
    _ = ((m + (k + 1)) * (m + k).choose k) *
        ((b + (r + 1)).choose (r + 1) * (r + 1)) * 10 ^ r * 9 ^ k * 90 := by
      dsimp [k]
      ring
    _ = _ := by rw [ha, ← hb]; ring

private lemma first_term (m b : ℕ) (hm : 0 < m) :
    mixedTerm m b m 1 * 9 = mixedTerm m b m 0 * (5 * (b + 1)) := by
  apply Nat.mul_left_cancel (show 0 < 2 * m by omega)
  have h := diagonal_step m b 0 hm
  simp only [Nat.sub_zero, Nat.add_zero] at h
  convert h using 1 <;> ring

private lemma second_term (a b : ℕ) :
    mixedTerm (a + 3) b (a + 3) 2 * ((2 * a + 5) * 81) =
      mixedTerm (a + 3) b (a + 3) 0 * (25 * (a + 2) * (b + 1) * (b + 2)) := by
  have h := diagonal_step (a + 3) b 1 (by omega)
  rw [show a + 3 - 1 = a + 2 by omega] at h
  apply Nat.mul_left_cancel (show 0 < 2 by decide)
  calc
    _ = mixedTerm (a + 3) b (a + 3) 2 * ((a + 3 + (a + 2)) * 2 * 9) * 9 := by ring
    _ = _ := by
      rw [h, mul_right_comm _ _ 9, first_term _ _ (by omega)]
      ring

private lemma third_term (a b : ℕ) :
    mixedTerm (a + 3) b (a + 3) 3 * ((2 * a + 5) * 2187) =
      mixedTerm (a + 3) b (a + 3) 0 * (125 * (a + 1) * (b + 1) * (b + 2) * (b + 3)) := by
  have h := diagonal_step (a + 3) b 2 (by omega)
  rw [show a + 3 - 2 = a + 1 by omega] at h
  apply Nat.mul_left_cancel (show 0 < 2 * (a + 2) by omega)
  calc
    _ = mixedTerm (a + 3) b (a + 3) 3 * ((a + 3 + (a + 1)) * 3 * 9) * ((2 * a + 5) * 81) := by ring
    _ = _ := by
      rw [h, mul_right_comm _ _ ((2 * a + 5) * 81), second_term]
      ring

/-- Clearing the common odd denominator of the first four normalized terms
gives a polynomial linear in `a = m - 3` and cubic in `b`. -/
private def normalized (a b : ℕ) : ℕ :=
  (2 * a + 5) * 2187 + 1215 * (2 * a + 5) * (b + 1) +
    675 * (a + 2) * (b + 1) * (b + 2) + 125 * (a + 1) * (b + 1) * (b + 2) * (b + 3)

private lemma first_four (a b : ℕ) :
    (∑ r ∈ Finset.range 4, mixedTerm (a + 3) b (a + 3) r) * ((2 * a + 5) * 2187) =
      mixedTerm (a + 3) b (a + 3) 0 * normalized a b := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  calc
    _ = mixedTerm (a + 3) b (a + 3) 0 * ((2 * a + 5) * 2187) +
        mixedTerm (a + 3) b (a + 3) 1 * 9 * ((2 * a + 5) * 243) +
        mixedTerm (a + 3) b (a + 3) 2 * ((2 * a + 5) * 81) * 27 +
        mixedTerm (a + 3) b (a + 3) 3 * ((2 * a + 5) * 2187) := by ring
    _ = _ := by
      rw [first_term _ _ (by omega), second_term, third_term, normalized]
      ring

private lemma normalized_valuation (a b : ℕ) :
    padicValNat 2 (normalized a b) = 2 * ((b + 1) % 2) := by
  have h : normalized a b ≡ normalized a (b % 8) [MOD 8] := by
    unfold normalized
    gcongr <;> exact (Nat.mod_modEq b 8).symm
  rw [show (b + 1) % 2 = (b % 8 + 1) % 2 by omega]
  generalize he : b % 8 = c at h ⊢
  have hc : c < 8 := by omega
  interval_cases c <;> apply valuation_eq
  all_goals
    rw [h.dvd_iff (by decide)]
    unfold normalized
    norm_num <;> omega

private lemma first_four_valuation (a b : ℕ) :
    padicValNat 2 (∑ r ∈ Finset.range 4, mixedTerm (a + 3) b (a + 3) r) =
      (Nat.digits 2 (a + 3)).sum + 2 * ((b + 1) % 2) := by
  have h := congrArg (padicValNat 2) (first_four a b)
  have hp : 0 < ∑ r ∈ Finset.range 4, mixedTerm (a + 3) b (a + 3) r :=
    Finset.sum_pos (fun r _ => mixedTerm_pos _ _ _ r) ⟨0, by decide⟩
  have hd : padicValNat 2 ((2 * a + 5) * 2187) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by omega)
  have hq : 0 < normalized a b := by unfold normalized; omega
  rw [padicValNat.mul hp.ne' (by omega), hd, add_zero, padicValNat.mul (mixedTerm_pos _ _ _ _).ne'
    hq.ne', central_valuation, normalized_valuation] at h
  exact h

private lemma tail_dvd (a b : ℕ) :
    2 ^ ((Nat.digits 2 (a + 3)).sum + 3) ∣
      ∑ i ∈ Finset.range a, mixedTerm (a + 3) b (a + 3) (4 + i) := by
  apply Finset.dvd_sum
  intro i hi
  rw [Finset.mem_range] at hi
  rw [padicValNat_dvd_iff_le (mixedTerm_pos _ _ _ _).ne']
  have h := mixedTerm_carry_bound (a + 3) b (a + 3) (4 + i) le_rfl (by omega)
  simp only [Nat.sub_self, Nat.digits_zero, List.sum_nil, add_zero] at h
  apply le_trans _ h
  apply Nat.add_le_add_left
  rw [← padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)]
  exact Nat.dvd_trans (by decide : 2 ^ 3 ∣ Nat.factorial 4)
    (Nat.factorial_dvd_factorial (by omega))

lemma valuation_add {x y e : ℕ} (hx : 0 < x) (he : padicValNat 2 x = e)
    (hy : 2 ^ (e + 1) ∣ y) : padicValNat 2 (x + y) = e := by
  subst e
  exact valuation_eq (Nat.dvd_add pow_padicValNat_dvd
    (Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ _)) hy))
    (fun h => pow_succ_padicValNat_not_dvd hx.ne' ((Nat.dvd_add_iff_left hy).mpr h))

/-- At degree `m ≥ 3`, the first factor sets the central valuation.
The parity of the second order determines the correction. -/
theorem diagonal_valuation (m b : ℕ) (hm : 3 ≤ m) :
    padicValNat 2 (∑ r ∈ Finset.range (m + 1), mixedTerm m b m r) =
      (Nat.digits 2 m).sum + 2 * ((b + 1) % 2) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show a + 3 + 1 = 4 + a by omega, Finset.sum_range_add]
  refine valuation_add (Finset.sum_pos (fun r _ => mixedTerm_pos _ _ _ r) ⟨0, by decide⟩)
    (first_four_valuation a b) ?_
  exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) (tail_dvd a b)

/-- The last coefficient gains exactly two bits when the order `m + 1` is odd. -/
theorem last_valuation (m : ℕ) (hm : 0 < m) :
    padicValNat 2 (numerator m m) = (Nat.digits 2 m).sum + 2 * ((m + 1) % 2) := by
  by_cases h : m < 3
  · interval_cases m <;> apply valuation_eq <;> decide
  exact diagonal_valuation m m (by omega)

end Max.Arithmetic.DyadicJetEndpoint
