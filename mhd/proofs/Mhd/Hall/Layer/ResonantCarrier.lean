import Mhd.Hall.Layer.LinkOrientation
import Mhd.Hall.Layer.ResonantWord

/-!
# Compression of the resonant orientation word

The integer comparison assigns the positive sign to both endpoints of the
positive sine half-period. Reflection cancels every contribution to the
mixed entry except those with midpoint index `2i+1` an odd multiple of
the reduced period.
-/

namespace Mhd.HallLayer.ResonantCarrier

open Finset Real
open LinkOrientation (carrier carrier_change carrier_variation)
open ResonantWord (sign plus)

noncomputable section

def angle (N m : ℕ) : ℝ := 2 * π * m / N

def phase (N m i : ℕ) : ℝ := (2 * i + 1) * angle N m

variable {N m : ℕ}

theorem angle_period (hN : 0 < N) (m : ℕ) :
    N * angle N m = m * (2 * π) := by
  unfold angle
  field_simp

theorem angle_bounds (hm : 0 < m) (h : 4 * m < N) :
    0 < angle N m ∧ angle N m < π / 2 := by
  have hN : 0 < N := by omega
  unfold angle
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N)]
  have hc : (4 : ℝ) * m < N := by exact_mod_cast h
  linarith only [mul_lt_mul_of_pos_left hc pi_pos]

private theorem phase_mod (hN : 0 < N) (m i : ℕ) :
    sin (phase N m i) = sin (↑(m * (2 * i + 1) % N) * (2 * π) / N) := by
  let x := m * (2 * i + 1)
  have hx : (x : ℝ) = ↑(x % N) + (N : ℝ) * ↑(x / N) := by
    exact_mod_cast (Nat.mod_add_div x N).symm
  have he : phase N m i = (x : ℝ) * (2 * π) / N := by
    unfold phase angle x
    push_cast
    ring
  rw [he, hx, show (↑(x % N) + (N : ℝ) * ↑(x / N)) * (2 * π) / N =
      ↑(x % N) * (2 * π) / N + ↑(x / N) * (2 * π) by field_simp,
    sin_add_nat_mul_two_pi]

/-- The completed real sign includes every exact zero in the positive branch. -/
theorem sign_eq (hN : 0 < N) (m i : ℕ) :
    sign N m i = if 0 ≤ sin (phase N m i) then 1 else -1 := by
  rw [phase_mod hN]
  simp only [sign, plus, decide_eq_true_eq]
  let r := m * (2 * i + 1) % N
  have hr : (r : ℝ) < N := by exact_mod_cast Nat.mod_lt _ hN
  have hN' : (0 : ℝ) < N := by positivity
  by_cases h : 2 * r ≤ N
  · have hc : (2 : ℝ) * r ≤ N := by exact_mod_cast h
    have hh : (r : ℝ) * (2 * π) / N ≤ π := by
      rw [div_le_iff₀ hN']
      linarith only [mul_le_mul_of_nonneg_right hc pi_pos.le]
    rw [if_pos h, if_pos (sin_nonneg_of_nonneg_of_le_pi (by positivity) hh)]
  · have hc : (N : ℝ) < 2 * r := by exact_mod_cast Nat.lt_of_not_ge h
    have hl : π < (r : ℝ) * (2 * π) / N := by
      rw [lt_div_iff₀ hN']
      linarith only [mul_lt_mul_of_pos_right hc pi_pos]
    have hu : (r : ℝ) * (2 * π) / N < 2 * π := by
      rw [div_lt_iff₀ hN']
      linarith only [mul_lt_mul_of_pos_right hr pi_pos]
    have hn : sin ((r : ℝ) * (2 * π) / N) < 0 := by
      rw [← sin_sub_two_pi]
      apply sin_neg_of_neg_of_neg_pi_lt <;> linarith
    rw [if_neg h, if_neg hn.not_ge]

/-- Bilinear jump form after cyclic summation by parts. The factor two
accounts for the square-root-of-two normalization of each real wave. -/
def entry (N m : ℕ) (v w : ℕ → ℝ) : ℝ :=
  2 / (N : ℝ) * ∑ i ∈ range N, sign N m i * (v i * w i - v (i + 1) * w (i + 1))

/-- The forward jump at node `i+1` includes the bond crossing the period. -/
theorem entry_eq_jump (hN : 0 < N) (m : ℕ) {v w : ℕ → ℝ}
    (hv : v N = v 0) (hw : w N = w 0) :
    entry N m v w = 2 / (N : ℝ) * ∑ i ∈ range N,
      (sign N m (i + 1) - sign N m i) * (v (i + 1) * w (i + 1)) := by
  unfold entry
  congr 1
  symm
  rw [← sub_eq_zero, ← sum_sub_distrib]
  have hs := ResonantWord.sign_period N m 0 hN
  rw [zero_add] at hs
  have ht := sum_range_sub (fun i ↦ sign N m i * (v i * w i)) N
  rw [hs, hv, hw, sub_self] at ht
  exact (sum_congr rfl fun i _ ↦ by ring).trans ht

def sine (θ : ℝ) (i : ℕ) : ℝ := sin (i * θ)

theorem cosine_entry (hN : 0 < N) (m : ℕ) :
    entry N m (carrier (angle N m)) (carrier (angle N m)) =
      2 / (N : ℝ) * ((∑ i ∈ range N, |sin (phase N m i)|) * sin (angle N m)) := by
  unfold entry
  rw [sum_mul]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sq, ← sq, ← neg_sub, carrier_change, sign_eq hN]
  unfold phase
  split
  · next h => rw [abs_of_nonneg h]; ring
  · next h => rw [abs_of_neg (lt_of_not_ge h)]; ring

theorem cosine_lower (hm : 0 < m) (h : 4 * m < N) :
    sin (angle N m) ≤ entry N m (carrier (angle N m)) (carrier (angle N m)) := by
  have hN : 0 < N := by omega
  obtain ⟨hl, hu⟩ := angle_bounds hm h
  have hs := sin_pos_of_pos_of_lt_pi hl (by linarith)
  have hv := carrier_variation hl hu (angle_period hN m)
  simp_rw [carrier_change, abs_mul, abs_neg, abs_of_pos hs] at hv
  rw [← sum_mul] at hv
  rw [cosine_entry hN]
  calc
    _ = 2 / (N : ℝ) * (N / 2 * sin (angle N m)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)

theorem sine_entry (N m : ℕ) :
    entry N m (sine (angle N m)) (sine (angle N m)) =
      -entry N m (carrier (angle N m)) (carrier (angle N m)) := by
  unfold entry sine carrier
  rw [← mul_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_neg]
  congr 1
  linarith only [sin_sq_add_cos_sq (i * angle N m),
    sin_sq_add_cos_sq (↑(i + 1 : ℕ) * angle N m)]

theorem mixed_entry (N m : ℕ) :
    entry N m (carrier (angle N m)) (sine (angle N m)) =
      -(2 / (N : ℝ)) * ((∑ i ∈ range N, sign N m i * cos (phase N m i)) *
        sin (angle N m)) := by
  unfold entry carrier sine phase
  rw [neg_mul, ← mul_neg, sum_mul, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  push_cast
  have hs := sin_sub_sin (2 * ((i + 1) * angle N m)) (2 * (i * angle N m))
  rw [show (2 * ((i + 1) * angle N m) - 2 * (i * angle N m)) / 2 = angle N m by ring,
      show (2 * ((i + 1) * angle N m) + 2 * (i * angle N m)) / 2 =
        (2 * i + 1) * angle N m by ring, sin_two_mul, sin_two_mul] at hs
  linarith only [congrArg (sign N m i * ·) hs]

private theorem phase_reflect (m : ℕ) {i : ℕ} (hi : i < N) :
    phase N m (N - 1 - i) = -phase N m i + ↑(2 * m : ℕ) * (2 * π) := by
  have hp := angle_period (show 0 < N by omega) m
  unfold phase
  rw [Nat.cast_sub (by omega : i ≤ N - 1), Nat.cast_sub (by omega : 1 ≤ N)]
  push_cast
  linarith only [hp]

/-- Only ties contribute to the mixed entry. -/
theorem reflected_sum (hN : 0 < N) (m : ℕ) :
    (∑ i ∈ range N, sign N m i * cos (phase N m i)) =
      ∑ i ∈ range N with sin (phase N m i) = 0, cos (phase N m i) := by
  let f := fun i ↦ sign N m i * cos (phase N m i)
  have pair (i : ℕ) (hi : i ∈ range N) :
      f i + f (N - 1 - i) = 2 * (if sin (phase N m i) = 0 then cos (phase N m i) else 0) := by
    unfold f
    rw [sign_eq hN, sign_eq hN, phase_reflect m (mem_range.mp hi),
      sin_add_nat_mul_two_pi, cos_add_nat_mul_two_pi, sin_neg, cos_neg]
    rcases lt_trichotomy (sin (phase N m i)) 0 with h|h|h
    · rw [if_neg h.not_ge, if_pos (neg_nonneg.mpr h.le), if_neg h.ne]
      ring
    · simp [h, two_mul]
    · rw [if_pos h.le, if_neg (neg_neg_of_pos h).not_ge, if_neg h.ne']
      ring
  have s := sum_congr (s₁ := range N) rfl pair
  rw [sum_add_distrib, sum_range_reflect, ← mul_sum, ← sum_filter, ← two_mul] at s
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) s

def repeats (N m : ℕ) : ℕ := Nat.gcd (2 * m) N

def period (N m : ℕ) : ℕ := N / repeats N m

def advance (N m : ℕ) : ℕ := 2 * m / repeats N m

theorem repeats_pos (hN : 0 < N) (m : ℕ) : 0 < repeats N m :=
  Nat.gcd_pos_of_pos_right _ hN

theorem period_pos (hN : 0 < N) (m : ℕ) : 0 < period N m :=
  Nat.div_pos (Nat.gcd_le_right _ hN) (repeats_pos hN m)

theorem period_mul (N m : ℕ) : period N m * repeats N m = N :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)

theorem advance_mul (N m : ℕ) : advance N m * repeats N m = 2 * m :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

private theorem phase_mul (hN : 0 < N) (m i : ℕ) :
    phase N m i * (period N m : ℝ) = ↑(advance N m * (2 * i + 1)) * π := by
  have hd : (repeats N m : ℝ) ≠ 0 := by exact_mod_cast (repeats_pos hN m).ne'
  apply mul_right_cancel₀ hd
  rw [mul_assoc, ← Nat.cast_mul, period_mul]
  unfold phase
  push_cast
  have ha : (advance N m : ℝ) * repeats N m = 2 * m := by exact_mod_cast advance_mul N m
  rw [mul_assoc, mul_comm (angle N m), angle_period hN]
  rw [show (advance N m : ℝ) * (2 * i + 1) * π * repeats N m =
      advance N m * (repeats N m : ℝ) * (2 * i + 1) * π by ring, ha]
  ring

theorem sign_period (hN : 0 < N) (m i : ℕ) :
    sign N m (i + period N m) = sign N m i := by
  have hp := phase_mul hN m 0
  simp only [phase, Nat.cast_zero, mul_zero, zero_add, mul_one, one_mul] at hp
  have he : phase N m (i + period N m) = phase N m i + advance N m * (2 * π) := by
    unfold phase
    push_cast
    linarith only [hp]
  rw [sign_eq hN, sign_eq hN, he, sin_add_nat_mul_two_pi]

theorem phase_of_multiple (hN : 0 < N) {i k : ℕ}
    (hi : 2 * i + 1 = period N m * k) :
    phase N m i = ↑(advance N m * k) * π := by
  have hz : (period N m : ℝ) ≠ 0 := by exact_mod_cast (period_pos hN m).ne'
  apply mul_right_cancel₀ hz
  rw [phase_mul hN, hi]
  push_cast
  ring

theorem tie_iff (hN : 0 < N) (m i : ℕ) :
    sin (phase N m i) = 0 ↔ period N m ∣ 2 * i + 1 := by
  constructor
  · intro hs
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp hs
    have hk' : 0 ≤ k := by
      have hp : 0 ≤ (k : ℝ) * π := by rw [hk]; unfold phase angle; positivity
      exact_mod_cast nonneg_of_mul_nonneg_left hp pi_pos
    lift k to ℕ using hk'
    have eqn := phase_mul hN m i
    rw [← hk] at eqn
    push_cast at eqn
    have hn : advance N m * (2 * i + 1) = period N m * k := by
      have hr : (advance N m : ℝ) * (2 * i + 1) = period N m * (k : ℝ) := by
        apply mul_right_cancel₀ pi_ne_zero
        linarith only [eqn]
      exact_mod_cast hr
    have co : Nat.Coprime (advance N m) (period N m) :=
      Nat.coprime_div_gcd_div_gcd (repeats_pos hN m)
    exact co.symm.dvd_of_dvd_mul_left ⟨k, hn⟩
  · rintro ⟨k, hk⟩
    rw [phase_of_multiple hN hk, sin_nat_mul_pi]

private theorem odd_of_tie (hN : 0 < N) {i : ℕ} (hi : sin (phase N m i) = 0) :
    Odd (period N m) ∧ cos (phase N m i) = (-1) ^ advance N m := by
  obtain ⟨k, hk⟩ := (tie_iff hN m i).mp hi
  have ho : Odd (period N m * k) := hk ▸ (show Odd (2 * i + 1) from ⟨i, rfl⟩)
  obtain ⟨hK, hk'⟩ := Nat.odd_mul.mp ho
  refine ⟨hK, ?_⟩
  rw [phase_of_multiple hN hk, cos_nat_mul_pi, mul_comm, pow_mul, hk'.neg_one_pow]

/-- For odd reduced period K the ties occur at 2i+1 = K(2j+1), one
per period. Even K cannot divide an odd integer. -/
theorem tie_count (hN : 0 < N) (m : ℕ) :
    #{i ∈ range N | sin (phase N m i) = 0} =
      if Odd (period N m) then repeats N m else 0 := by
  split
  · next hK =>
    let f := fun j : ℕ ↦ period N m * (2 * j + 1) / 2
    have hf (j : ℕ) : 2 * f j + 1 = period N m * (2 * j + 1) := by
      have ho := Nat.odd_iff.mp (hK.mul (show Odd (2 * j + 1) from ⟨j, rfl⟩))
      unfold f
      omega
    have bound (j : ℕ) : f j < N ↔ j < repeats N m := by
      have hh : period N m * (2 * repeats N m) = 2 * N := by
        rw [mul_left_comm, period_mul]
      have he := hf j
      constructor
      · intro h
        have ht : period N m * (2 * j + 1) < period N m * (2 * repeats N m) := by omega
        have := Nat.lt_of_mul_lt_mul_left ht
        omega
      · intro h
        have ht := Nat.mul_lt_mul_of_pos_left (show 2 * j + 1 < 2 * repeats N m by omega)
          (period_pos hN m)
        omega
    symm
    calc
      repeats N m = #(range (repeats N m)) := (card_range _).symm
      _ = _ := by
        refine card_bij (fun j _ ↦ f j) ?_ ?_ ?_
        · intro j hj
          exact mem_filter.mpr ⟨mem_range.mpr ((bound j).mpr (mem_range.mp hj)),
            (tie_iff hN m _).mpr ⟨2 * j + 1, hf j⟩⟩
        · intro j _ k _ he
          have ht : period N m * (2 * j + 1) = period N m * (2 * k + 1) := by
            rw [← hf, ← hf, he]
          have := Nat.mul_left_cancel (period_pos hN m) ht
          omega
        · intro i hi
          obtain ⟨hi, ht⟩ := mem_filter.mp hi
          obtain ⟨k, hk⟩ := (tie_iff hN m i).mp ht
          have ho : Odd (period N m * k) := hk ▸ (show Odd (2 * i + 1) from ⟨i, rfl⟩)
          obtain ⟨j, rfl⟩ := (Nat.odd_mul.mp ho).2
          have hji : f j = i := by have := hf j; omega
          exact ⟨j, mem_range.mpr ((bound j).mp (hji ▸ mem_range.mp hi)), hji⟩
  · next hK =>
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i _ hi
    exact hK (odd_of_tie hN hi).1

theorem signed_cosine_sum (hN : 0 < N) (m : ℕ) :
    (∑ i ∈ range N, sign N m i * cos (phase N m i)) =
      if Odd (period N m) then (repeats N m : ℝ) * (-1) ^ advance N m else 0 := by
  rw [reflected_sum hN]
  calc
    _ = ∑ i ∈ range N with sin (phase N m i) = 0, (-1 : ℝ) ^ advance N m :=
      sum_congr rfl fun _ hi ↦ (odd_of_tie hN (mem_filter.mp hi).2).2
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, tie_count hN]
      split <;> simp

/-- The off-diagonal entry is signed by the common cosine of the ties. -/
theorem mixed_exact (hN : 0 < N) (m : ℕ) :
    entry N m (carrier (angle N m)) (sine (angle N m)) =
      if Odd (period N m) then
        -(2 * sin (angle N m) / period N m) * (-1) ^ advance N m else 0 := by
  rw [mixed_entry, signed_cosine_sum hN]
  split
  · have hp : (0 : ℝ) < period N m := by exact_mod_cast period_pos hN m
    have he : (period N m : ℝ) * repeats N m = N := by exact_mod_cast period_mul N m
    field_simp
    linarith only [congrArg (· * sin (angle N m)) he]
  · simp

/-- The relative off-diagonal is at most 2/K, hence at most 4m/N
without any restriction on the prime factors of the mesh. -/
theorem mixed_bound (hm : 0 < m) (h : 4 * m < N) :
    |entry N m (carrier (angle N m)) (sine (angle N m))| ≤
        2 / (period N m : ℝ) * entry N m (carrier (angle N m)) (carrier (angle N m)) ∧
      2 / (period N m : ℝ) ≤ 4 * m / (N : ℝ) := by
  have hN : 0 < N := by omega
  have hp : (0 : ℝ) < period N m := by exact_mod_cast period_pos hN m
  obtain ⟨hl, hu⟩ := angle_bounds hm h
  have hs := sin_pos_of_pos_of_lt_pi hl (by linarith)
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (cosine_lower hm h) (by positivity))
    rw [mixed_exact hN]
    split
    · rw [abs_mul, abs_neg, abs_neg_one_pow, abs_of_pos (by positivity)]
      exact le_of_eq (by ring)
    · rw [abs_zero]
      positivity
  · have he : (period N m : ℝ) * repeats N m = N := by exact_mod_cast period_mul N m
    have hd : (repeats N m : ℝ) ≤ 2 * m := by
      exact_mod_cast Nat.gcd_le_left N (show 0 < 2 * m by omega)
    rw [div_le_div_iff₀ hp (by positivity : (0 : ℝ) < N)]
    linarith only [he, mul_le_mul_of_nonneg_left hd hp.le]

end

end Mhd.HallLayer.ResonantCarrier
