import Max.Arithmetic.DyadicDepth
import Max.Arithmetic.ModularAlgebraSoundness

/-!. Finite dyadic residue classes of a perturbed principal unit. -/

namespace Max.Arithmetic.DyadicLinearCoset

open DyadicExchange ModularAlgebraSoundness

set_option autoImplicit false

variable {V s R : ℕ} {g U : ℤ}

/-- A step of size 2^k changes the bit at V + k and no lower bit.
Choose the next exponent bit without disturbing those already matched. -/
theorem lift_bits (f : ℕ → ℤ)
    (step : ∀ z k : ℕ, ∃ a : ℤ, Odd a ∧ f (z + 2 ^ k) - f z = 2 ^ (V + k) * a)
    (T : ℕ) (q : ℤ) :
    (∃ z : ℕ, q ≡ f z [ZMOD 2 ^ T]) ↔ q ≡ f 0 [ZMOD 2 ^ min T V] := by
  constructor
  · rintro ⟨z, hz⟩
    have same : f z ≡ f 0 [ZMOD 2 ^ V] := by
      clear hz
      induction z with
      | zero => rfl
      | succ z ih =>
        obtain ⟨a, _, ha⟩ := step z 0
        have h : f z ≡ f (z + 1) [ZMOD 2 ^ V] :=
          Int.modEq_iff_dvd.mpr ⟨a, by simpa using ha⟩
        exact h.symm.trans ih
    exact (hz.of_dvd (pow_dvd_pow _ (min_le_left ..))).trans
      (same.of_dvd (pow_dvd_pow _ (min_le_right ..)))
  intro h
  rcases le_total T V with low | high
  · rw [min_eq_left low] at h
    exact ⟨0, h⟩
  rw [min_eq_right high] at h
  suffices ∀ k : ℕ, ∃ z, q ≡ f z [ZMOD 2 ^ (V + k)] by
    simpa [Nat.add_sub_of_le high] using this (T - V)
  intro k
  induction k with
  | zero => exact ⟨0, h⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp hz
    rw [Nat.add_succ, pow_succ]
    by_cases even : 2 ∣ a
    · exact ⟨z, Int.modEq_iff_dvd.mpr (ha.symm ▸ mul_dvd_mul dvd_rfl even)⟩
    obtain ⟨b, hb, diff⟩ := step z k
    have add : 2 ∣ a + b := by rw [Int.odd_iff] at hb; omega
    refine ⟨z + 2 ^ k, Int.modEq_iff_dvd.mpr ?_⟩
    rw [show f (z + 2 ^ k) - q = 2 ^ (V + k) * (a + b) by linear_combination diff + ha]
    exact mul_dvd_mul dvd_rfl add

private lemma odd_of_congr (hv : 1 ≤ V) (hg : g ≡ 1 [ZMOD 2 ^ V]) : Odd g := by
  rw [Int.odd_iff]
  exact hg.of_dvd (by simpa using pow_dvd_pow (2 : ℤ) hv)

/-- At each precision the powers fill the entire additive residue class. -/
theorem powers (hv : 2 ≤ V) (hu : depth (U - 1) = V) {a : ℤ} (ha : Odd a)
    (T : ℕ) (q : ℤ) :
    (∃ z : ℕ, q ≡ a * U ^ z [ZMOD 2 ^ T]) ↔ q ≡ a [ZMOD 2 ^ min T V] := by
  obtain ⟨b, hb, eq⟩ := (depth_iff _ _).mp hu
  have odd := odd_of_congr (by omega : 1 ≤ V)
    (Int.modEq_iff_dvd.mpr (show (2 : ℤ) ^ V ∣ U - 1 from ⟨b, eq⟩)).symm
  have nd : ¬ ((2 : ℕ) : ℤ) ∣ b := by
    rw [Nat.cast_ofNat, ← even_iff_two_dvd, Int.not_even_iff_odd]
    exact hb
  have step (z k : ℕ) : ∃ d : ℤ, Odd d ∧
      a * U ^ (z + 2 ^ k) - a * U ^ z = 2 ^ (V + k) * d := by
    obtain ⟨c, hc, nc⟩ := principal_unit_pow_prime_pow Nat.prime_two (by omega : 1 ≤ V)
      (fun _ => hv) b nd k
    rw [Nat.cast_ofNat, show 1 + 2 ^ V * b = U by omega] at hc
    rw [Nat.cast_ofNat, ← even_iff_two_dvd, Int.not_even_iff_odd] at nc
    refine ⟨a * U ^ z * c, (ha.mul odd.pow).mul nc, ?_⟩
    rw [pow_add, hc]
    ring
  simpa using lift_bits (V := V) (fun z => a * U ^ z) step T q

private lemma linear (hl : R ≤ s) (hg : (2 : ℤ) ^ s ∣ g - 1) (x : ℕ) :
    g ^ x ≡ 1 + (g - 1) * x [ZMOD 2 ^ (s + R)] := by
  have square : (2 : ℤ) ^ (s + R) ∣ (g - 1) ^ 2 := by
    rw [pow_add, sq]
    exact mul_dvd_mul hg ((pow_dvd_pow _ hl).trans hg)
  induction x with
  | zero => simp
  | succ x ih =>
    rw [pow_succ]
    apply (ih.mul_right g).trans
    rw [Int.modEq_iff_dvd, Nat.cast_succ]
    rw [show 1 + (g - 1) * (x + 1 : ℤ) - (1 + (g - 1) * x) * g =
      (g - 1) ^ 2 * -(x : ℤ) by ring]
    exact dvd_mul_of_dvd_left square _

/-- The perturbation exponent can be replaced by an independent natural
coordinate in the linear congruence range. -/
theorem coset (hs : 2 ≤ s) (hr : 1 ≤ R) (hl : R ≤ s)
    (hg : depth (g - 1) = s) (hu : depth (U - 1) = ((s + R : ℕ) : ℕ∞))
    (x T : ℕ) (q : ℤ) :
    (∃ z : ℕ, q ≡ g ^ x * U ^ z [ZMOD 2 ^ T]) ↔
    (∃ z : ℕ, q ≡ 1 + (g - 1) * ((x : ℤ) + 2 ^ R * z) [ZMOD 2 ^ T]) := by
  obtain ⟨a, ha, eq⟩ := (depth_iff _ _).mp hg
  have dvd : (2 : ℤ) ^ s ∣ g - 1 := ⟨a, eq⟩
  have odd := odd_of_congr (by omega : 1 ≤ s) (Int.modEq_iff_dvd.mpr dvd).symm
  let f (z : ℕ) := 1 + (g - 1) * ((x : ℤ) + 2 ^ R * z)
  have step (z k : ℕ) : ∃ b : ℤ, Odd b ∧ f (z + 2 ^ k) - f z = 2 ^ (s + R + k) * b := by
    refine ⟨a, ha, ?_⟩
    simp only [f, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, eq, pow_add]
    ring
  have hv : 2 ≤ s + R := Nat.add_le_add (show 1 ≤ s by omega) hr
  rw [powers hv hu odd.pow, lift_bits f step]
  have same : g ^ x ≡ f 0 [ZMOD 2 ^ min T (s + R)] := by
    apply Int.ModEq.of_dvd (pow_dvd_pow _ (min_le_right ..))
    simpa [f] using linear hl dvd x
  exact ⟨fun h => h.trans same, fun h => h.trans same.symm⟩

/-- A slope already congruent to one at the perturbation depth disappears. -/
theorem absorbed (hv : 2 ≤ V) (hg : g ≡ 1 [ZMOD 2 ^ V])
    (hu : depth (U - 1) = V) (x T : ℕ) (q : ℤ) :
    (∃ z : ℕ, q ≡ g ^ x * U ^ z [ZMOD 2 ^ T]) ↔
    (∃ z : ℕ, q ≡ 1 + 2 ^ V * (z : ℤ) [ZMOD 2 ^ T]) := by
  have odd := odd_of_congr (by omega) hg
  let f (z : ℕ) := 1 + 2 ^ V * (z : ℤ)
  have step (z k : ℕ) : ∃ b : ℤ, Odd b ∧ f (z + 2 ^ k) - f z = 2 ^ (V + k) * b := by
    refine ⟨1, odd_one, ?_⟩
    simp only [f, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    ring
  rw [powers hv hu odd.pow, lift_bits f step]
  have same : g ^ x ≡ f 0 [ZMOD 2 ^ min T V] := by
    apply Int.ModEq.of_dvd (pow_dvd_pow _ (min_le_right ..))
    simpa [f] using hg.pow x
  exact ⟨fun h => h.trans same, fun h => h.trans same.symm⟩

end Max.Arithmetic.DyadicLinearCoset
