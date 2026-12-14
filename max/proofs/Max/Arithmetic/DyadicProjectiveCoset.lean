import Max.Arithmetic.DyadicLinearCoset

/-!. A fractional linear change of the slope coordinate through
the second dyadic correction. -/

namespace Max.Arithmetic.DyadicProjective

open DyadicExchange DyadicLinearCoset

set_option autoImplicit false

variable {g U d : ℤ} {s R : ℕ}

/-- The quadratic correction leaves a multiple of (g - 1)^3 / 2
at each power step. -/
private lemma quadratic (hl : R ≤ 2 * s - 1) (hg : (2 : ℤ) ^ s ∣ g - 1)
    (hd : (2 : ℤ) ^ (s - 1) ∣ d) (eq : g - 1 = 2 * d) (x : ℕ) :
    g ^ x ≡ 1 + (g - 1) * (x + d * x * (x - 1 : ℤ)) [ZMOD 2 ^ (s + R)] := by
  have cubic : (2 : ℤ) ^ (s + R) ∣ (g - 1) * ((g - 1) * d) := by
    apply (pow_dvd_pow _ (show s + R ≤ s + (s + (s - 1)) by omega)).trans
    rw [pow_add, pow_add]
    exact mul_dvd_mul hg (mul_dvd_mul hg hd)
  induction x with
  | zero => simp
  | succ x ih =>
    rw [pow_succ]
    apply (ih.mul_right g).trans
    rw [Int.modEq_iff_dvd, Nat.cast_succ]
    convert dvd_mul_of_dvd_left cubic (-(x : ℤ) * (x - 1 : ℤ)) using 1 <;> try rfl
    rw [show g = 1 + 2 * d by omega]
    ring

/-- The extra bit comes from the even factor x(x - 1). -/
private lemma correction (hs : 2 ≤ s) (hl : R ≤ 2 * s - 1)
    (hd : (2 : ℤ) ^ (s - 1) ∣ d) (x t : ℤ)
    (he : (1 - d * x) * t ≡ (1 - d) * x [ZMOD 2 ^ R]) :
    x + d * x * (x - 1) ≡ t [ZMOD 2 ^ R] := by
  have even : (2 : ℤ) ∣ x * (x * (x - 1)) := by
    rcases show 2 ∣ x ∨ 2 ∣ x - 1 by omega with h | h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _
  have error : (2 : ℤ) ^ R ∣ (d * d) * (x * (x * (x - 1))) := by
    apply (pow_dvd_pow _ (show R ≤ (s - 1) + (s - 1) + 1 by omega)).trans
    rw [pow_succ, pow_add]
    exact mul_dvd_mul (mul_dvd_mul hd hd) even
  have odd : Odd (1 - d * x) := by
    have two : (2 : ℤ) ∣ d := by
      simpa using (pow_dvd_pow (2 : ℤ) (show 1 ≤ s - 1 by omega)).trans hd
    have := dvd_mul_of_dvd_left two x
    rw [Int.odd_iff]
    omega
  apply Int.modEq_iff_dvd.mpr
  apply (Int.isCoprime_two_left.mpr odd).pow_left.dvd_of_dvd_mul_left
  rw [mul_sub]
  apply Int.modEq_iff_dvd.mp
  apply Int.ModEq.trans _ he.symm
  rw [Int.modEq_iff_dvd]
  convert error using 1
  ring

/-- The projective congruence gives the exact ordinate class at every
precision, including the endpoint R = 2s - 1. -/
theorem coset (hs : 2 ≤ s) (hr : 1 ≤ R) (hl : R ≤ 2 * s - 1)
    (hg : depth (g - 1) = s) (hu : depth (U - 1) = ((s + R : ℕ) : ℕ∞))
    (x t T : ℕ) (he : (1 - ((g - 1) / 2) * x) * t ≡ (1 - (g - 1) / 2) * x [ZMOD 2 ^ R])
    (q : ℤ) :
    (∃ z : ℕ, q ≡ g ^ x * U ^ z [ZMOD 2 ^ T]) ↔
    ∃ z : ℕ, q ≡ 1 + (g - 1) * ((t : ℤ) + 2 ^ R * z) [ZMOD 2 ^ T] := by
  obtain ⟨a, ha, eq⟩ := (depth_iff _ _).mp hg
  have dvd : (2 : ℤ) ^ s ∣ g - 1 := ⟨a, eq⟩
  let d := (g - 1) / 2
  have half : d = 2 ^ (s - 1) * a := by
    rw [show s = s - 1 + 1 by omega, pow_succ] at eq
    unfold d
    rw [eq, mul_right_comm, Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)]
  have hd : (2 : ℤ) ^ (s - 1) ∣ d := ⟨a, half⟩
  have two : (2 : ℤ) ∣ g - 1 := by
    simpa using (pow_dvd_pow (2 : ℤ) (show 1 ≤ s by omega)).trans dvd
  have odd : Odd g := by rw [Int.odd_iff]; omega
  have same : g ^ x ≡ 1 + (g - 1) * t [ZMOD 2 ^ (s + R)] := by
    apply (quadratic hl dvd hd (by unfold d; omega) x).trans
    rw [Int.modEq_iff_dvd, add_sub_add_left_eq_sub, ← mul_sub, pow_add]
    exact mul_dvd_mul dvd (Int.modEq_iff_dvd.mp (correction hs hl hd x t he))
  let f (z : ℕ) := 1 + (g - 1) * ((t : ℤ) + 2 ^ R * z)
  have step (z k : ℕ) : ∃ b : ℤ, Odd b ∧ f (z + 2 ^ k) - f z = 2 ^ (s + R + k) * b := by
    refine ⟨a, ha, ?_⟩
    simp only [f, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, eq, pow_add]
    ring
  have hv : 2 ≤ s + R := Nat.add_le_add (show 1 ≤ s by omega) hr
  rw [powers hv hu odd.pow, lift_bits f step]
  have h : g ^ x ≡ f 0 [ZMOD 2 ^ min T (s + R)] := by
    simpa [f] using same.of_dvd (pow_dvd_pow _ (min_le_right T _))
  exact ⟨fun e => e.trans h, fun e => e.trans h.symm⟩

end Max.Arithmetic.DyadicProjective
