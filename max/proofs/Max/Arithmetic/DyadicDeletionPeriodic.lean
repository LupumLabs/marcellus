import Max.Arithmetic.DyadicDeletionDifference
import Max.Arithmetic.DyadicDeletionThree

/-!. Deletion at orders divisible by 2^(V - 2), and the exact
divisibility criterion for simultaneous full lengths. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

open Module Polynomial

set_option autoImplicit false

noncomputable section

variable {n V : ℕ}

private theorem lift_power {a : ℤ} {d : ℕ} (hd : 1 ≤ d) (ha : 2 ^ d ∣ a) (m : ℕ) :
    C ((2 : ℤ) ^ (d + m)) ∣ X ^ (2 ^ m) - (X - C a) ^ (2 ^ m) := by
  induction m with
  | zero =>
    obtain ⟨b, rfl⟩ := ha
    exact ⟨C b, by simp⟩
  | succ m ih =>
    let P := (X : ℤ[X]) ^ (2 ^ m)
    let R := (X - C a) ^ (2 ^ m)
    have he : C (2 : ℤ) ∣ P - R :=
      dvd_trans (map_dvd C (dvd_pow_self (2 : ℤ) (by omega : d + m ≠ 0))) ih
    have hs : C (2 : ℤ) ∣ P + R := by
      convert dvd_add he (dvd_mul_right (C (2 : ℤ)) R) using 1
      simp only [C_ofNat]
      ring
    rw [← add_assoc, pow_succ (2 : ℤ), map_mul, pow_succ (2 : ℕ), pow_mul, pow_mul]
    convert mul_dvd_mul ih hs using 1
    change P ^ 2 - R ^ 2 = (P - R) * (P + R)
    ring

private theorem shifted_power {a : ℤ} {d m : ℕ} (hd : 1 ≤ d)
    (ha : 2 ^ d ∣ a) (hm : 2 ^ m ∣ n) :
    C ((2 : ℤ) ^ (d + m)) ∣ X ^ n - (X - C a) ^ n := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_mul, pow_mul]
  exact (lift_power hd ha m).trans (sub_dvd_pow_sub_pow _ _ k)

private theorem top_obstruction {h : ℤ} (hn : 1 ≤ n) (hh : h ≠ 0) (A R S : ℤ[X])
    (he : C h * (X ^ (n - 1) - C 2 * A) = X ^ n * R + C (2 * h) * S) : False := by
  have hc := congrArg (fun P : ℤ[X] => P.coeff (n - 1)) he
  rw [coeff_C_mul, coeff_sub, coeff_X_pow_self, coeff_C_mul, coeff_add,
    coeff_X_pow_mul', if_neg (by omega), zero_add, coeff_C_mul, mul_comm 2 h,
    mul_assoc h 2] at hc
  have := mul_left_cancel₀ hh hc
  omega

private theorem weak_congruences (hv : 3 ≤ V) (hm : 2 ^ (V - 2) ∣ n) :
    C (2 * 2 ^ V : ℤ) ∣ X ^ n - (X - C 8) ^ n ∧
    C (2 * 2 ^ V : ℤ) ∣ X ^ n - (X - C 80) ^ n := by
  rw [← pow_succ', show V + 1 = 3 + (V - 2) by omega]
  exact ⟨shifted_power (by decide) (by decide) hm, shifted_power (by decide) (by decide) hm⟩

private theorem kill_linear {h : ℤ}
    (h₁ : C (2 * h) ∣ X ^ n - (X - C 8) ^ n)
    (h₂ : C (2 * h) ∣ X ^ n - (X - C 80) ^ n) :
    (delta n h ^ n) (alpha n h) = 0 := by
  obtain ⟨R, hr⟩ := h₁
  obtain ⟨S, hs⟩ := h₂
  let A := generator n h 1 0
  let B := generator n h 2 0
  have he : act n h (X ^ n) A = (2 : ℤ) •
      (act n h (C h * R) A + act n h (C 2 * (S - R)) B) := by
    apply Subtype.ext
    apply ((act_generator _ _ 1 _).eq_iff (((act_generator _ _ 1 _).add
      (act_generator _ _ 2 _)).scale 2)).mpr
    intro j
    fin_cases j <;> simp (config := { decide := true }) [node, weight]
    · refine ⟨C h, ?_⟩
      simp at hr ⊢
      linear_combination (h : ℤ[X]) * hr
    · refine ⟨C (2 * h), ?_⟩
      simp at hs ⊢
      linear_combination 2 * (h : ℤ[X]) * hs
  have hz := congrArg (reduce n h) he
  rw [act_pow, step_pow_reduce, two_smul, map_add, double_zero] at hz
  exact hz

private theorem survives {h : ℤ} (hn : 1 ≤ n) (hh : h ≠ 0)
    (hc : C (2 * h) ∣ X ^ n - (X - C 8) ^ n) (b : ℤ) :
    (delta n h ^ (n - 1)) (alpha n h + b • beta n h) ≠ 0 := by
  intro hz
  obtain ⟨A, B, P, D, E, ⟨R, rfl⟩, hd, _⟩ :=
    equations (h := h) (n := n) (k := n - 1) 1 b (by simpa using hz)
  obtain ⟨S, hs⟩ := hc
  rw [map_one, one_mul] at hd
  apply top_obstruction hn hh A (R + D) (-(S * D))
  linear_combination hd - D * hs

/-- All integral shears have length exactly the order under the shorter
divisibility condition. -/
theorem periodic_length (hn : 1 ≤ n) (hv : 3 ≤ V) (hm : 2 ^ (V - 2) ∣ n) (b : ℤ) :
    length (delta n (2 ^ V)) (alpha n (2 ^ V) + b • beta n (2 ^ V)) = n := by
  obtain ⟨h₁, h₂⟩ := weak_congruences hv hm
  have hu : (delta n (2 ^ V) ^ n) (alpha n (2 ^ V) + b • beta n (2 ^ V)) = 0 := by
    rw [map_add, kill_linear h₁ h₂, map_zsmul, kill_beta, zero_add]
    exact smul_zero b
  have h := length_le_iff _ _ ⟨n, hu⟩
  have hl := mt (h (n - 1)).mp (survives hn (by positivity) h₁ b)
  have ht := (h n).mpr hu
  omega

theorem periodic_p (hn : 1 ≤ n) (hv : 3 ≤ V) (hm : 2 ^ (V - 2) ∣ n) :
    p n (2 ^ V) = n := by
  simpa [p] using periodic_length hn hv hm 0

theorem periodic_cost (hn : 1 ≤ n) (hv : 3 ≤ V) (hm : 2 ^ (V - 2) ∣ n) :
    simplified n (2 ^ V) = coupled n (2 ^ V) := by
  have hs := simplified_add n (2 ^ V)
  have hc := coupled_add n (2 ^ V)
  have he := periodic_length hn hv hm 1
  rw [one_smul] at he
  rw [periodic_p hn hv hm] at hs
  rw [he] at hc
  omega

open DyadicBlock DyadicExchange DyadicFrontier

/-- Deletion at multiples of the smaller power of two. -/
theorem periodic {U : ℤ} (hn : 1 ≤ n) (hv : 3 ≤ V) (hm : 2 ^ (V - 2) ∣ n)
    (hu : depth (U - 1) = V) :
    ∀ k, Bound n (unit 9 U) k ↔ ListBound n (2 ^ V) false k := by
  rw [deletion hn hv hu, ← deletion_iff]
  exact periodic_cost hn hv hm

/-- At depth three the two separate lengths alone miss the odd-order loss. -/
theorem full_ranks_iff (hn : 1 ≤ n) (hv : 3 ≤ V) :
    (p n (2 ^ V) = n ∧ q n (2 ^ V) = n ∧
      length (delta n (2 ^ V)) (alpha n (2 ^ V) + beta n (2 ^ V)) = n ∧
      finrank Binary (Q n (2 ^ V)) = 2 * n) ↔ period V ∣ n := by
  constructor
  · rintro ⟨_, hq, hr, _⟩
    rcases hv.eq_or_lt with rfl | hV
    · change length (delta n 8) (alpha n 8 + beta n 8) = n at hr
      rw [three_coupled hn] at hr
      change 2 ∣ n
      omega
    exact (q_full_iff hV).mp hq
  intro hm
  have hw : 2 ^ (V - 2) ∣ n := (pow_dvd_pow 2 (by omega : V - 2 ≤ 2 * V - 5)).trans hm
  have hp := periodic_p hn hv hw
  have hr := periodic_length hn hv hw 1
  rw [one_smul] at hr
  have hq : q n (2 ^ V) = n := by
    rcases hv.eq_or_lt with rfl | hV
    · exact (three_axes hn).2
    exact (q_full_iff hV).mpr hm
  have hd := (deletion_iff _ _).mp (periodic_cost hn hv hw)
  rw [hp, hq] at hd
  exact ⟨hp, hq, hr, hd.2 rfl hn⟩

/-- The original separate congruence budget suffices as a corollary. -/
theorem full_period (hn : 1 ≤ n) (hv : 3 ≤ V) (hm : 2 ^ (2 * V - 3) ∣ n) :
    p n (2 ^ V) = n ∧ q n (2 ^ V) = n ∧
      length (delta n (2 ^ V)) (alpha n (2 ^ V) + beta n (2 ^ V)) = n ∧
      finrank Binary (Q n (2 ^ V)) = 2 * n :=
  (full_ranks_iff hn hv).mpr ((pow_dvd_pow 2 (by omega : 2 * V - 5 ≤ 2 * V - 3)).trans hm)

end
end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
