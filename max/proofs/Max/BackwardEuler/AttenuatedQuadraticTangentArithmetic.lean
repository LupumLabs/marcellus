import Max.BackwardEuler.AttenuatedQuadraticTangentCaps

/-! # Integer exclusion tests for a sharp local quadratic budget

The real numerator of (3+4i)^k is 3 modulo 5 for every positive k.
The resulting explicit gap already forces unbounded list length. Tighter finite
controls replay a single integer recurrence with a Bernoulli lower bound on damping.
-/

namespace Max.AttenuatedQuadraticTangent

open Max.NeutralQuadraticEnvelope

set_option autoImplicit false

/-- Integer multiplication by the Gaussian integer 3+4i. -/
def gaussianStep (p : ℤ × ℤ) : ℤ × ℤ := (3 * p.1 - 4 * p.2, 4 * p.1 + 3 * p.2)

def gaussian : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => gaussianStep (gaussian k)

theorem gaussian_coordinates (k : ℕ) :
    ((generator : ℂ) ^ k).re = (gaussian k).1 / (5 : ℝ) ^ k ∧
      ((generator : ℂ) ^ k).im = (gaussian k).2 / (5 : ℝ) ^ k := by
  induction k with
  | zero => norm_num [gaussian]
  | succ k ih =>
    rw [pow_succ]
    simp only [Complex.mul_re, Complex.mul_im, ih.1, ih.2]
    simp only [generator_coordinates, gaussian, gaussianStep, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_add, pow_succ]
    constructor <;> ring

private theorem gaussian_mod_five (k : ℕ) : (gaussian (k + 1)).1 % 5 = 3 ∧
    (gaussian (k + 1)).2 % 5 = 4 := by
  induction k with
  | zero => decide
  | succ k ih =>
    change (3 * (gaussian (k + 1)).1 - 4 * (gaussian (k + 1)).2) % 5 = 3 ∧
      (4 * (gaussian (k + 1)).1 + 3 * (gaussian (k + 1)).2) % 5 = 4
    omega

/-- Quantitative separation from the initial direction, with its exact denominator. -/
theorem gaussian_separation {k : ℕ} (hk : 0 < k) :
    ((generator : ℂ) ^ k).re ≤ 1 - 2 / (5 : ℝ) ^ k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hnorm : ((generator : ℂ) ^ (k + 1)).re ≤ 1 := by
    simpa using Complex.re_le_norm ((generator : ℂ) ^ (k + 1))
  rw [(gaussian_coordinates _).1, div_le_iff₀ (by positivity), one_mul] at hnorm
  have upper : (gaussian (k + 1)).1 ≤ (5 : ℤ) ^ (k + 1) := by exact_mod_cast hnorm
  have modPow : (5 : ℤ) ^ (k + 1) % 5 = 0 := by simp [pow_succ]
  have lower : (gaussian (k + 1)).1 + 2 ≤ (5 : ℤ) ^ (k + 1) := by
    have hm := (gaussian_mod_five k).1
    omega
  have rl : ((gaussian (k + 1)).1 : ℝ) + 2 ≤ (5 : ℝ) ^ (k + 1) := by exact_mod_cast lower
  rw [(gaussian_coordinates _).1]
  field_simp
  change ((gaussian (k + 1)).1 : ℝ) ≤ 5 ^ (k + 1) - 2
  linarith

noncomputable def binaryDamping (b : ℕ) : ℝ := 1 - 1 / (2 : ℝ) ^ b

theorem binaryDamping_mem (b : ℕ) : 0 ≤ binaryDamping b ∧ binaryDamping b ≤ 1 := by
  have h : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr h), sub_le_self _ (by positivity)⟩

private theorem threshold_linear {ρ : ℝ} (hρ : 0 ≤ ρ) (J : ℕ) :
    1 - 4 * (J : ℝ) * (1 - ρ) ≤ 2 * ρ ^ (2 * J) - 1 := by
  have h := one_add_mul_sub_le_pow (show -1 ≤ ρ by linarith) (2 * J)
  push_cast at h
  linear_combination 2 * h

private theorem damping_threshold (b J : ℕ) :
    1 - 4 * (J : ℝ) / (2 : ℝ) ^ b ≤ 2 * binaryDamping b ^ (2 * J) - 1 := by
  have h := threshold_linear (binaryDamping_mem b).1 J
  unfold binaryDamping at h ⊢
  linear_combination h

namespace Certificate
variable {V : Type*} {I : V → Type*} [∀ v, Fintype (I v)] [∀ v, Nonempty (I v)]

/-- A fixed active-piece budget J fails throughout the entire punctured neighborhood
given by 2 J 5^J (1 − ρ) < 1, uniformly over all causal memories. -/
theorem active_card_of_small_damping {ρ : ℝ} {J : ℕ} (C : Certificate I ρ (17 / 16))
    (hρ : 0 ≤ ρ) (h₁ : ρ ≤ 1) {v : V} (hm : C.Minimum v)
    (small : 2 * (J : ℝ) * 5 ^ J * (1 - ρ) < 1) : J + 1 ≤ Fintype.card (C.Active v) := by
  apply C.active_card_of_separation hρ h₁ hm
  intro k hk hJ
  have order := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
    (show 0 < (5 : ℝ) ^ k by positivity)
    (show (5 : ℝ) ^ k ≤ 5 ^ J from pow_le_pow_right₀ (by norm_num) hJ)
  have strict : 4 * (J : ℝ) * (1 - ρ) < 2 / 5 ^ J := by
    apply (lt_div_iff₀ (by positivity)).mpr
    linear_combination 2 * small
  exact (show ((generator : ℂ) ^ k).re < 1 - 4 * (J : ℝ) * (1 - ρ) by
    linarith [gaussian_separation hk]).trans_le (threshold_linear hρ J)

/-- A numerical necessity for the actual local number of active pieces at any minimum. -/
theorem active_count_necessary {ρ : ℝ} (C : Certificate I ρ (17 / 16))
    (hρ : 0 ≤ ρ) (h₁ : ρ ≤ 1) {v : V} (hm : C.Minimum v) :
    let m := Fintype.card (C.Active v)
    1 ≤ 2 * (m : ℝ) * 5 ^ m * (1 - ρ) := by
  dsimp only
  by_contra! small
  exact Nat.not_succ_le_self _ (C.active_card_of_small_damping hρ h₁ hm small)

/-- An integer-only exclusion of local budget J for every finite causal memory size. -/
theorem active_card_of_binary_budget {b J : ℕ} (C : Certificate I (binaryDamping b) (17 / 16))
    {v : V} (hm : C.Minimum v) (budget : 2 * J * 5 ^ J < 2 ^ b) :
    J + 1 ≤ Fintype.card (C.Active v) := by
  apply C.active_card_of_small_damping (binaryDamping_mem b).1 (binaryDamping_mem b).2 hm
  have bound : 2 * (J : ℝ) * 5 ^ J < (2 : ℝ) ^ b := by exact_mod_cast budget
  rw [binaryDamping, sub_sub_cancel, mul_one_div, div_lt_one (by positivity)]
  exact bound

end Certificate

/-- Check D times each numerator against L times its denominator for n future powers. -/
def checkProjections (D L : ℤ) : ℕ → ℤ × ℤ → ℤ → Bool
  | 0, _, _ => true
  | n + 1, p, s =>
    let q := gaussianStep p
    let t := s * 5
    decide (D * q.1 < L * t) && checkProjections D L n q t

private theorem checkProjections_sound (D L : ℤ) (n : ℕ) (j k : ℕ) (hk : 0 < k) (hkn : k ≤ n)
    (check : checkProjections D L n (gaussian j) (5 ^ j) = true) :
    D * (gaussian (j + k)).1 < L * (5 : ℤ) ^ (j + k) := by
  induction n generalizing j k with
  | zero => omega
  | succ n ih =>
    change (decide (D * (gaussian (j + 1)).1 < L * (5 ^ j * 5)) &&
      checkProjections D L n (gaussian (j + 1)) (5 ^ j * 5)) = true at check
    rw [Bool.and_eq_true, decide_eq_true_eq, ← pow_succ] at check
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    cases k with
    | zero => exact check.1
    | succ k =>
      have h := ih (j + 1) (k + 1) (by omega) (by omega) check.2
      rwa [show j + 1 + (k + 1) = j + (k + 1).succ by omega] at h

/-- The sharp local lower bound can be replayed using only integer projections
and the linear Bernoulli lower bound on the threshold. -/
theorem Certificate.active_card_of_projection_check {V : Type*} {I : V → Type*}
    [∀ v, Fintype (I v)] [∀ v, Nonempty (I v)] {b J : ℕ}
    (C : Certificate I (binaryDamping b) (17 / 16)) {v : V} (hm : C.Minimum v)
    (check : checkProjections (2 ^ b) (2 ^ b - 4 * J) J (1, 0) 1 = true) :
    J + 1 ≤ Fintype.card (C.Active v) := by
  apply C.active_card_of_separation (binaryDamping_mem b).1 (binaryDamping_mem b).2 hm
  intro k hk hJ
  have h := checkProjections_sound ((2 : ℤ) ^ b) (2 ^ b - 4 * (J : ℤ)) J 0 k hk hJ (by simpa [gaussian] using check)
  simp only [Nat.zero_add] at h
  have hr : (2 : ℝ) ^ b * (gaussian k).1 < ((2 : ℝ) ^ b - 4 * (J : ℝ)) * 5 ^ k := by
    exact_mod_cast h
  rw [(gaussian_coordinates k).1]
  apply lt_of_lt_of_le _ (damping_threshold b J)
  rw [lt_sub_iff_add_lt]
  field_simp
  linarith

theorem Certificate.active_card_at_sixteen_bits {V : Type*} {I : V → Type*}
    [∀ v, Fintype (I v)] [∀ v, Nonempty (I v)]
    (C : Certificate I (binaryDamping 16) (17 / 16)) {v : V} (hm : C.Minimum v) :
    61 ≤ Fintype.card (C.Active v) :=
  C.active_card_of_projection_check (J := 60) hm (by decide)

set_option maxRecDepth 2048 in
theorem Certificate.active_card_at_twenty_four_bits {V : Type*} {I : V → Type*}
    [∀ v, Fintype (I v)] [∀ v, Nonempty (I v)]
    (C : Certificate I (binaryDamping 24) (17 / 16)) {v : V} (hm : C.Minimum v) :
    393 ≤ Fintype.card (C.Active v) :=
  C.active_card_of_projection_check (J := 392) hm (by decide)

set_option maxRecDepth 8192 in
theorem Certificate.active_card_at_thirty_two_bits {V : Type*} {I : V → Type*}
    [∀ v, Fintype (I v)] [∀ v, Nonempty (I v)]
    (C : Certificate I (binaryDamping 32) (17 / 16)) {v : V} (hm : C.Minimum v) :
    2690 ≤ Fintype.card (C.Active v) :=
  C.active_card_of_projection_check (J := 2689) hm (by decide)

end Max.AttenuatedQuadraticTangent

/-- info: 'Max.AttenuatedQuadraticTangent.gaussian_separation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedQuadraticTangent.gaussian_separation

/-- info: 'Max.AttenuatedQuadraticTangent.Certificate.active_card_of_small_damping' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedQuadraticTangent.Certificate.active_card_of_small_damping

/-- info: 'Max.AttenuatedQuadraticTangent.Certificate.active_count_necessary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedQuadraticTangent.Certificate.active_count_necessary

/-- info: 'Max.AttenuatedQuadraticTangent.Certificate.active_card_of_binary_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedQuadraticTangent.Certificate.active_card_of_binary_budget

/-- info: 'Max.AttenuatedQuadraticTangent.Certificate.active_card_of_projection_check' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedQuadraticTangent.Certificate.active_card_of_projection_check

/-- info: 'Max.AttenuatedQuadraticTangent.Certificate.active_card_at_sixteen_bits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedQuadraticTangent.Certificate.active_card_at_sixteen_bits

/-- info: 'Max.AttenuatedQuadraticTangent.Certificate.active_card_at_twenty_four_bits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedQuadraticTangent.Certificate.active_card_at_twenty_four_bits

/-- info: 'Max.AttenuatedQuadraticTangent.Certificate.active_card_at_thirty_two_bits' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AttenuatedQuadraticTangent.Certificate.active_card_at_thirty_two_bits
