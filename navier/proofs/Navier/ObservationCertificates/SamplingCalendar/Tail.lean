import Navier.ObservationCertificates.SamplingCalendar
import Mathlib.Data.Real.Basic

/-! # Truncating old observations

The completed variance stays in the boundary. Truncation discards only old contributions to
past/future cross covariance. Finite covariance memory makes this exact; a geometric covariance
envelope instead yields an error in variance units with explicit dependence on both calendars.
-/

namespace Navier.ObservationCertificates.SamplingCalendar

/-- Keep observations of age strictly less than the cutoff. -/
def recent (cutoff : ℕ) : Calendar ℝ → Calendar ℝ
  | [] => []
  | (a, w) :: p => if a < cutoff then (a, w) :: recent cutoff p else recent cutoff p

/-- The total absolute weight discarded at the cursor. -/
def oldMass (cutoff : ℕ) : Calendar ℝ → ℝ
  | [] => 0
  | (a, w) :: p => if a < cutoff then oldMass cutoff p else |w| + oldMass cutoff p

/-- The sum of absolute weights discounted by their dates in the given calendar. -/
def discountedMass (ρ : ℝ) : Calendar ℝ → ℝ
  | [] => 0
  | (a, w) :: p => |w| * ρ ^ a + discountedMass ρ p

/-- Reuse the exact completed variance and update future cross terms from recent observations. -/
noncomputable def truncatedContinuation (γ : ℕ → ℝ) (cutoff : ℕ) (p u : Calendar ℝ) : ℝ :=
  quadratic γ p + 2 * weightedSum (dates u) (signature γ (recent cutoff p)) + quadratic γ (dates u)

private theorem signature_cons (γ : ℕ → ℝ) (p : Calendar ℝ) (a : ℕ) (w : ℝ) (k : ℕ) :
    signature γ ((a, w) :: p) k = w * γ (a + k) + signature γ p k := rfl

/-- A certified finite covariance support permits an exact bounded-age boundary. -/
theorem finite_memory_exact {γ : ℕ → ℝ} {cutoff : ℕ} (vanish : ∀ n, cutoff ≤ n → γ n = 0)
    (p u : Calendar ℝ) : quadratic γ (extend p u) = truncatedContinuation γ cutoff p u := by
  have hs (k : ℕ) : signature γ p k = signature γ (recent cutoff p) k := by
    induction p with
    | nil => rfl
    | cons e p ih =>
      obtain ⟨a, w⟩ := e
      by_cases h : a < cutoff
      · simp only [recent, if_pos h, signature_cons, ih]
      · simp only [recent, if_neg h, signature_cons, vanish (a + k) (by omega), mul_zero,
          zero_add, ih]
  rw [quadratic_extend, truncatedContinuation, funext hs]

private theorem signature_error {γ : ℕ → ℝ} {C ρ : ℝ} (hC : 0 ≤ C)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (decay : ∀ n, |γ n| ≤ C * ρ ^ n)
    (cutoff : ℕ) (p : Calendar ℝ) (k : ℕ) :
    |signature γ p k - signature γ (recent cutoff p) k| ≤ oldMass cutoff p * (C * ρ ^ (cutoff + k)) := by
  induction p with
  | nil => simp [signature, recent, weightedSum, oldMass]
  | cons e p ih =>
    obtain ⟨a, w⟩ := e
    by_cases h : a < cutoff
    · simpa only [recent, if_pos h, signature_cons, oldMass, add_sub_add_left_eq_sub] using ih
    · have hg : |γ (a + k)| ≤ C * ρ ^ (cutoff + k) := (decay _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ hρ' (by omega)) hC)
      rw [recent, if_neg h, oldMass, if_neg h, signature_cons, add_sub_assoc, add_mul]
      exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; gcongr) ih)

private theorem weighted_error {f h : ℕ → ℝ} {B ρ : ℝ}
    (bound : ∀ k, |f k - h k| ≤ B * ρ ^ k) (p : Calendar ℝ) :
    |weightedSum p f - weightedSum p h| ≤ B * discountedMass ρ p := by
  induction p with
  | nil => simp [weightedSum, discountedMass]
  | cons e p ih =>
    obtain ⟨a, w⟩ := e
    rw [weightedSum, weightedSum, discountedMass, show w * f a + weightedSum p f -
        (w * h a + weightedSum p h) = w * (f a - h a) + (weightedSum p f - weightedSum p h) by ring]
    calc
      _ ≤ |w * (f a - h a)| + |weightedSum p f - weightedSum p h| := abs_add_le _ _
      _ ≤ |w| * (B * ρ ^ a) + B * discountedMass ρ p := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (bound a) (abs_nonneg w)) ih
      _ = _ := by ring

/-- A geometric covariance envelope controls the error of every finite weighted continuation:
the cutoff contributes a power of ρ, and each future delay discounts its absolute weight. -/
theorem geometric_truncation_bound {γ : ℕ → ℝ} {C ρ : ℝ} (hC : 0 ≤ C)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (decay : ∀ n, |γ n| ≤ C * ρ ^ n)
    (cutoff : ℕ) (p u : Calendar ℝ) :
    |quadratic γ (extend p u) - truncatedContinuation γ cutoff p u| ≤
      2 * (oldMass cutoff p * C * ρ ^ cutoff) * discountedMass ρ (dates u) := by
  let B := oldMass cutoff p * C * ρ ^ cutoff
  have hb (k : ℕ) : |signature γ p k - signature γ (recent cutoff p) k| ≤ B * ρ ^ k := by
    simpa only [B, pow_add, mul_assoc] using signature_error hC hρ hρ' decay cutoff p k
  rw [quadratic_extend, truncatedContinuation]
  have hd : quadratic γ p + 2 * weightedSum (dates u) (signature γ p) + quadratic γ (dates u) -
      (quadratic γ p + 2 * weightedSum (dates u) (signature γ (recent cutoff p)) +
        quadratic γ (dates u)) =
      2 * (weightedSum (dates u) (signature γ p) -
        weightedSum (dates u) (signature γ (recent cutoff p))) := by ring
  rw [hd, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (weighted_error hb (dates u)) (by norm_num)

end Navier.ObservationCertificates.SamplingCalendar

/-- info: 'Navier.ObservationCertificates.SamplingCalendar.finite_memory_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SamplingCalendar.finite_memory_exact

/-- info: 'Navier.ObservationCertificates.SamplingCalendar.geometric_truncation_bound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SamplingCalendar.geometric_truncation_bound
