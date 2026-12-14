import Mathlib.Data.Set.Card
import Max.Hypotheses.Electrostatics.HarmonicJetAngles

/-! # A rectangular grid of nonzero critical points

Adjacency makes the amplitude equation linear after cancelling a nonzero
power of the shared coordinate. Its sign need not be positive.
-/

namespace Max.Hypotheses.Electrostatics.HarmonicJet

set_option autoImplicit false
noncomputable section

open Complex

abbrev Label (p q : ℕ) := Fin (p - 1) × Fin (q - 1)

def coeff₁ (p : ℕ) (j : Fin (p - 1)) : ℝ :=
  p * (-1) ^ j.val / Real.sin (left j) ^ (p - 1)

def coeff₂ (q : ℕ) (k : Fin (q - 1)) : ℝ :=
  q * (-1) ^ k.val / Real.cos (right k) ^ (q - 1)

def height (p q : ℕ) (i : Label p q) : ℝ :=
  if p + 1 = q then coeff₁ p i.1 / coeff₂ q i.2 else coeff₂ q i.2 / coeff₁ p i.1

def ray (p q : ℕ) (i : Label p q) (y : ℝ) : V := ![a i.1 * y, y, b i.2 * y]

def root (p q : ℕ) (i : Label p q) : V := ray p q i (height p q i)

def amplitude (p q : ℕ) (i : Label p q) : ℝ := coeff₁ p i.1 * height p q i ^ (p - 1)

variable {p q : ℕ}

theorem coeff₁_ne (hp : 2 ≤ p) (j : Fin (p - 1)) : coeff₁ p j ≠ 0 :=
  div_ne_zero (mul_ne_zero (by exact_mod_cast (show p ≠ 0 by omega))
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) (pow_ne_zero _ (sin_left_pos j).ne')

theorem coeff₂_ne (hq : 2 ≤ q) (k : Fin (q - 1)) : coeff₂ q k ≠ 0 :=
  div_ne_zero (mul_ne_zero (by exact_mod_cast (show q ≠ 0 by omega))
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) (pow_ne_zero _ (cos_right_ne_zero k))

theorem height_ne (hp : 2 ≤ p) (hq : 2 ≤ q) (i : Label p q) : height p q i ≠ 0 := by
  unfold height
  split
  · exact div_ne_zero (coeff₁_ne hp _) (coeff₂_ne hq _)
  · exact div_ne_zero (coeff₂_ne hq _) (coeff₁_ne hp _)

theorem amplitude_ne (hp : 2 ≤ p) (hq : 2 ≤ q) (i : Label p q) : amplitude p q i ≠ 0 :=
  mul_ne_zero (coeff₁_ne hp _) (pow_ne_zero _ (height_ne hp hq i))

theorem first_ray₁ (p q : ℕ) (i : Label p q) (y : ℝ) :
    first p (plane 0 1 (ray p q i y)) = I * ((coeff₁ p i.1 * y ^ (p - 1) : ℝ) : ℂ) := by
  rw [first, plane_apply]
  change _ * (((a i.1 * y : ℝ) : ℂ) + I * y) ^ (p - 1) = _
  rw [left_ray, mul_pow, mul_assoc, ← mul_assoc α, left_phase, coeff₁]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_neg, Complex.ofReal_one, div_pow]
  ring

theorem first_ray₂ (p q : ℕ) (i : Label p q) (y : ℝ) :
    first q (plane 1 2 (ray p q i y)) = ((coeff₂ q i.2 * y ^ (q - 1) : ℝ) : ℂ) := by
  rw [first, plane_apply]
  change _ * ((y : ℂ) + I * ((b i.2 * y : ℝ) : ℂ)) ^ (q - 1) = _
  rw [right_ray, mul_pow, mul_assoc, ← mul_assoc α, right_phase, coeff₂]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_neg, Complex.ofReal_one, div_pow]
  ring

private theorem solve {A B y : ℝ} (hB : B ≠ 0) (hy : y ≠ 0) (n : ℕ) :
    A * y ^ n = B * y ^ (n + 1) ↔ y = A / B := by
  rw [eq_div_iff hB, pow_succ, ← mul_assoc, mul_right_comm B, mul_left_inj' (pow_ne_zero n hy),
    mul_comm B, eq_comm]

theorem balance_iff (hp : 2 ≤ p) (hq : 2 ≤ q) (hadj : p + 1 = q ∨ q + 1 = p)
    (i : Label p q) {y : ℝ} (hy : y ≠ 0) :
    coeff₁ p i.1 * y ^ (p - 1) = coeff₂ q i.2 * y ^ (q - 1) ↔ y = height p q i := by
  unfold height
  split
  · have e : y ^ (q - 1) = y ^ (p - 1 + 1) := congrArg (y ^ ·) (by omega)
    rw [e]
    exact solve (coeff₂_ne hq _) hy _
  · have e : y ^ (p - 1) = y ^ (q - 1 + 1) := congrArg (y ^ ·) (by omega)
    rw [e, eq_comm]
    exact solve (coeff₁_ne hp _) hy _

theorem grad_ray_iff (hp : 2 ≤ p) (hq : 2 ≤ q) (hadj : p + 1 = q ∨ q + 1 = p)
    (i : Label p q) {y : ℝ} (hy : y ≠ 0) : grad p q (ray p q i y) = 0 ↔ y = height p q i := by
  rw [← balance_iff hp hq hadj i hy]
  constructor
  · intro h
    have e := congrFun h 1
    symm
    simpa [grad, first_ray₁, first_ray₂, -Complex.ofReal_mul, -Complex.ofReal_pow, sub_eq_zero] using e
  · intro h
    exact grad_eq_zero (first_ray₁ p q i y) (by rw [first_ray₂, h])

theorem first_root₁ (p q : ℕ) (i : Label p q) :
    first p (plane 0 1 (root p q i)) = I * amplitude p q i := first_ray₁ _ _ _ _

theorem first_root₂ (hp : 2 ≤ p) (hq : 2 ≤ q) (hadj : p + 1 = q ∨ q + 1 = p) (i : Label p q) :
    first q (plane 1 2 (root p q i)) = amplitude p q i := by
  rw [root, first_ray₂, amplitude, (balance_iff hp hq hadj i (height_ne hp hq i)).mpr rfl]

theorem root_spec (hp : 2 ≤ p) (hq : 2 ≤ q) (hadj : p + 1 = q ∨ q + 1 = p) (i : Label p q) :
    root p q i 1 ≠ 0 ∧ grad p q (root p q i) = 0 ∧ (hessian p q (root p q i)).det ≠ 0 := by
  have h₁ := first_root₁ p q i
  have h₂ := first_root₂ hp hq hadj i
  exact ⟨height_ne hp hq i, grad_eq_zero h₁ h₂,
    det_hessian_ne_zero hp hq (by omega) h₁ h₂ (amplitude_ne hp hq i) (height_ne hp hq i)⟩

theorem root_injective (hp : 2 ≤ p) (hq : 2 ≤ q) (_hadj : p + 1 = q ∨ q + 1 = p) :
    Function.Injective (root p q) := by
  intro i j h
  have hy : height p q i = height p q j := congrFun h 1
  have hx : a i.1 * height p q i = a j.1 * height p q j := congrFun h 0
  have hz : b i.2 * height p q i = b j.2 * height p q j := congrFun h 2
  rw [hy] at hx hz
  exact Prod.ext (a_injective (mul_right_cancel₀ (height_ne hp hq j) hx))
    (b_injective (mul_right_cancel₀ (height_ne hp hq j) hz))

theorem card_range_root (hp : 2 ≤ p) (hq : 2 ≤ q) (hadj : p + 1 = q ∨ q + 1 = p) :
    (Set.range (root p q)).ncard = (p - 1) * (q - 1) := by
  rw [Set.ncard_range_of_injective (root_injective hp hq hadj)]
  simp [Label, Nat.card_eq_fintype_card]

end
end Max.Hypotheses.Electrostatics.HarmonicJet
