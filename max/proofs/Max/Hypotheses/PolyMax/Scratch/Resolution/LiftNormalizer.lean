import Max.Hypotheses.PolyMax.Scratch.Resolution.LiftSigned
import Max.Hypotheses.PolyMax.Scratch.Resolution.LiftProject

/-! # A sign-independent denominator for the determinant

Let E be the sum of squares of the unsigned inverse-cube scalar weights.
Then S² ≤ n E, where S is the unsigned slope. Thus the squared determinant
divided by E³ costs at most n³ times the squared relative determinant.
Every sign choice has exactly the same E. It is positive whenever the
array has at least one nonzero strength and the observation is off-site.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.LiftNormalizer

open Height HeightRadial LiftCleared Electrostatics Conditioned Finset
open LiftInteger (sites charges)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {r : Fin n → ℝ} {x : Space}
  {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ} {s : Sheet.Signs n}

def energy (p : Fin n → Space) (r : Fin n → ℝ) (x : Space) :=
  ∑ i, (|r i| / dist x (p i) ^ 3)^2

def ratio (p : Fin n → Space) (r : Fin n → ℝ) (x : Space) :=
  (fderiv ℝ (field p r) x).det ^ 2 / energy p r x ^ 3

def base (a : Fin n → Fin 3 → ℤ) (q : Fin n → ℤ) (s : Sheet.Signs n) (x : Space) :=
  ratio (sites a) (Sheet.charges (charges q) s) x / value (radius a) x

def projected (a : Fin n → Fin 3 → ℤ) (q : Fin n → ℤ)
    (c : Axis n → ℕ) (s : Sheet.Signs n) (x : Space) :=
  base a q s x * factor c x (Sheet.distance (sites a) s x)

theorem cauchy (p : Fin n → Space) (r : Fin n → ℝ) (x : Space) :
    slope p r x ^ 2 ≤ n * energy p r x := by
  simpa [energy, Conditioned.slope] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ))
    (fun i => |r i| / dist x (p i)^3)

theorem positive (live : ∃ i, r i ≠ 0) (off : ∀ i, x ≠ p i) : 0 < energy p r x := by
  have h := (sq_pos_of_pos (slope_pos live off)).trans_le (cauchy p r x)
  exact pos_of_mul_pos_right h (by positivity)

theorem compare (live : ∃ i, r i ≠ 0) (off : ∀ i, x ≠ p i) :
    |ratio p r x| ≤ (n:ℝ)^3 * |LiftProject.relative p r x|^2 := by
  have S := slope_pos live off
  have E := positive live off
  have h := pow_le_pow_left₀ (sq_nonneg _) (cauchy p r x) 3
  rw [mul_pow] at h
  rw [ratio, abs_of_nonneg (by positivity), sq_abs, LiftProject.relative]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (fderiv ℝ (field p r) x).det)]

theorem active (live : ∃ i, q i ≠ 0) (s : Sheet.Signs n) :
    ∃ i, Sheet.charges (charges q) s i ≠ 0 := by
  obtain ⟨i, hi⟩ := live
  exact ⟨i, mul_ne_zero (Sheet.polarity_ne _) (Int.cast_ne_zero.mpr hi)⟩

theorem radius_one (a : Fin n → Fin 3 → ℤ) (x : Space) : 1 ≤ value (radius a) x := by
  simp only [HeightRadial.radius, value_add, value_one, value_sum, value_pow, value_X, distance]
  exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))

theorem moment_eq (q : Fin n → ℤ) (s : Sheet.Signs n) (off : ∀ i, x ≠ sites a i) :
    value (moment a q) x = value (W a) x * energy (sites a) (Sheet.charges (charges q) s) x := by
  rw [moment, value_sum, energy, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (off i))
  have pol : Sheet.polarity (s i) ^ 2 = 1 := by cases s i <;> norm_num [Sheet.polarity]
  rw [value_mul, value_pow, value_C, LiftSigned.split a i, Sheet.charges, charges,
    dist_eq_norm, div_pow, sq_abs, mul_pow, pol]
  field_simp

theorem denominator_pos (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ sites a i)
    (i : Option (Fin 3)) : 0 < value (bottom a q i) x := by
  have W := LiftSigned.positive off
  have A := zero_lt_one.trans_le (radius_one a x)
  cases i with
  | none =>
    let s : Sheet.Signs n := fun _ => true
    have E' := positive (active live s) off
    rw [LiftCleared.bottom, Option.elim_none, denominator, value_mul, value_mul,
      value_pow, value_pow,
      moment_eq q s off]
    positivity
  | some => exact W

theorem base_ne (live : ∃ i, q i ≠ 0)
    (reg : Nondegenerate (sites a) (Sheet.charges (charges q) s) x) :
    base a q s x ≠ 0 :=
  div_ne_zero (div_ne_zero (pow_ne_zero _ ((det_ne_iff_bijective _).mpr reg.2))
    (pow_ne_zero _ (positive (active live s) reg.1.1).ne'))
    (zero_lt_one.trans_le (radius_one a x)).ne'

theorem observable (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ sites a i)
    (c : Axis n → ℕ) (s : Sheet.Signs n) :
    top a q c none x (Sheet.distance (sites a) s x) =
      value (bottom a q none) x * projected a q c s x := by
  have E := positive (active live s) off
  have A := zero_lt_one.trans_le (radius_one a x)
  rw [top, Option.elim_none, LiftSigned.determinant q s off,
    LiftCleared.bottom, Option.elim_none,
    denominator, value_mul, value_mul, value_pow, value_pow, moment_eq q s off, projected,
    base, ratio]
  field_simp

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.LiftNormalizer
