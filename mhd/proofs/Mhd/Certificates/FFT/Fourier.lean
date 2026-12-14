import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-! Positive-sign discrete Fourier sums and the two radix-two identities. -/

namespace Mhd.Certificates.FFT

noncomputable def wave (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩

noncomputable def phase (k j : ℕ) : ℝ := (j : ℝ) * (2 * Real.pi) / (2 : ℝ)^k

noncomputable def fourier (k : ℕ) (c : ℕ → ℤ) (j : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (2^k), (c i : ℂ) * wave (i * phase k j)

def mass (k : ℕ) (c : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range (2^k), |c i|

theorem norm_wave (θ : ℝ) : ‖wave θ‖ = 1 := by
  rw [wave, Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, Real.cos_sq_add_sin_sq,
    Real.sqrt_one]

private theorem wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  apply Complex.ext <;> simp [wave, Real.cos_add, Real.sin_add, add_comm]

private theorem sum_pairs {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ i ∈ Finset.range (2*n), f i =
      (∑ i ∈ Finset.range n, f (2*i)) + ∑ i ∈ Finset.range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc _ (f (2*n)), add_add_add_comm]

theorem mass_succ (k : ℕ) (c : ℕ → ℤ) :
    mass (k+1) c = mass k (fun i => c (2*i)) + mass k (fun i => c (2*i+1)) := by
  unfold mass
  rw [pow_succ', sum_pairs]

theorem fourier_le (k : ℕ) (c : ℕ → ℤ) (j : ℕ) : ‖fourier k c j‖ ≤ (mass k c : ℝ) := by
  unfold fourier mass
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_intCast, norm_wave, mul_one, Int.cast_sum, Int.cast_abs,
    le_refl]

theorem fourier_zero (c : ℕ → ℤ) : fourier 0 c 0 = (c 0 : ℂ) := by
  simp [fourier, wave, show (⟨1, 0⟩ : ℂ) = 1 from rfl]

private theorem phase_double (k j : ℕ) : 2 * phase (k+1) j = phase k j := by
  unfold phase
  rw [pow_succ', ← mul_div_assoc, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]

private theorem phase_period (k j : ℕ) : phase k (j + 2^k) = phase k j + 2 * Real.pi := by
  unfold phase
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, add_mul, add_div,
    mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero)]

private theorem fourier_period (k : ℕ) (c : ℕ → ℤ) (j : ℕ) :
    fourier k c (j + 2^k) = fourier k c j := by
  simp only [fourier, phase_period, mul_add, wave, Real.cos_add_nat_mul_two_pi,
    Real.sin_add_nat_mul_two_pi]

theorem fourier_add (k : ℕ) (c : ℕ → ℤ) (j : ℕ) :
    fourier (k+1) c j = fourier k (fun i => c (2*i)) j +
      wave (phase (k+1) j) * fourier k (fun i => c (2*i+1)) j := by
  unfold fourier
  rw [pow_succ', sum_pairs, Finset.mul_sum]
  have even (i : ℕ) : ((2*i : ℕ) : ℝ) * phase (k+1) j = i * phase k j := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ), mul_assoc, phase_double]
  simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, even, wave_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem fourier_sub (k : ℕ) (c : ℕ → ℤ) (j : ℕ) :
    fourier (k+1) c (j + 2^k) = fourier k (fun i => c (2*i)) j -
      wave (phase (k+1) j) * fourier k (fun i => c (2*i+1)) j := by
  have shift : phase (k+1) (j + 2^k) = phase (k+1) j + Real.pi := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
    rw [mul_add, phase_double, phase_double, phase_period]
  rw [fourier_add, fourier_period, fourier_period, shift, sub_eq_add_neg, ← neg_mul]
  simp only [wave, Real.cos_add_pi, Real.sin_add_pi]
  rfl

end Mhd.Certificates.FFT
