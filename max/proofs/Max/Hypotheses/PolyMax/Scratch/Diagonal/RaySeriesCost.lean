import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesGrowth

/-! # Tail cost after cancellation

The normalizing moment is selected before any differentiation.
A further 1024 terms per source absorb the entire loss in the signed
recurrence, both for the value and for all normalized directional rates.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesCost

open Conditioned.InvCube RaySeriesGrowth
set_option autoImplicit false
noncomputable section

def depth (n d : ℕ) := 128*(8*n+d+20)

theorem rate (n d : ℕ) : (127/128:ℝ)^(depth n d+1) ≤ 1/2^(8*n+d+20) := by
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 127/128) (by norm_num)
    (show depth n d ≤ depth n d+1 by omega)).trans ?_
  rw [depth,pow_mul,← one_pow (8*n+d+20),← div_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem constant (n d : ℕ) :
    2 * 256^n * ((127/128:ℝ)^(depth n d+1) * 4096) ≤ 1/2^(d+7) := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (rate n d) (by norm_num : (0:ℝ) ≤ 4096)) (by positivity : (0:ℝ) ≤ 2*256^n)).trans ?_
  rw [pow_add,pow_add,pow_mul,show (256:ℝ) = 2^8 by norm_num,pow_add]
  field_simp
  norm_num

theorem bound {z : ℝ} {f : ℕ → ℝ} {n d : ℕ} {A : ℝ} (pos : 0 ≤ A)
    (h : HasSum (fun j => coeff (j+depth n d+1) * f (j+depth n d)) z)
    (le : ∀ k, |f k| ≤ envelope n k 1 * A) : |z| ≤ 1/2^(d+7) * A := by
  let N := depth n d
  have t := tail (N+1) (by norm_num : (0:ℝ) ≤ 63/64) (by norm_num)
  have pay := tail_bound (N+1) (by norm_num : (0:ℝ) ≤ 63/64)
    (by norm_num : (0:ℝ) ≤ 255/256) (by norm_num)
    (by norm_num : (0:ℝ) ≤ 127/128) (by norm_num) (by norm_num)
  have eq : value (255/256) = 4096 := by
    have s : Real.sqrt (1-255/256) = 1/16 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [value,s]
    norm_num
  rw [eq] at pay
  rw [← Real.norm_eq_abs]
  refine (h.norm_le_of_bounded ((t.mul_left (2*256^n)).mul_right A) ?_).trans
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans pay) (by positivity)).trans (constant n d)) pos)
  intro j
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (coeff_pos _)]
  refine (mul_le_mul_of_nonneg_left (le (j+depth n d)) (coeff_pos _).le).trans ?_
  unfold envelope
  rw [← Nat.add_assoc,pow_succ]
  dsimp only [N]
  linarith only [show 0 ≤ coeff (j+depth n d+1) * 256^n * (63/64)^(j+depth n d) * A from
    mul_nonneg (mul_nonneg (mul_nonneg (coeff_pos _).le (by positivity))
      (by positivity)) pos]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesCost
