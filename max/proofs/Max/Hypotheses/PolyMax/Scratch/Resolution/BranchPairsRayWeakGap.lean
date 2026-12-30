import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakRead

/-! # Uniform separation of the near and opposite kernel coefficients

In the sign-separated layout the same coordinate supplies the first
unshifted moment and the shift-independent anchor. A fixed height
window covers every fitted cone at the reference. Its extra slack
allows arbitrary small motions of sites, charges and observations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakGap

open BranchPairsMoments BranchPairsData BranchCircleInverse BranchPairsRayWeak
open BranchPairsRayWeakClasses BranchPairsRayWeakRead
open Set

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {A r H : ℝ}

theorem gap (lo : 1 ≤ A) (hi : A ≤ 303/100) (rp : 0 ≤ r) (rs : r ≤ 1)
    (near : 2*r ≤ A^2) : 1/64 < kernel A r 0 - kernel A r 2 := by
  have ap : 0 < A := zero_lt_one.trans_le lo
  have l : kernel A r 0 * A^3 = 1 - r/A^2 := by
    rw [kernel,zero_add,div_mul_cancel₀ _ (by positivity)]
  have u : kernel A r 2 * A^3 ≤ (A/(2+A))^3 := by
    rw [kernel,div_mul_eq_mul_div,div_pow]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))) (by positivity)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ A^3 by positivity)
  rw [sub_mul,l]
  rcases le_total A 2 with sm|lg
  · have b : r/A^2 ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have c : (A/(2+A))^3 ≤ (1/2:ℝ)^3 := pow_le_pow_left₀ (by positivity)
      ((div_le_iff₀ (by positivity)).mpr (by linarith)) _
    linarith only [b,u.trans c,pow_le_pow_left₀ ap.le sm 3]
  have b : r/A^2 ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have c : (A/(2+A))^3 ≤ (5/8:ℝ)^3 := pow_le_pow_left₀ (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by linarith)) _
  linarith only [b,u.trans c,pow_le_pow_left₀ ap.le hi 3]

def band := Icc (49/100:ℝ) (101/100)

def Above (z : Joint (N m)) (i : Fin (N m)) (H : ℝ) (k : Fin 3) :=
  BranchPairsRayWeakClasses.scale z < 2^8 * |row z i H 0 k| ∧
    BranchPairsRayWeakClasses.scale z < 2^8 * |anchor z i H k|

theorem detect (mp : 0 < m) (i : Idx m) (k : Fin 2) (hh : H ∈ band) :
    Above (ref m) (label i k) H (coord i) := by
  obtain ⟨lo,hi⟩ := hh
  unfold Above
  rw [plain,shifted]
  constructor
  · exact amount mp i k (gap (by linarith) (by linarith) zero_le_one le_rfl
      (by nlinarith [show (147:ℝ)/100 ≤ 3*H by linarith]))
  exact amount mp i k (gap (by linarith) (by linarith) le_rfl zero_le_one
    (by rw [mul_zero]; exact sq_nonneg _))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakGap
