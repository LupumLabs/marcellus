import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakSpectators

/-! # Controlling the farther endpoint of a dominant pair

The inverse-cube mass gap and the absolute charge gap are separate
hypotheses. Together they compare distances and bound the price of
moving the farther mass to the nearer radius.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakRadius

open Electrostatics Challenge.Record RayShiftWeakBalance RayShiftWeakSpectators
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {i j : Fin n} {δ : ℝ}

theorem weight (tiny : RayShiftWeakBalance.Small δ q i j) :
    |q j| ≤ (1+δ) * |q i| := by
  have h := tiny i
  rw [rest,if_pos rfl] at h
  have h' := abs_sub (q i + q j) (q i)
  rw [add_sub_cancel_left] at h'
  linarith only [h,h']

theorem close (pair : Pair δ p q x i j) :
    (1-δ) * load p q x i < load p q x j := by
  simpa only [mass,load,dist_eq_norm] using pair.left.close

theorem twice (hd : δ ≤ 1/2) (pair : Pair δ p q x i j)
    (tiny : RayShiftWeakBalance.Small δ q i j) (off : ∀ k, x ≠ p k) :
    dist x (p j) ≤ 2 * dist x (p i) := by
  have rp := dist_pos.mpr (off i)
  have sp := dist_pos.mpr (off j)
  have hi : 0 ≤ load p q x i := by unfold load; positivity
  have pos : 0 ≤ (1-δ) * load p q x i := mul_nonneg (by linarith) hi
  have h := close pair
  rw [show load p q x j = |q j| / dist x (p j)^3 from rfl,lt_div_iff₀ (pow_pos sp 3)] at h
  by_contra! bad
  have test := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) bad.le 3)
    pos).trans_lt (h.trans_le (weight tiny))
  have e : (1-δ)*load p q x i * (2*dist x (p i))^3 = 8*(1-δ)*|q i| := by
    rw [load]
    field_simp
    ring
  rw [e] at test
  exact test.not_ge (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

theorem difference (pair : Pair δ p q x i j) (tiny : RayShiftWeakBalance.Small δ q i j)
    (off : ∀ k, x ≠ p k) (near : dist x (p i) ≤ dist x (p j)) :
    |q j / dist x (p j)^3 - q j / dist x (p i)^3| ≤ 2*δ * load p q x i := by
  have rp := dist_pos.mpr (off i)
  have high : |q j| / dist x (p i)^3 ≤ (1+δ) * load p q x i := by
    rw [load,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (weight tiny) (by positivity)
  have le : 0 ≤ 1 / dist x (p i)^3 - 1 / dist x (p j)^3 :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ rp.le near 3))
  rw [abs_sub_comm,show q j / dist x (p i)^3 - q j / dist x (p j)^3 =
      q j * (1 / dist x (p i)^3 - 1 / dist x (p j)^3) by ring,abs_mul,
    abs_of_nonneg le,mul_sub,mul_one_div,mul_one_div]
  have lower := close pair
  rw [show load p q x j = |q j| / dist x (p j)^3 from rfl] at lower
  linarith only [high,lower]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakRadius
