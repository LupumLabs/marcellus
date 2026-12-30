import Max.Hypotheses.PolyMax.Annulus.Equations

/-! # Levels and sign walls for complex Coulomb radii -/

namespace Max.Hypotheses.PolyMax.Annulus.Survival

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {X : ℝ} {r : Fin n → ℂ}

/-- Base X logarithm of the squared modulus of a radius. -/
def level (X : ℝ) (r : Fin n → ℂ) (i : Fin n) : ℝ :=
  Real.log (‖r i‖^2) / Real.log X

theorem level_le_iff (hx : 2 ≤ X) (nz : ∀ i, r i ≠ 0) (i j : Fin n) (d : ℕ) :
    level X r i ≤ level X r j + d ↔ ‖r i‖^2 ≤ X^d * ‖r j‖^2 := by
  have px : 0 < X := by linarith
  have hL := Real.log_pos (show 1 < X by linarith)
  have pi := pow_pos (norm_pos_iff.mpr (nz i)) 2
  have pj := pow_pos (norm_pos_iff.mpr (nz j)) 2
  rw [level, level, ← Real.log_le_log_iff pi (mul_pos (pow_pos px d) pj),
    Real.log_mul (pow_pos px d).ne' pj.ne', Real.log_pow X d,
    div_le_iff₀ hL, add_mul, div_mul_cancel₀ _ hL.ne', add_comm]

theorem one_le_gap (hx : 2 ≤ X) (nz : ∀ i, r i ≠ 0) (i j : Fin n) :
    1 ≤ level X r j - level X r i ↔ X * ‖r i‖^2 ≤ ‖r j‖^2 := by
  have px : 0 < X := by linarith
  have hL := Real.log_pos (show 1 < X by linarith)
  have pi := pow_pos (norm_pos_iff.mpr (nz i)) 2
  have pj := pow_pos (norm_pos_iff.mpr (nz j)) 2
  rw [level, level, ← Real.log_le_log_iff (mul_pos px pi) pj,
    Real.log_mul px.ne' pi.ne', le_sub_iff_add_le, le_div_iff₀ hL, add_mul,
    div_mul_cancel₀ _ hL.ne', one_mul]

/-- A pair with close squares cannot meet the imaginary-axis sign
wall while the comparison radius is at most eight levels higher. -/
theorem wall (hx : 2 ≤ X) (nz : ∀ i, r i ≠ 0) (i j s : Fin n)
    (close : X^10 * ‖(r i)^2 - (r j)^2‖ ≤ ‖r s‖^2)
    (near : level X r s - level X r j ≤ 8) :
    (r i / r j).re ≠ 0 := by
  have px : 1 < X := by linarith
  have pj := pow_pos (norm_pos_iff.mpr (nz j)) 2
  have upper := (level_le_iff hx nz s j 8).mp (by push_cast; linarith only [near])
  have diff : ‖(r i)^2 - (r j)^2‖ < ‖r j‖^2 :=
    lt_of_mul_lt_mul_left ((close.trans upper).trans_lt
      (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ px (by decide : 8 < 10)) pj))
      (pow_pos (by linarith : 0 < X) _).le
  have small : ‖1 - (r i / r j)^2‖ < 1 := by
    have e : 1 - (r i / r j)^2 = ((r j)^2 - (r i)^2) / (r j)^2 := by
      rw [div_pow, sub_div, div_self (pow_ne_zero 2 (nz j))]
    rw [e, norm_div, norm_pow, norm_sub_rev]
    exact (div_lt_one pj).mpr diff
  intro eq
  have e := (Complex.re_le_norm _).trans_lt small
  rw [Complex.sub_re, Complex.one_re, sq, Complex.mul_re, eq] at e
  nlinarith [sq_nonneg (r i / r j).im]

/-- Fixed five-coordinate site vectors represent the squared radii
by a common linear functional at each solution. -/
theorem coordinates (p : Fin n → Space) :
    ∃ v : Fin n → Fin 5 → ℂ, ∀ (a : Fin n → ℂ) (z : Lift.Point n), Lift.system p a z = 0 →
      ∃ c : Fin 5 → ℂ, ∀ i, (Lift.radii z i)^2 = ∑ l, c l * v i l := by
  let w (i : Fin n) (j : Fin 3) := (p i j : ℂ)
  refine ⟨fun i => ![1, w i 0, w i 1, w i 2, ∑ j, w i j ^ 2], fun a z hz => ?_⟩
  let x := z ∘ Sum.inl
  refine ⟨![∑ j : Fin 3, x j ^ 2, -2*x 0, -2*x 1, -2*x 2, 1], fun i => ?_⟩
  rw [Lift.squares hz i]
  simp [quad, Fin.sum_univ_succ, x, w]
  ring

end
end Max.Hypotheses.PolyMax.Annulus.Survival
