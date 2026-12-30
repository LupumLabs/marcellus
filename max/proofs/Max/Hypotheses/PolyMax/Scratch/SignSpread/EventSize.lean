import Max.Hypotheses.PolyMax.Scratch.SignSpread.EventModel

/-! # What a positive score certifies

Use a componentwise box in the three force entries and the determinant.
A positive score lies inside this box. A box with a quarter of the
width suffices for strict positivity.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.EventSize

open Finset EventModel

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x : Space}
  {w : Fin n → ℝ} {δ : ℝ}

def Small (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space)
    (w : Fin n → ℝ) (δ : ℝ) : Prop :=
  (∀ a, |residual p q i x w a| ≤ δ * (dist x (p i) * mass p q i x w)) ∧
    |(matrix p q i x w).det| ≤ δ * (dist x (p i)^6 * mass p q i x w ^ 3)

theorem sum_iff :
    0 < score p q i x w δ ↔
      (dist x (p i)^5 * mass p q i x w ^ 2)^2 * (∑ a, residual p q i x w a ^ 2) +
        (matrix p q i x w).det ^ 2 < (δ * (dist x (p i)^6 * mass p q i x w ^ 3))^2 := by
  unfold score defect r2
  rw [sub_pos]
  ring_nf

theorem upper (pos : 0 < δ) (away : x ≠ p i) (hm : 0 < mass p q i x w)
    (h : 0 < score p q i x w δ) : Small p q i x w δ := by
  have le := (sum_iff.mp h).le
  let d := dist x (p i)
  let m := mass p q i x w
  have hd : 0 < d := dist_pos.mpr away
  have hs : 0 ≤ ∑ a, residual p q i x w a ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have pos' : 0 < δ * (d^6 * m^3) := by unfold m; positivity
  constructor
  · intro a
    have v := single_le_sum (f := fun b => residual p q i x w b ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ a)
    have le' := ((mul_le_mul_of_nonneg_left v (sq_nonneg (d^5*m^2))).trans
      (le_add_of_nonneg_right (sq_nonneg _))).trans le
    have b : 0 < d^5*m^2 := by unfold m; positivity
    rw [← mul_pow,← sq_abs] at le'
    have t := (sq_le_sq₀ (abs_nonneg _) pos'.le).mp le'
    rw [abs_mul,abs_of_pos b] at t
    refine (le_of_mul_le_mul_left ?_ b)
    exact t.trans_eq (show δ * (d^6 * m^3) = d^5*m^2 * (δ * (d*m)) by ring)
  · refine (sq_le_sq₀ (abs_nonneg _) pos'.le).mp ?_
    rw [sq_abs]
    exact (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hs)).trans le

theorem lower (pos : 0 < δ) (away : x ≠ p i) (hm : 0 < mass p q i x w)
    (h : Small p q i x w (δ/4)) : 0 < score p q i x w δ := by
  let d := dist x (p i)
  let m := mass p q i x w
  have hd : 0 < d := dist_pos.mpr away
  have hm' : 0 < m := hm
  have r (a) : residual p q i x w a^2 ≤ (δ/4 * (d*m))^2 :=
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (h.1 a) 2)
  have k : (matrix p q i x w).det^2 ≤ (δ/4 * (d^6*m^3))^2 :=
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h.2 2)
  have le := sum_le_sum (s := univ) (fun a _ => r a)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
  refine sum_iff.mpr ((add_le_add (mul_le_mul_of_nonneg_left le
    (sq_nonneg (d^5*m^2))) k).trans_lt ?_)
  change _ < (δ * (d^6 * m^3))^2
  norm_num
  linarith only [show 0 < δ^2*d^12*m^6 by positivity]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.EventSize
