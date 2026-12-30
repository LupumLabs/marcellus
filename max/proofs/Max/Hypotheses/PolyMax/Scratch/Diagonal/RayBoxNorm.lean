import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBoxJet

/-! # Size of the local reconstruction

All seven rows are bounded by ‖F‖ + 2h at the observation. All
coefficient vectors have norm at most four. No derivative size
bound is needed on the affine model itself.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBoxNorm

open Electrostatics RayJet RayBox RayBoxJet RayAdjugate
set_option autoImplicit false
noncomputable section

variable {M : RayBox.Box} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x u : Space} {E : End} {B : ℝ}

def Good (M : RayBox.Box) (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  ‖coord M x‖ ≤ M.h ∧ ‖field p q x - model M x‖ ≤ M.h ∧
    ∃ E : End, ‖E‖ ≤ 1 ∧ ∀ v, fderiv ℝ (field p q) x v = M.J v + E (M.D v)

theorem small (h : Good M p q x) (e : ‖E‖ ≤ 1) : ‖remainder M p q x E‖ ≤ 2 := by
  rw [remainder,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr M.pos),
    inv_mul_le_iff₀ M.pos]
  apply (norm_sub_le ..).trans
  have a := (E.le_opNorm (coord M x)).trans
    (mul_le_of_le_one_left (norm_nonneg _) e)
  linarith only [h.2.1,a,h.1]

theorem coeff (C : Chart M) (e : ‖E‖ ≤ 1) (h : ‖u‖ ≤ 2) (i : Slot) :
    ‖coefficients C E u i‖ ≤ 4 := by
  have unit (j) : ‖basis j‖ = 1 := OrthonormalBasis.norm_eq_one _ _
  rcases i with _|j
  · exact h.trans (by norm_num)
  rcases j with j|j
  · rw [coefficients,unit]
    norm_num
  rw [coefficients]
  apply (norm_sub_le ..).trans
  have a : ‖E (basis j)‖ ≤ 1 := by
    apply (E.le_opNorm _).trans
    rwa [unit,mul_one]
  have b : ‖C.a j • basis j‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,unit,mul_one]
    exact C.small j
  have c : ‖if j = 0 then u else 0‖ ≤ 2 := by
    split
    · exact h
    · norm_num
  linarith only [norm_sub_le (E (basis j)) (C.a j • basis j),a,b,c]

theorem bound (C : Chart M) (h : Good M p q x) (i : Slot) :
    |eval (rows C i) x| ≤ ‖field p q x‖ + 2*M.h := by
  have pos := M.pos
  have r (j) : |coord M x j| ≤ M.h := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans h.1
  rcases i with _|j
  · rw [rows,C.offset]
    apply (abs_add_le ..).trans
    rw [abs_of_pos pos]
    linarith only [r 0,norm_nonneg (field p q x)]
  rcases j with j|j
  · rw [rows,C.project]
    apply (abs_add_le ..).trans
    have a : ‖model M x‖ ≤ ‖field p q x‖ + M.h := by
      conv_lhs => rw [← sub_sub_cancel (field p q x) (model M x)]
      exact (norm_sub_le ..).trans (by gcongr; exact h.2.1)
    have b : |C.a j * coord M x j| ≤ M.h := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (C.small j)).trans (r j)
    rw [← Real.norm_eq_abs (model M x j)]
    linarith only [b,(PiLp.norm_apply_le (model M x) j).trans a]
  rw [radius]
  linarith only [r j,norm_nonneg (field p q x),pos]

theorem cost (C : Chart M) (h : Good M p q x) (large : M.h ≤ B * ‖field p q x‖) :
    RayJetArea.Cost (rows C) p q x (4 * (1 + 2*B)) := by
  obtain ⟨E,e,err⟩ := h.2.2
  refine ⟨_,fits C err,fun s i => ?_⟩
  apply (mul_le_mul (bound C h s) (coeff C e (small h e) i) (norm_nonneg _)
    (by have := M.pos; positivity)).trans
  linarith only [large]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBoxNorm
