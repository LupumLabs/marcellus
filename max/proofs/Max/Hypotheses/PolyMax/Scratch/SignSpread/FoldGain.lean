import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldBox

/-! # A lower bound for the derivative of the four event equations

The direction is measured in units of the nearest spatial gap.
For each direction one of the three force entries or the determinant
must respond at a stated fraction of its own scale. No inverse or
nondegeneracy is required of the spatial field Jacobian.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldGain

open FoldScale FoldJet FoldControl FoldBox EventModel EventZeros EventBarrier

set_option autoImplicit false
noncomputable section


variable {n K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x v : Space} {C δ : ℝ}

def Gain (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) (K : ℕ) : Prop :=
  ∀ v, (∃ a, tol K * ‖v‖ * first p q i x ≤ |fderiv ℝ (value p q i x a) 0 v|) ∨
    tol K * ‖v‖ * third p q i x ≤ |fderiv ℝ (volume p q i x) 0 v|

private theorem scalar {f : Space → ℝ} {A : ℝ} (pos : 0 < A)
    (b : Bound f (C*A)) (z : f 0 = 0)
    (hv : ‖v‖ ≤ 1/2) (localize : C*‖v‖ ≤ tol K / 2)
    (lin : tol K * ‖v‖ * A ≤ |fderiv ℝ f 0 v|) (val : |f v| ≤ δ*A) :
    tol K * ‖v‖ ≤ 2*δ := by
  have err := b.err v hv
  rw [z,sub_zero] at err
  have low := (abs_sub (f v) (f v - fderiv ℝ f 0 v)).trans (add_le_add val err)
  rw [sub_sub_cancel] at low
  have rem := mul_le_mul_of_nonneg_right localize (show 0 ≤ A*‖v‖ by positivity)
  apply le_of_mul_le_mul_right _ pos
  linarith only [lin.trans low,rem]

theorem restrict (cert : Control p q i x C) (live : q i ≠ 0)
    (z : Vanishing p q i x) (gain : Gain p q i x K)
    (hv : ‖v‖ ≤ 1/2) (localize : C*‖v‖ ≤ tol K / 2)
    (box : FoldBox.Box p q i x v δ) : tol K * ‖v‖ ≤ 2*δ := by
  have d := dist_pos.mpr (z.1 i)
  have m : 0 < massAt p q i x := EventModel.positive p q i x z.1 live
  rcases gain v with ⟨a,h⟩|h
  · apply scalar (by unfold first; positivity) (cert.force a) _ hv localize h (box.1 a)
    simpa only [value,point,smul_zero,add_zero] using z.2.1 a
  apply scalar (by unfold third; positivity) cert.det _ hv localize h box.2
  simpa only [volume,entries,point,smul_zero,add_zero] using z.2.2

theorem weak (bad : ¬ Gain p q i x K) :
    ∃ u : Space, ‖u‖ = 1 ∧
      (∀ a, |fderiv ℝ (value p q i x a) 0 u| < tol K * first p q i x) ∧
      |fderiv ℝ (volume p q i x) 0 u| < tol K * third p q i x := by
  unfold Gain at bad
  push Not at bad
  obtain ⟨w,small,low⟩ := bad
  have h : w ≠ 0 := by rintro rfl; simp at low
  have pos := norm_pos_iff.mpr h
  have conv {b : ℝ} {L : Space →L[ℝ] ℝ} (le : |L w| < tol K * ‖w‖ * b) :
      |L (‖w‖⁻¹ • w)| < tol K * b := by
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr pos),inv_mul_lt_iff₀ pos]
    exact le.trans_eq (by ring)
  exact ⟨_,norm_smul_inv_norm h,fun a => conv (small a),conv low⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldGain
