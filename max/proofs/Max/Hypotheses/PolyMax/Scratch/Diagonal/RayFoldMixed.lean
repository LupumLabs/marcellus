import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldAxis

/-! # A tested mixed contraction rules out near-kernel chords

For unit v test the contraction of H(v,·) against nearby kernel
directions at two different points. If this contraction vanishes
somewhere on the chord, its value on the central pair is small. A
direction too close to either sign of the central kernel would then
contradict the nonzero cubic of the reference jet.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldMixed

open Electrostatics Resolution Resolution.SplitScale Resolution.BranchCuspImplicit
open RayFoldSignal RayNormal RayExposeControl
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c e a b v x : Space} {C : ℝ}

theorem approximate (h : Signal p q c L C e)
    (small : 8*‖H p q x - H p q c‖ ≤ cubic p q c e)
    (va : ‖a‖ = 1) (vb : ‖b‖ = 1) (vv : ‖v‖ = 1)
    (da : ‖a-e‖ ≤ angle p q c e) (db : ‖b-e‖ ≤ angle p q c e)
    (null : ⟪a,H p q x v b⟫ = 0) :
    2*|⟪e,H p q c v e⟫| ≤ cubic p q c e := by
  let K := H p q c
  let D := H p q x - K
  have d := estimate D a v b
  have u := estimate K (a-e) v b
  have w := estimate K e v (b-e)
  rw [va,vv,vb,mul_one,mul_one,one_mul] at d
  rw [vv,vb,mul_one,mul_one] at u
  rw [h.axis.1,vv,mul_one,one_mul] at w
  have eq : ⟪a,H p q x v b⟫ - ⟪e,H p q c v e⟫ =
      ⟪a,D v b⟫ + ⟪a-e,K v b⟫ + ⟪e,K v (b-e)⟫ := by
    simp only [D,K,_root_.sub_apply,inner_sub_left,inner_sub_right,map_sub]
    ring
  have le := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add d u)) w)
  rw [← eq,null,zero_sub,abs_neg] at le
  have amount : 8*angle p q c e * ‖K‖ = cubic p q c e := aperture h
  have dx : 8*‖D‖ ≤ cubic p q c e := small
  linarith only [le,amount,dx,h.live,mul_le_mul_of_nonneg_right da (norm_nonneg K),
    mul_le_mul_of_nonneg_left db (norm_nonneg K)]

theorem away (h : Signal p q c L C e)
    (low : 2*|⟪e,H p q c v e⟫| ≤ cubic p q c e) :
    2*angle p q c e ≤ ‖v-e‖ := by
  have le := estimate (H p q c) e (v-e) e
  rw [h.axis.1,mul_one,one_mul,map_sub,_root_.sub_apply,inner_sub_right] at le
  have a := (abs_sub_abs_le_abs_sub ⟪e,H p q c e e⟫ ⟪e,H p q c v e⟫)
  rw [abs_sub_comm] at le
  have bound : cubic p q c e - |⟪e,H p q c v e⟫| ≤ ‖H p q c‖ * ‖v-e‖ := a.trans le
  apply le_of_mul_le_mul_left _ (h.live.trans_le (bounded h))
  linarith only [bound,low,aperture h,h.live]

theorem stretch (off : ∀ i, c ≠ p i) (h : Signal p q c L C e) (vv : ‖v‖ = 1)
    (low : 2*|⟪e,H p q c v e⟫| ≤ cubic p q c e) :
    angle p q c e * ‖J p q c‖ ≤ ‖J p q c v‖ := by
  have po (w) (unit : ‖w‖ = 1) (positive : 0 ≤ ⟪w,e⟫)
      (short : 2*|⟪e,H p q c w e⟫| ≤ cubic p q c e) :
      angle p q c e * ‖J p q c‖ ≤ ‖J p q c w‖ := by
    have cost := mul_le_mul_of_nonneg_left (away h short) (norm_nonneg (J p q c))
    linarith only [cost,RayFoldAxis.gain off h.axis unit positive]
  rcases le_total 0 ⟪v,e⟫ with a|a
  · exact po _ vv a low
  have bound := po (-v) (by rwa [norm_neg]) (by rw [inner_neg_left]; linarith)
    (by rw [map_neg,_root_.neg_apply,inner_neg_right,abs_neg]; exact low)
  rwa [map_neg,norm_neg] at bound

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldMixed
