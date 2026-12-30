import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainPlane

/-! # Six distinct regular zeros for a single signed insertion model

Only the two axial observations have both transverse projections
zero. The other four are separated by which projection is nonzero
and by its sign. No lower bound on their separation is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainSix

open Electrostatics Scale Limit Frame GainOffset GainAxis GainSpectrum
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private theorem separate (P Q : Space → ℝ) {a b c d e f : Space} (ne : a ≠ b)
    (pa : P a = 0) (pb : P b = 0) (qa : Q a = 0) (qb : Q b = 0)
    (pc : 0 < P c) (pd : P d < 0) (qc : Q c = 0) (qd : Q d = 0)
    (qe : 0 < Q e) (qf : Q f < 0) (pe : P e = 0) (pf : P f = 0) :
    Function.Injective ![a,b,c,d,e,f] := by
  intro i j eq
  fin_cases i <;> fin_cases j <;> simp at eq ⊢ <;> grind

theorem model_six {u w v : Space} {L : Space →L[ℝ] Space} {μ k l : ℝ}
    (H : Shape L u w v μ k l) :
    ∃ a c, c ≠ 0 ∧ ∃ z : Fin 6 → Space, Function.Injective z ∧ ∀ i, Good L a c (z i) := by
  obtain ⟨h,W⟩ := GainOffset.choose H.pos H.small H.large
  have kl := (H.small.trans H.large).ne
  obtain ⟨a,b⟩ := GainAxis.pair H W
  obtain ⟨c,d,hc,hd,pc,pd,qc,qd⟩ := GainPlane.pair H.axes.swap H.first H.third H.second
    H.nz kl W.right H.pos W.low
  obtain ⟨e,f,he,hf,qe,qf,pe,pf⟩ := GainPlane.pair H.axes H.first H.second H.third
    H.nz kl.symm W.right (by linarith [H.large]) W.high
  refine ⟨offset h • u,μ*charge h,mul_ne_zero H.nz (positive W.right).ne',
    ![u,h^2 • u,c,d,e,f],?_,?_⟩
  · have ne : u ≠ h^2 • u := by
      intro eq
      have n := congrArg norm eq
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),H.axes.first,mul_one] at n
      nlinarith [W.right]
    have wu : ⟪w,u⟫ = 0 := (real_inner_comm _ _).trans H.axes.uw
    exact separate (fun x => ⟪w,x⟫) (fun x => ⟪v,x⟫) ne wu
      (by simp [real_inner_smul_right,wu]) H.axes.vu
      (by simp [real_inner_smul_right,H.axes.vu]) pc pd qc qd qe qf pe pf
  · intro i
    fin_cases i
    · exact a
    · exact b
    · exact hc
    · exact hd
    · exact he
    · exact hf

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainSix
