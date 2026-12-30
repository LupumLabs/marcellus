import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcSystem

/-! # The moving balance map is regular

Three signed cancellations remove every infinitesimal edit.
The remaining observer velocity is at once parallel to the chart
axis by the field equation, and perpendicular by the height equation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcRegular

open Electrostatics BranchArcFrame BranchArcTerms BranchArcRate BranchCircleInverse
open BranchCircleBalanced BranchArcEdit BranchArcSystem BranchArcScalar
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {L M : ℕ} {p : Fin 4 → Space} {q : Fin 4 → ℝ} {x e v : Space} {a b : ℝ}

theorem components (off : ∀ i, x ≠ p i) (D : E) (e : Space) (w : Unknown)
    (zero : HasDerivAt (fun t : ℝ => system D x e (p,q) (0+t • w)) 0 0) :
    let d := D w.1
    let y := w.2
    HasDerivAt (fun t : ℝ => field (p+t • d.1) (q+t • d.2) (x+t • y)) 0 0 ∧
    HasDerivAt (fun t : ℝ => moment ((p,q)+t • d) (x+t • y) 3) 0 0 ∧
    HasDerivAt (fun t : ℝ => moment ((p,q)+t • d) (x+t • y) 1) 0 0 ∧
    ⟪e,y⟫ = 0 := by
  have df : HasDerivAt (fun t : ℝ => (system D x e (p,q) (0+t • w)).1) 0 0 :=
    zero.hasFDerivAt.fst.hasDerivAt.congr_deriv (by simp)
  have ds : HasDerivAt (fun t : ℝ => (system D x e (p,q) (0+t • w)).2) 0 0 :=
    zero.hasFDerivAt.snd.hasDerivAt.congr_deriv (by simp)
  simp only [system,zero_add,Prod.smul_fst,Prod.smul_snd,map_smul] at df ds
  have dl := scalar_deriv off q w.2 (D w.1) 3 (Or.inr rfl)
  have dm := scalar_deriv off q w.2 (D w.1) 1 (Or.inl rfl)
  have dh : HasDerivAt (fun t : ℝ => ⟪e,t • w.2⟫) ⟪e,w.2⟫ 0 := by
    simpa using! (hasDerivAt_const (0:ℝ) e).inner ℝ ((hasDerivAt_id' 0).smul_const w.2)
  have dd := ((dl.smul_const X).fun_add (dm.smul_const Y)).fun_add (dh.smul_const Z)
  obtain ⟨l,m,s⟩ := BranchCircleRatios.coords _ _ _ (dd.unique ds)
  exact ⟨df,dl.congr_deriv l,dm.congr_deriv m,s⟩

theorem kernel (C : BranchChartLine.Param p q x e L M) (h : Frame p x e v a b)
    (zero : ∑ i, weight p q x i = 0) (active : q 0 ≠ 0) :
    BranchCircleSolve.Trivial (system (edit p x e v a b) x e) (p,q) 0 := by
  intro w dw
  obtain ⟨df,dl,dm,dh⟩ := components C.root.1 _ _ w dw
  have first : w.1 = 0 := by
    by_contra ne
    exact detect h active ne (BranchArcLinear.silent h C.root zero df dl dm)
  simp only [first,map_zero,Prod.fst_zero,Prod.snd_zero,smul_zero,add_zero] at df
  have dy : HasDerivAt (fun t : ℝ => x+t • w.2) w.2 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).smul_const w.2).const_add x
  have F := (analyticAt_field C.root.1 q).differentiableAt.hasFDerivAt
  have deriv := F.comp_hasDerivAt_of_eq (0:ℝ) dy (by simp)
  have second := BranchArcChart.axis C (deriv.unique df)
  rw [dh,zero_smul] at second
  exact Prod.ext first second

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcRegular
