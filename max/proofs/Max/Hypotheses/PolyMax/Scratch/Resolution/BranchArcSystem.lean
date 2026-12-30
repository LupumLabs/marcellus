import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcLinear

/-! # The six real equations for a centered balanced input

Moving all three observer coordinates is convenient. One extra
height equation fixes the tangent freedom. The three scalar
constraints are packed in the fixed standard basis of space.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcSystem

open Electrostatics BranchCircleInverse BranchCircleBalanced
open scoped RealInnerProductSpace ContDiff

set_option autoImplicit false
noncomputable section

abbrev Unknown := Space × Space

abbrev X := BranchCircleData.u
abbrev Y := BranchCircleSystem.axis
abbrev Z := BranchCircleData.e
abbrev E := Space →L[ℝ] Data 4

abbrev moment := BranchCircleSystem.scalar

def system (D : E) (x e : Space) (a : Data 4) (w : Unknown) : Unknown :=
  let f := a+D w.1
  let y := x+w.2
  (field f.1 f.2 y, moment f y 3 • X + moment f y 1 • Y + ⟪e,w.2⟫ • Z)

variable {p : Fin 4 → Space} {q : Fin 4 → ℝ} {x : Space}

theorem start (h : Balanced (p,q) x) (D : E) (e : Space) :
    system D x e (p,q) 0 = 0 := by
  simp only [system,Prod.fst_zero,Prod.snd_zero,map_zero,add_zero,h.root.2,
    moment,h.sum,h.moment,inner_zero_right,zero_smul]
  rfl

theorem smooth (off : ∀ i, x ≠ p i) (q : Fin 4 → ℝ) (D : E) (e : Space) :
    ContDiffAt ℝ 1 (Function.uncurry (system D x e)) ((p,q),0) := by
  let f := fun w : Data 4 × Unknown => w.1+D w.2.1
  let y := fun w : Data 4 × Unknown => x+w.2.2
  have cf : ContDiffAt ℝ ω f ((p,q),0) :=
    contDiffAt_fst.add (D.contDiff.contDiffAt.comp _ contDiffAt_snd.fst)
  have cy : ContDiffAt ℝ ω y ((p,q),0) := contDiffAt_const.add contDiffAt_snd.snd
  have legal (i) : y ((p,q),0) ≠ (f ((p,q),0)).1 i := by simpa [f,y] using off i
  have ck (k : ℕ) :
      ContDiffAt ℝ ω (fun w => moment (f w) (y w) k) ((p,q),0) := by
    apply ContDiffAt.sum
    intro i _
    have cp := (contDiff_apply ℝ Space i).contDiffAt.comp _ cf.fst
    have cq := (contDiff_apply ℝ ℝ i).contDiffAt.comp _ cf.snd
    exact cq.div ((cy.dist ℝ cp (legal i)).pow k) (pow_ne_zero _ (dist_ne_zero.mpr (legal i)))
  have ct : ContDiffAt ℝ ω (fun w : Data 4 × Unknown => ⟪e,w.2.2⟫) ((p,q),0) :=
    contDiffAt_const.inner ℝ contDiffAt_snd.snd
  exact ((BranchCircleInverse.smooth cf cy legal).prodMk
    ((((ck 3).smul contDiffAt_const).add ((ck 1).smul contDiffAt_const)).add
      (ct.smul contDiffAt_const))).of_le (by simp)

theorem recover {D : E} {a : Data 4} {e : Space} {w : Unknown}
    (off : ∀ i, x+w.2 ≠ (a+D w.1).1 i) (live : (a+D w.1).2 0 ≠ 0)
    (eq : system D x e a w = 0) : Balanced (a+D w.1) (x+w.2) := by
  unfold system at eq
  dsimp only at eq
  obtain ⟨f,s⟩ := Prod.mk.inj eq
  obtain ⟨l,m,_⟩ := BranchCircleRatios.coords _ _ _ s
  exact ⟨⟨off,f⟩,l,m,live⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcSystem
