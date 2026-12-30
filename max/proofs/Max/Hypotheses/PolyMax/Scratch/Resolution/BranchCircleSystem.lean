import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleEdit
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSolve

/-! # Five equations for a nearby unsplit input

Use the three site-and-charge coordinates of the edit together with
two observation coordinates. The equations are the three field
components, the signed inverse-cube sum, and the signed potential.
All are smooth near the four-site reference.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSystem

open Electrostatics BranchCircleData BranchCircleApproach BranchCircleInverse
open BranchCircleEdit Finset
open scoped RealInnerProductSpace ContDiff

set_option autoImplicit false
noncomputable section

abbrev Unknown := Space × ℝ × ℝ

def axis : Space := EuclideanSpace.single 1 1

def observer : Unknown →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w => w.2.1 • u + w.2.2 • axis
    map_add' := by
      intro v w
      simp [add_smul,add_add_add_comm]
    map_smul' := by
      intro t w
      simp [smul_add,smul_smul]
  }

def scalar (a : Data 4) (y : Space) (k : ℕ) := ∑ i, a.2 i / dist y (a.1 i)^k

def system (a : Data 4) (w : Unknown) : Unknown :=
  let b := a+edit w.1
  let y := observer w
  (field b.1 b.2 y,scalar b y 3,scalar b y 1)

theorem start : system reference 0 = 0 := by
  have l : scalar reference 0 3 = 0 := by
    change BranchCircleField.value p (q 0) 0 = 0
    rw [value,mul_zero]
  have h : scalar reference 0 1 = 0 := by
    norm_num [scalar,reference,distance,r,q,Fin.sum_univ_four,Matrix.cons_val_two,
      Matrix.cons_val_three]
  have f : field reference.1 reference.2 0 = 0 := (root 0).2
  simp only [system,Prod.fst_zero,map_zero,add_zero,f,l,h]
  rfl

theorem smooth : ContDiffAt ℝ 1 (Function.uncurry system) (reference,0) := by
  let b := fun w : Data 4 × Unknown => w.1+edit w.2.1
  let y := fun w : Data 4 × Unknown => observer w.2
  have cb : ContDiffAt ℝ ω b (reference,0) :=
    contDiffAt_fst.add (edit.contDiff.contDiffAt.comp _ contDiffAt_snd.fst)
  have cy : ContDiffAt ℝ ω y (reference,0) := observer.contDiff.contDiffAt.comp _ contDiffAt_snd
  have off (i) : y (reference,0) ≠ (b (reference,0)).1 i := by
    simpa [b,y,reference] using (root 0).1 i
  have smoothScalar (k : ℕ) :
      ContDiffAt ℝ ω (fun w => scalar (b w) (y w) k) (reference,0) := by
    apply ContDiffAt.sum
    intro i _
    have ps := (contDiff_apply ℝ Space i).contDiffAt.comp _ cb.fst
    have qs := (contDiff_apply ℝ ℝ i).contDiffAt.comp _ cb.snd
    exact qs.div ((cy.dist ℝ ps (off i)).pow k) (pow_ne_zero _ (dist_ne_zero.mpr (off i)))
  exact ((BranchCircleInverse.smooth cb cy off).prodMk
    ((smoothScalar 3).prodMk (smoothScalar 1))).of_le (by simp)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSystem
