import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleApproach

/-! # Three transverse coordinates in the four-site parameter space

Move the first site radially and normally, and adjust its strength.
Every nonzero such edit is detected at first order by the variation
on the original equilibrium circle.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleEdit

open Electrostatics BranchCircleData BranchCircleApproach BranchCircleInverse
open BranchCircleTerms BranchCircleCap BranchCircleCone Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def change (v : Space) : Data 4 :=
  (fun i => if i = 0 then v 0 • u + v 2 • e else 0,
   fun i => if i = 0 then v 1 else 0)

def edit : Space →L[ℝ] Data 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := change
    map_add' := by
      intro v w
      ext i
      · simp only [change,Prod.fst_add,Pi.add_apply,PiLp.add_apply]
        split
        · simp [add_smul,add_add_add_comm]
        simp
      by_cases h : i = 0 <;> simp [change,h]
    map_smul' := by
      intro t v
      apply Prod.ext
      · funext i
        simp [change,smul_add,smul_smul]
      funext i
      simp [change]
  }

theorem first (v : Space) :
    A p (q 0) 0 (edit v) = v 1-v 0 ∧ B p (q 0) 0 u (edit v) = v 0-7/4*v 1 ∧
    Z p (q 0) 0 e (edit v) = v 2 := by
  rw [show edit v = change v from rfl]
  have p0 : p 0 = u := by ext i; fin_cases i <;> rfl
  norm_num [A,B,Z,change,Fin.sum_univ_four,distance,weights,r,w,p0,
    inner_add_right,real_inner_smul_right,frame.unit,frame.horiz,frame.orth,
    real_inner_comm e u,show (2:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 0 by decide]
  ring_nf

theorem detected {v : Space} (nz : v ≠ 0) : Detected p (q 0) 0 e u (edit v) := by
  rintro ⟨a,b,z⟩
  obtain ⟨f,g,h⟩ := first v
  apply nz
  ext j
  fin_cases j <;> simp <;> linarith!

theorem price {v : Space} (nz : v ≠ 0) :
    ∃ ρ > 0, Cap reference 0 (edit v) ρ 3 := by
  by_contra! bad
  obtain ⟨C⟩ := BranchCircleChart.exists_chart (ε := 0) le_rfl (by norm_num)
  exact detected nz (obstruction (C := C) frame (by rw [value]; ring) bad)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleEdit
