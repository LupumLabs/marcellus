import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomial
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTraces

/-! # Generic bearings avoid each transverse spatial intersection

A single local inverse gives a parametrization covering all the nearby
common zeros, including zeros on either side of the point. The countable
cover is only used for removing a null set of directions. No lower
bound on the size of a chart enters this argument.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRegular

open Electrostatics Set Module JointCurve JointNull JointSpan JointCharge JointHits
open Resolution Resolution.HeightApolloniusJet Resolution.HeightApolloniusDimension
open Resolution.HeightApolloniusCross Resolution.HeightApolloniusHilbert MvPolynomial
open JointPolynomial Filter Topology

set_option autoImplicit false
noncomputable section

open scoped ContDiff Matrix

variable {κ : Type} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {I : Finset κ} {U B S : Finset Space} {g : κ → Space → Space}
  {P Q : Poly} {d N : ℕ}

def regular (P Q : Poly) (k : Fin 3) :=
  {x ∈ locus P Q | eval (vec.symm x) (normal P Q k) ≠ 0}

theorem equation {x : Space} (h : x ∈ locus P Q) (k : Fin 3) :
    evaluate (system P Q k) (vec.symm x) = vertical (vec.symm x k) := by
  obtain ⟨a,b⟩ := h
  ext i
  fin_cases i <;> simp [evaluate,system,vertical,Matrix.cons_val_two,a,b]

theorem smooth (t : ℝ) : ContDiffAt ℝ ω vertical t := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i <;> simp [vertical,Matrix.cons_val_two] <;> fun_prop

theorem traces (P Q : Poly) (k : Fin 3) : JointTraces.Covered (regular P Q k) := by
  apply JointTraces.near
  intro x hx
  obtain ⟨e,eq,src,inv⟩ := HeightApolloniusCross.inverse
    (x := vec.symm x) (F := system P Q k) (by rw [HeightApolloniusCross.det]; exact hx.2)
  rw [equation hx.1] at inv
  let f := e.symm ∘ vertical
  have a : ContDiffAt ℝ ω f (vec.symm x k) := inv.comp _ (smooth _)
  have c : ContinuousAt (fun y => vec.symm y k) x :=
    (continuous_apply k).continuousAt.comp vec.symm.continuousAt
  refine ⟨vec ∘ f,?_⟩
  filter_upwards [c.eventually a.analyticAt.eventually_analyticAt,
    vec.symm.continuousAt.eventually (e.open_source.eventually_mem src)] with y hy inside
  intro hit
  refine ⟨vec.symm y k,vec.differentiableAt.comp _ hy.differentiableAt,?_⟩
  unfold f
  rw [Function.comp_apply,Function.comp_apply,← equation hit.1,← eq,e.left_inv inside,
    vec.apply_symm_apply]

theorem avoid (p : Fin n → Space) (q : Fin n → ℝ) (P Q : Poly) (k : Fin 3) :
    Absent p q (regular P Q k) :=
  (traces P Q k).miss p q

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRegular
