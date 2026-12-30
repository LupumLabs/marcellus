import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSheet

/-! # Velocity and polynomial differentiation along a sheet

The derivatives used in the Wronskians are the ordinary derivatives
with respect to the chosen coordinate. The cross product supplies a
common denominator, including on sheets of negative orientation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusVelocity

open HeightApolloniusJet HeightApolloniusCross HeightApolloniusSheet
open MvPolynomial Filter Topology Finset
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {P Q : Poly} {k : Fin 3} {I : Set ℝ} {f : ℝ → Point} {t : ℝ}

theorem vertical_line (t : ℝ) : HasDerivAt vertical (vertical 1) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  exact hasDerivAt_id' _

theorem velocity (C : Chart P Q k I f) (ht : t ∈ I) :
    HasDerivAt f ((eval (f t) (normal P Q k))⁻¹ • evaluate (normal P Q) (f t)) t := by
  let F := system P Q k
  have eq : vertical =ᶠ[𝓝 t] evaluate F ∘ f := by
    filter_upwards [C.op.eventually_mem ht] with s hs
    obtain ⟨a,b⟩ := C.equations s hs
    exact (congrArg vertical (C.right _ hs).symm).trans (through a b k).symm
  have h := (C.analytic t ht).differentiableAt.hasDerivAt
  have d := ((vector F (f t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h
  apply h.congr_deriv
  apply regular (F := F) (x := f t) (by rw [show F = system P Q k from rfl,det]; exact C.live t ht)
  exact (d.unique ((vertical_line t).congr_of_eventuallyEq eq.symm)).trans
    (scale (C.live t ht)).symm

def observe (f : ℝ → Point) (A : Poly) (t : ℝ) := eval (f t) A

theorem analytic (C : Chart P Q k I f) (ht : t ∈ I) (A : Poly) :
    AnalyticAt ℝ (observe f A) t :=
  (smooth A (f t)).analyticAt.comp (C.analytic t ht)

theorem slope (C : Chart P Q k I f) (ht : t ∈ I) (A : Poly) :
    HasDerivAt (observe f A)
      (observe f (tangent (normal P Q) A) t / observe f (normal P Q k) t) t := by
  apply (along (velocity C ht) A).congr_deriv
  simp only [observe,tangent,evaluate,map_sum,map_mul,Pi.smul_apply,smul_eq_mul]
  rw [div_eq_inv_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc ..

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusVelocity
