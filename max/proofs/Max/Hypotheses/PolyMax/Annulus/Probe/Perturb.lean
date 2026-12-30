import Max.Hypotheses.PolyMax.ComplexDegree.Linearization
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Regularizing a spatial derivative by a small trace-free diagonal change -/

namespace Max.Hypotheses.PolyMax.Annulus.Probe

open Filter Topology Finset ComplexDegree ComplexDegree.Linearization

set_option autoImplicit false
noncomputable section

/-- The sixth moment changes the derivative in this invertible direction. -/
def diagonal (j : Fin 3) : ℂ := if j = 2 then -2 else 1

private theorem nonzero (j : Fin 3) : diagonal j ≠ 0 := by
  unfold diagonal
  split <;> norm_num

private def scaled (J : Entry → ℂ) : Module.End ℂ V where
  toFun v j := -(∑ k, J (.inr (j,k)) * v k) / diagonal j
  map_add' v w := by
    ext j : 1
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
    ring
  map_smul' c v := by
    ext j : 1
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm (J _) c,← mul_sum]
    ring

def change (f : V) (h : ℂ) : Entry → ℂ :=
  Sum.elim (fun j => -f j) fun (j,k) => if k = j then h * diagonal j else 0

/-- Removing the force and avoiding the finite generalized spectrum are independent. -/
theorem perturb (J : Entry → ℂ) (f : V) {δ : ℝ} (pos : 0 < δ) :
    ∃ h : ℂ, ‖h‖ ≤ δ ∧ Regular (J + change f h) := by
  have avoid : ∀ᶠ h in cofinite, ¬ (scaled J).HasEigenvalue h :=
    (scaled J).finite_hasEigenvalue.eventually_cofinite_notMem
  have near : ∀ᶠ h : ℂ in 𝓝 0, ‖h‖ < δ := by
    simpa [Metric.ball,dist_zero_right] using
      (show ∀ᶠ h : ℂ in 𝓝 0, h ∈ Metric.ball 0 δ from Metric.ball_mem_nhds _ pos)
  obtain ⟨h,out,small⟩ := ((avoid.filter_mono (nhdsNE_le_cofinite 0)).and
    (near.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨h,small.le,fun v ker => ?_⟩
  by_contra ne
  apply out
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
  rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff]
  refine ⟨?_,ne⟩
  ext j : 1
  have eq := ker j
  simp only [Pi.add_apply,change,Sum.elim_inr,add_mul,ite_mul,zero_mul,
    sum_add_distrib,sum_ite_eq',mem_univ,if_true] at eq
  change -(∑ k, J (.inr (j,k)) * v k) / diagonal j = h * v j
  rw [div_eq_iff (nonzero _)]
  linear_combination -eq

end
end Max.Hypotheses.PolyMax.Annulus.Probe
