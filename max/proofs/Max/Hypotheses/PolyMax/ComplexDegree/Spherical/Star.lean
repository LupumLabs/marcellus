import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Bound

/-! # A sharp comparison with the value at one direction -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Spherical

open Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {s : Finset ι} {v : ι → Space}

private theorem compare_north (hv : ∀ i ∈ s, ‖v i‖ = 1) :
    likelihood s v north ≤ ((s.card:ℝ)+1) * mean (likelihood s v) := by
  let n := s.card+1
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (n:ℂ))
  have pos : 0 < n := Nat.succ_pos _
  have pr : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n pos.ne'
  have unitζ (j : Fin n) : ‖ζ^j.val‖ = 1 := by
    rw [norm_pow,pr.norm'_eq_one pos.ne',one_pow]
  let g (j : Fin n) := (spin (ζ^j.val) (unitζ j)).symm
  have le : mean (((n:ℝ) * likelihood s v north) • likelihood s (fun _ => pole)) ≤
      mean (∑ j : Fin n, likelihood s (g j ∘ v)) := by
    refine mean_mono fun w => ?_
    rw [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc]
    exact latitude hv pr (Nat.lt_succ_self _) unitζ w
  simp only [map_smul,smul_eq_mul,mean_constant s pole norm_pole,map_sum,mean_rotate,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,n,Nat.cast_add,Nat.cast_one] at le
  simpa only [mul_comm ((s.card:ℝ)+1) (likelihood s v north),mul_assoc,
    one_div,mul_inv_cancel₀ (by positivity : (s.card:ℝ)+1 ≠ 0),mul_one] using le

/-- The loss is exactly attained when every direction agrees with the pole.
The comparison works at every evaluation point, including antipodes. -/
theorem compare_mean (hv : ∀ i ∈ s, ‖v i‖ = 1) (w : UnitSphere) :
    likelihood s v w ≤ ((s.card:ℝ)+1) * mean (likelihood s v) := by
  let g := (ℝ ∙ ((w:Space) - pole))ᗮ.reflection
  have send : g w = pole := Submodule.reflection_sub ((unit w).trans norm_pole.symm)
  have back : act g.symm north = w :=
    Subtype.ext (show g.symm pole = (w:Space) by rw [← send,g.symm_apply_apply])
  have le := compare_north (s := s) (v := g ∘ v) (fun i hi => by simp [hv i hi])
  rwa [mean_rotate,likelihood_rotate,back] at le

end
end Max.Hypotheses.PolyMax.ComplexDegree.Spherical
