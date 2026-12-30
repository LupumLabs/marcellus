import Max.Hypotheses.PolyMax.Challenge.Folds.Double

/-! # The dipole and quadrupole rank test -/

namespace Max.Hypotheses.PolyMax.Challenge.Folds

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Path

variable {n : ℕ} {z : P n} {x p v a b : Space}

private def profile (v a b X : Space) := dipole X a + ⟪action X v,b⟫

private theorem cleared (v a b X : Space) :
    ‖X‖^5 * profile v a b X =
      ‖X‖^2 * (⟪X,a⟫ + ⟪v,b⟫) - 3 * ⟪X,v⟫ * ⟪X,b⟫ := by
  by_cases hz : X = 0
  · simp [hz]
  simp only [profile,action,dipole,inner_sub_left,real_inner_smul_left]
  have hn := norm_ne_zero_iff.mpr hz
  field_simp
  ring

private theorem slope (hx : x ≠ p) (hz : profile v a b (x-p) = 0)
    (flat : Flat (fun u => profile v a b (x-u)) p) (u : Space) :
    2 * ⟪x-p,u⟫ * (⟪x-p,a⟫ + ⟪v,b⟫) + ‖x-p‖^2 * ⟪u,a⟫ -
      (3 * ⟪u,v⟫ * ⟪x-p,b⟫ + 3 * ⟪x-p,v⟫ * ⟪u,b⟫) = 0 := by
  let X (t : ℝ) := x - (p - t • u)
  have dX : HasDerivAt X u 0 := relative_slope x p u
  have X0 : X 0 = x - p := by simp [X]
  have ne : X 0 ≠ 0 := X0.trans_ne (sub_ne_zero.mpr hx)
  have dh : HasDerivAt (fun t => profile v a b (X t)) 0 0 :=
    flat (fun t => p - t • u) (by simp) (by fun_prop)
  have dn := dX.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr ne))
  simp only [Real.sqrt_sq (norm_nonneg _)] at dn
  have l := (dn.pow 5).mul dh
  simp only [X0,hz,mul_zero,add_zero] at l
  have dp (w : Space) : HasDerivAt (fun t => ⟪X t,w⟫) ⟪u,w⟫ 0 := by
    simpa only [inner_zero_right,zero_add] using dX.inner ℝ (hasDerivAt_const 0 w)
  have da : HasDerivAt (fun t => ⟪X t,a⟫ + ⟪v,b⟫) ⟪u,a⟫ 0 := (dp a).add_const _
  have rr := HasDerivAt.sub (dX.norm_sq.mul da) (((dp v).const_mul 3).mul (dp b))
  simpa only [X0,add_comm] using rr.unique (l.congr_of_eventuallyEq
    (Eventually.of_forall fun t => (cleared v a b (X t)).symm))

/-- An annihilating functional on the field and one Jacobian column
vanishes if its second vector, like the distinguished column, is in the
kernel. No choice of an orthogonal frame is needed. -/
theorem single (good : Good z) (root : Equilibrium z.1 z.2 x)
    (hv : v ≠ 0) (kv : jacobian z.1 z.2 x v = 0) (kb : jacobian z.1 z.2 x b = 0)
    (flat : Flat (fun p : P n =>
      ⟪field p.1 p.2 x,a⟫ + ⟪jacobian p.1 p.2 x v,b⟫) z) :
    a = 0 ∧ b = 0 := by
  let X i := x-z.1 i
  have hn (i) := norm_ne_zero_iff.mpr (show X i ≠ 0 from sub_ne_zero.mpr (root.1 i))
  have van : Flat (fun p : P n => ∑ i, p.2 i * profile v a b (x-p.1 i)) z := by
    simpa only [field_scalar,jacobian_scalar,profile,mul_add,Finset.sum_add_distrib] using flat
  have atSite := split_sources good (fun u => profile v a b (x-u)) van
  have test (i) := slope (root.1 i) (atSite i).1 (atSite i).2
  have ortho (i) : ⟪X i,a⟫ = 0 := by
    have eq := cleared v a b (X i)
    rw [show profile v a b (X i) = 0 from (atSite i).1,mul_zero] at eq
    have rad := test i (X i)
    change 2 * ⟪X i,X i⟫ * (⟪X i,a⟫ + ⟪v,b⟫) + ‖X i‖^2 * ⟪X i,a⟫ -
      (3 * ⟪X i,v⟫ * ⟪X i,b⟫ + 3 * ⟪X i,v⟫ * ⟪X i,b⟫) = 0 at rad
    rw [real_inner_self_eq_norm_sq] at rad
    exact (mul_eq_zero.mp (show ‖X i‖^2 * ⟪X i,a⟫ = 0 by linarith only [eq,rad])).resolve_left
      (pow_ne_zero _ (hn i))
  have ha : a = 0 := by
    obtain ⟨i⟩ := some_site good
    have h := test i a
    rw [ortho i,real_inner_comm v a,kernel_perp good root kv ortho,real_inner_comm b a,
      kernel_perp good root kb ortho] at h
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    apply (mul_eq_zero.mp (show ‖X i‖^2 * ⟪a,a⟫ = 0 from ?_)).resolve_left (pow_ne_zero _ (hn i))
    simpa only [zero_mul,mul_zero,zero_add,sub_zero] using h
  let c := ⟪v,b⟫ • v + (3 * ‖v‖^2) • b
  have perp (i) : ⟪x-z.1 i,c⟫ = 0 := by
    have e := test i v
    rw [ha,inner_zero_right,inner_zero_right,real_inner_self_eq_norm_sq] at e
    unfold c
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    linarith
  have hvc := kernel_perp good root kv perp
  have hbc := kernel_perp good root kb perp
  simp only [c,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm v b] at hvc hbc
  have vb : ⟪v,b⟫ = 0 := by
    apply (mul_eq_zero.mp (show ‖v‖^2 * ⟪v,b⟫ = 0 by linarith only [hvc])).resolve_left
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  rw [vb,zero_mul,zero_add] at hbc
  exact ⟨ha,norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hbc).resolve_left
    (by positivity)))⟩

end
end Max.Hypotheses.PolyMax.Challenge.Folds
