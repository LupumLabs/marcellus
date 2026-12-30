import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Primary.Avoid

/-! # The augmented equations away from a zero Jacobian -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Primary

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p a : Sites n} {q : Fin n → ℝ} {x v B : Space}
  {path : ℝ → Sites n} {t c : ℝ}

theorem multiple (crit : Critical (p,q) x v) (nz : jacobian p q x ≠ 0)
    (ker : jacobian p q x B = 0) : ∃ r : ℝ, B = r • v := by
  have bal : Balanced (jacobian p q x) := by
    rw [← fderiv_field crit.root.1]
    exact ⟨symmetric_fderiv_field crit.root.1 q,trace_fderiv_field crit.root.1 q⟩
  obtain ⟨k,onto⟩ := bal.rows nz
  let T := ((rows k).comp (jacobian p q x)).toLinearMap
  have dim : Module.finrank ℝ (LinearMap.ker T) = 1 := by
    have eq := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_prod] at eq
    norm_num [Space] at eq
    omega
  have mem {u : Space} (hu : jacobian p q x u = 0) : u ∈ LinearMap.ker T :=
    LinearMap.mem_ker.mpr ((congrArg (rows k) hu).trans (map_zero _))
  let w : LinearMap.ker T := ⟨v,mem crit.ker⟩
  have ne : w ≠ 0 := fun e => crit.ne (congrArg Subtype.val e)
  obtain ⟨r,eq⟩ := (finrank_eq_one_iff_of_nonzero' w ne).mp dim ⟨B,mem ker⟩
  exact ⟨r,congrArg Subtype.val eq.symm⟩

private theorem multiplier (crit : Critical (p,q) x v)
    (flat : Flat (fun u => c*(‖u‖^2-1) + ⟪jacobian p q x u,B⟫) v) :
    c = 0 ∧ jacobian p q x B = 0 := by
  let J := jacobian p q x
  have eq (u : Space) : c*(2*⟪v,u⟫) + ⟪J u,B⟫ = 0 := by
    have df := fixed_line v u
    have left := (df.norm_sq.sub_const 1).const_mul c
    have dj : HasFDerivAt J J (v+(0:ℝ) • u) := J.hasFDerivAt
    have right := (dj.comp_hasDerivAt (0:ℝ) df).inner ℝ (hasDerivAt_const 0 B)
    simpa only [zero_smul,add_zero,inner_zero_right,zero_add] using
      (left.add right).unique (flat _ (by simp) df.differentiableAt)
  have hc : c = 0 := by
    have h := eq v
    rw [show J v = 0 from crit.ker,real_inner_self_eq_norm_sq,crit.unit,inner_zero_left] at h
    linarith
  have h := eq (J B)
  rw [hc,zero_mul,zero_add] at h
  change ⟪jacobian p q x (J B),B⟫ = 0 at h
  rw [jacobian_symm (p,q) x crit.root.1] at h
  exact ⟨hc,(inner_self_eq_zero (𝕜 := ℝ)).mp h⟩

theorem rank (sm : ContDiff ℝ 1 path) (hq : ∀ i, q i ≠ 0)
    (ne : ∃ i j, (a+path t) i ≠ (a+path t) j)
    (crit : Critical (a+path t,q) x v) (nz : jacobian (a+path t) q x ≠ 0) :
    Function.Surjective (fderiv ℝ (FixedFolds.family path q) (a,t,x,v)) := by
  apply Folds.onto
  intro φ kill
  obtain ⟨c,A,B,form⟩ := coordinates φ
  have d := (FixedFolds.family_smooth (q := q) sm (a,t,x,v) crit.root.1).differentiableAt one_ne_zero
  have flat := pullback d kill (g := fun u : Space => (a,t,x,u)) (by fun_prop) (a := v) rfl
  have mv : Flat (fun u => c*(‖u‖^2-1) + ⟪jacobian (a+path t) q x u,B⟫) v := by
    simpa only [FixedFolds.family,system,travel,test,form,crit.root.2,inner_zero_left,add_zero]
      using flat
  obtain ⟨hc,kb⟩ := multiplier crit mv
  obtain ⟨r,rfl⟩ := multiple crit nz kb
  have vary := pullback d kill (g := fun u : Sites n => (u-path t,t,x,v))
    (by fun_prop) (a := a + path t) (by simp)
  obtain ⟨_,_,hne⟩ := ne
  obtain ⟨ha,hb⟩ := no_repeated (a := A) (c := r) hne hq crit (by
    simpa only [FixedFolds.family,system,travel,test,form,hc,zero_mul,zero_add,
      sub_add_cancel] using vary)
  rintro ⟨s,y,w⟩
  simp [form,hc,ha,hb]

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Primary
