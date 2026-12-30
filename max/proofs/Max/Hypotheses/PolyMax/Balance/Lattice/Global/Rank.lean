import Max.Hypotheses.PolyMax.Balance.Lattice.Global.Family

/-! # The parameter rank of the meridional and axial systems -/

namespace Max.Hypotheses.PolyMax.Balance.Lattice.Family

open Electrostatics

set_option autoImplicit false
noncomputable section

variable {m : ℕ} (D : Family m) {x : Space}

private theorem diff (h : D.Away x) (b : Bool) (t : ℝ × ℝ) :
    DifferentiableAt ℝ (fun y => D.equations b y x) t :=
  ((D.smooth h b t).differentiableAt one_ne_zero).comp t (f := fun y => (y,x)) (by fun_prop)

private theorem line (h : D.Away x) (b : Bool) (t w : ℝ × ℝ) :
    ∃ v : ℝ × ℝ, ∀ a : ℝ, D.equations b (t + a • v) x = D.equations b t x + a • w := by
  let P := x 1 - D.s * D.i
  let Q := x 1 - D.s * D.j
  have ne : P - Q ≠ 0 := by
    apply sub_ne_zero.mpr
    exact fun e => D.distinct (Fin.ext (by
      have h := mul_left_cancel₀ D.pos.ne' (sub_right_injective e)
      exact_mod_cast h))
  let A := (w.1-w.2*Q) / (P-Q)
  let B := w.2-A
  have y : A*P+B*Q=w.1 := by
    have e : A*(P-Q) = w.1-w.2*Q := div_mul_cancel₀ _ ne
    unfold B
    linarith
  have s : A+B=w.2 := by unfold B; ring
  let d := dist x (D.p (.inr D.i)) ^ 3
  let e := dist x (D.p (.inr D.j)) ^ 3
  have nd : d ≠ 0 := pow_ne_zero _ (dist_ne_zero.mpr (h _))
  have ne : e ≠ 0 := pow_ne_zero _ (dist_ne_zero.mpr (h _))
  refine ⟨(A*d,B*e),fun a => ?_⟩
  rw [parameter,parameter D x b t]
  have l : (t.1 + a*(A*d))/d = t.1/d + a*A := by field_simp
  have r : (t.2 + a*(B*e))/e = t.2/e + a*B := by field_simp
  change _ + (((t.1+a*(A*d))/d)*P + ((t.2+a*(B*e))/e)*Q,
    (t.1+a*(A*d))/d + (t.2+a*(B*e))/e) =
    _ + (t.1/d * P + t.2/e * Q,t.1/d + t.2/e) + _
  rw [l,r]
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    linear_combination a*y
  · simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    linear_combination a*s

theorem param_rank (h : D.Away x) (b : Bool) (t : ℝ × ℝ) :
    Function.Surjective (fderiv ℝ (fun y => D.equations b y x) t) := by
  intro w
  obtain ⟨v,hv⟩ := D.line h b t w
  have d := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add t
  rw [one_smul] at d
  have f := (D.diff h b t).hasFDerivAt
  have base : t+(0:ℝ) • v = t := by simp
  have g := (show HasFDerivAt (fun y => D.equations b y x)
    (fderiv ℝ (fun y => D.equations b y x) t) (t+(0:ℝ) • v) from base.symm ▸ f)
  have k := ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add (D.equations b t x)
  rw [one_smul] at k
  have e : HasDerivAt (fun a : ℝ => D.equations b (t + a • v) x) w 0 :=
    k.congr_of_eventuallyEq (Filter.Eventually.of_forall hv)
  have z := g.comp_hasDerivAt 0 d
  exact ⟨v,z.unique e⟩

theorem axial_rank (h : D.Away x) (t : ℝ × ℝ) :
    Function.Surjective (fderiv ℝ (fun y => D.Y y x) t) := by
  intro w
  obtain ⟨v,hv⟩ := D.param_rank h false t (w,0)
  have d := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp t
    (D.diff h false t).hasFDerivAt
  change HasFDerivAt (fun y => D.Y y x) _ _ at d
  refine ⟨v,?_⟩
  rw [d.fderiv,ContinuousLinearMap.comp_apply,hv]
  rfl

end
end Max.Hypotheses.PolyMax.Balance.Lattice.Family
