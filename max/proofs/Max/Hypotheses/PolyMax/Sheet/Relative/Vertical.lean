import Max.Hypotheses.PolyMax.Sheet.Relative.Differential

/-! # The triangular equations in the auxiliary directions

Once the spatial tangent is zero, the norm row determines the first
remaining coordinate. Each ratio row then determines one more coordinate,
since its diagonal derivative is twice a nonzero ratio times a positive
squared distance.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Relative

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {p : Fin n → Space} {q : Fin n → ℝ}
  {s : Signs n} {t : ℝ} {x : Space} {w z : Point j}

/-- Read a row of the Jacobian by differentiating along a line. -/
theorem along (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ)
    (z w : Point j) (a : Spatial ⊕ Ratio j) :
    HasDerivAt (fun r : ℝ => system p q j t (z + r • w) a)
      (fderiv ℝ (system p q j t) z w a) 0 := by
  have line : HasDerivAt (fun r : ℝ => z + r • w) w 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add z
  have d := (differentiable_system p q j t (z + (0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt 0 line
  have e := (hasFDerivAt_apply (𝕜 := ℝ) a _).comp_hasDerivAt 0 d
  simpa only [zero_smul,add_zero,Function.comp_def,ContinuousLinearMap.proj_apply] using! e

private theorem first_row (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ)
    (z : Point j) (zero : project j w = 0) :
    fderiv ℝ (system p q j t) z w (.inl none) = w.1 none := by
  have spatial (k : Fin 3) : w.1 (some k) = 0 := congrArg (fun y : Space => y k) zero
  have d := along p q t z w (.inl none)
  simp only [system_norm,Prod.fst_add,Prod.smul_fst,Pi.add_apply,Pi.smul_apply,spatial,
    smul_eq_mul,mul_zero,add_zero] at d
  apply d.unique
  simpa only [one_mul] using ((((hasDerivAt_id' (0 : ℝ)).mul_const (w.1 none)).const_add
    (z.1 none)).sub_const (∑ k, z.1 (some k)^2))

private theorem next_row (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ)
    (z : Point j) (zero : w.1 = 0) (i : Ratio j) :
    fderiv ℝ (system p q j t) z w (.inr i) =
      2 * z.2 i * w.2 i * D p j t z i.val := by
  have fixed (r : ℝ) (k : Fin n) : D p j t (z + r • w) k = D p j t z k := by
    simp [D,zero]
  have d := along p q t z w (.inr i)
  simp only [system_ratio, fixed,Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul] at d
  apply d.unique
  have scalar := ((hasDerivAt_id' (0 : ℝ)).mul_const (w.2 i)).const_add (z.2 i)
  simpa using (((scalar.pow 2).mul_const (D p j t z i.val)).sub_const (D p j t z j))

theorem vertical (ht : 0 < t) (zero : project j w = 0)
    (first : fderiv ℝ (system p q j t) (lift p j t s x) w (.inl none) = 0)
    (last : ∀ i, fderiv ℝ (system p q j t) (lift p j t s x) w (.inr i) = 0) :
    w = 0 := by
  have left : w.1 = 0 := by
    funext a
    cases a with
    | none => exact (first_row p q t _ zero).symm.trans first
    | some k => exact congrArg (fun y : Space => y k) zero
  refine Prod.ext left (funext fun i => ?_)
  have eq := last i
  rw [next_row p q t _ left,D_lift] at eq
  exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right
    (Soft.square_pos p ht.ne' x i.val).ne')).resolve_left
      (mul_ne_zero two_ne_zero (ratio_ne ht p s x i))

end
end Max.Hypotheses.PolyMax.Sheet.Relative
