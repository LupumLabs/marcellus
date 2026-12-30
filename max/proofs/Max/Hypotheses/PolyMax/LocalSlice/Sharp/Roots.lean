import Max.Hypotheses.PolyMax.LocalSlice.Sharp.Amplitude

/-! # Choosing the relative amplitude

A sufficiently large relative amplitude makes the prescribed grid the
entire real zero set, makes each point regular and excludes all real
zero directions of the leading term.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice.Sharp

open Electrostatics HarmonicJet Finset Polynomial Complex

set_option autoImplicit false
noncomputable section

variable {k : ℕ} {β : ℝ}

private theorem parts {P : ℝ[X]} (hb : 0 < β)
    {x : V} (h : model β P x = 0) :
    (poly P (plane 0 1 x)).re = 0 ∧ (poly P (plane 2 1 x)).re = 0 ∧
      (poly P (plane 0 1 x)).im + β * (poly P (plane 2 1 x)).im = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [model, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Pi.zero_apply] at h0 h1 h2
  exact ⟨h0, (mul_eq_zero.mp h2).resolve_left hb.ne', by linarith⟩

private theorem nodal_poly (a : Fin k → ℝ) (x y : ℝ) :
    poly (Lagrange.nodal univ a) (x + I * y) = product a 1 x y := by
  simp [poly, Lagrange.nodal, product, Polynomial.map_prod, eval_prod]

private theorem grid_regular {P : ℝ[X]} {x y : ℝ}
    (ha : (derivative P).eval x ≠ 0) (hb : β * (derivative P).eval y ≠ 0)
    (hc : (derivative P).eval x + β * (derivative P).eval y ≠ 0) :
    Function.Bijective (fderiv ℝ (model β P) (grid x y)) := by
  suffices h : Function.Injective (fderiv ℝ (model β P) (grid x y)) from
    ⟨h, (LinearMap.injective_iff_surjective (f := (fderiv ℝ (model β P)
      (grid x y)).toLinearMap)).mp h⟩
  intro v w eq
  rw [grid_deriv, grid_deriv] at eq
  funext j
  fin_cases j
  · exact mul_left_cancel₀ ha (congrFun eq 0)
  · exact mul_left_cancel₀ (neg_ne_zero.mpr hc) (congrFun eq 1)
  · exact mul_left_cancel₀ hb (congrFun eq 2)

/-- Any prescribed set of real coordinates works on both axes. -/
theorem regular_grid {a : Fin k → ℝ} (inj : Function.Injective a) :
    ∃ (P : ℝ[X]) (β : ℝ), P.natDegree = k ∧ P.coeff k = 1 ∧ 0 < β ∧
      (∀ x, model β (X^k) x = 0 → x = 0) ∧
      (∀ x, model β P x = 0 → ∃ i j, x = grid (a i) (a j)) ∧
      ∀ i j, model β P (grid (a i) (a j)) = 0 ∧
        Function.Bijective (fderiv ℝ (model β P) (grid (a i) (a j))) := by
  let P := Lagrange.nodal univ a
  have deg : P.natDegree = k := by simp [P]
  have monic : P.coeff k = 1 := by
    rw [← deg]
    exact Lagrange.nodal_monic.coeff_natDegree
  have roots (i : Fin k) : P.eval (a i) = 0 := Lagrange.eval_nodal_at_node (mem_univ i)
  let d i := (derivative P).eval (a i)
  have nz (i : Fin k) : d i ≠ 0 := by
    unfold d P
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i)]
    exact Lagrange.eval_nodal_not_at_node fun j hj => inj.ne (mem_erase.mp hj).1.symm
  let bad (ij : Fin k × Fin k) := -d ij.1 / d ij.2
  obtain ⟨c,hc⟩ := (Set.finite_range bad).bddAbove
  obtain ⟨β,large,flat⟩ := amplitude inj (max 0 c)
  have pos := (le_max_left _ _).trans_lt large
  refine ⟨P, β, deg, monic, pos, ?_, ?_, fun i j => ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨h0,h2,h⟩ := parts pos hx
    have poly_eq (i : Fin 3) : poly (X^k) (plane i 1 x) = product a 0 (x i) (x 1) := by
      simp [poly, plane_apply, product]
    rw [poly_eq] at h0 h2
    rw [poly_eq, poly_eq] at h
    have hz := flat 0 x h0 h2 h
    have e (j : Fin 3) : product a 0 (x j) (x 1) = ↑(x j^k) := by
      simp [product, hz]
    rw [e, ofReal_re] at h0 h2
    funext j
    fin_cases j
    · exact eq_zero_of_pow_eq_zero h0
    · exact hz
    · exact eq_zero_of_pow_eq_zero h2
  · intro x hx
    obtain ⟨h0,h2,h⟩ := parts pos hx
    simp only [P, plane_apply, nodal_poly] at h0 h2 h
    have hz := flat 1 x h0 h2 h
    have mem (i : Fin 3) (hi : (product a 1 (x i) (x 1)).re = 0) : ∃ l, x i = a l := by
      have hx : P.eval (x i) = 0 := by
        rw [← nodal_poly, hz, ofReal_zero, mul_zero, add_zero, poly_real, ofReal_re] at hi
        exact hi
      rw [show P = Lagrange.nodal univ a from rfl, Lagrange.eval_nodal, prod_eq_zero_iff] at hx
      obtain ⟨j,_,hj⟩ := hx
      exact ⟨j,sub_eq_zero.mp hj⟩
    obtain ⟨i,hi⟩ := mem 0 h0
    obtain ⟨j,hj⟩ := mem 2 h2
    refine ⟨i,j,funext fun l => ?_⟩
    fin_cases l
    · exact hi
    · exact hz
    · exact hj
  · rw [model_grid, roots, roots, mul_zero]
    funext l
    fin_cases l <;> rfl
  · refine grid_regular (nz i) (mul_ne_zero pos.ne' (nz j)) ?_
    intro h
    have eq : bad (i,j) = β := (div_eq_iff (nz j)).mpr (by change d i + β * d j = 0 at h; linarith)
    exact ((le_max_right _ _).trans_lt large).not_ge (hc ⟨(i,j),eq⟩)

end
end Max.Hypotheses.PolyMax.LocalSlice.Sharp
