import Max.Hypotheses.PolyMax.Parabola.Turn

/-! # A degenerate equilibrium of five charges on a parabola

Five charges sit on the parabola at the parameters -2, -1, 1/5, 1 and 3.
Each is its parameter times the cube of its distance to the point (0,0,1),
divided by the derivative of the nodal polynomial at the parameter. Their
signs are -, +, +, -, +. The weights at that point kill 1, t and t², so it
is an equilibrium off the plane. The Hankel determinant of charge over the
fifth power of distance vanishes there, so the equilibrium is degenerate.
The data are those of the strict turn in `docs/maxwell-projective-turns.typ`.
Only the degeneracy is proved here, not that the cubic coefficient turns.
-/

namespace Max.Hypotheses.PolyMax.Parabola.Singular

open Electrostatics Polynomial Set
open scoped Classical

set_option autoImplicit false
noncomputable section

open Challenge Projective.Moments Finset

/-- Five parameters on the parabola. -/
def nodes : Fin 5 → ℝ := ![-2, -1, 1/5, 1, 3]

/-- Charges whose weights at the point (0,0,1) are t / D'(t). -/
def charges : Fin 5 → ℝ :=
  ![-2/33 * 21 ^ (3/2 : ℝ), 5/48 * 3 ^ (3/2 : ℝ), 125/3696 * (651/625) ^ (3/2 : ℝ),
    -5/48 * 3 ^ (3/2 : ℝ), 3/112 * 91 ^ (3/2 : ℝ)]

private def weights : Fin 5 → ℝ := ![-2/33, 5/48, 125/3696, -5/48, 3/112]

private def values : Fin 5 → ℝ := ![21, 3, 651/625, 3, 91]

private theorem charges_eq (j : Fin 5) : charges j = weights j * values j ^ (3/2 : ℝ) := by
  fin_cases j <;> rfl

private theorem values_pos (j : Fin 5) : 0 < values j := by
  fin_cases j <;> norm_num [values]

private theorem eval_nodes (j : Fin 5) :
    (quartic !₂[(0:ℝ),0,1]).eval (nodes j) = values j := by
  fin_cases j <;> simp [quartic,nodes,values] <;> norm_num

private theorem weight_eq (j : Fin 5) : charges j / values j ^ (3/2 : ℝ) = weights j := by
  rw [charges_eq,mul_div_assoc,div_self (Real.rpow_pos_of_pos (values_pos j) _).ne',mul_one]

/-- The parameters increase. -/
theorem nodes_strictMono : StrictMono nodes := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  fin_cases i <;> simp [nodes] <;> norm_num

/-- Every charge is nonzero. -/
theorem charges_ne (j : Fin 5) : charges j ≠ 0 := by
  rw [charges_eq]
  refine mul_ne_zero ?_ (Real.rpow_pos_of_pos (values_pos j) _).ne'
  fin_cases j <;> norm_num [weights]

/-- The point above the vertex is an equilibrium off the plane. -/
theorem mem_outside : !₂[(0:ℝ),0,1] ∈ outside nodes charges := by
  have off : (!₂[(0:ℝ),0,1] : Space) 2 ≠ 0 := one_ne_zero
  refine mem_outside_iff.mpr ⟨off,⟨(shape _).1,(shape _).2,positive off,fun m hm => ?_⟩,
    cubic_zero _,?_⟩
  · have term (j : Fin 5) : charges j * nodes j ^ m /
        (quartic !₂[(0:ℝ),0,1]).eval (nodes j) ^ (3/2 : ℝ) = weights j * nodes j ^ m := by
      rw [eval_nodes,mul_div_right_comm,weight_eq]
    rw [sum_congr rfl fun j _ => term j,Fin.sum_univ_five]
    interval_cases m <;> simp [weights,nodes] <;> norm_num
  · rw [heightSq_quartic]
    simp

/-- The Hessian of the potential of these five charges is degenerate at the point
above the vertex. -/
theorem degenerate :
    ¬HasNondegenerateHessianAt (potential charges (site ∘ nodes)) !₂[(0:ℝ),0,1] := by
  rw [hessian_iff_hankel mem_outside,not_not]
  have entry (m k : Fin 3) : hankel nodes charges !₂[(0:ℝ),0,1] m k =
      ∑ j, weights j * nodes j ^ ((m : ℕ) + k) / values j := by
    rw [hankel,Matrix.of_apply]
    refine sum_congr rfl fun j _ => ?_
    have five : dist !₂[(0:ℝ),0,1] (site (nodes j)) ^ 5 = values j ^ (3/2 : ℝ) * values j := by
      rw [← eval_nodes j,cube,eval_quartic]
      ring
    have p := (Real.rpow_pos_of_pos (values_pos j) (3/2 : ℝ)).ne'
    have v := (values_pos j).ne'
    rw [five,← weight_eq j]
    field_simp
  rw [Matrix.det_fin_three]
  simp only [entry,Fin.sum_univ_five]
  simp [weights,nodes,values]
  norm_num

end
end Max.Hypotheses.PolyMax.Parabola.Singular
