import Max.Hypotheses.Electrostatics.MirrorSupport

/-! # Four coplanar unit charges defeat a span-free minimum -/

namespace Max.Hypotheses.Electrostatics.PlanarSquare

open MirrorArc (Point)
open AffineSubspace EuclideanGeometry

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def sites : Fin 4 → Point := ![!₂[1, 0, 0], !₂[-1, 0, 0], !₂[0, 1, 0], !₂[0, -1, 0]]

def signs : Fin 4 → ℝ := ![1, 1, -1, -1]

theorem exceptional (t : ℝ) : Exceptional sites signs !₂[0, 0, t] := by
  have sq (i : Fin 4) : dist !₂[0, 0, t] (sites i) ^ 2 = 1 + t ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> norm_num [sites, Real.dist_eq, sq_abs]
  have hw (i) : weight sites signs !₂[0, 0, t] i = signs i / (√(1 + t ^ 2)) ^ 3 := by
    rw [weight, ← sq i, Real.sqrt_sq dist_nonneg]
  rw [exceptional_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i he
    have h := sq i
    rw [he, dist_self] at h
    nlinarith [sq_nonneg t]
  · simp only [Fin.sum_univ_four, hw]
    norm_num [signs]
    ring
  · simp only [Fin.sum_univ_four, hw]
    ext j
    fin_cases j <;> norm_num [sites, signs]

theorem four_coplanar :
    Function.Injective sites ∧ (∀ i, |signs i| = 1) ∧
    affineSpan ℝ (Set.range sites) ≠ ⊤ ∧ Set.Infinite {p | Exceptional sites signs p} := by
  have inj : Function.Injective sites := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [sites, PiLp.ext_iff, Fin.forall_fin_succ]
  have axis : Function.Injective (fun t : ℝ => (!₂[0, 0, t] : Point)) :=
    fun _ _ h => congrArg (fun p : Point => p 2) h
  have inf : Set.Infinite {p | Exceptional sites signs p} := by
    apply (Set.infinite_range_of_injective axis).mono
    rintro _ ⟨t, rfl⟩
    exact exceptional t
  refine ⟨inj, by intro i; fin_cases i <;> norm_num [signs], ?_, inf⟩
  intro span
  let a : Point := !₂[0, 0, 1]
  let b : Point := !₂[0, 0, -1]
  have h : affineSpan ℝ (Set.range sites) ≤ perpBisector a b := by
    apply affineSpan_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_perpBisector_iff_dist_eq', ← sq_eq_sq₀ dist_nonneg dist_nonneg,
      EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> norm_num [sites, a, b, Real.dist_eq]
  rw [span] at h
  have eq := left_mem_perpBisector.mp (h (mem_top ℝ Point a))
  norm_num [a, b, PiLp.ext_iff, Fin.forall_fin_succ] at eq

end
end Max.Hypotheses.Electrostatics.PlanarSquare
