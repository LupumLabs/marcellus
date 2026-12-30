import Max.Hypotheses.PolyMax.Energy.RootTest.Chart
import Max.Hypotheses.PolyMax.Splitting.Coulomb
import Max.Hypotheses.PolyMax.Splitting.Planar

/-! # Nonvanishing of the field derivative in the site plane

A nonzero symmetric trace-free derivative cannot kill an entire
plane. At a planar root the normal eigenvalue is the sum of the
inverse-cube weights.
-/

namespace Max.Hypotheses.PolyMax.Strength

open Electrostatics Filter Topology Set MeasureTheory AffineSubspace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q e : Fin n → ℝ} {x : Space}

/-- A nonzero spatial derivative acts nontrivially on the plane. -/
theorem exists_planar_derivative (off : ∀ i, x ≠ p i)
    (dim : Module.finrank ℝ (vectorSpan ℝ (range p)) = 2)
    (nz : fderiv ℝ (field p q) x ≠ 0) :
    ∃ u ∈ vectorSpan ℝ (range p), fderiv ℝ (field p q) x u ≠ 0 := by
  have bound := Energy.RootTest.ker_bound (symmetric_fderiv_field off q)
    (trace_fderiv_field off q) nz
  by_contra! h
  have sub : vectorSpan ℝ (range p) ≤ LinearMap.ker (fderiv ℝ (field p q) x).toLinearMap :=
    fun u hu => LinearMap.mem_ker.mpr (h u hu)
  have small := (Submodule.finrank_mono sub).trans bound
  omega

namespace RankOne

theorem displacement (mem : x ∈ affineSpan ℝ (range p)) (i : Fin n) :
    x - p i ∈ vectorSpan ℝ (range p) := by
  have eq := vsub_mem_direction mem (mem_affineSpan ℝ (mem_range_self i))
  rwa [direction_affineSpan,vsub_eq_sub] at eq

theorem nonempty (mem : x ∈ affineSpan ℝ (range p)) : Nonempty (Fin n) := by
  by_contra! h
  have e : affineSpan ℝ (range p) ≤ ⊥ := affineSpan_le.mpr (by rw [range_eq_empty]; simp)
  exact notMem_bot ℝ Space _ (e mem)

theorem derivative_mem (off : ∀ i, x ≠ p i) (mem : x ∈ affineSpan ℝ (range p))
    (q : Fin n → ℝ) {u : Space} (hu : u ∈ vectorSpan ℝ (range p)) :
    fderiv ℝ (field p q) x u ∈ vectorSpan ℝ (range p) := by
  rw [fderiv_field off,jacobian_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.sub_mem _
    (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ (displacement mem i))

end RankOne

/-- On the site plane, nonzero total inverse-cube weight gives a
nonzero eigenvalue in the normal direction. -/
theorem fderiv_ne_of_weight_sum (off : ∀ i, x ≠ p i)
    (mem : x ∈ affineSpan ℝ (range p)) (dim : Module.finrank ℝ (vectorSpan ℝ (range p)) = 2)
    (sum : ∑ i, weight p q x i ≠ 0) : fderiv ℝ (field p q) x ≠ 0 := by
  obtain ⟨v,unit,plane⟩ := PlaneTarget.normal (vectorSpan ℝ (range p))
    (by rw [dim]; simp [Space])
  have ortho (i) : ⟪x - p i,v⟫ = 0 := by
    have d := RankOne.displacement mem i
    rwa [plane,Submodule.mem_orthogonal_singleton_iff_inner_left] at d
  have ev : fderiv ℝ (field p q) x v = (∑ i,weight p q x i) • v := by
    simp only [fderiv_field off,jacobian_apply,ortho,mul_zero,zero_smul,sub_zero,
      Finset.sum_smul,weight]
  intro h
  rw [h,zero_apply] at ev
  exact (smul_ne_zero sum (show v ≠ 0 by intro eq; simp [eq] at unit)) ev.symm

/-- The sign-definite case needs no extra condition on the weights. -/
theorem fderiv_ne_of_same_sign (off : ∀ i, x ≠ p i)
    (mem : x ∈ affineSpan ℝ (range p)) (dim : Module.finrank ℝ (vectorSpan ℝ (range p)) = 2)
    (sgn : (∀ i, 0 < q i) ∨ (∀ i, q i < 0)) : fderiv ℝ (field p q) x ≠ 0 := by
  haveI := RankOne.nonempty mem
  apply fderiv_ne_of_weight_sum off mem dim
  rcases sgn with pos | neg
  · exact (Finset.sum_pos (fun i _ => div_pos (pos i)
      (pow_pos (dist_pos.mpr (off i)) 3)) Finset.univ_nonempty).ne'
  · exact (Finset.sum_neg (fun i _ => div_neg_of_neg_of_pos (neg i)
      (pow_pos (dist_pos.mpr (off i)) 3)) Finset.univ_nonempty).ne

end
end Max.Hypotheses.PolyMax.Strength
