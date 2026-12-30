import Max.Hypotheses.PolyMax.Meridian.Dual.Approximation
import Max.Hypotheses.PolyMax.Meridian.Dual.Isolation

/-! # Sharp component counts from an off-axis meridian count

Orthogonal projection of the sites gives affine numerators over
inverse-cube distance profiles. Isolated zeros admit the sharp bound
even on lines through sites and with coincident projected profiles.
Positive charges and a nonorthogonal test vector ensure isolation.
-/

namespace Max.Hypotheses.PolyMax.Meridian

open Electrostatics Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {e v : Space}

private theorem line_distance (a y : Space) (unit : ‖e‖ = 1) (t : ℝ) :
    dist (a + t • e) y ^ 2 =
      (⟪y-a,e⟫ - t)^2 + ‖(y-a) - ⟪y-a,e⟫ • e‖^2 := by
  rw [dist_comm, dist_eq_norm, ← sub_sub]
  simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul, unit, mul_one,
    Real.norm_eq_abs, sq_abs]
  ring

/-- A bound for signed charges and any test vector, counting
only the off-site roots isolated along the line. -/
theorem count_component_isolated (a : Space) (unit : ‖e‖ = 1)
    (T : Finset ℝ)
    (zeros : ∀ t ∈ T, (∀ i, a + t • e ≠ p i) ∧ ⟪field p q (a + t • e), v⟫ = 0)
    (isolated : ∀ t ∈ T, ∀ᶠ s in 𝓝[≠] t, ⟪field p q (a + s • e), v⟫ ≠ 0) :
    T.card ≤ 2*n - 1 := by
  let c (i : Fin n) := ⟪p i - a,e⟫
  let b (i : Fin n) := ‖(p i - a) - c i • e‖
  let A (i : Fin n) := q i * ⟪a - p i,v⟫
  let B (i : Fin n) := q i * ⟪e,v⟫
  have square (i) (t : ℝ) :
      (c i - t)^2 + b i ^ 2 = dist (a + t • e) (p i) ^ 2 :=
    (line_distance a (p i) unit t).symm
  have total (t : ℝ) : Dual.profile c b A B t = ⟪field p q (a + t • e),v⟫ := by
    rw [Dual.profile, field, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [Dual.kernel, square, Real.sqrt_sq dist_nonneg, real_inner_smul_left, weight,
      add_sub_right_comm, inner_add_left, real_inner_smul_left]
    unfold A B
    simp only [div_eq_mul_inv]
    ring
  refine Dual.count_isolated c b A B T (fun t ht => ⟨?_, (total t).trans (zeros t ht).2⟩) ?_
  · intro i
    rw [square]
    exact sq_pos_of_pos (dist_pos.mpr ((zeros t ht).1 i))
  intro t ht
  exact (isolated t ht).mono fun s nz z => nz ((total s).symm.trans z)

/-- Sharp line bound for a positive charge array. Sites on
the line are omitted and repetitions of site positions are allowed. -/
theorem count_component (pos : ∀ i, 0 < q i) (a : Space)
    (unit : ‖e‖ = 1) (he : 0 < ⟪e, v⟫) (T : Finset ℝ)
    (zeros : ∀ t ∈ T, (∀ i, a + t • e ≠ p i) ∧ ⟪field p q (a + t • e), v⟫ = 0) :
    T.card ≤ 2*n - 1 :=
  count_component_isolated a unit T zeros (fun t _ => line_isolated p pos a unit he t)

end
end Max.Hypotheses.PolyMax.Meridian
