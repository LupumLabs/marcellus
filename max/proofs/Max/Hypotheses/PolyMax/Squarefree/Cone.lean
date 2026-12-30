import Max.Hypotheses.PolyMax.Squarefree.Family

/-! # Quantitative exclusion near a transverse real plane

On the sphere, the sum of the two absolute field components and the distance
to the plane is strictly positive. Homogeneity transports this bound to a
cone, and the little-o remainder permits passage to the original field.
-/

namespace Max.Hypotheses.PolyMax

open MvPolynomial Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x v w : Space} {k : ℕ}
  {P : MvPolynomial (Fin 3) ℝ}

/-- The tangential components dominate the indicated power of distance in
an entire conical neighborhood of the punctured plane. -/
def SliceBound (f : Space → Space) (x v w : Space) (k : ℕ) (c : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 (0 : Space), ∀ z ∈ Submodule.span ℝ {v, w}, dist y z ≤ c * ‖y‖ →
    c * ‖y‖ ^ k ≤ |⟪f (x + y), v⟫| + |⟪f (x + y), w⟫|

theorem SliceBound.excludes {c : ℝ} (h : SliceBound f x v w k c) (hc : 0 < c) :
    ∀ᶠ y in 𝓝 (0 : Space), f (x + y) = 0 → y ≠ 0 →
      ∀ z ∈ Submodule.span ℝ {v, w}, c * ‖y‖ < dist y z := by
  filter_upwards [h] with y hy
  intro eq ne z hz
  by_contra! le
  have a := hy z hz le
  rw [eq, inner_zero_left, inner_zero_left, abs_zero, zero_add] at a
  exact (mul_pos hc (pow_pos (norm_pos_iff.mpr ne) k)).not_ge a

namespace PrincipalPotential

private theorem sphere_min (h : PrincipalPotential H k P) (a : Principal f x H k)
    (plane : HarmonicForm.Transverse P v w) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Space, ‖u‖ = 1 →
      3 * c ≤ |⟪H u, v⟫| + |⟪H u, w⟫| + Metric.infDist u (Submodule.span ℝ {v, w}) := by
  let S := Submodule.span ℝ {v, w}
  let g (u : Space) := |⟪H u, v⟫| + |⟪H u, w⟫| + Metric.infDist u S
  have cont : Continuous H := continuous_iff_continuousAt.mpr fun u => (a.analytic u).continuousAt
  have cd : Continuous (fun y => Metric.infDist y (S : Set Space)) :=
    Metric.continuous_infDist_pt _
  have part (z : Space) : Continuous (fun u => |⟪H u, z⟫|) :=
    (cont.inner (continuous_const (y := z))).abs
  have cg : Continuous g := ((part v).add (part w)).add cd
  obtain ⟨u, hu, least⟩ := (isCompact_sphere (0 : Space) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) cg.continuousOn
  have pos : 0 < g u := by
    by_contra! le
    have ni : 0 ≤ Metric.infDist u S := Metric.infDist_nonneg
    change |⟪H u, v⟫| + |⟪H u, w⟫| + Metric.infDist u S ≤ 0 at le
    have nv := abs_nonneg ⟪H u, v⟫
    have nw := abs_nonneg ⟪H u, w⟫
    have dv : ⟪H u, v⟫ = 0 := abs_eq_zero.mp (by linarith)
    have dw : ⟪H u, w⟫ = 0 := abs_eq_zero.mp (by linarith)
    have mem : u ∈ S := (S.closed_of_finiteDimensional.mem_iff_infDist_zero
      ⟨0, S.zero_mem⟩).mpr (by linarith)
    obtain ⟨t, s, eq⟩ := Submodule.mem_span_pair.mp mem
    rw [add_comm] at eq
    obtain ⟨hs, ht⟩ := h.transverse_real (s := s) (t := t) plane (by rwa [eq]) (by rwa [eq])
    simp [← eq, hs, ht] at hu
  refine ⟨g u / 3, by positivity, fun y hy => ?_⟩
  rw [show 3 * (g u / 3) = g u by ring]
  exact least (mem_sphere_zero_iff_norm.mpr hy)

private theorem component_error (a b v : Space) :
    |⟪a, v⟫| - |⟪b, v⟫| ≤ ‖b - a‖ * ‖v‖ := by
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [abs_sub_comm, ← inner_sub_left]
  exact abs_real_inner_le_norm _ _

/-- The original analytic field has a uniform order bound in a cone around
the chosen transverse plane. The constant can depend on the equilibrium. -/
theorem slice_bound (h : PrincipalPotential H k P) (a : Principal f x H k)
    (plane : HarmonicForm.Transverse P v w) : ∃ c > 0, SliceBound f x v w k c := by
  obtain ⟨c, hc, lower⟩ := h.sphere_min a plane
  let S := Submodule.span ℝ {v, w}
  let D := ‖v‖ + ‖w‖ + 1
  have hd : 0 < D := by unfold D; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [a.error.bound (div_pos hc hd)] with y rem
  intro z hz close
  by_cases zero : y = 0
  · rw [zero, norm_zero, zero_pow a.pos.ne', mul_zero]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  have ny := norm_pos_iff.mpr zero
  let u := ‖y‖⁻¹ • y
  have nu : ‖u‖ = 1 := by simp [u, norm_smul, ny.ne']
  have near : Metric.infDist u S ≤ c := by
    refine (Metric.infDist_le_dist_of_mem (S.smul_mem ‖y‖⁻¹ hz)).trans ?_
    rw [dist_smul₀, norm_inv, Real.norm_of_nonneg ny.le, inv_mul_le_iff₀ ny, mul_comm ‖y‖]
    exact close
  have low : 2 * c ≤ |⟪H u, v⟫| + |⟪H u, w⟫| := by
    have lo := lower u nu
    change 3 * c ≤ _ + Metric.infDist u S at lo
    linarith
  have top := mul_le_mul_of_nonneg_left low (pow_nonneg ny.le k)
  have scale : ‖y‖ ^ k • H u = H y := by
    rw [← a.hom, smul_inv_smul₀ ny.ne' y]
  rw [mul_add, ← abs_of_nonneg (pow_nonneg ny.le k), ← abs_mul, ← abs_mul,
    ← real_inner_smul_left, ← real_inner_smul_left, scale, abs_of_nonneg (pow_nonneg ny.le k)] at top
  rw [Real.norm_of_nonneg (pow_nonneg ny.le k)] at rem
  have err : ‖f (x + y) - H y‖ * (‖v‖ + ‖w‖) ≤ c * ‖y‖ ^ k := by
    calc
      _ ≤ c / D * ‖y‖ ^ k * D := mul_le_mul rem (by unfold D; linarith)
        (by positivity) (by positivity)
      _ = _ := by field_simp
  linarith [component_error (H y) (f (x + y)) v, component_error (H y) (f (x + y)) w]

end PrincipalPotential
end
end Max.Hypotheses.PolyMax
