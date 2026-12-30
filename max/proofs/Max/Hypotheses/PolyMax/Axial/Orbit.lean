import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Equilibrium circles about a line of charges

The weight sum at an off-axis equilibrium vanishes. Moving around the
circle normal to the line keeps all distances fixed, and hence preserves
the equilibrium. Connectedness of the circle rules out isolation.
-/

namespace Max.Hypotheses.PolyMax.Axial

open Electrostatics Finset Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def point (o u : Space) (t : ℝ) := o + t • u

theorem point_injective {u : Space} (o : Space) (hu : u ≠ 0) :
    Function.Injective (point o u) :=
  fun _ _ h => smul_left_injective ℝ hu (add_left_cancel h)

/-- The coordinate of the orthogonal projection onto the line. -/
def coord (o u x : Space) := ⟪u, x - o⟫ / ‖u‖ ^ 2

variable {ι : Type*} {p : ι → Space} {o u x : Space} {a : ι → ℝ}

theorem parametrize (line : Collinear ℝ (Set.range p)) :
    ∃ o u : Space, u ≠ 0 ∧ ∃ a : ι → ℝ, ∀ i, p i = point o u (a i) := by
  obtain ⟨o, u, h⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp line
  choose a ha using fun i => h (p i) (Set.mem_range_self i)
  by_cases hu : u = 0
  · obtain ⟨v, hv⟩ := exists_ne (0 : Space)
    exact ⟨o, v, hv, fun _ => 0, fun i => by simp [ha i, hu, point]⟩
  exact ⟨o, u, hu, a, fun i => by rw [ha i, vadd_eq_add, add_comm, point]⟩

variable [Fintype ι] {q : ι → ℝ}

/-- The equilibrium property propagates to the whole perpendicular circle. -/
theorem circle {z w : Space} (perp : ∀ i, ⟪z - p i, w⟫ = 0) (hw : w ≠ 0)
    (hx : Equilibrium p q (z + w)) {v : Space}
    (hv : ∀ i, ⟪z - p i, v⟫ = 0) (r : ‖v‖ = ‖w‖) : Equilibrium p q (z + v) := by
  have dist_eq (i) : dist (z + v) (p i) = dist (z + w) (p i) := by
    rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm, add_sub_right_comm z w,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, norm_add_sq_real, hv, perp, r]
  have cancel : ∑ i, weight p q (z + w) i = 0 := by
    have h := congrArg (fun y => ⟪y, w⟫) hx.2
    simp only [field, sum_inner, real_inner_smul_left, add_sub_right_comm z w,
      inner_add_left, perp, zero_add, ← sum_mul, inner_zero_left] at h
    exact (mul_eq_zero.mp h).resolve_right (inner_self_ne_zero.mpr hw)
  have eq : weight p q (z + v) = weight p q (z + w) := by
    funext i
    rw [weight, weight, dist_eq]
  refine ⟨fun i => dist_ne_zero.mp ((dist_eq i).trans_ne (dist_ne_zero.mpr (hx.1 i))), ?_⟩
  rw [field_eq, eq, cancel, zero_smul]
  simpa only [field_eq, cancel, zero_smul] using hx.2

private theorem isolated_on_sphere {L : Submodule ℝ Space}
    (dim : 1 < Module.finrank ℝ L) (w : L)
    (iso : ∀ᶠ v in 𝓝 w, ‖v‖ = ‖w‖ → v = w) : w = 0 := by
  by_contra ne
  obtain ⟨U, sub, op, mem⟩ := mem_nhds_iff.mp iso
  have con := isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank dim) (0 : L) ‖w‖
  have cover : Metric.sphere (0 : L) ‖w‖ ⊆ U ∪ {w}ᶜ := by
    intro v _
    rcases eq_or_ne v w with rfl | h
    · exact Or.inl mem
    exact Or.inr h
  have antipode : -w ≠ w := by
    intro h
    exact (show (-1 : ℝ) ≠ 1 by norm_num) (smul_left_injective ℝ ne (by simpa using h))
  obtain ⟨y, hy, hyU, hy'⟩ := con U {w}ᶜ op isOpen_compl_singleton cover
    ⟨w, by simp, mem⟩ ⟨-w, by simp, antipode⟩
  exact hy' (sub hyU (by simpa using hy))

/-- Every isolated equilibrium lies on any nondegenerate line containing
the sites. The argument works for arbitrary signs and also for zero charges. -/
theorem isolated_on_axis (hu : u ≠ 0) (hp : ∀ i, p i = point o u (a i))
    (hx : x ∈ isolatedLocus p q) : x = point o u (coord o u x) := by
  let z := point o u (coord o u x)
  let L := (ℝ ∙ u)ᗮ
  have dim : 1 < Module.finrank ℝ L := by
    have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu, show Module.finrank ℝ Space = 3 by simp [Space]] at h
    change 1 + Module.finrank ℝ L = 3 at h
    omega
  have orth : x - z ∈ L := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    unfold z point coord
    rw [← sub_sub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hn, sub_self]
  let w : L := ⟨x - z, orth⟩
  have center : z + (w : Space) = x := add_sub_cancel _ _
  have perp (v : L) (i) : ⟪z - p i, (v : Space)⟫ = 0 := by
    have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
    rw [hp, show z = o + coord o u x • u from rfl, point, add_sub_add_left_eq_sub,
      ← sub_smul, real_inner_smul_left, h, mul_zero]
  suffices w = 0 from sub_eq_zero.mp (congrArg (fun v : L => (v : Space)) this)
  by_contra ne
  apply ne
  apply isolated_on_sphere dim w
  have cont : Tendsto (fun v : L => z + (v : Space)) (𝓝 w) (𝓝 x) :=
    center ▸ (continuous_const.add continuous_subtype_val).continuousAt
  have hw : (w : Space) ≠ 0 := fun e => ne (Subtype.ext e)
  have eq : Equilibrium p q (z + (w : Space)) := by rw [center]; exact hx.1
  filter_upwards [cont.eventually hx.2] with v hv r
  exact Subtype.ext (add_left_cancel ((hv (circle (perp w) hw eq (perp v) r)).trans center.symm))

end
end Max.Hypotheses.PolyMax.Axial
