import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSlope
import Max.Hypotheses.PolyMax.Splitting.Coulomb

/-! # A signed chart for the entire scalar height interval

Choose the rank-one update once. Shrink the interval to keep its
determinant away from zero and of one sign. No lower bound on the
determinant of the original physical field is required.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedChart

open Electrostatics Level RayChart RayEnd RayCapacity RayTransverse RayDirection
open JointMixedSlope
open Set Filter Topology Metric
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c x : Space}
  {e : OpenPartialHomeomorph Space Space} {L : Space →L[ℝ] ℝ}

theorem choose (off : ∀ i, x ≠ p i) (tr : Transverse p q c x) :
    ∃ (L : Space →L[ℝ] ℝ) (e : OpenPartialHomeomorph Space Space), x ∈ e.source ∧
      (∀ y, e y = shift p q c L y) ∧ (matrix p q c L x).det ≠ 0 := by
  obtain ⟨L,b⟩ := tr
  let u := ContinuousLinearMap.isUnit_iff_bijective.mpr b
  let D := ContinuousLinearEquiv.ofUnit u.unit
  have diff : HasStrictFDerivAt (shift p q c L) (D : Space →L[ℝ] Space) x := by
    rw [show (D : Space →L[ℝ] Space) = _ from u.unit_spec,fderiv_field off]
    exact (hasStrictFDerivAt_field off).add (L.hasStrictFDerivAt.smul_const c)
  exact ⟨L,diff.toOpenPartialHomeomorph _,diff.mem_toOpenPartialHomeomorph_source,
    fun _ => rfl,(det_ne_iff_bijective _).mpr b⟩

theorem interval (off : ∀ i, x ≠ p i) (hx : x ∈ e.source)
    (form : ∀ y, e y = shift p q c L y) (nz : (matrix p q c L x).det ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), let y := e.symm (axis e x c t)
      0 < (matrix p q c L x).det * (matrix p q c L y).det ∧
      HasDerivAt (height e x c L)
        ((fderiv ℝ (field p q) y).det / (matrix p q c L y).det) t := by
  have smooth : ContDiffAt ℝ 1 (field p q) x := (analyticAt_field off q).contDiffAt
  have ct : ContinuousAt (fun y => (matrix p q c L x).det * (matrix p q c L y).det) x :=
    continuousAt_const.mul (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((smooth.continuousAt_fderiv one_ne_zero).add continuousAt_const))
  have good := ct.eventually (lt_mem_nhds (mul_self_pos.mpr nz))
  have start : axis e x c 0 ∈ e.target := by simpa [axis] using e.map_source hx
  have ax : Continuous (axis e x c) := by unfold axis; fun_prop
  have tend : Tendsto (fun t => e.symm (axis e x c t)) (𝓝 0) (𝓝 x) := by
    simpa only [ContinuousAt,axis,zero_smul,add_zero,e.left_inv hx,Function.comp_def] using
      (e.symm.continuousAt start).comp ax.continuousAt
  have near : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i :=
    eventually_all.mpr fun i => eventually_ne_nhds (off i)
  filter_upwards [ax.continuousAt.eventually (e.open_target.mem_nhds start),
    tend.eventually good,tend.eventually near] with t inside pos away
  exact ⟨pos,derivative form t inside away (right_ne_zero_of_mul pos.ne')⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedChart
