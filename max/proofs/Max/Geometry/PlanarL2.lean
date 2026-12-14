import Max.Remeshing.RemeshingWhitneyNoDwellGeometry
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Square-integrable planar fields

`Plane Ω` is two copies of `L²` of Lebesgue measure restricted to `Ω ⊆ ℝ × ℝ`, with
`⟪x, y⟫_ℝ = ∑ k, ⟪x k, y k⟫_ℝ`. `Square Ω f` says that both components of `f : ℝ × ℝ → ℝ × ℝ` are
in `L²` of that measure, and `toPlane` sends such a field to its class. `inner_toPlane` gives
`⟪toPlane hf, toPlane hg⟫_ℝ = ∫ x in Ω, dot (f x) (g x)`.
-/

namespace Max.PlanarL2

open MeasureTheory Set
open RemeshingWhitneyNoDwellGeometry (Point dot)
open scoped InnerProductSpace

set_option autoImplicit false

/-- Two copies of `L²` of Lebesgue measure restricted to `Ω`. -/
abbrev Plane (Ω : Set Point) : Type := PiLp 2 fun _ : Fin 2 => Lp ℝ 2 (volume.restrict Ω)

/-- Both components of `f` are square integrable on `Ω`. -/
structure Square (Ω : Set Point) (f : Point → Point) : Prop where
  fst : MemLp (fun x => (f x).1) 2 (volume.restrict Ω)
  snd : MemLp (fun x => (f x).2) 2 (volume.restrict Ω)

noncomputable section

/-- The class of a square-integrable planar field. -/
def toPlane {Ω : Set Point} {f : Point → Point} (h : Square Ω f) : Plane Ω :=
  WithLp.toLp 2 ![h.fst.toLp _, h.snd.toLp _]

/-- The inner product of two classes is the integral of the dot product on `Ω`. -/
theorem inner_toPlane {Ω : Set Point} {f g : Point → Point} (hf : Square Ω f)
    (hg : Square Ω g) : ⟪toPlane hf, toPlane hg⟫_ℝ = ∫ x in Ω, dot (f x) (g x) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [toPlane, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _)
    (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [hf.fst.coeFn_toLp, hf.snd.coeFn_toLp, hg.fst.coeFn_toLp,
    hg.snd.coeFn_toLp] with x a b c d
  rw [a, b, c, d, Real.inner_apply, Real.inner_apply, dot]

/-- Square integrability transfers along almost-everywhere equal domains. -/
theorem Square.congr_set {Ω Ω' : Set Point} {f : Point → Point} (h : Square Ω f)
    (e : Ω =ᵐ[volume] Ω') : Square Ω' f :=
  ⟨Measure.restrict_congr_set e ▸ h.fst, Measure.restrict_congr_set e ▸ h.snd⟩

/-- A continuous field is square integrable on a compact set. -/
theorem Square.of_continuous {Ω : Set Point} (hΩ : IsCompact Ω) {f : Point → Point}
    (hf : Continuous f) : Square Ω f := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  have bound (π : Point → ℝ) (hπ : Continuous π) :
      MemLp (fun x => π (f x)) 2 (volume.restrict Ω) := by
    obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn (hπ.comp hf).continuousOn
    refine MemLp.of_bound (hπ.comp hf).aestronglyMeasurable C ?_
    exact ae_restrict_of_forall_mem hΩ.measurableSet fun x hx => hC x hx
  exact ⟨bound Prod.fst continuous_fst, bound Prod.snd continuous_snd⟩

end

end Max.PlanarL2

/-- info: 'Max.PlanarL2.inner_toPlane' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarL2.inner_toPlane
