import Max.Hypotheses.PolyMax.Splitting.Planar.RankOne.Derivative
import Max.Hypotheses.PolyMax.Splitting.Strength.Chart
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # A planar implicit chart with the strength as an unknown

At transverse coordinate `y`, solve the two field equations for a
strength change and the displacement along a direction with nonzero
field derivative. These are the last two coordinates of the chart.
-/

namespace Max.Hypotheses.PolyMax.Strength

open Electrostatics Filter Topology Set MeasureTheory AffineSubspace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q e : Fin n → ℝ} {x : Space}

namespace RankOne

variable {u w : Space}

def point (x u w : Space) (z : ℝ × ℝ × ℝ) := x + (z.2.2 • u + z.1 • w)

@[simp] theorem point_zero (x u w : Space) : point x u w 0 = x := by simp [point]

def test (p : Fin n → Space) (q e : Fin n → ℝ) (x u w : Space) (z : ℝ × ℝ × ℝ) :=
  (vectorSpan ℝ (range p)).orthogonalProjectionOnto
    (field p q (point x u w z) + z.2.1 • field p e (point x u w z))

theorem smooth (off : ∀ i, x ≠ p i) (q e : Fin n → ℝ) (u w : Space) :
    ContDiffAt ℝ 1 (test p q e x u w) 0 := by
  have point_cd : ContDiffAt ℝ 1 (point x u w) 0 := by unfold point; fun_prop
  have f (r) : ContDiffAt ℝ 1 (field p r) (point x u w 0) := by
    rw [point_zero]
    exact (analyticAt_field off r).contDiffAt
  exact (vectorSpan ℝ (range p)).orthogonalProjectionOnto.contDiff.contDiffAt.comp 0
    (((f q).comp 0 point_cd).add (contDiffAt_snd.fst.smul ((f e).comp 0 point_cd)))

private theorem partial_apply (off : ∀ i, x ≠ p i) (q e : Fin n → ℝ) (u w : Space)
    (z : ℝ × ℝ) :
    (fderiv ℝ (test p q e x u w) 0 ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) z =
      (vectorSpan ℝ (range p)).orthogonalProjectionOnto
        (z.2 • fderiv ℝ (field p q) x u + z.1 • field p e x) := by
  let L := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have partial_d := ((smooth off q e u w).differentiableAt one_ne_zero).hasFDerivAt.comp
    (f := L) (0 : ℝ × ℝ) L.hasFDerivAt
  let y (a : ℝ × ℝ) := x + a.2 • u
  have dp := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).smul_const u).const_add x
  have off' (i) : y 0 ≠ p i := by simpa [y] using off i
  have f (r) := (analyticAt_field off' r).differentiableAt.hasFDerivAt.comp 0 dp
  have d := (vectorSpan ℝ (range p)).orthogonalProjectionOnto.hasFDerivAt.comp 0
    ((f q).add (hasFDerivAt_fst.smul (f e)))
  have eq : test p q e x u w ∘ L = (vectorSpan ℝ (range p)).orthogonalProjectionOnto ∘
      ((field p q ∘ y) + (Prod.fst : ℝ × ℝ → ℝ) • (field p e ∘ y)) := by
    funext a
    simp [test,L,point,y]
  rw [eq] at partial_d
  have eval := DFunLike.congr_fun (partial_d.unique d) z
  simpa [y,L] using eval

theorem projection_zero {E : Submodule ℝ Space} {v : Space} (mem : v ∈ E)
    (zero : E.orthogonalProjectionOnto v = 0) : v = 0 := by
  apply norm_eq_zero.mp
  rw [← E.norm_orthogonalProjectionOnto_apply mem,zero,norm_zero]

theorem transverse_zero (hw : w ∉ ℝ ∙ u) {a b : ℝ} (sum : a • u + b • w = 0) :
    b = 0 := by
  by_contra ne
  apply hw
  rw [Submodule.mem_span_singleton]
  exact ⟨b⁻¹ * (-a),by rw [mul_smul,neg_smul,
    ← eq_neg_of_add_eq_zero_right sum,inv_smul_smul₀ ne]⟩

theorem regular (off : ∀ i, x ≠ p i) (mem : x ∈ affineSpan ℝ (range p))
    (dim : Module.finrank ℝ (vectorSpan ℝ (range p)) = 2)
    (hu : u ∈ vectorSpan ℝ (range p)) (nu : fderiv ℝ (field p q) x u ≠ 0)
    (he : field p e x ∉ ℝ ∙ fderiv ℝ (field p q) x u) (w : Space) :
    (fderiv ℝ (test p q e x u w) 0 ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
  let D := fderiv ℝ (test p q e x u w) 0 ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have ker : LinearMap.ker D.toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun z hz => ?_
    change D z = 0 at hz
    rw [show D z = _ from partial_apply off q e u w z] at hz
    let E := vectorSpan ℝ (range p)
    have value : field p e x ∈ E := by simpa using PlaneTarget.field_mem mem e E.zero_mem
    have sum := projection_zero (E.add_mem (E.smul_mem z.2 (derivative_mem off mem q hu))
      (E.smul_mem z.1 value)) hz
    have z1 := transverse_zero he sum
    rw [z1,zero_smul,add_zero] at sum
    exact Prod.ext z1 ((smul_eq_zero.mp sum).resolve_right nu)
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by simp [Module.finrank_prod,dim])).mp (LinearMap.ker_eq_bot.mp ker)
  exact ⟨ContinuousLinearEquiv.ofBijective D ker (LinearMap.range_eq_top.mpr surj),rfl⟩

end RankOne
end
end Max.Hypotheses.PolyMax.Strength
