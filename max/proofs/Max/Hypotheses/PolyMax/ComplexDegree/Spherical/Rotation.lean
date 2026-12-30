import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Measure
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Infinitesimal rotations of linear functions on the sphere -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Spherical

open Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Submodule

/-- Composition of two line reflections. Its velocity is the skew
operator from the ordered pair of vectors, up to a factor of two. -/
def turn (a b : Space) (t : ℝ) : Space ≃ₗᵢ[ℝ] Space :=
  (ℝ ∙ b).reflection.trans (ℝ ∙ (b + t • a)).reflection

@[simp] theorem turn_zero (a b v : Space) : turn a b 0 v = v := by
  simp [turn]

def velocity (a b v : Space) : Space :=
  (2:ℝ) • (⟪b,v⟫ • a - ⟪a,v⟫ • b)

theorem turn_deriv (a b v : Space) (hb : ‖b‖ = 1) :
    HasDerivAt (fun t => turn a b t v) (velocity a b v) 0 := by
  let u (t : ℝ) := b + t • a
  let z := (ℝ ∙ b).reflection v
  have h0 : u 0 = b := by simp [u]
  have du : HasDerivAt u a 0 := by
    simpa [u] using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add b
  have den : ⟪u 0,u 0⟫ ≠ 0 := by simp [h0,hb]
  have quot := (du.inner ℝ (hasDerivAt_const (0:ℝ) z)).div (du.inner ℝ du) den
  have d := ((quot.smul du).const_smul (2:ℝ)).sub_const z
  have expr (t : ℝ) : turn a b t v =
      (2:ℝ) • ((⟪u t,z⟫ / ⟪u t,u t⟫) • u t) - z := by
    change (ℝ ∙ u t).reflection z = _
    rw [reflection_singleton_apply,real_inner_self_eq_norm_sq]
    simp [two_smul]
  simp_rw [expr]
  have hz : z = (2:ℝ) • (⟪b,v⟫ • b) - v := by
    simp [z,reflection_singleton_apply,hb,two_smul]
  have bz : ⟪b,z⟫ = ⟪b,v⟫ := by
    rw [hz,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hb]
    ring
  have az : ⟪a,z⟫ = 2 * (⟪b,v⟫ * ⟪a,b⟫) - ⟪a,v⟫ := by
    rw [hz,inner_sub_right,real_inner_smul_right,real_inner_smul_right]
  convert! d using 1
  simp only [velocity,Pi.div_apply,h0,real_inner_self_eq_norm_sq,hb,one_pow,div_one,inner_zero_right,
    zero_add,bz,az,real_inner_comm b a]
  module

/-- A linear function on the sphere, with the vector as parameter. -/
def linear : Space →L[ℝ] C(UnitSphere, ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ⟨fun w => ⟪v,(w:Space)⟫, by fun_prop⟩
      map_add' := fun u v => ContinuousMap.ext fun w => by
        change ⟪u+v,(w:Space)⟫ = ⟪u,(w:Space)⟫ + ⟪v,(w:Space)⟫
        rw [inner_add_left]
      map_smul' := fun r v => ContinuousMap.ext fun w => by
        change ⟪r • v,(w:Space)⟫ = r * ⟪v,(w:Space)⟫
        rw [real_inner_smul_left] }

@[simp] theorem linear_apply (v : Space) (w : UnitSphere) :
    linear v w = ⟪v,(w:Space)⟫ := rfl

theorem linear_turn_deriv (a b v : Space) (hb : ‖b‖ = 1) :
    HasDerivAt (fun t => linear (turn a b t v)) (linear (velocity a b v)) 0 :=
  linear.hasFDerivAt.comp_hasDerivAt _ (turn_deriv a b v hb)

end
end Max.Hypotheses.PolyMax.ComplexDegree.Spherical
