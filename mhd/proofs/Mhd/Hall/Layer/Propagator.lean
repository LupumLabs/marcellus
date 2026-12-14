import Mhd.Hall.Layer.Propagation
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Existence of finite-dimensional Hall trajectories
-/

namespace Mhd.HallLayer.Propagation

open NormedSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {A : E →ₗ[ℂ] E}

/-- The operator exponential gives a trajectory for all real times. -/
theorem exists_flow (_hA : A.IsSymmetric) (g : ℝ) (x : E) :
    ∃ u, Flow A g u ∧ u 0 = x := by
  letI := FiniteDimensional.complete ℂ E
  let G := ((Complex.I * (g : ℂ)) • A.toContinuousLinearMap).restrictScalars ℝ
  refine ⟨fun t : ℝ ↦ exp (t • G) x, fun t ↦ ?_, by simp⟩
  simpa only [map_zero, add_zero] using!
    (hasDerivAt_exp_smul_const' G t).clm_apply (hasDerivAt_const t x)

/-- The midpoint solve is invertible at every signed step size. -/
private theorem solve (hA : A.IsSymmetric) (d : ℝ) (x : E) :
    ∃ y, y - x = (Complex.I * (d : ℂ)) • A ((2 : ℂ)⁻¹ • (y + x)) := by
  letI := InnerProductSpace.complexToReal (G := E)
  let G : E →ₗ[ℂ] E := (Complex.I * (d : ℂ)) • A.comp ((2 : ℂ)⁻¹ • LinearMap.id)
  have hinj : Function.Injective ((LinearMap.id : E →ₗ[ℂ] E) - G) := by
    refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_
    have he : y = G y := sub_eq_zero.mp hy
    have ho : ⟪y, G y⟫_ℝ = 0 := midpoint_orthogonal hA d y
    rw [← he] at ho
    exact inner_self_eq_zero.mp ho
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hinj (x + G x)
  refine ⟨y, show y - x = G (y + x) from ?_⟩
  rw [map_add]
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp (show y - G y = x + G x from hy)).trans
    (by abel))

theorem exists_schedule (hA : A.IsSymmetric) (d : ℕ → ℝ) (x : E) :
    ∃ u, Schedule A d u ∧ u 0 = x := by
  choose S hS using fun n y ↦ solve hA (d n) y
  exact ⟨Nat.rec x S, fun n ↦ hS n _, rfl⟩

theorem exists_steps (hA : A.IsSymmetric) (d : ℝ) (x : E) :
    ∃ u, Steps A d u ∧ u 0 = x :=
  exists_schedule hA (fun _ ↦ d) x

end Mhd.HallLayer.Propagation
