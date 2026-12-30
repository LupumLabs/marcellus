import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaMove
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaTrack

/-! # The cleared gradient has the same kernel at a critical point

Only the original reference distances are cleared here. The sample
has already moved under a common tilt. No interpolation identity
at the new points is required.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaRegular

open HeightApolloniusFormula HeightApolloniusFormulaGradient HeightApolloniusFormulaDiff
open HeightApolloniusTrackGram HeightApolloniusSubstitute Filter Topology

set_option autoImplicit false
noncomputable section

variable {b d : ℕ} {r : Fin b → Space} {f : Space → ℝ} {H : Fin 3 → Space → ℝ}
  {G : Space → Space} {x c : Space} {J : Type*} [Fintype J]

theorem regular (off : Off r x) (diff : DifferentiableAt ℝ G x) (zero : G x = c)
    (inj : Function.Injective (fderiv ℝ G x))
    (same : ∀ t, Off r t → ∀ i, H i t = HeightApolloniusFormulaDiff.clear r t * (G t i-c i)) :
    Regular H x := by
  intro v hit
  apply inj
  rw [map_zero]
  ext i
  let π : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have top := (π.hasFDerivAt.comp x diff.hasFDerivAt).sub_const (c i)
  have bot := (HeightApolloniusFormulaDiff.diff (denominator r) off).hasFDerivAt
  have eq := (bot.fun_mul top).congr_of_eventuallyEq (f₁ := H i)
    ((near off).mono fun t ht => same t ht i)
  obtain ⟨L,hL,hv⟩ := hit i
  rw [hL.unique eq,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,
    ContinuousLinearMap.comp_apply,Function.comp_apply,zero] at hv
  have cancel : π c - c i = 0 := sub_self _
  rw [cancel,zero_smul,add_zero,smul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left (positive off).ne'

omit [Fintype J] in
theorem identity (r : Fin b → Space) (z : J → Space) :
    Paid r r z (fun _ _ => 1) 1 := by
  intro i
  refine ⟨HeightApolloniusCost.fixed 1,?_⟩
  simpa only [one_mul] using HeightApolloniusRadii.radius (x := z) (p := r) i

theorem count {z : J → Space} (inj : Function.Injective z) (off : ∀ j, Off r (z j))
    (low : ∀ i, Built r d (H i)) (root : ∀ j i, H i (z j) = 0)
    (reg : ∀ j, Regular H (z j)) :
    Fintype.card J ≤ 2^b * (3*(b+d)+b+1)^3 := by
  let M (j) := HeightApolloniusFormulaTrack.weight r z (z j)
  have nz (j) : M j j ≠ 0 :=
    (HeightApolloniusFormulaTrack.positive (x := z) (off j) j).ne'
  have small := HeightApolloniusTrackRank.sample (identity r z) (fun _ _ => one_ne_zero)
    inj root reg nz (fun j i => HeightApolloniusFormulaTrack.all (off j) (low i))
  simpa using small

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaRegular
