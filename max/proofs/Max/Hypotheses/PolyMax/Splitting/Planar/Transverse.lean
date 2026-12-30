import Max.Hypotheses.PolyMax.Splitting.Principal
import Max.Hypotheses.PolyMax.Parametric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Regular values on a plane away from critical normal derivatives

Vary a target in the plane and independently translate the input. The
two parameter variations together span the ambient space wherever the
normal component of the field has nonzero derivative. After Sard, a
single good translation suffices since it just changes coordinates.
-/

namespace Max.Hypotheses.PolyMax.PlaneTarget

open Electrostatics Filter Topology MeasureTheory
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x n : Space} {k : ℕ} {E : Submodule ℝ Space}

private def system (E : Submodule ℝ Space) (H : Space → Space)
    (z : (Space × E) × Space) := H (z.2 + z.1.1) - z.1.2

private theorem rank (a : Principal f x H k) (plane : E = (ℝ ∙ n)ᗮ)
    (u : Space × E) (y : Space) (nz : fderiv ℝ H (y + u.1) n ≠ 0) :
    Function.Surjective (fderiv ℝ (fun s => system E H (s,y)) u) := by
  let A := fderiv ℝ H (y + u.1)
  have d := ((a.analytic (y + u.1)).differentiableAt.hasFDerivAt.comp u
    (hasFDerivAt_fst.const_add y)).sub
    (E.subtypeL.hasFDerivAt.comp u hasFDerivAt_snd)
  intro v
  let r := ⟪n,v⟫ / ⟪A n,A n⟫
  let w := r • A n
  have mem : A w - v ∈ E := by
    rw [plane, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      ← a.symm (y + u.1) n w, real_inner_smul_right]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (inner_self_ne_zero.mpr nz))
  refine ⟨(w,⟨A w - v,mem⟩),?_⟩
  rw [show fderiv ℝ (fun s => system E H (s,y)) u = _ from d.fderiv]
  exact sub_sub_cancel (A w) v

theorem transverse (a : Principal f x H k) (plane : E = (ℝ ∙ n)ᗮ) :
    ∀ᵐ b : E, ∀ y, H y = b → fderiv ℝ H y n ≠ 0 →
      Function.Bijective (fderiv ℝ H y) := by
  let U := {z : (Space × E) × Space | fderiv ℝ H (z.2 + z.1.1) n ≠ 0}
  have smooth (z) (_ : z ∈ U) : ContDiffAt ℝ 1 (system E H) z := by
    have h := (a.analytic (z.2 + z.1.1)).contDiffAt (n := 1)
    exact (h.comp z (f := fun w => w.2 + w.1.1)
      (contDiffAt_snd.add contDiffAt_fst.fst)).sub
      (E.subtypeL.contDiff.contDiffAt.comp z (f := fun w => w.1.2) contDiffAt_fst.snd)
  have g := Parametric.ae_regular ((volume : Measure Space).prod volume) smooth
    (fun z h _ => rank a plane z.1 z.2 h)
  obtain ⟨u,good⟩ := (Measure.ae_ae_of_ae_prod g).exists
  filter_upwards [good] with b hb y hit nz
  have hu : (y - u) + u = y := sub_add_cancel y u
  have reg := hb (y-u) (show ((u,b),y-u) ∈ U by simpa [U,hu] using nz)
    (by simp [system,hu,hit])
  have d := ((a.analytic ((y-u)+u)).differentiableAt.hasFDerivAt.comp (y-u)
    ((hasFDerivAt_id (𝕜 := ℝ) (y-u)).add_const u)).sub_const (b : Space)
  rw [show fderiv ℝ (fun z => system E H ((u,b),z)) (y-u) = _ from d.fderiv, hu] at reg
  exact reg

end
end Max.Hypotheses.PolyMax.PlaneTarget
