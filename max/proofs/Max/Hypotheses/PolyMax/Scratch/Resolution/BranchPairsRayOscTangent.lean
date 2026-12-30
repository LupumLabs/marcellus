import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscGraph
import Mathlib.Analysis.Complex.RealDeriv

/-! # The derivative along a physical kernel vector

A displacement in the kernel changes only the axial coordinate
to first order in the lifted chart. The corresponding derivative
of the physical signed height vanishes. These are derivatives in
real directions, taken without continuing a critical set.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscTangent

open Electrostatics BranchComplexVector BranchPairsRayOscFrame BranchPairsRayOscLift
open BranchPairsRayOscGraph
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x c y v : Space}

def emb := embed.mkContinuous 1 fun x => by simpa using size x

def run (x y v : Space) (s : ℝ) := y+s • v-x

theorem motion (x y v : Space) : HasDerivAt (run x y v) v 0 := by
  simpa only [one_smul,run] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y).sub_const x

theorem flat (off : ∀ i, y ≠ p i) (kill : fderiv ℝ (field p q) y v = 0) :
    HasDerivAt (fun s : ℝ => field p q (y+s • v)) 0 0 := by
  have d : HasDerivAt (fun s : ℝ => y+s • v) v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  exact kill ▸ (analyticAt_field off q).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 d (by simp)

variable (C : Frame p q x c L)

theorem lifted (off : ∀ i, y ≠ p i) (kill : fderiv ℝ (field p q) y v = 0) :
    HasDerivAt (fun s : ℝ => transform C (embed (run x y v s)))
      (⟪C.e,v⟫ • embed C.e) 0 := by
  have a := ((innerSL ℝ C.e).hasFDerivAt.comp_hasDerivAt 0 (motion x y v)).smul_const C.e
  have b := C.B.hasFDerivAt.comp_hasDerivAt 0 ((flat off kill).sub_const (field p q x))
  have d := emb.hasFDerivAt.comp_hasDerivAt 0 (a.add b)
  simp only [map_zero,add_zero,map_smul] at d
  refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [projection,run,add_sub_cancel]
  rfl

theorem quiet (off : ∀ i, y ≠ p i) (kill : fderiv ℝ (field p q) y v = 0) :
    HasDerivAt (fun s : ℝ => response C (embed (run x y v s))) 0 0 := by
  have h := (innerSL ℝ c).hasFDerivAt.comp_hasDerivAt 0
    ((flat off kill).sub_const (field p q x))
  have d := (h.div_const (‖c‖^2)).ofReal_comp
  simp only [map_zero,zero_div,Complex.ofReal_zero] at d
  refine d.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [BranchPairsRayOscGraph.real,run,add_sub_cancel]
  rfl

theorem exists_kernel (crit : Discriminant.critical p q y) :
    ∃ v : Space, v ≠ 0 ∧ fderiv ℝ (field p q) y v = 0 := by
  by_contra! fail
  let T := fderiv ℝ (field p q) y
  have ker : LinearMap.ker T.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot'.mpr (fun v hv => Classical.byContradiction fun ne => fail v ne hv)
  exact (det_ne_iff_bijective T).mpr ⟨LinearMap.ker_eq_bot.mp ker,
    LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker)⟩ crit.2

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscTangent
