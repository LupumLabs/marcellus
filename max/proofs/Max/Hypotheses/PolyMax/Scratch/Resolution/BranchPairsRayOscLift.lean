import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscFrame

/-! # The holomorphic graph over a transverse inverse

On the spatial box of radius gap/(32768·2^L), the nonlinear
correction has relative Lipschitz constant at most one half.
Invert on the full quarter box. Every displacement whose field
increment lies on the given real line has the indicated parameter.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscLift

open Electrostatics Conditioned SplitScale BranchComplexChart BranchComplexVector
open BranchComplexField BranchComplexInverse BranchPairsRayOscFrame Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x c : Space} {z w : V} (C : Frame p q x c L)

def transform (z : V) := z + lift C.B (remainder p q x z)

theorem comparison (hz : ‖z‖ < box p x L) (hw : ‖w‖ < box p x L) :
    ‖transform C z - transform C w - (z-w)‖ ≤ ‖z-w‖ / 2 := by
  have sp := slope_pos C.live C.off
  have err := BranchComplexBounds.lip C.off q (ratios L) (keep hz) (keep hw)
  rw [transform,transform,add_sub_add_comm,add_sub_cancel_left,← map_sub]
  apply le_of_mul_le_mul_left _ sp
  refine (control sp.le C.bound _).trans ?_
  apply (mul_le_mul_of_nonneg_left err (by positivity : (0:ℝ) ≤ 3*2^L)).trans
  linarith only [mul_le_mul_of_nonneg_right (cost (le_refl L))
    (mul_nonneg sp.le (norm_nonneg (z-w)))]

abbrev Lift := Chart (transform C) (box p x L)

theorem exists_lift : Nonempty (Lift C) := by
  refine exists_chart ⟨?_,?_,fun _ _ => comparison C,?_⟩
  · exact mul_pos (by norm_num) (reach_pos C.off L)
  · simp [transform,BranchComplexField.zero]
  intro z hz
  have d := BranchComplexBounds.smooth C.off q (ratios L) (keep hz)
  exact differentiableAt_id.add ((lift C.B).differentiableAt.comp z d)

omit [NeZero n]

def position (y : Space) := ⟪C.e,y-x⟫

theorem projection (h : Space) :
    transform C (embed h) =
      embed (⟪C.e,h⟫ • C.e + C.B (field p q (x+h) - field p q x)) := by
  rw [transform,BranchComplexField.physical C.off,BranchComplexVector.real,
    map_sub,C.recover,BranchCone.perp,← map_add]
  congr 1
  abel

def OnLine {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ) (x c y : Space) : Prop :=
  ∃ r : ℝ, field p q y - field p q x = r • c

theorem real {y : Space} (hit : OnLine p q x c y) :
    transform C (embed (y-x)) = (position C y : ℂ) • embed C.e := by
  obtain ⟨r,h⟩ := hit
  rw [projection,add_sub_cancel,h,map_smul,C.kill,smul_zero,add_zero,scalar]
  rfl

theorem lower (y : Space) : ‖(position C y : ℂ)‖ ≤ dist y x := by
  rw [Complex.norm_real,Real.norm_eq_abs,position,dist_eq_norm]
  exact (abs_real_inner_le_norm C.e (y-x)).trans_eq (by rw [C.unit,one_mul])

theorem embed_injective : Function.Injective embed := by
  intro y z h
  ext i
  exact Complex.ofReal_injective (congrFun h i)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscLift
