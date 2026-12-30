import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscPlot
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscCount

/-! # Two-sided physical identification on the real axis

Every real height in the chart has a physical observation with a
real signed change in the bias. Conversely every position in the
spatial ball whose field lies on the specified affine line has the
stated real height. This is a common chart for all labels and all
points, with no singularity condition at the center.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscReal

open Electrostatics SplitScale BranchComplexVector BranchPairsRayOscFrame
open BranchPairsRayOscLift BranchPairsRayOscGraph BranchPairsRayOscCount
open BranchComplexChart (box)
open BranchChartLine (radius)
open BranchPairsRayOscPlot (project)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x c : Space} {t : ℝ} {C : Frame p q x c L} (D : Lift C)

omit [NeZero n] in
theorem projected {h : Space} (eq : project C h = t • C.e) :
    ⟪C.e,h⟫ = t ∧ OnLine p q x c (x+h) := by
  unfold project at eq
  have test := congrArg (innerSL ℝ C.e) eq
  simp only [innerSL_apply_apply,inner_add_right,real_inner_smul_right,C.ortho,
    real_inner_self_eq_norm_sq,C.unit,one_pow,mul_one,add_zero] at test
  rw [test,add_eq_left] at eq
  exact ⟨test,C.null _ eq⟩

theorem plot (ht : |t| ≤ radius p x L) :
    ∃ (y : Space) (a : ℝ), (∀ i, y ≠ p i) ∧ dist y x ≤ 7/2 * |t| ∧
      position C y = t ∧ curve D t = embed (y-x) ∧
      field p q y - field p q x = a • c ∧ bias D t = (a : ℂ) := by
  obtain ⟨h,near,eq⟩ := BranchPairsRayOscPlot.cover C ht
  obtain ⟨arg,a,e⟩ := projected eq
  have dx : dist (x+h) x = ‖h‖ := by rw [dist_eq_norm,add_sub_cancel_left]
  have fit : dist (x+h) x < box p x L := by
    rw [dx,box]
    linarith [reach_pos C.off L]
  have pos : position C (x+h) = t := by rw [position,add_sub_cancel_left,arg]
  have g := graph D ⟨a,e⟩ fit
  have atHeight := identify D e fit
  rw [param,pos] at g atHeight
  refine ⟨x+h,a,off_near C.off (L := L) (by rwa [dist_comm,dx]),?_,pos,g,e,atHeight⟩
  have ready : ‖(t:ℂ)‖ ≤ box p x L/4 := by
    rw [Complex.norm_real,Real.norm_eq_abs,box]
    unfold radius at ht
    linarith [reach_pos C.off L]
  have ds := bound D ready
  rw [g,Complex.norm_real,Real.norm_eq_abs] at ds
  rw [dist_eq_norm]
  exact (BranchPairsRayOscPlot.norm _).trans
    ((mul_le_mul_of_nonneg_left ds (by norm_num : (0:ℝ) ≤ 7/4)).trans_eq (by ring))

theorem actual {ρ : ℝ} (fit : ρ ≤ radius p x L) (ht : |t| ≤ ρ/4) :
    ∃ a : ℝ, observed p q x c ρ a ∧ bias D t = (a : ℂ) := by
  obtain ⟨y,a,_,near,_,_,eq,hit⟩ := plot D (by linarith [abs_nonneg t] : |t| ≤ radius p x L)
  exact ⟨a,⟨y,by linarith [abs_nonneg t],eq⟩,hit⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscReal
