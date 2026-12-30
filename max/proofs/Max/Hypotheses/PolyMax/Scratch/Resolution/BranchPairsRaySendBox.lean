import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendGuard
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendRate
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendWalls

/-! # Closed transfer regions

The transfer changes just one sender and the receiver. The
compact barrier below includes both signs of the axial
coordinate but omits a neighbourhood of height zero. All
intermediate equilibria, including singular ones, obey the estimate.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendBox

open Electrostatics BranchCircleInverse BranchPairsMoments BranchPairsData
open SignSpread SignSpread.Graph Diagonal Filter Topology Metric Set
open BranchPairsRaySendPath
open BranchArcSystem BranchPairsDirections BranchPairsChart BranchPairsRayJet
open scoped RealInnerProductSpace ContDiff
open BranchPairsRaySendMoment
open BranchPairsRaySendSide BranchPairsRaySendShift
open BranchPairsRaySendRate BranchPairsRaySendGuard

set_option autoImplicit false
noncomputable section


variable {m : ℕ} {u : Idx m → Space} {i j : Fin (N m)}
  {t h s σ R b r l D a M : ℝ} {y : Space}

def box (R l r : ℝ) := closedBall (0:Space) R ∩ {y | |axial y| ∈ Icc l r}

theorem compact (R l r : ℝ) : IsCompact (box R l r) :=
  (isCompact_closedBall ..).inter_right (isClosed_Icc.preimage
    (show Continuous (fun y : Space => |axial y|) by unfold axial; fun_prop))

theorem inside (low : l < |axial y|) (high : |axial y| < r)
    (sp : ‖side y‖ < R/2) (ap : r < R/2) : y ∈ interior (box R l r) := by
  have small : ‖y‖ < R := calc
    _ = ‖side y + axial y • Z‖ := by rw [side,sub_add_cancel]
    _ ≤ ‖side y‖ + ‖axial y • Z‖ := norm_add_le ..
    _ < R := by
      rw [norm_smul,Real.norm_eq_abs,BranchSixData.norm_Z,mul_one]
      linarith
  have op : IsOpen {y : Space | |axial y| ∈ Ioo l r} := isOpen_Ioo.preimage
    (show Continuous (fun y : Space => |axial y|) by unfold axial; fun_prop)
  exact interior_maximal (inter_subset_inter ball_subset_closedBall
    (show {z : Space | |axial z| ∈ Ioo l r} ⊆ {z : Space | |axial z| ∈ Icc l r} from
      fun _ h => Ioo_subset_Icc_self h)) (isOpen_ball.inter op)
      ⟨mem_ball_zero_iff.mpr small,low,high⟩

theorem scaled (good : Good u) (tp : 0 < t)
    (ctrl : σ * amount u t (h,axial y • Z) ≤ -(b*s)) :
    σ * BranchPairsScale.axial m t h |axial y| ≤ -(b*s*|axial y|) := by
  have flip : amount u t (h,|axial y| • Z) = amount u t (h,axial y • Z) := by
    by_cases p : 0 ≤ axial y
    · rw [abs_of_nonneg p]
    rw [abs_of_neg (lt_of_not_ge p),neg_smul,reflected]
  rw [← on_axis good tp.le,flip,mul_left_comm,mul_comm (b*s),← mul_neg]
  exact mul_le_mul_of_nonneg_left ctrl (abs_nonneg _)

theorem guard (good : Good u) (tp : 0 < t) (hp : 0 < h) (bp : 0 < b) (dp : 0 < D)
    (ap : 0 < a) (unit : |σ| = 1) (lhs : h ≤ l) (rhs : r ≤ (2*(m:ℝ)+1)*h)
    (first : 0 < σ * BranchPairsScale.axial m t h l)
    (last : 0 < σ * BranchPairsScale.axial m t h r)
    (room : r < R/2) (small : D*a < R/2)
    (upper : ∀ z, |z| ≤ (2*(m:ℝ)+1)*h →
      |BranchPairsScale.axial m t h z| < b*a*h)
    (bound : ∀ s ∈ Icc (0:ℝ) a, ∀ y ∈ box R l r, axial y ≠ 0 →
      controls u t i j σ D b (h,s,y)) :
    clear (data u (t,h)) i j a (box R l r) := by
  intro s hs y hy
  obtain ⟨lo,hi⟩ := hy.2
  have hz := lhs.trans lo
  obtain ⟨off,inc⟩ := bound s hs y hy (abs_pos.mp (hp.trans_le hz))
  refine ⟨off,fun eq => ?_⟩
  obtain ⟨drift,sign⟩ := inc hs.1 eq
  have c := scaled good tp sign
  have np := c.trans (neg_nonpos.mpr (mul_nonneg (mul_nonneg bp.le hs.1) (abs_nonneg _)))
  refine ⟨lt_of_le_of_ne hs.2 ?_,inside (lt_of_le_of_ne lo ?_) (lt_of_le_of_ne hi ?_)
    ((drift.trans (mul_le_mul_of_nonneg_left hs.2 dp.le)).trans_lt small) room⟩
  · rintro rfl
    have u := upper |axial y| (by rw [abs_abs]; exact hi.trans rhs)
    have small := (neg_le_abs (σ * BranchPairsScale.axial m t h |axial y|)).trans_lt (by
      rw [abs_mul,unit,one_mul]; exact u)
    exact (not_le_of_gt small) ((mul_le_mul_of_nonneg_left hz (by positivity)).trans
      (neg_le_neg_iff.mp (by simpa only [neg_neg] using c)))
  · exact fun e => not_lt_of_ge np (e ▸ first)
  exact fun e => not_lt_of_ge np (e.symm ▸ last)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendBox
