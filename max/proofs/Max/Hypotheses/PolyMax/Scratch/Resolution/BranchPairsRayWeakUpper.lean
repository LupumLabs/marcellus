import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakRoom
import Max.Hypotheses.PolyMax.Diagonal.JointWeak

/-! # Upper price for all rows, including the shifted anchors

The two-class transport plan is independent of the observation,
the nearest-site label, the height and the shift. Its price controls
every shifted entry, even away from a zero of the physical field.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakUpper

open Electrostatics BranchPairsData BranchCircleInverse BranchPairsRayWeak
open BranchPairsRayWeakPlan BranchPairsRayWeakStrip
open PolyMax.Diagonal RayRationalFrame RayShiftPivot RayRationalField
open PolyMax.Resolution.SplitScale (gap)
open Finset

set_option autoImplicit false
noncomputable section

variable {m e d : ℕ} {a : Data (N m)} {x : Space} {f : Chart (N m)} {β ε : ℝ}

def shipping (a : Data (N m)) : RaySignedPlan.Plan (N m) (N m) :=
  ⟨id,BranchPairsRayWeakPlan.anchor,a.2⟩

theorem ship (a : Data (N m)) : RaySignedPlan.add (net a.2) (shipping a) = a.2 :=
  funext (restore a.2)

theorem bound (fit : Fits a.1 f x) (small : RayShiftFrame.Small β)
    (r : Label (N m)) : |entry a.1 a.2 f β r x| ≤ cost (a,x) := by
  have g : 0 < gap a.1 x := by
    rw [RayShiftTransport.nearest_eq fit]
    exact fit.pos.trans_le fit.lower
  have sp : 0 ≤ Conditioned.slope a.1 (net a.2) x := sum_nonneg fun _ _ => by positivity
  have ep := RayMomentField.nonneg a.1 (shipping a) x 3
  change _ ≤ ‖field a.1 a.2 x‖ + gap a.1 x * (225 * Conditioned.slope a.1 (net a.2) x +
    907875 * RayMomentField.edges a.1 (shipping a) x 3)
  rcases r with k|r
  · refine (RayShiftSigned.charge fit (ship a) k).trans (add_le_add ?_ ?_)
    · exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ _)
    gcongr <;> norm_num
  have h := RayShiftTransport.ceiling fit small (net a.2) (shipping a) r
  rw [ship] at h
  exact h.trans (le_add_of_nonneg_left (norm_nonneg _))

theorem cheap (ok : Quiet e (a,x)) :
    2^e * cost (a,x) < gap a.1 x * Conditioned.slope a.1 a.2 x := by
  have gp : 0 ≤ gap a.1 x := le_inf' _ _ fun _ _ => dist_nonneg
  exact (ok.2 0).trans_le (mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun j => |a.2 j| / dist x (a.1 j)^3)
      (fun _ _ => by positivity) (mem_univ 0)) gp)

theorem all (ok : Quiet e (a,x)) (size : 250 ≤ 2^e * ε)
    (fit : Fits a.1 f x) (small : RayShiftFrame.Small β) (r : Label (N m)) :
    |entry a.1 a.2 f β r x| < ε * normalizer a.1 a.2 f x := by
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2^e by positivity)
  rw [← mul_assoc _ ε]
  have pos : 0 ≤ normalizer a.1 a.2 f x :=
    sum_nonneg fun j _ => RayRationalField.nn _ fit.pos j
  exact (mul_le_mul_of_nonneg_left (bound fit small r) (by positivity)).trans_lt
    ((cheap ok).trans_le ((JointWeakFloor.lower _ fit).trans
      (mul_le_mul_of_nonneg_right size pos)))

theorem dim (ok : Quiet e (a,x)) (size : 250 ≤ 2^e * ε)
    (fit : Fits a.1 f x) (nonneg : 0 ≤ field a.1 a.2 x 0) (d : ℕ) :
    JointWeak.Dim a.1 a.2 ε d f x := by
  exact ⟨fit,fun j r => (all ok size fit (RayShiftGrid.small j) r).le.trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) nonneg))⟩

theorem tiny (ok : Quiet e (a,x)) (size : 250 ≤ 2^e * ε)
    (floor : JointWeakFloor.Floor a.1 a.2 β) (off : ∀ j, x ≠ a.1 j) :
    2 * β < ε := by
  obtain ⟨f,fit⟩ := RayRationalFrame.select off
  obtain ⟨k,h,rfl,_,lo⟩ := JointWeakFloor.select floor fit
  have hi := all ok size fit (RayShiftGrid.small k.2.1) k.2.2.1
  rw [max_eq h] at lo
  exact lt_of_mul_lt_mul_right (lo.trans_lt hi)
    (sum_nonneg fun _ _ => RayRationalField.nn _ fit.pos _)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakUpper
