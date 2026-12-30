import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakFloor

/-! # One explicit common tolerance below the prescribed initial failure

The near part is computed from a fixed lower separation s and a
global radius expressed using the actual net charge. The tolerance
may shrink when the net tends to zero. For these inputs every valid
global floor is strictly below 1 / 2^(e+1). Thus the same starts can
be tested at two prices with at least a prescribed ratio.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakLevel

open Electrostatics BranchPairsData BranchCircleInverse BranchPairsRayWeakRoom
open BranchPairsRayWeakStrip BranchPairsRayBasin BranchPairsRayWeakUpper
open BranchPairsRayWeakFloor
open PolyMax.Diagonal RayRationalFrame RayShiftPivot
open PolyMax.Resolution.SplitScale (gap)
open Conditioned (slope)
open Finset

set_option autoImplicit false
noncomputable section

variable {m n e d : ℕ} {a : Data (N m)} {x : Space} {f : Chart (N m)}
  {s R h δ τ B ε : ℝ}

def radius (q : Fin n → ℝ) :=
  2 + 2560000 * 907875 * (4 * ∑ j, |q j|) / |∑ j, q j|

def priceAt (q : Fin n → ℝ) (s : ℝ) :=
  JointWeakFloor.level q (baseRate n s (radius q))

theorem load (room : Room s (a,x)) (i : Fin (N m)) :
    JointWeakFar.load a.1 a.2 i ≤ 4 * ∑ j, |a.2 j| := by
  rw [JointWeakFar.load,mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hi : dist x (a.1 i) ≤ 2 := room.near i
  have hj : dist x (a.1 j) ≤ 2 := room.near j
  have t := dist_triangle (a.1 i) x (a.1 j)
  rw [dist_comm _ x] at t
  rw [mul_comm 4]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

theorem actual (sp : 0 < s) (hp : 0 < h) (test : Replay (layout e s) a B R h δ) :
    JointWeakFloor.Floor a.1 a.2 (priceAt a.2 s) := by
  have net := BranchPairsRayWeakRoom.net test
  have rp : 0 < radius a.2 := by unfold radius; positivity
  have room : Room s (a,0) :=
    (test.2 0 (Metric.mem_closedBall_self (by positivity))).2
  apply JointWeakFloor.explicit test.1.1.regular.1.inj test.1.1.regular.1.active net _
    (base_pos sp rp) (fits rp room)
  intro i
  rw [mul_comm |∑ j, a.2 j|,← div_le_iff₀ (abs_pos.mpr net)]
  refine le_trans ?_ (le_add_of_nonneg_left (show (0:ℝ) ≤ 2 by norm_num))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (load room i) (by norm_num)) (abs_nonneg _)

theorem shrink (ok : Quiet e (a,x)) (off : ∀ i, x ≠ a.1 i)
    (floor : JointWeakFloor.Floor a.1 a.2 τ) :
    2^(e+1) * τ < 1 := by
  obtain ⟨f,fit⟩ := RayRationalFrame.select off
  obtain ⟨k,h,rfl,ch⟩ := RayShiftPivot.select fit floor.live
  have lo := floor.bound k x h ch
  have hi := (max_eq h).trans_le (bound h.cone (RayShiftGrid.small k.2.1) k.2.2.1)
  have u := (mul_le_mul_of_nonneg_left (lo.trans hi)
    (show 0 ≤ (2:ℝ)^e by positivity)).trans_lt (cheap ok)
  have nn : 0 ≤ gap a.1 x * slope a.1 a.2 x :=
    mul_nonneg (le_inf' _ _ fun _ _ => dist_nonneg) (sum_nonneg fun _ _ => by positivity)
  rw [← mul_assoc,← mul_assoc (2^e:ℝ) 2,← pow_succ] at u
  exact lt_of_mul_lt_mul_right (u.trans_eq (one_mul _).symm) nn

theorem compare (ok : Quiet e (a,x)) (off : ∀ i, x ≠ a.1 i)
    (floor : JointWeakFloor.Floor a.1 a.2 τ) (size : 250 ≤ 2^e * ε) :
    500 * τ < ε := by
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2^e by positivity)
  have lo := shrink ok off floor
  rw [pow_succ] at lo
  linarith only [lo,size]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakLevel
