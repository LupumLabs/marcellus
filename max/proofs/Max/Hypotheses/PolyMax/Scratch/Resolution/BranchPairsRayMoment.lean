import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayJet
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetLagrange

/-! # The signed comparison remains nonzero at the balanced circle

Use the normalized inverse-cube defects for a chart of height H
based at label i. At the reference centre the i-th defect is the
unique smallest one. The first n moments of the first coordinate
therefore detect this label even when other defects coincide.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayMoment

open BranchPairsMoments BranchPairsData BranchPairsDirections BranchCircleInverse
open Finset Filter Topology

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {u : Idx m → Space} {H : ℝ}

def lengthAt (z : Joint (N m)) (i : Fin (N m)) (H : ℝ) (j : Fin (N m)) :=
  dist (z.1.1 i) (z.1.1 j) + 3 * H

def defect (z : Joint (N m)) (i : Fin (N m)) (H : ℝ) (j : Fin (N m)) :=
  1 - dist z.2 (z.1.1 j)^2 / lengthAt z i H j ^ 2

def factor (z : Joint (N m)) (i : Fin (N m)) (H : ℝ) (j : Fin (N m)) :=
  z.1.2 j * (z.2-z.1.1 j) 0 / lengthAt z i H j ^ 3

def moment (z : Joint (N m)) (i : Fin (N m)) (H : ℝ) (k : ℕ) :=
  ∑ j, factor z i H j * defect z i H j ^ (k+1)

theorem unit (good : Good u) (i : Fin (N m)) : dist 0 ((base u).1 i) = 1 := by
  rw [dist_comm,dist_eq_norm]
  exact (circle good).radius i

theorem live_coord (good : Good u) (i : Fin (N m)) : (0-(base u).1 i) 0 ≠ 0 := by
  obtain ⟨j,k,rfl⟩ := labels i
  change (0-p u 0 (label j k)) 0 ≠ 0
  fin_cases k <;> simp [fst,snd,initial,(good.left j).ne']

theorem signal (good : Good u) (i : Fin (N m)) (large : 1 < 3*H) :
    ∃ k < N m, moment (base u,0) i H k ≠ 0 := by
  let z : Joint (N m) := (base u,0)
  let v := defect z i H
  let w := factor z i H
  have diag : lengthAt z i H i = 3*H := by simp [lengthAt]
  have pos : 0 < v i := by
    change 0 < 1 - dist 0 ((base u).1 i)^2 / lengthAt z i H i ^ 2
    rw [unit good,diag,one_pow,sub_pos,div_lt_one (by positivity)]
    nlinarith
  have ne (j) (hj : j ≠ i) : v i - v j ≠ 0 := by
    have e : lengthAt z i H i < lengthAt z i H j := by
      rw [diag,lengthAt]
      exact lt_add_of_pos_left _ (dist_pos.mpr ((distinct good).ne hj.symm))
    apply sub_ne_zero.mpr
    apply ne_of_lt
    change 1 - dist 0 ((base u).1 i)^2 / lengthAt z i H i ^ 2 <
      1 - dist 0 ((base u).1 j)^2 / lengthAt z i H j ^ 2
    rw [unit good,unit good,one_pow,sub_lt_sub_iff_left]
    exact one_div_lt_one_div_of_lt (by rw [diag]; positivity)
      (pow_lt_pow_left₀ e (by rw [diag]; linarith) (by decide))
  have nz : w i ≠ 0 := by
    have livei : (base u).2 i ≠ 0 := live i
    change (base u).2 i * (0-(base u).1 i) 0 / lengthAt z i H i ^ 3 ≠ 0
    rw [diag]
    exact div_ne_zero (mul_ne_zero livei (live_coord good i)) (by positivity)
  obtain ⟨k,small,le⟩ := BranchJetLagrange.detect v (fun j => w j * v j) (mem_univ i)
  rw [card_univ,Fintype.card_fin] at small
  refine ⟨k,small,fun bad => ?_⟩
  have e : BranchJetLagrange.power v (fun j => w j * v j) univ k = 0 := by
    simpa only [BranchJetLagrange.power,moment,v,w,z,pow_succ',mul_assoc] using bad
  rw [e,abs_zero,mul_zero] at le
  exact (mul_pos (abs_pos.mpr (mul_ne_zero nz pos.ne'))
    (prod_pos fun j hj => abs_pos.mpr (ne j (mem_erase.mp hj).1))).not_ge le

theorem continuous (z : Joint (N m)) (i : Fin (N m)) (hp : 0 < H) (k : ℕ) :
    ContinuousAt (fun t : Joint (N m) × ℝ => moment t.1 i t.2 k) (z,H) := by
  unfold moment factor defect lengthAt
  fun_prop (disch := positivity)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayMoment
