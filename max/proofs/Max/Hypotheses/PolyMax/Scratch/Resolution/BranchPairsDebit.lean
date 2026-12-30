import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsControl
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsMargin

/-! # One physical error budget for locations, signs and the upper count

The same data radius pays for three requirements. The response pays
for endpoint signs, path error for transverse displacement, and the
highest derivative for exclusion of any extra zeros.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsDebit

open BranchArcSystem BranchPairsMoments BranchPairsData BranchPairsDirections BranchPairsChart
open BranchCircleInverse BranchCirclePath BranchCircleMixed BranchPairsWindow BranchPairsScale
open BranchPairsControl Set Metric Filter Topology

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} {C : Model u L} (D : Chart C)
  {R K η ε t h : ℝ} {a : Data (N m)}

theorem limits (m : ℕ) (tp : 0 < t) (hp : 0 < h) (st : t ≤ 1) (sh : h ≤ 1)
    (ep : 0 < η) (small : η ≤ ε/4) (tiny : ε < 1) :
    η * size m t h ≤ h*(ε/2) ∧ η * size m t h ≤ t^m := by
  have one : (t*h^2)^m ≤ 1 := pow_le_one₀ (show 0 ≤ t*h^2 by positivity)
    (mul_le_one₀ st (by positivity) (pow_le_one₀ hp.le sh))
  have high := pow_le_pow_left₀ (by positivity : 0 ≤ t*h^2)
    (mul_le_of_le_one_right tp.le (pow_le_one₀ hp.le sh))
  unfold size
  constructor
  · have le := mul_le_mul_of_nonneg_left one (show 0 ≤ η*(2*h) by positivity)
    linarith only [le,mul_le_mul_of_nonneg_left small hp.le]
  have e : η*(2*h) ≤ 1 := by
    linarith only [small,tiny,sh,mul_le_of_le_one_right ep.le sh]
  rw [← mul_assoc]
  exact (mul_le_of_le_one_left (by positivity) e).trans (high m)

theorem transfer (good : Good u) (box : BranchPairsControl.Box D R K) (kp : 0 < K)
    (tp : 0 < t) (hp : 0 < h) (st : t ≤ 1) (sh : h ≤ 1)
    (ep : 0 < η) (small : η ≤ ε/4) (tiny : ε < 1)
    (inside : data u (t,h) ∈ ball (base u) R) (near : a ∈ ball (base u) R)
    (rise : ∀ z ∈ Icc (-R) R, t^m < vertical (response D) (2*m+1) (data u (t,h),z))
    (short : dist a (data u (t,h)) < (η/K)*size m t h) :
    Window D a R (h*(ε/2)) ∧ ∀ z ∈ Icc (-R) R,
      dist (response D (a,z)) (axial m t h z) < η*size m t h := by
  have le : K * dist a (data u (t,h)) < η*size m t h := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ kp] at short
    linarith
  have step (z) (hz : z ∈ Icc (-R) R) :
      Fixed D a z (h*(ε/2)) ∧ dist (response D (a,z)) (axial m t h z) < η*size m t h := by
    have d := (box.lip a near _ inside z hz).trans_lt le
    simp only [jet,Prod.dist_eq,max_lt_iff] at d
    obtain ⟨p,r⟩ := explicit D good tp.le (box.patch _ inside z hz)
    obtain ⟨s,g⟩ := limits m tp hp st sh ep small tiny
    rw [p,r] at d
    refine ⟨⟨box.patch _ near z hz,?_,d.1.trans_le s⟩,d.2.1⟩
    have e := d.2.2.trans_le g
    rw [Real.dist_eq] at e
    linarith only [(abs_lt.mp e).1,rise z hz]
  exact ⟨fun z hz => (step z hz).1,fun z hz => (step z hz).2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsDebit
