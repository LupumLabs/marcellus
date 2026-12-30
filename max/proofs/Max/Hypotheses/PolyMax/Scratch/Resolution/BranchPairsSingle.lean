import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsFirst
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsFlanks

/-! # Recovering the sole equilibrium on the fixed spatial ball

The two opposite signs produce a spatial zero. The derivative
comparison off the excluded middle band applies on the entire
remaining height interval. Every equilibrium in the closed ball
is accounted for, regardless of the size of its determinant.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsSingle

open BranchArcSystem BranchPairsMoments BranchPairsData BranchPairsChart BranchPairsFirst
open BranchPairsScale BranchCircleInverse BranchCirclePath BranchCircleCone
open Set Metric

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} {C : Model u L} (D : Chart C)
  {a : Data (N m)} {R K t h r y δ : ℝ}

theorem continuous (box : First D R K) (ha : a ∈ ball (base u) R) :
    ContinuousOn (fun z => response D (a,z)) (Icc (-R) R) :=
  fun z hz => (BranchCircleMixed.line (box.patch _ ha z hz).smooth).continuousAt.continuousWithinAt

theorem crossing (box : First D R K) (ha : a ∈ ball (base u) R)
    (err : ∀ z ∈ Icc (-R) R, Comparison D a t h z δ)
    (yp : 0 < y) (dp : 0 < δ) (fit : y + δ < R) (large : δ < axial m t h y) :
    ∃ x ∈ roots a 0 R, dist 0 x < y + δ := by
  have le : y ≤ R := by linarith
  have sub := Icc_subset_Icc (neg_le_neg le) le
  have lo := (err (-y) (sub (left_mem_Icc.mpr (neg_le_self yp.le)))).signal
  have hi := (err y (sub (right_mem_Icc.mpr (neg_le_self yp.le)))).signal
  rw [Real.dist_eq,BranchPairsScale.flip] at lo
  rw [Real.dist_eq] at hi
  have lt : response D (a,-y) < 0 := by linarith only [large,(abs_lt.mp lo).2]
  have gt : 0 < response D (a,y) := by linarith only [large,(abs_lt.mp hi).1]
  obtain ⟨z,hz,zero⟩ := intermediate_value_Icc (neg_le_self yp.le)
    ((continuous D box ha).mono sub) ⟨lt.le,gt.le⟩
  have dist : dist 0 (path D (a,z)) < y + δ := by
    refine (dist_triangle _ (z • Z) _).trans_lt (add_lt_add_of_le_of_lt ?_ ?_)
    · rw [dist_zero_left,norm_smul,Real.norm_eq_abs,BranchSixData.norm_Z,mul_one]
      exact abs_le.mpr hz
    rw [dist_comm]
    exact (err z (sub hz)).path
  exact ⟨_,⟨(dist.trans fit).le,(box.patch _ ha z (sub hz)).physical zero⟩,dist⟩

theorem sole (box : First D R K) (ha : a ∈ ball (base u) R)
    (err : ∀ z ∈ Icc (-R) R, Comparison D a t h z δ)
    (rp : 0 ≤ r) (fit : r ≤ R) (away : ∀ z, |z| ≤ r → response D (a,z) ≠ 0)
    (rise : ∀ z, r ≤ |z| → |z| ≤ R → δ < deriv (axial m t h) z) :
    (roots a 0 R).Subsingleton := by
  obtain ⟨maps,inj⟩ := transfer D box.src ha
  have pos (z) (low : r ≤ |z|) (hi : |z| ≤ R) : 0 < deriv (fun v => response D (a,v)) z := by
    have rate := (err z (abs_le.mp hi)).rate
    rw [Real.dist_eq] at rate
    linarith only [(abs_lt.mp rate).1,rise z low hi]
  have one := BranchPairsFlanks.unique rp fit (continuous D box ha) away pos
  intro x hx y hy
  exact inj hx hy (one (maps hx) (maps hy))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsSingle
