import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsKick

/-! # Exact norm of the first variation at the balanced circle

The full input norm is the maximum over site displacements and
charge changes. Only motion normal to the plane contributes at
first order. Moving each site a unit distance against its signed
normal attains the total absolute mass.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsLoad

open BranchArcSystem BranchPairsMoments BranchPairsData BranchPairsDirections BranchPairsChart
open BranchCircleInverse BranchCirclePath BranchCircleVariation BranchCircleMove
open Metric Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} {C : Model u L} (D : Chart C)

def mass (m : ℕ) := ∑ i : Fin (N m), |q 0 0 i|

def push (m : ℕ) : Data (N m) :=
  (fun i => if q 0 0 i < 0 then Z else -Z,0)

theorem positive (m : ℕ) : 0 < mass m :=
  Finset.sum_pos (fun i _ => abs_pos.mpr (live i)) Finset.univ_nonempty

theorem unit (m : ℕ) : ‖push m‖ = 1 := by
  have each (i) : ‖(push m).1 i‖ = 1 := by
    simp only [push]
    split <;> simp [BranchSixData.norm_Z]
  have le : ‖(push m).1‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (each i).le
  rw [Prod.norm_def]
  exact le_antisymm (max_le le (by simp [push]))
    (((each 0).symm.le.trans (norm_le_pi_norm _ _)).trans (le_max_left _ _))

theorem formula (mp : 0 < m) (good : Good u) (d : Data (N m)) :
    variation D d 0 = ∑ i, -q 0 0 i * ⟪Z,d.1 i⟫ := by
  have eq := (BranchArcVariation.identity D (BranchPairsFrame.frame good)
    (BranchPairsFrame.balanced mp good)).self_of_nhds d
  have e : variation D d 0 = motion (p u 0) (q 0 0) 0 Z d := by
    simpa [BranchArcFrame.axial,BranchArcFrame.point,BranchArcFrame.step,
      BranchArcTangent.T] using eq
  rw [e,motion]
  apply Finset.sum_congr rfl
  intro i _
  have v := (circle good).plane i
  rw [sub_zero] at v
  simp [atom,BranchPairsFrame.distance good,v]

theorem bound (mp : 0 < m) (good : Good u) (d : Data (N m)) :
    |variation D d 0| ≤ mass m * ‖d‖ := by
  rw [formula D mp good,mass,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_neg]
  have h := abs_real_inner_le_norm Z (d.1 i)
  rw [BranchSixData.norm_Z,one_mul] at h
  refine mul_le_mul_of_nonneg_left ((h.trans (norm_le_pi_norm _ _)).trans ?_) (abs_nonneg _)
  rw [Prod.norm_def]
  exact le_max_left ..

theorem attained (mp : 0 < m) (good : Good u) : variation D (push m) 0 = mass m := by
  rw [formula D mp good,mass]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [push]
  split
  · rename_i neg
    simp [abs_of_neg neg,BranchSixData.norm_Z]
  rename_i pos
  simp [abs_of_nonneg (le_of_not_gt pos),BranchSixData.norm_Z]

theorem linearize {η : ℝ} (pos : 0 < η) :
    ∃ r > 0, ∀ a ∈ ball (base u) r, ∀ b ∈ ball (base u) r, ∀ z : ℝ, |z| < r →
      |response D (b,z) - response D (a,z) - variation D (b-a) 0| ≤ η * dist b a := by
  have little := ((analytic D).hasStrictFDerivAt (by simp)).isLittleO.def pos
  obtain ⟨r,rp,near⟩ := Metric.eventually_nhds_iff.mp little
  refine ⟨r,rp,fun a ha b hb z hz => ?_⟩
  have step : dist ((b,z),(a,z)) ((base u,0),(base u,0)) < r := by
    simp only [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] at ha hb ⊢
    exact ⟨⟨hb,hz⟩,ha,hz⟩
  have err := near step
  rw [show (b,z)-(a,z) = (b-a,(0:ℝ)) by simp,
    Prod.norm_def, norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs] at err
  rwa [dist_eq_norm]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsLoad
