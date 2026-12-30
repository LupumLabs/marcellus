import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRingFailure

/-! # Exact reduction on the common transverse zero set

In the ring chart the first two field components vanish together
exactly on the axis. On this entire locus, even before imposing
the remaining equation, its third component is the third component
of a single source at the first original site with the combined
charge 2ε. No such identity off this locus is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRingSurface

open Electrostatics BranchJetRing BranchJetAxis BranchJetRingChart
open BranchChart BranchChartLine Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ε : ℝ} {y : Space}

def Surface (ε : ℝ) (y : Space) :=
  field p (q ε) y 0 = 0 ∧ field p (q ε) y 1 = 0

theorem aligned (ε : ℝ) (y : Space) :
    Surface ε y ↔ ∃ a : ℝ, field p (q ε) y = a • e := by
  constructor
  · intro h
    refine ⟨field p (q ε) y 2,?_⟩
    ext j
    fin_cases j <;> simp [e,BranchFlatModel.basis,h.1,h.2]
  rintro ⟨a,ha⟩
  simp [Surface,ha,e,BranchFlatModel.basis]

theorem line (C : Chart ε) (near : ‖y‖ ≤ width) :
    Surface ε y ↔ y = y 2 • e := by
  constructor
  · intro h
    obtain ⟨a,eq⟩ := (aligned ε y).mp h
    have src : y ∈ C.P.source := by
      rw [C.source,mem_ball,dist_zero_right]
      have u := width_pos
      rw [← exact_width,radius] at u near
      linarith
    have here : C.P y = y 2 • e := by
      rw [C.coe,BranchChartMap.coord,height,sub_zero,coord,eq,map_smul,C.inv.zero,
        smul_zero,add_zero]
    have low : |y 2| ≤ width := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ _).trans near
    exact (C.P.left_inv src).symm.trans
      ((congrArg C.P.symm here).trans (BranchJetAxis.point C low))
  intro h
  rw [aligned]
  refine ⟨2*ε*y 2 / R (y 2)^3,?_⟩
  exact (congrArg (field p (q ε)) h).trans (axial ε (y 2))

def site : Fin 1 → Space := fun _ => p 0
def charge (ε : ℝ) : Fin 1 → ℝ := fun _ => 2*ε

theorem along (ε s : ℝ) : ⟪e,field site (charge ε) (s • e)⟫ = 2*ε*s/R s^3 := by
  simp only [field,Fin.sum_univ_one,weight,site,charge,distance,real_inner_smul_right,
    inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,unit_e,ortho]
  ring

theorem compressed (C : Chart ε) (near : ‖y‖ ≤ width) (h : Surface ε y) :
    ⟪e,field p (q ε) y⟫ = ⟪e,field site (charge ε) y⟫ := by
  rw [(line C near).mp h,along,axial,real_inner_smul_right,real_inner_self_eq_norm_sq,unit_e]
  ring

theorem same (C : Chart ε) (near : ‖y‖ ≤ width) (h : Surface ε y) :
    field p (q ε) y = 0 ↔ ⟪e,field site (charge ε) y⟫ = 0 := by
  rw [← compressed C near h,coord]
  constructor
  · intro z
    rw [z,PiLp.zero_apply]
  intro z
  ext j
  fin_cases j <;> simp [h.1,h.2,z]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRingSurface
