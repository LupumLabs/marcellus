import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCrossings

/-! # Three-root patches accumulate on the balanced array

First choose a small height window and the ratio of the two edit
velocities. Then shrink the edit size. The sign test succeeds
throughout an open neighborhood of each successful point on this ray.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleOpen

open Electrostatics BranchCircleData BranchCircleApproach BranchCircleInverse BranchCirclePath
open BranchCircleSigns BranchCircleCrossings BranchCircleEdit BranchCircleCone
open Filter Metric Set Topology

set_option autoImplicit false
noncomputable section

variable {C : BranchCircleChart.Chart 0} (H : Chart C) {ρ h : ℝ} {a : Data 4}

theorem persist (pos : 0 < h) (good : ∀ t ∈ Icc (-h) h, Good H ρ a t)
    (alt : Alternate (fun t => response H (a,t)) h) :
    ∀ᶠ b in 𝓝 a, Alternate (fun t => response H (b,t)) h := by
  have ct (t) (lo : -h ≤ t) (hi : t ≤ h) :
      ContinuousAt (fun b => response H (b,t)) a :=
    (good t ⟨lo,hi⟩).continuous.comp (f := fun b => (b,t))
      (continuousAt_id.prodMk_nhds continuousAt_const)
  exact ((ct (-h) le_rfl (by linarith)).eventually (lt_mem_nhds alt.1)).and
    (((ct (-(h/2)) (by linarith) (by linarith)).eventually (gt_mem_nhds alt.2.1)).and
      (((ct (h/2) (by linarith) (by linarith)).eventually (lt_mem_nhds alt.2.2.1)).and
        ((ct h (by linarith) le_rfl).eventually (gt_mem_nhds alt.2.2.2))))

theorem frequent (pos : 0 < ρ) :
    ∃ᶠ a in 𝓝 reference, ∀ᶠ b in 𝓝 a, 3 ≤ (roots b 0 ρ).encard := by
  obtain ⟨C⟩ := BranchCircleChart.exists_chart (ε := 0) le_rfl (by norm_num)
  obtain ⟨H⟩ := BranchCircleInverse.exists_chart C
  obtain ⟨r,rp,sub⟩ := Metric.eventually_nhds_iff.mp (chart H pos)
  obtain ⟨h,hp,hb,hit⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds rp).filter_mono nhdsWithin_le_nhds).and (pattern H))).exists
  change 0 < h at hp
  let d := edit (direction h)
  let line := fun s : ℝ => reference+s • d
  have ct : Continuous line := by unfold line; fun_prop
  have lim : Tendsto line (𝓝[>] 0) (𝓝 reference) := by
    simpa only [line,zero_smul,add_zero] using ct.continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have charted (b : Data 4) (near : b ∈ ball reference r) (t) (ht : t ∈ Icc (-h) h) :
      Good H ρ b t := by
    apply sub (y := (b,t))
    rw [Prod.dist_eq,Real.dist_eq,sub_zero]
    exact max_lt near ((abs_le.mpr ht).trans_lt hb)
  apply lim.frequently
  apply Eventually.frequently
  filter_upwards [hit,lim.eventually (ball_mem_nhds _ rp)] with s hs near
  have g := persist H hp (charted _ near) hs
  filter_upwards [g,isOpen_ball.eventually_mem near] with b alt nb
  exact lower H hp (charted _ nb) alt

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleOpen
