import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixCount

/-! # Open sets of five-root arrays approach the balanced six-site input

The height scale h is fixed before choosing the radial change t.
Both radii remain positive. Under the final small perturbation the
geometric symmetry may be lost, but all five sign changes persist
in the same inverse chart.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixOpen

open Electrostatics BranchSixData BranchSixPattern BranchSixChart BranchSixCount
open BranchCircleInverse BranchCirclePath BranchCircleCone Filter Metric Set Topology

set_option autoImplicit false
noncomputable section

variable {L : ℕ} {C : Model L} (D : Chart C) {h t ρ : ℝ}

theorem actual (pos : 0<h) (small : |t|<1)
    (good : ∀ z ∈ Icc (-(3*h)) (3*h), Good D ρ (data h t) z)
    (hit : Pattern (sample h t) h) :
    Pattern (fun z => response D (data h t,z)) h := by
  have eq (z) (lo : -(3*h) ≤ z) (hi : z ≤ 3*h) :=
    exact_value D small (good z ⟨lo,hi⟩)
  simp only [Pattern]
  rw [eq _ le_rfl (by linarith),eq (-(2*h)) (by linarith) (by linarith),
    eq (-h) (by linarith) (by linarith),eq h (by linarith) (by linarith),
    eq (2*h) (by linarith) (by linarith),eq _ (by linarith) le_rfl]
  exact hit

theorem frequent (pos : 0 < ρ) :
    ∃ᶠ a in 𝓝 base, ∀ᶠ b in 𝓝 a, 5 ≤ (roots b 0 ρ).encard := by
  obtain ⟨L,⟨C⟩⟩ := chart
  obtain ⟨H⟩ := BranchCircleInverse.exists_chart C
  obtain ⟨r,rp,sub⟩ := Metric.eventually_nhds_iff.mp (BranchSixChart.near H pos)
  let h := r/4
  have hp : 0<h := by unfold h; positivity
  have hb : 3*h<r := by unfold h; linarith
  have cover (b : Data 6) (near : b ∈ ball base r) (z) (hz : z ∈ Icc (-(3*h)) (3*h)) :
      Good H ρ b z := by
    apply sub (y := (b,z))
    rw [Prod.dist_eq,Real.dist_eq,sub_zero]
    exact max_lt (mem_ball.mp near) ((abs_le.mpr hz).trans_lt hb)
  have lim := (BranchSixData.tendsto h).mono_left (nhdsWithin_le_nhds
    (s := Ioi (0:ℝ)))
  have narrow : ∀ᶠ t in 𝓝[>] (0:ℝ), |t|<1 :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds
      (show |(0:ℝ)|<1 by norm_num))).filter_mono nhdsWithin_le_nhds
  apply lim.frequently
  apply Eventually.frequently
  filter_upwards [pattern hp,narrow,lim.eventually (ball_mem_nhds _ rp)] with t sign small near
  have hit := actual H hp small (cover _ near) sign
  filter_upwards [persist H hp (cover _ near) hit,isOpen_ball.eventually_mem near] with b alt nb
  exact lower H hp (cover _ nb) alt

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixOpen
