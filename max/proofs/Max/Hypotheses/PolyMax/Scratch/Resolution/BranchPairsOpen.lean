import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsCount

/-! # Exactly 2m+1 roots on open sets converging to the reference circle

The control ball is chosen before either parameter or the desired
relative error. Positive t,h can approach zero independently. The
neighborhood around each such input allows arbitrary perturbations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsOpen

open Electrostatics BranchPairsMoments BranchPairsData BranchPairsDirections BranchPairsChart
open BranchCircleInverse BranchCirclePath BranchCircleCone BranchPairsWindow BranchPairsCount
open BranchPairsLattice BranchPairsPattern Set Metric Filter Topology

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {u : Idx m → Space} {a : Data (N m)} {R h ε : ℝ}

theorem card (hit : Exact a R h ε) : (roots a 0 R).encard = ↑(2*m+1) := by
  obtain ⟨f,inj,eq,_⟩ := hit
  rw [← eq,← image_univ,inj.encard_image]
  simp [two_mul]

theorem shrink (hit : Exact a R h ε) (hp : 0 < h) (small : ε < 1)
    (fit : h*(2*(m:ℝ)+1) < R) : roots a 0 (h*(2*(m:ℝ)+1)) = roots a 0 R := by
  refine Subset.antisymm (fun y hy => ⟨hy.1.trans fit.le,hy.2⟩) ?_
  obtain ⟨f,_,eq,cl⟩ := hit
  intro y hy
  obtain ⟨i,rfl⟩ := eq.symm ▸ hy
  exact ⟨(BranchPairsCount.radius hp small (cl i)).le,hy.2⟩

theorem apart (hit : Exact a R h ε) (hp : 0 < h) {x y : Space}
    (hx : x ∈ roots a 0 R) (hy : y ∈ roots a 0 R) (ne : x ≠ y) :
    (2-2*ε)*h < dist x y := by
  obtain ⟨f,_,eq,cl⟩ := hit
  obtain ⟨i,rfl⟩ := eq.symm ▸ hx
  obtain ⟨j,rfl⟩ := eq.symm ▸ hy
  have ij : i ≠ j := fun h => ne (congrArg f h)
  linarith only [cl i,cl j,separation hp ij,dist_triangle_left (mark h i) (mark h j) (f i),
    dist_triangle (f i) (f j) (mark h j)]

theorem common (mp : 0 < m) (good : Good u) :
    ∃ R > 0, ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
        w.2*(2*(m:ℝ)+1) < R ∧ ∀ᶠ a in 𝓝 (data u w), Exact a R w.2 ε := by
  obtain ⟨L,⟨C⟩⟩ := BranchPairsFrame.chart mp good
  obtain ⟨D⟩ := BranchCircleInverse.exists_chart C
  obtain ⟨R,rp,sub,room⟩ := BranchPairsWindow.common D good
  refine ⟨R,rp,fun ε ep small => ?_⟩
  have half : ε/2 < 1 := by linarith
  have ct : Continuous (fun w : ℝ × ℝ => w.2*(2*(m:ℝ)+1)) := by fun_prop
  have near : ∀ᶠ w : ℝ × ℝ in 𝓝 0, w.2*(2*(m:ℝ)+1) < R :=
    ct.continuousAt.eventually (gt_mem_nhds (by simpa using rp))
  filter_upwards [room,BranchPairsPattern.uniform m (half_pos ep) half,near]
    with w hw alt fit tp hp
  have all := hw tp (w.2*(ε/2)) (mul_pos hp (half_pos ep))
  refine ⟨fit,?_⟩
  have persist := BranchPairsCross.stable D good tp hp (half_pos ep) half fit
    all.self_of_nhds.2 (alt tp hp)
  filter_upwards [all,persist] with a ha signs
  exact tight D hp ep small fit sub ha.1 ha.2 signs

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsOpen
