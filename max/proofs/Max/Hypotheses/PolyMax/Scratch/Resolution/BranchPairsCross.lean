import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsPattern
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsWindow

/-! # Transferring all the sign changes to one nearby array

Nearby inputs may move every site and strength. For any fixed
positive h the sign margins are strict at all 4m+2 test positions.
The small neighborhoods may depend on h.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsCross

open BranchArcSystem BranchPairsMoments BranchPairsData BranchPairsDirections BranchPairsChart
open BranchCircleInverse BranchCirclePath BranchPairsScale BranchPairsWindow
open BranchPairsLattice BranchPairsPattern Set Metric Filter Topology

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} {C : Model u L} (D : Chart C)
  {a : Data (N m)} {R δ h ε t : ℝ}

theorem endpoints (hp : 0 < h) (ep : 0 < ε) (small : ε < 1)
    (fit : h*(2*(m:ℝ)+1) < R) (i : Spot m) :
    h*(site i-ε) ≤ h*(site i+ε) ∧
    Icc (h*(site i-ε)) (h*(site i+ε)) ⊆ Icc (-R) R := by
  have b := abs_le.mp (bound i)
  refine ⟨mul_le_mul_of_nonneg_left (by linarith) hp.le,Icc_subset_Icc ?_ ?_⟩
  · linarith only [fit,mul_le_mul_of_nonneg_left b.1 hp.le,mul_lt_mul_of_pos_left small hp]
  linarith only [fit,mul_le_mul_of_nonneg_left b.2 hp.le,mul_lt_mul_of_pos_left small hp]

theorem stable (good : Good u) (tp : 0 < t) (hp : 0 < h) (ep : 0 < ε) (small : ε < 1)
    (fit : h*(2*(m:ℝ)+1) < R) (window : Window D (data u (t,h)) R δ)
    (sign : Signs m h ε (axial m t h)) :
    ∀ᶠ a in 𝓝 (data u (t,h)), Signs m h ε (fun z => response D (a,z)) := by
  have ct (z) (hz : z ∈ Icc (-R) R) :
      ContinuousAt (fun a => response D (a,z)) (data u (t,h)) :=
    (window _ hz).1.smooth.continuousAt.comp (f := fun a => (a,z))
      (continuousAt_id.prodMk_nhds continuousAt_const)
  apply eventually_all.mpr
  intro i
  obtain ⟨le,sub⟩ := endpoints hp ep small fit i
  have left := sub (left_mem_Icc.mpr le)
  have right := sub (right_mem_Icc.mpr le)
  refine ((ct _ left).mul (ct _ right)).eventually (gt_mem_nhds ?_)
  simp only [Pi.mul_apply]
  rw [(explicit D good tp.le (window _ left).1).2,(explicit D good tp.le (window _ right).1).2]
  exact sign i

theorem cross (hp : 0 < h) (ep : 0 < ε) (small : ε < 1)
    (fit : h*(2*(m:ℝ)+1) < R) (window : Window D a R δ)
    (sign : Signs m h ε (fun z => response D (a,z))) (i : Spot m) :
    ∃ z ∈ Icc (-R) R, Near i h ε z ∧ response D (a,z) = 0 := by
  let f := fun z => response D (a,z)
  obtain ⟨le,sub⟩ := endpoints hp ep small fit i
  have ct : ContinuousOn f (Icc (-R) R) := fun _ hz =>
    ((window _ hz).1.smooth.continuousAt.comp (f := fun t => (a,t))
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have hit : ∃ z ∈ Ioo (h*(site i-ε)) (h*(site i+ε)), f z = 0 := by
    rcases mul_neg_iff.mp (sign i) with ⟨a,b⟩|⟨a,b⟩
    · exact intermediate_value_Ioo' le (ct.mono sub) ⟨b,a⟩
    exact intermediate_value_Ioo le (ct.mono sub) ⟨a,b⟩
  obtain ⟨z,hz,eq⟩ := hit
  refine ⟨z,sub (Ioo_subset_Icc_self hz),abs_lt.mpr ⟨?_,?_⟩,eq⟩
  · linarith only [hz.1]
  linarith only [hz.2]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsCross
