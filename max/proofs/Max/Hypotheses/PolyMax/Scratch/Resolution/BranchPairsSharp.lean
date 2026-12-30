import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsClear
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsGeneric

/-! # Sharp order of the unrestricted tolerance for spatial localization

For one fixed circular reference, the data radius preserving the
2m+1 local roots and their normalized positions is bounded above
and below by positive constants times t^m h^(2m+1). Both outcomes
are witnessed by prepared arrays in general position with the same
charge signs and every signing regular.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsSharp

open BranchPairsMoments BranchPairsData BranchPairsDirections BranchPairsCount
open BranchPairsScale BranchPairsKick BranchPairsShift BranchPairsGeneric BranchPairsRobust
open BranchCircleInverse BranchCircleCone Filter Metric Topology Set

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {u : Idx m → Space} {h ε R : ℝ} {a : Data (N m)}

theorem impossible (hp : 0 < h) (small : ε < 1)
    (none : roots a 0 (h*(2*(m:ℝ)+1)) = ∅) : ¬ Exact a R h ε := by
  rintro ⟨f,_,eq,cl⟩
  let i : BranchPairsLattice.Spot m := Option.none
  have mem : f i ∈ roots a 0 R := eq ▸ mem_range_self i
  have hit : f i ∈ roots a 0 (h*(2*(m:ℝ)+1)) :=
    ⟨(BranchPairsCount.radius hp small (cl i)).le,mem.2⟩
  exact notMem_empty _ (none ▸ hit)

theorem sharp (mp : 0 < m) (good : Good u) :
    ∃ R > 0, ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c > 0, ∃ C > 0,
      ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
        Stable u R ε c w ∧ (∃ᶠ a in 𝓝 (data u w), Packet a R w.2 ε) ∧
        ∃ b ∈ ball (data u w) (C*size m w.1 w.2), Generic b ∧
          roots b 0 (w.2*(2*(m:ℝ)+1)) = ∅ ∧ ¬ Exact b R w.2 ε := by
  obtain ⟨R,rp,all⟩ := BranchPairsRobust.common mp good
  obtain ⟨B,bp,r,rr,out⟩ := BranchPairsClear.away mp good (2*(m:ℝ)+1)
  refine ⟨R,rp,fun ε ep small => ?_⟩
  obtain ⟨c,cp,main⟩ := all ε ep small
  let C := (r+‖kick m‖)*B
  obtain ⟨s,sp,sgn⟩ := Metric.mem_nhds_iff.mp (signs u)
  have ct : Continuous (fun w : ℝ × ℝ => w.2*(2*(m:ℝ)+1)) := by fun_prop
  have near : ∀ᶠ w : ℝ × ℝ in 𝓝 0, w.2*(2*(m:ℝ)+1) < R :=
    ct.continuousAt.eventually (gt_mem_nhds (by simpa using rp))
  have hn : 4 ≤ N m := by unfold N; omega
  refine ⟨c,cp,C,by unfold C; positivity,?_⟩
  filter_upwards [main,out,near,nested u sp C,nested u sp c] with w keep bad fit big tiny tp hp
  have pos := BranchPairsMargin.positive m tp hp
  have ok := keep tp hp
  refine ⟨ok,?_,?_⟩
  · refine ((SignSpread.GenericDense.full hn (data u w)).and_eventually
      (ball_mem_nhds _ (mul_pos cp pos))).mono ?_
    rintro a ⟨⟨prep,gp,all⟩,ha⟩
    exact packet hp small fit ⟨prep,gp,all,sgn (tiny ha)⟩ (ok a ha)
  have step := mul_pos bp pos
  obtain ⟨b,⟨prep,gp,all⟩,hb⟩ := ((SignSpread.GenericDense.full hn (displaced u B w)).and_eventually
    (ball_mem_nhds _ (mul_pos rr step))).exists
  have lo : b ∈ ball (data u w) (C*size m w.1 w.2) := BranchPairsClear.within u w step hb
  have empty := bad tp hp b hb
  rw [mul_comm _ w.2] at empty
  exact ⟨b,lo,⟨prep,gp,all,sgn (big lo)⟩,empty,impossible hp small empty⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsSharp
