import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsDrop
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsGeneric

/-! # Sharp order of the tolerance for the full fixed-ball count

Fix m ≥ 1 and any of the admissible limiting signed circles. A
data perturbation of size less than c·2t^m h^(2m+1) preserves all
2m+1 equilibria and their positions within εh of the prescribed
lattice. A fixed multiple of the same budget permits a full open
ball of deformations leaving just one equilibrium in the very same
closed spatial ball. Both input neighborhoods contain prepared
arrays in general position with the original charge signs and
regularity at every signing. No relation between t and h is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsThreshold

open BranchPairsMoments BranchPairsData BranchPairsDirections BranchPairsScale BranchPairsCount
open BranchPairsKick BranchPairsShift BranchPairsGeneric BranchPairsRobust
open BranchCircleInverse BranchCircleCone Metric Topology Filter Set

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {u : Idx m → Space} {s R h ε : ℝ} {a : Data (N m)}

theorem restrict (hit : Exact a s h ε) (hp : 0 < h) (small : ε < 1)
    (fit : h*(2*(m:ℝ)+1) < R) (le : R ≤ s) : Exact a R h ε := by
  obtain ⟨f,inj,eq,cl⟩ := hit
  refine ⟨f,inj,Subset.antisymm ?_ (fun x hx => eq.symm ▸ ⟨hx.1.trans le,hx.2⟩),cl⟩
  rintro _ ⟨i,rfl⟩
  have has : f i ∈ roots a 0 s := eq ▸ mem_range_self i
  exact ⟨((BranchPairsCount.radius hp small (cl i)).trans fit).le,has.2⟩

structure Change (u : Idx m → Space) (R ε c B r H : ℝ) (w : ℝ × ℝ) : Prop where
  high : Stable u R ε c w
  many : ∃ᶠ a in 𝓝 (data u w), Packet a R w.2 ε
  low : ∀ b ∈ ball (displaced u B w) (r*(B*size m w.1 w.2)),
    BranchPairsDrop.One b R w.2 (2*(m:ℝ)+1) H
  single : ∃ᶠ b in 𝓝 (displaced u B w), Generic b ∧
    dist b (data u w) < ((r+‖kick m‖)*B)*size m w.1 w.2 ∧
    (roots b 0 R).encard = 1 ∧ localRoots b R = roots b 0 R ∧
    BranchPairsDrop.One b R w.2 (2*(m:ℝ)+1) H

theorem threshold (mp : 0 < m) (good : Good u) :
    ∃ R > 0, ∃ B > 0, ∃ r > 0, ∃ H > 0, ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c > 0,
      ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 → Change u R ε c B r H w := by
  obtain ⟨s,sp,all⟩ := BranchPairsRobust.common mp good
  obtain ⟨R,rp,le,B,bp,r,rr,H,high,out⟩ := BranchPairsDrop.precision mp good sp (2*(m:ℝ)+1)
  refine ⟨R,rp,B,bp,r,rr,H,high,fun ε ep small => ?_⟩
  obtain ⟨c,cp,main⟩ := all ε ep small
  obtain ⟨v,vp,sgn⟩ := Metric.mem_nhds_iff.mp (signs u)
  have ct : Continuous (fun w : ℝ × ℝ => w.2*(2*(m:ℝ)+1)) := by fun_prop
  have near : ∀ᶠ w : ℝ × ℝ in 𝓝 0, w.2*(2*(m:ℝ)+1) < R :=
    ct.continuousAt.eventually (gt_mem_nhds (by simpa using rp))
  have hn : 4 ≤ N m := by unfold N; omega
  refine ⟨c,cp,?_⟩
  filter_upwards [main,out,near,nested u vp ((r+‖kick m‖)*B),nested u vp c]
    with w keep drop fit big tiny tp hp
  have pos := BranchPairsMargin.positive m tp hp
  have ok : Stable u R ε c w := fun a ha => restrict (keep tp hp a ha) hp small fit le
  refine ⟨ok,?_,drop tp hp,?_⟩
  · refine ((SignSpread.GenericDense.full hn (data u w)).and_eventually
      (ball_mem_nhds _ (mul_pos cp pos))).mono ?_
    rintro a ⟨⟨prep,gp,all⟩,ha⟩
    exact packet hp small fit ⟨prep,gp,all,sgn (tiny ha)⟩ (ok a ha)
  have step := mul_pos bp pos
  refine ((SignSpread.GenericDense.full hn (displaced u B w)).and_eventually
    (ball_mem_nhds _ (mul_pos rr step))).mono ?_
  rintro b ⟨⟨prep,gp,all⟩,hb⟩
  have lo := BranchPairsClear.within u w step hb
  have one := drop tp hp b hb
  refine ⟨⟨prep,gp,all,sgn (big lo)⟩,mem_ball.mp lo,?_,?_,one⟩
  · obtain ⟨x,eq,_⟩ := one
    rw [eq,encard_singleton]
  refine Subset.antisymm (fun _ h => ⟨h.1,h.2.1⟩) ?_
  intro x hx
  exact ⟨hx.1,hx.2,(prep.initial _ hx.2).isolated.mono fun _ h u => h u.2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsThreshold
