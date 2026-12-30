import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendLoss

/-! # The same original sample and all transfer columns

The collision scale h is made small after the radial spacing t.
All pairwise tests and all extra open conditions are imposed
on one selected perturbation of the physical sources.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendCommon

open Electrostatics BranchCircleInverse BranchPairsMoments BranchPairsData
open SignSpread SignSpread.Graph Diagonal Filter Topology Metric Set
open BranchPairsRaySendPath
open BranchArcSystem BranchPairsDirections BranchPairsChart BranchPairsRayJet
open scoped RealInnerProductSpace ContDiff
open BranchPairsRaySendMoment
open BranchPairsRaySendSide BranchPairsRaySendShift
open BranchPairsRaySendRate BranchPairsRaySendGuard
open BranchPairsRaySendBox BranchPairsRaySendWalls
open BranchPairsRaySendLoss

set_option autoImplicit false
noncomputable section


variable {m L : ℕ} {u : Idx m → Space} {ε : ℝ}

def All (a : Data (N m)) (h ε : ℝ) :=
  ∀ i j, slot i ≠ slot j → Failed a i j h ε

def Enclosed (a : Data (N m)) (h ε A : ℝ) :=
  ∀ i j, slot i ≠ slot j → Fence a i j h ε A

theorem Enclosed.all {a : Data (N m)} {h A : ℝ} (c : Enclosed a h ε A) : All a h ε :=
  fun i j ne => (c i j ne).failed

theorem jointly {A : ℝ} (cap : 0 < A) (C : Model u L) (mp : 0 < m) (good : Good u)
    (ep : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < t → ∀ᶠ h : ℝ in 𝓝 0, 0 < h →
      ∀ᶠ a in 𝓝 (data u (t,h)), Enclosed a h ε A := by
  obtain ⟨M,_,main⟩ := shelf mp
  obtain ⟨ρ,rp,fits⟩ := Metric.eventually_nhds_iff.mp main
  filter_upwards [rate C mp good,gt_mem_nhds rp] with t prices ts tp
  have simultaneous : ∀ᶠ h : ℝ in 𝓝 0, ∀ i j, slot i ≠ slot j → 0 < h →
      Shelf m M t h → ∀ᶠ a in 𝓝 (data u (t,h)), Fence a i j h ε A := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases ne : slot i = slot j
    · exact Eventually.of_forall fun h no => (no ne).elim
    exact (enclose cap mp good tp ep (prices tp i j) ne M).mono fun _ f _ => f
  filter_upwards [simultaneous,gt_mem_nhds rp] with h all hs hp
  have room : dist (t,h) 0 < ρ := by
    rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos tp,
      abs_of_pos hp]
    exact max_lt ts hs
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases ne : slot i = slot j
  · exact Eventually.of_forall fun _ no => (no ne).elim
  exact (all i j ne hp (fits room tp hp)).mono fun _ f _ => f

theorem together (C : Model u L) (mp : 0 < m) (good : Good u) (ep : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < t → ∀ᶠ h : ℝ in 𝓝 0, 0 < h →
      ∀ᶠ a in 𝓝 (data u (t,h)), All a h ε := by
  filter_upwards [jointly zero_lt_one C mp good ep] with t ok tp
  filter_upwards [ok tp] with h fits hp
  exact (fits hp).mono fun _ f => f.all

theorem choose_at {A : ℝ} (cap : 0 < A) (C : Model u L) (mp : 0 < m) (good : Good u)
    (ep : 0 < ε) {F : ℝ × ℝ → Data (N m) → Prop}
    (ok : ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
      ∃ᶠ a in 𝓝 (data u w), F w a) :
    ∃ t > 0, ∃ h > 0, ∃ a : Data (N m), F (t,h) a ∧ Enclosed a h ε A := by
  obtain ⟨ρ,rp,test⟩ := Metric.eventually_nhds_iff.mp ok
  have small : ∀ᶠ x : ℝ in 𝓝[>] 0, x < ρ ∧ 0 < x :=
    ((gt_mem_nhds rp : ∀ᶠ x in 𝓝 (0:ℝ), x < ρ).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  obtain ⟨t,all,ts,tp⟩ := (((jointly cap C mp good ep).filter_mono
    nhdsWithin_le_nhds).and small).exists
  obtain ⟨h,ready,hs,hp⟩ := (((all tp).filter_mono nhdsWithin_le_nhds).and small).exists
  have room : dist (t,h) 0 < ρ := by
    rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos tp,
      abs_of_pos hp]
    exact max_lt ts hs
  exact ⟨t,tp,h,hp,((test room tp hp).and_eventually (ready hp)).exists⟩

theorem stages (C : Model u L) (mp : 0 < m) (good : Good u) (ep : 0 < ε)
    {F : ℝ × ℝ → Data (N m) → Prop}
    (ok : ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
      ∃ᶠ a in 𝓝 (data u w), F w a) :
    ∃ t > 0, ∃ h > 0, ∃ a : Data (N m), F (t,h) a ∧ All a h ε := by
  obtain ⟨t,tp,h,hp,a,ha,all⟩ := choose_at zero_lt_one C mp good ep ok
  exact ⟨t,tp,h,hp,a,ha,all.all⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendCommon
