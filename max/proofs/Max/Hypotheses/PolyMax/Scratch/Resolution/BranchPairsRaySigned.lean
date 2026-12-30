import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayMoment

/-! # All signed pivot charts near the collision

The ratio of the field norm to the largest absolute signed moment
tends to zero, uniformly in the anchor and chart height in the
admissible range. For each actual choice of anchor and signed
coordinate defining the height, a single order works throughout
a neighborhood of the reference array and observation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySigned

open BranchPairsMoments BranchPairsData BranchPairsDirections BranchCircleInverse
open BranchPairsRayJet BranchPairsRayMoment Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {u : Idx m → Space}

theorem ct (mp : 0 < m) (good : Good u) : ContinuousAt (full m) (base u,0) := by
  obtain ⟨L,⟨C⟩⟩ := BranchPairsFrame.chart mp good
  exact (BranchPairsRayJet.smooth C).continuousAt

theorem fixed (mp : 0 < m) (good : Good u) (B : ℝ) (i : Fin (N m))
    {H : ℝ} (large : 1 < 3*H) :
    ∃ k < N m, ∀ᶠ z : Joint (N m) × ℝ in 𝓝 ((base u,0),H),
      B * ‖full m z.1‖ < |moment z.1 i z.2 k| := by
  obtain ⟨k,hk,nz⟩ := signal good i large
  have pos : B * ‖full m (base u,0)‖ < |moment (base u,0) i H k| := by
    have e : full m (base u,0) = 0 := (BranchPairsFrame.root mp good).2
    simpa only [e,norm_zero,mul_zero] using abs_pos.mpr nz
  have cs := (ct mp good).comp (x := ((base u,0),H)) (f := Prod.fst) continuousAt_fst
  exact ⟨k,hk,(continuousAt_const.mul cs.norm).eventually_lt
    (BranchPairsRayMoment.continuous _ i (by linarith : 0 < H) k).abs pos⟩

def Fit (z : Joint (N m)) (i : Fin (N m)) (H : ℝ) :=
  H ≤ dist z.2 (z.1.1 i) ∧ dist z.2 (z.1.1 i) ≤ 2*H

theorem chart (mp : 0 < m) (good : Good u) (B : ℝ) (i : Fin (N m))
    {H : Joint (N m) → ℝ} (c : ContinuousAt H (base u,0)) :
    ∃ k < N m, ∀ᶠ z in 𝓝 (base u,0), Fit z i (H z) →
      B * ‖full m z‖ < |moment z i (H z) k| := by
  by_cases big : 1 < 3*H (base u,0)
  · obtain ⟨k,hk,ok⟩ := fixed mp good B i big
    exact ⟨k,hk,((continuousAt_id.prodMk_nhds c).eventually ok).mono fun _ h _ => h⟩
  have norm : Continuous (fun z : Joint (N m) => dist z.2 (z.1.1 i)) := by fun_prop
  have small : 2*H (base u,0) < dist 0 ((base u).1 i) := by rw [unit good]; linarith
  exact ⟨0,by unfold N; omega,((continuousAt_const.mul c).eventually_lt norm.continuousAt
    small).mono fun _ h f => (h.not_ge f.2).elim⟩

def Signed (B : ℝ) (z : Joint (N m)) :=
  ∀ i H, Fit z i H → ∃ k < N m, B * ‖full m z‖ < |moment z i H k|

theorem uniform (mp : 0 < m) (good : Good u) (B : ℝ) :
    ∀ᶠ z in 𝓝 (base u,0), Signed B z := by
  unfold Signed
  refine eventually_all.mpr fun i => ?_
  have norm : Continuous (fun z : Joint (N m) => dist z.2 (z.1.1 i)) := by fun_prop
  have mid : dist 0 ((base u).1 i) ∈ Ioo (4/5:ℝ) 2 := by rw [unit good]; norm_num
  have all : ∀ᶠ z in 𝓝 (base u,0), ∀ H ∈ Icc (2/5:ℝ) 2,
      ∃ k < N m, B * ‖full m z‖ < |moment z i H k| := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro H h
    obtain ⟨k,hk,ok⟩ := fixed mp good B i (by linarith [h.1] : 1 < 3*H)
    exact ok.mono fun _ e => ⟨k,hk,e⟩
  filter_upwards [all,norm.continuousAt.eventually (Ioo_mem_nhds mid.1 mid.2)]
    with z ok lo H f
  exact ok H ⟨by linarith only [lo.1,f.2],f.1.trans lo.2.le⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySigned
