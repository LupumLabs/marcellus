import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakWide
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakRoom

/-! # One physical realization for both angular windows

The same list of 2m starts has m distinct reached positions at every
bearing in the original strip and uniform confinement outside any
chosen horizontal band of width γ. These properties coexist with
the prescribed weakness and fixed separation. The latter separation
is fixed before the bandwidth or the field comparison level.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakRealize

open BranchPairsMoments BranchPairsData BranchPairsDirections BranchCircleInverse
open BranchPairsGeneric BranchPairsRayBasin BranchPairsRayWeakStrip BranchPairsRayWeakRoom
open BranchPairsRayRegion BranchPairsRayRoute BranchPairsRayStop BranchPairsRayWeakCage
open BranchPairsRayWeakWide (Stays)
open BranchPairsScale (size)
open Diagonal RayAngle Filter Topology Metric Set

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {P : Joint (N m) → Prop} {a : Data (N m)} {γ B R r l h δ D : ℝ}

theorem choose (mp : 0 < m) (hp : 0 < h) (gp : 0 < γ)
    (fit : h*(2*(m:ℝ)+1) < min r l) (test : Replay P a B R h D)
    (wall : Wall a h r δ) (small : δ < 1) (cage : Cage γ⁻¹ a h l) :
    ∃ z, Basin a z B R h δ ∧ Stays a z h γ := by
  obtain ⟨_,old⟩ := test.1.2
  obtain ⟨z,sample,mark⟩ := BranchPairsRayLabels.select mp hp fit test.1.1
  have left (j) : z j ∈ region m h r :=
    ⟨closedBall_subset_closedBall (min_le_left ..) (mark j).2.1,(mark j).2.2⟩
  have right (j) : z j ∈ region m h l :=
    ⟨closedBall_subset_closedBall (min_le_right ..) (mark j).2.1,(mark j).2.2⟩
  refine ⟨z,⟨sample,fun j => (mark j).1,small,old.low,old.rank,?_,?_⟩,
    BranchPairsRayWeakWide.lift gp cage right⟩
  · intro j c cp view t y hit
    have up : BranchPairsRayCone.Up c := by
      have f := dilate (cone view) cp.le
      rwa [← recover cp.ne'] at f
    have info := capture wall (left j) up hit
    exact ⟨by simpa [zone] using info.distance,info.force,info.planar⟩
  exact fun j d hd => stop test.1.1.regular.1.inj test.1.1.regular.1.active wall small
    (sample.reg j) (left j) hd

/-- Preserve the frequent generic realization, including arbitrary local tests. -/
theorem realize {u : Idx m → Space} {K : ℝ} (mp : 0 < m) (good : Good u)
    (gp : 0 < γ) (gs : γ ≤ 1/2)
    (work : ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
      ∃ᶠ a in 𝓝 (data u w), Replay P a B R w.2 (K*size m w.1 w.2)) :
    ∃ A > 0, ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
      ∃ᶠ a in 𝓝 (data u w), Replay P a B R w.2 (A*size m w.1 w.2) ∧
        ∃ z, Basin a z B R w.2 (A*size m w.1 w.2) ∧ Stays a z w.2 γ := by
  obtain ⟨r,rr,c,cp,A,ap,guard⟩ := BranchPairsRayUniform.common mp good
  have gl : 1 ≤ γ⁻¹ := one_le_inv₀ gp |>.mpr (by linarith)
  obtain ⟨l,lp,cage⟩ := BranchPairsRayWeakCage.common mp good gl
  have test : ∀ᶠ w : ℝ × ℝ in 𝓝 0, w.2*(2*(m:ℝ)+1) < min r l :=
    (continuousAt_snd.mul continuousAt_const).eventually
      (gt_mem_nhds (by simpa using lt_min rr lp))
  refine ⟨A,ap,?_⟩
  filter_upwards [work,guard,cage,test,BranchPairsDrop.slack mp A,
    continuousAt_snd.eventually (gt_mem_nhds zero_lt_one)]
    with w base wall extra fits thin short tp hp
  have pos := BranchPairsMargin.positive m tp hp
  have ball := ball_mem_nhds (data u w) (mul_pos cp pos)
  refine ((base tp hp).and_eventually ((extra tp hp).and ball)).mono ?_
  rintro a ⟨ok,atCage,close⟩
  obtain ⟨z,b,stays⟩ := choose mp hp gp fits ok (wall tp hp a close)
    ((thin tp hp).1.trans short) atCage
  exact ⟨⟨⟨ok.1.1,z,b⟩,ok.2⟩,z,b,stays⟩

theorem actual (m e : ℕ) (mp : 0 < m) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ B γ : ℝ, 0 < γ → γ ≤ 1/2 →
      ∃ (a : Data (N m)) (z : Fin (2*m) → Space) (R h δ : ℝ), 0 < R ∧ 0 < h ∧ 0 < δ ∧
        Replay (layout e s) a B R h δ ∧ Basin a z B R h δ ∧ Stays a z h γ := by
  obtain ⟨s,sp,sl,u,good,R,rp,K,_,work⟩ := BranchPairsRayWeakRoom.family m e mp
  refine ⟨s,sp,sl,fun B γ gp gs => ?_⟩
  obtain ⟨A,ap,pick⟩ := realize mp good gp gs (work B)
  have near : Tendsto (fun t : ℝ => (t,t)) (𝓝[>] (0:ℝ)) (𝓝 (0 : ℝ × ℝ)) :=
    (continuous_id.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨h,ok,hp⟩ := ((near.eventually pick).and self_mem_nhdsWithin).exists
  obtain ⟨a,ha,z,basin,stay⟩ := (ok hp hp).exists
  exact ⟨a,z,R,h,_,rp,hp,mul_pos ap (BranchPairsMargin.positive m hp hp),ha,basin,stay⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakRealize
