import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendZone

/-! # Joint generic realization of angular costs and transfer losses

The extra predicate H can specialize to any dense preparation
compatible with regularity of all signings. The sign chamber,
transfer barriers, angular window and all open geometric tests are
enforced on one physical perturbation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendChoose

open Electrostatics BranchCircleInverse BranchPairsMoments BranchPairsData
open BranchArcSystem BranchPairsDirections BranchPairsChart BranchPairsRayJet
open Diagonal RaySurface RayAngle BranchPairsRayWeakWide
open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open BranchPairsRayWeakStrip BranchPairsRayWeakRoom BranchPairsRayFocusRealize
open BranchPairsRayFocusScale BranchPairsRayBasin BranchPairsRaySendCommon
open BranchPairsGeneric BranchPairsRaySendZone
open BranchPairsScale (size)
open Challenge Chamber Height

set_option autoImplicit false
noncomputable section


variable {m n L e d K : ℕ} {u : Idx m → Space} {s γ ε B : ℝ}

/-- Density is simultaneous with the ordinary regular preparation. -/
def Frequent (H : Data n → Prop) :=
  ∀ a, ∃ᶠ b in 𝓝 a, SignSpread.Prepared.Data b.1 b.2 ∧ GeneralPosition b.1 ∧
    AllGood (parameters b.1 b.2) ∧ H b

theorem generic (hn : 4 ≤ n) : Frequent (n := n) (fun _ => True) := by
  intro a
  exact (SignSpread.GenericDense.full hn a).mono fun _ h => ⟨h.1,h.2.1,h.2.2,trivial⟩

/-- Retain the angular cage itself, so an arrival from any added row
can also be tested against the same spatial boundary. -/
def ClosedBand (a : Data (N m)) (h γ : ℝ) :=
  ∃ r, (2*(m:ℝ)+1)*h < r ∧ BranchPairsRayWeakCage.Cage γ⁻¹ a h r

theorem guarded (mp : 0 < m) (good : Good u) (ep : 0 < ε)
    {P : Joint (N m) → Prop} (live : ∀ᶠ z in 𝓝 (base u,0), P z)
    {H : Data (N m) → Prop} (freq : Frequent H) (B : ℝ)
    (gp : 0 < γ) (gs : γ ≤ 1/2) :
    ∃ (a : Data (N m)) (z : Fin (2*m) → Space) (R h δ : ℝ), 0 < R ∧ 0 < h ∧ 0 < δ ∧
      H a ∧ Replay P a B R h δ ∧ Basin a z B R h δ ∧ Stays a z h γ ∧
      Enclosed a h ε R ∧ ClosedBand a h γ := by
  obtain ⟨R,rp,c,cp,T,_,ok⟩ := BranchPairsRayWeakStrip.common mp good live
  let F := fun z : Joint (N m) => P z ∧ H z.1
  have given : ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
      ∃ᶠ a in 𝓝 (data u w), Replay F a B R w.2 (T*size m w.1 w.2) := by
    filter_upwards [ok B,(BranchPairsData.close u).eventually (signs u).eventually_nhds]
      with w replay near tp hp
    have room := ball_mem_nhds (data u w) (mul_pos cp (BranchPairsMargin.positive m tp hp))
    refine ((freq (data u w)).and_eventually (near.and room)).mono ?_
    rintro a ⟨⟨pr,pos,all,h⟩,sg,small⟩
    have r := replay tp hp a small ⟨pr,pos,all,sg⟩
    exact ⟨r.1,fun y hy => ⟨r.2 y hy,h⟩⟩
  obtain ⟨A,ap,pick⟩ := BranchPairsRayWeakRealize.realize mp good gp gs given
  obtain ⟨L,⟨C⟩⟩ := BranchPairsFrame.chart mp good
  have large : 1 ≤ γ⁻¹ := (one_le_inv₀ gp).mpr (by linarith)
  obtain ⟨r,rad,wall⟩ := BranchPairsRayWeakCage.common mp good large
  have fits : ∀ᶠ w : ℝ × ℝ in 𝓝 0, (2*(m:ℝ)+1)*w.2 < r :=
    (continuousAt_const.mul continuousAt_snd).eventually (gt_mem_nhds (by simpa))
  have both : ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
      ∃ᶠ a in 𝓝 (data u w), ClosedBand a w.2 γ ∧
        Replay F a B R w.2 (A*size m w.1 w.2) ∧
        ∃ z, Basin a z B R w.2 (A*size m w.1 w.2) ∧ Stays a z w.2 γ := by
    filter_upwards [pick,wall,fits] with w f g h tp hp
    exact ((f tp hp).and_eventually (g tp hp)).mono fun _ data => ⟨⟨r,h,data.2⟩,data.1⟩
  obtain ⟨t,tp,h,hp,a,⟨guard,test,z,b,stay⟩,fail⟩ :=
    BranchPairsRaySendCommon.choose_at rp C mp good ep both
  have center : (0:Space) ∈ zone m h := mem_closedBall_self (by positivity)
  exact ⟨a,z,R,h,_,rp,hp,mul_pos ap (BranchPairsMargin.positive m tp hp),
    (test.2 _ center).2,⟨test.1,fun y hy => (test.2 y hy).1⟩,b,stay,fail,guard⟩

theorem fixture (mp : 0 < m) (good : Good u) (ep : 0 < ε)
    {P : Joint (N m) → Prop} (live : ∀ᶠ z in 𝓝 (base u,0), P z)
    {H : Data (N m) → Prop} (freq : Frequent H) (B : ℝ)
    (gp : 0 < γ) (gs : γ ≤ 1/2) :
    ∃ (a : Data (N m)) (z : Fin (2*m) → Space) (R h δ : ℝ), 0 < R ∧ 0 < h ∧ 0 < δ ∧
      H a ∧ Replay P a B R h δ ∧ Basin a z B R h δ ∧ Stays a z h γ ∧ All a h ε := by
  obtain ⟨a,z,R,h,δ,rp,hp,dp,extra,test,b,stay,fail,_⟩ :=
    guarded mp good ep live freq B gp gs
  exact ⟨a,z,R,h,δ,rp,hp,dp,extra,test,b,stay,fail.all⟩

theorem enclosed (m e : ℕ) (mp : 0 < m) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ d L K : ℕ, ∀ B γ ε : ℝ, 0 < γ → γ ≤ 1/2 → 0 < ε →
      ∀ H : Data (N m) → Prop, Frequent H →
        ∃ (a : Data (N m)) (z : Fin (2*m) → Space) (R h δ : ℝ),
          0 < R ∧ 0 < h ∧ 0 < δ ∧ H a ∧ Replay (Fit e s d L K γ) a B R h δ ∧
          Basin a z B R h δ ∧ Stays a z h γ ∧
          Enclosed a h ε R ∧ ClosedBand a h γ := by
  have ok : ∀ᶠ z in 𝓝 (BranchPairsRayWeakMove.reference (fun _ : Idx m => 1)), Quiet e z :=
    (BranchPairsRayWeakLocal.uniform mp e).and (BranchPairsRayWeakPlan.cheap mp e)
  obtain ⟨u,good,ev⟩ := BranchPairsRayWeakMove.select (fun _ => zero_le_one) ok
  obtain ⟨s,sp,sl,room⟩ := BranchPairsRayWeakRoom.choose good
  exact ⟨s,sp,sl,fun d L K B γ ε gp gs ep H freq =>
    guarded mp good ep (near mp good gp (ev.and room) d L K) freq B gp gs⟩

theorem choose (m e : ℕ) (mp : 0 < m) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ d L K : ℕ, ∀ B γ ε : ℝ, 0 < γ → γ ≤ 1/2 → 0 < ε →
      ∀ H : Data (N m) → Prop, Frequent H →
        ∃ (a : Data (N m)) (z : Fin (2*m) → Space) (R h δ : ℝ),
          0 < R ∧ 0 < h ∧ 0 < δ ∧ H a ∧ Replay (Fit e s d L K γ) a B R h δ ∧
          Basin a z B R h δ ∧ Stays a z h γ ∧ All a h ε := by
  obtain ⟨s,sp,sl,pick⟩ := enclosed m e mp
  refine ⟨s,sp,sl,?_⟩
  intro d L K B γ ε gp gs ep H freq
  obtain ⟨a,z,R,h,δ,rp,hp,dp,extra,test,b,stay,fail,_⟩ := pick d L K B γ ε gp gs ep H freq
  exact ⟨a,z,R,h,δ,rp,hp,dp,extra,test,b,stay,fail.all⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendChoose
