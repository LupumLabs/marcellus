import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusRoutes

/-! # The same orientation for arbitrarily small slabs and apertures

The source label and positive separation are fixed before prescribing
the relative field test, physical radius or excluded angular band.
Both perturbation budgets are enforced on the final generic array.
The aperture is positive and does not vary between starts.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusFamily

open BranchCircleInverse BranchPairsMoments BranchPairsData BranchPairsDirections
open BranchPairsChart BranchPairsRayBasin BranchPairsRayFocusAlign BranchPairsRayFocusRoutes
open BranchPairsRayFocusRealize BranchPairsRayWeakCage BranchPairsRayWeakWide
open BranchPairsRayWeakStrip BranchPairsRayWeakRoom BranchPairsRayLow Diagonal RaySurface
open BranchPairsScale (size)
open Filter Topology Metric Set

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} {P : Joint (N m) → Prop}
  {C : Model u L} {k : Fin 2} {η γ : ℝ}

theorem common (mp : 0 < m) (good : Good u) (face : Facing C k)
    (live : ∀ᶠ z in 𝓝 (base u,0), P z) (B : ℝ)
    (ep : 0 < η) (gp : 0 < γ) (gs : γ ≤ 1/2) :
    ∃ (a : Data (N m)) (z : Fin (2*m) → Space) (R h δ : ℝ),
      0 < R ∧ 0 < h ∧ 0 < δ ∧ (2*(m:ℝ)+2)*h < η ∧
      Replay P a B R h δ ∧ Routes a z (BranchPairsRayFocusGap.mark m k) B R h δ γ := by
  obtain ⟨R,rp,c,cp,K,_,ok⟩ := BranchPairsRayWeakStrip.common mp good
    (live.and (BranchPairsRayFocusFrame.uniform mp good gp))
  have pl : 1 ≤ γ⁻¹ := one_le_inv₀ gp |>.mpr (by linarith)
  obtain ⟨r,rr,l,lp,A,ap,cover⟩ := common_tube mp good pl
  have thin : ∀ᶠ w : ℝ × ℝ in 𝓝 0, (2*(m:ℝ)+2)*w.2 < η :=
    (continuousAt_const.mul continuousAt_snd).eventually
      (gt_mem_nhds (show (2*(m:ℝ)+2)*(0:ℝ × ℝ).2 < η by simpa using ep))
  have fits : ∀ᶠ w : ℝ × ℝ in 𝓝 0, w.2*(2*(m:ℝ)+1) < r :=
    (continuousAt_snd.mul continuousAt_const).eventually (gt_mem_nhds (by simpa using rr))
  let F (t h : ℝ) := ∃ a z, (2*(m:ℝ)+2)*h < η ∧
    Replay P a B R h (A*size m t h) ∧
    Routes a z (BranchPairsRayFocusGap.mark m k) B R h (A*size m t h) γ
  have all : ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
      BranchPairsRayFocusGap.Room m w.1 w.2 → F w.1 w.2 := by
    filter_upwards [thin,fits,ok B,cover,BranchPairsDrop.slack mp A,
      continuousAt_snd.eventually (gt_mem_nhds zero_lt_one),
      BranchPairsRayFocusSelect.choose C mp good (lt_min cp lp) A k]
      with w sh fit replay cage small short choose tp hp room
    obtain ⟨a,ha,g,one⟩ := choose tp hp room
    have scale := (BranchPairsMargin.positive m tp hp).le
    have first := replay tp hp a
      (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left ..) scale) ha) g
    have full := cage tp hp a
      (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_right ..) scale) ha)
    obtain ⟨z,b⟩ := assemble mp gp gs hp fit first full ((small tp hp).1.trans short)
      (fun y hy => (first.2 y hy).2) one face
    exact ⟨a,z,sh,⟨⟨first.1.1,z,b.basin⟩,fun y hy => (first.2 y hy).1⟩,b⟩
  obtain ⟨t,tp,h,hp,a,z,sh,test,b⟩ := stages m all
  exact ⟨a,z,R,h,_,rp,hp,mul_pos ap (BranchPairsMargin.positive m tp hp),sh,test,b⟩

theorem family (m e : ℕ) (mp : 0 < m) :
    ∃ (i : Fin (N m)) (s : ℝ), 0 < s ∧ s ≤ 1 ∧ ∀ d : ℕ, ∀ B η γ : ℝ,
      0 < η → 0 < γ → γ ≤ 1/2 →
        ∃ (a : Data (N m)) (z : Fin (2*m) → Space) (R h δ : ℝ),
          0 < R ∧ 0 < h ∧ 0 < δ ∧ (2*(m:ℝ)+2)*h < η ∧
          Replay (Safe e s d) a B R h δ ∧ Routes a z i B R h δ γ := by
  have ok : ∀ᶠ z in 𝓝 (BranchPairsRayWeakMove.reference (fun _ : Idx m => 1)), Quiet e z :=
    (BranchPairsRayWeakLocal.uniform mp e).and (BranchPairsRayWeakPlan.cheap mp e)
  obtain ⟨u,L,C,k,good,face,ev⟩ := BranchPairsRayFocusAlign.select mp ok
  obtain ⟨s,sp,sl,room⟩ := BranchPairsRayWeakRoom.choose good
  refine ⟨BranchPairsRayFocusGap.mark m k,s,sp,sl,fun d B η γ ep gp gs =>
    common mp good face ?_ B ep gp gs⟩
  exact (ev.and room).and ((unsigned mp good _).and (clear good))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusFamily
