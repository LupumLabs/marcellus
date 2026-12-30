import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusWindow

/-! # Joint realization with unique nearest-site control

Fix one limiting transverse chart. A common angular window of area
at least 1/4 works for every precision and every requested small
radius. The selected generic array retains the clearance and signed
tests on the whole spatial observation ball.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusRealize

open BranchCircleInverse BranchPairsMoments BranchPairsData BranchPairsDirections
open BranchPairsChart BranchPairsRayBasin BranchPairsRayFocusSelect BranchPairsRayFocusWindow
open BranchPairsRayWeakStrip BranchPairsRayWeakRoom BranchPairsRayLow Diagonal RaySurface
open BranchPairsScale (size)
open Filter Topology Metric MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} {P : Joint (N m) → Prop}
  {η : ℝ}

theorem stages (m : ℕ) {F : ℝ → ℝ → Prop}
    (work : ∀ᶠ w : ℝ × ℝ in 𝓝 0,
      0 < w.1 → 0 < w.2 → BranchPairsRayFocusGap.Room m w.1 w.2 → F w.1 w.2) :
    ∃ t > 0, ∃ h > 0, F t h := by
  obtain ⟨b,bp,step⟩ := Metric.eventually_nhds_iff.mp work
  let t := b/2
  have tp : 0 < t := half_pos bp
  have small : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h < b :=
    (gt_mem_nhds bp : ∀ᶠ h in 𝓝 (0:ℝ), h < b).filter_mono nhdsWithin_le_nhds
  obtain ⟨h,room,lt,hp⟩ := (((BranchPairsRayFocusGap.room m tp).filter_mono
    nhdsWithin_le_nhds).and (small.and self_mem_nhdsWithin)).exists
  have ph : 0 < h := hp
  refine ⟨t,tp,h,ph,step (y := (t,h)) ?_ tp ph room⟩
  rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos tp,abs_of_pos ph]
  exact max_lt (half_lt_self bp) lt

theorem common (mp : 0 < m) (good : Good u) (C : Model u L) (k : Fin 2)
    (live : ∀ᶠ z in 𝓝 (base u,0), P z) (B : ℝ) (ep : 0 < η) :
    ∃ (a : Data (N m)) (z : Fin (2*m) → Space) (R h δ : ℝ),
      0 < R ∧ 0 < h ∧ 0 < δ ∧ (2*(m:ℝ)+2)*h < η ∧
      Replay P a B R h δ ∧ Basin a z B R h δ ∧ One C k a h δ := by
  obtain ⟨R,rp,c,cp,K,kp,ok⟩ := BranchPairsRayWeakStrip.common mp good live
  let F (t h : ℝ) := ∃ (a : Data (N m)), (2*(m:ℝ)+2)*h < η ∧
    Replay P a B R h (K*size m t h) ∧ One C k a h (K*size m t h)
  have thin : ∀ᶠ w : ℝ × ℝ in 𝓝 0, (2*(m:ℝ)+2)*w.2 < η :=
    (continuousAt_const.mul continuousAt_snd).eventually
      (gt_mem_nhds (show (2*(m:ℝ)+2)*(0:ℝ × ℝ).2 < η by simpa using ep))
  have all : ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 →
      BranchPairsRayFocusGap.Room m w.1 w.2 → F w.1 w.2 := by
    filter_upwards [thin,ok B,BranchPairsRayFocusSelect.choose C mp good cp K k]
      with w sh replay choose tp hp room
    obtain ⟨a,ha,g,one⟩ := choose tp hp room
    exact ⟨a,sh,replay tp hp a ha g,one⟩
  obtain ⟨t,tp,h,hp,a,sh,proof,one⟩ := stages m all
  obtain ⟨z,b⟩ := proof.1.2
  exact ⟨a,z,R,h,_,rp,hp,mul_pos kp (BranchPairsMargin.positive m tp hp),sh,proof,b,one⟩

theorem clear (good : Good u) :
    ∀ᶠ z in 𝓝 ((base u,0) : Joint (N m)), ∀ i, 1/2 < dist z.2 (z.1.1 i) := by
  refine eventually_all.mpr fun i => ?_
  have ct : Continuous (fun z : Joint (N m) => dist z.2 (z.1.1 i)) := by fun_prop
  have room : 1/2 < dist 0 ((base u).1 i) := by
    rw [BranchPairsRayMoment.unit good]
    norm_num
  exact ct.continuousAt.eventually (lt_mem_nhds room)

def Safe (e : ℕ) (s : ℝ) (d : ℕ) (w : Joint (N m)) :=
  layout e s w ∧ Low (2^d) w ∧ ∀ i, 1/2 < dist w.2 (w.1.1 i)

theorem family (m e : ℕ) (mp : 0 < m) :
    ∃ (s : ℝ) (u : Idx m → Space) (L : ℕ) (C : Model u L) (k : Fin 2),
      0 < s ∧ (1:ℝ≥0∞)/4 ≤ volume (window C k) ∧
      ∀ d : ℕ, ∀ B η : ℝ, 0 < η →
        ∃ (a : Data (N m)) (z : Fin (2*m) → Space) (R h δ : ℝ),
          0 < R ∧ 0 < h ∧ 0 < δ ∧ (2*(m:ℝ)+2)*h < η ∧
          Replay (Safe e s d) a B R h δ ∧ Basin a z B R h δ ∧ One C k a h δ := by
  have ok : ∀ᶠ z in 𝓝 (BranchPairsRayWeakMove.reference (fun _ : Idx m => 1)), Quiet e z :=
    (BranchPairsRayWeakLocal.uniform mp e).and (BranchPairsRayWeakPlan.cheap mp e)
  obtain ⟨u,good,ev⟩ := BranchPairsRayWeakMove.select (fun _ => zero_le_one) ok
  obtain ⟨s,sp,_,room⟩ := BranchPairsRayWeakRoom.choose good
  obtain ⟨L,⟨C⟩⟩ := BranchPairsFrame.chart mp good
  obtain ⟨k,vol⟩ := BranchPairsRayFocusWindow.choose C
  refine ⟨s,u,L,C,k,sp,vol,fun d B η ep => common mp good C k ?_ B ep⟩
  exact (ev.and room).and ((unsigned mp good _).and (clear good))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusRealize
