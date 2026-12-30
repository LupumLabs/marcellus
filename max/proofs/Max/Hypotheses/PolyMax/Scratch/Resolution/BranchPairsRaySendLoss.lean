import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendBox

/-! # Every regular start in the protected height band loses its continuation

Choose the spacing of the radial distances first. For fixed spacing
the same compact box survives all sufficiently small perturbations of
the physical data, including perturbations of the sites off the plane.
The stopping time can be required to precede any prescribed positive
fraction of the transfer.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendLoss

open Electrostatics BranchCircleInverse BranchPairsMoments BranchPairsData
open SignSpread SignSpread.Graph Diagonal Filter Topology Metric Set
open BranchPairsRaySendPath
open BranchArcSystem BranchPairsDirections BranchPairsChart BranchPairsRayJet
open scoped RealInnerProductSpace ContDiff
open BranchPairsRaySendMoment
open BranchPairsRaySendSide BranchPairsRaySendShift
open BranchPairsRaySendRate BranchPairsRaySendGuard
open BranchPairsRaySendBox BranchPairsRaySendWalls

set_option autoImplicit false
noncomputable section


variable {m L : ℕ} {u : Idx m → Space} {i j : Fin (N m)}
  {t h s σ R b r l D a M ε : ℝ} {y : Space}

def Inner (m : ℕ) (h : ℝ) (x : Space) :=
  ‖x‖ ≤ (2*(m:ℝ)+1)*h ∧ 3*h ≤ |axial x| ∧ |axial x| ≤ (2*(m:ℝ)-1)*h

def Failed (a : Data (N m)) (i j : Fin (N m)) (h ε : ℝ) :=
  ∀ x : Space, Nondegenerate a.1 a.2 x → Inner m h x → Loses a.1 a.2 i j x ε

def Shelf (m : ℕ) (M t h : ℝ) :=
  (∀ σ : ℝ, |σ| = 1 → Faces m t h σ) ∧
    ∀ z, |z| ≤ (2*(m:ℝ)+1)*h →
      |BranchPairsScale.axial m t h z| < BranchPairsScale.size m t h * M

theorem shelf (mp : 0 < m) :
    ∃ M > 0, ∀ᶠ w : ℝ × ℝ in 𝓝 0, 0 < w.1 → 0 < w.2 → Shelf m M w.1 w.2 := by
  obtain ⟨M,p,tot⟩ := BranchPairsBlowup.uniform m (2*(m:ℝ)+1)
  refine ⟨M,p,?_⟩
  filter_upwards [tot,BranchPairsRaySendWalls.both mp] with w up lo tp hp
  exact ⟨lo tp hp,up tp hp⟩


/-- One compact set traps all the indicated starts, including any
singular intervening solutions through the final empty slice. -/
def Fence (a : Data (N m)) (i j : Fin (N m)) (h ε A : ℝ) :=
  ∃ (K : Set Space) (b : ℝ), IsCompact K ∧ 0 < b ∧ b < ε ∧ b < 1 ∧
    clear a i j b K ∧ K ⊆ closedBall 0 A ∧ ∀ x, Inner m h x → x ∈ K

theorem Fence.failed {a : Data (N m)} {A : ℝ} (f : Fence a i j h ε A) : Failed a i j h ε := by
  obtain ⟨K,b,ck,bp,be,bs,safe,_,all⟩ := f
  exact fun x root inside => stop ck safe bp be.le bs.le root (all x inside)

theorem enclose {A : ℝ} (cap : 0 < A) (mp : 0 < m) (good : Good u)
    (tp : 0 < t) (ep : 0 < ε) (rt : Rate u t i j) (ne : slot i ≠ slot j) (M : ℝ) :
    ∀ᶠ h : ℝ in 𝓝 0, 0 < h → Shelf m M t h →
      ∀ᶠ a in 𝓝 (data u (t,h)), Fence a i j h ε A := by
  obtain ⟨σ,unit,up⟩ : ∃ σ : ℝ, |σ| = 1 ∧ 0 < σ * jump u t i j 0 := by
    rcases lt_or_gt_of_ne (active good tp ne) with neg|pos
    · exact ⟨-1,by norm_num,by simpa using neg⟩
    exact ⟨1,by simp,by simpa using pos⟩
  obtain ⟨D,dp,b,bp,near⟩ := rt σ unit up
  obtain ⟨ρ,rp,rate⟩ := Metric.eventually_nhds_iff.mp near
  let R := min (ρ/2) A
  have rp' : 0 < R := lt_min (half_pos rp) cap
  have rs : R < ρ := lt_of_le_of_lt (min_le_left ..) (half_lt_self rp)
  obtain ⟨a,ap,ab⟩ := exists_between
    (lt_min (lt_min ep one_pos) (lt_min rp (div_pos (half_pos rp') dp)))
  simp only [lt_min_iff] at ab
  obtain ⟨⟨ae,as⟩,ar,ad⟩ := ab
  have small : D*a < R/2 := by rw [mul_comm]; exact (lt_div_iff₀ dp).mp ad
  have size : ∀ᶠ h : ℝ in 𝓝 0, (2*(m:ℝ)+1)*h < R/2 :=
    (show ContinuousAt (fun h : ℝ => (2*(m:ℝ)+1)*h) 0 by fun_prop).eventually
      (gt_mem_nhds (show (2*(m:ℝ)+1)*0 < R/2 by rw [mul_zero]; positivity))
  have tail : ∀ᶠ h : ℝ in 𝓝 0, 2*(t*h^2)^m*M < b*a :=
    (show Continuous (fun h : ℝ => 2*(t*h^2)^m*M) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (show 2*(t*0^2)^m*M < b*a by
        rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_pow mp.ne',mul_zero,zero_mul]; positivity))
  filter_upwards [size,tail] with h room small_h hp base
  obtain ⟨l,r,lh,th,hr,rh,first,last⟩ := base.1 σ unit
  have paid : BranchPairsScale.size m t h * M < b*a*h := by
    unfold BranchPairsScale.size
    exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_right small_h hp)
  have clean : clear (data u (t,h)) i j a (box R l r) := by
    apply guard good tp hp bp dp ap unit lh rh first last (rh.trans_lt room) small
      (fun z hz => (base.2 z hz).trans paid)
    intro s hs y hy
    refine rate (y := (h,s,y)) ?_
    rw [dist_zero_right,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hp,abs_of_nonneg hs.1]
    have hρ : h < ρ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hp.le]
    exact max_lt hρ (max_lt (hs.2.trans_lt ar)
      ((mem_closedBall_zero_iff.mp hy.1).trans_lt rs))
  filter_upwards [stable (compact ..) clean] with u safe
  refine ⟨_,a,compact ..,ap,ae,as,safe,?_,fun x inside => ?_⟩
  · exact fun y hy => closedBall_subset_closedBall (min_le_right ..) hy.1
  exact ⟨mem_closedBall_zero_iff.mpr
    (inside.1.trans (room.le.trans (half_le_self rp'.le))),th.trans inside.2.1,
    inside.2.2.trans hr⟩

theorem shell (mp : 0 < m) (good : Good u) (tp : 0 < t) (ep : 0 < ε)
    (rt : Rate u t i j) (ne : slot i ≠ slot j) (M : ℝ) :
    ∀ᶠ h : ℝ in 𝓝 0, 0 < h → Shelf m M t h →
      ∀ᶠ a in 𝓝 (data u (t,h)), Failed a i j h ε := by
  filter_upwards [enclose zero_lt_one mp good tp ep rt ne M] with h ok hp base
  exact (ok hp base).mono fun _ f => f.failed

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendLoss
