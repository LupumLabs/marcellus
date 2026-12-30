import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusCore
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusBypass

/-! # Every initial, intermediate and terminal position on the same set

The spatial support applies to the entire family of regular
components, allowing arbitrary rescaling of the target. It includes
their closures, hence all approaches to every retained terminal.
The core lower bound can consequently be restricted to points with
a single strict nearest label and with no crossing on any of those
approaches. No regularity at the terminal is required.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusSheet

open Electrostatics BranchCircleInverse BranchPairsData BranchPairsRayBasin
open BranchPairsRayFocusRealize BranchPairsRayFocusRoutes BranchPairsRayFocusMass
open BranchPairsRayFocusGap BranchPairsRayFocusScale BranchPairsRayFocusBypass
open BranchPairsRayWeakWide BranchPairsRayWeakFloor BranchPairsRayWeakStrip
open Diagonal RayTrace RayChart RayAngle RayIntegral RaySurface JointWeakFloor
open Level MeasureTheory Metric Set
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {m e d D : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space} {i : Fin (N m)}
  {s B τ R h δ σ γ : ℝ} {S : Set Space}

def visits (a : Data (N m)) (z : Fin (2*m) → Space) (γ : ℝ) :=
  {y | ∃ j c, 0 < c 0 ∧ angle c ∈ window γ ∧
    ∃ t, (t,y) ∈ closure (route a.1 a.2 (z j) c)}

theorem starts (b : Routes a z i B R h δ γ) (gs : γ ≤ 1/2) (j : Fin (2*m)) :
    z j ∈ visits a z γ := by
  let d : Plane := (1/2,3/4)
  have hd : d ∈ window γ :=
    ⟨⟨by norm_num [d],by norm_num [d]⟩,by change γ < 3/4; linarith⟩
  refine ⟨j,dir d,zero_lt_one,by simpa [angle,dir] using hd,0,subset_closure ?_⟩
  apply mem_connectedComponentIn
  change Regular _ _ (RayTube.path (dir d) 0) _
  simpa [RayTube.path] using b.basin.sample.reg j

theorem ends (b : Routes a z i B R h δ γ) (τ : ℝ) (d : ℕ) :
    portion b.basin.sample τ d (window γ) ⊆ visits a z γ := by
  rintro y ⟨⟨⟨reach,_⟩,_⟩,view⟩
  obtain ⟨j,hit⟩ := ((RayReached.iff b.basin.sample).mp reach).2
  exact ⟨j,_,reach.1.2,view,1,hit⟩

theorem confined (b : Routes a z i B R h δ γ) :
    visits a z γ ⊆ {y ∈ zone m h | Closest a i y} := by
  rintro y ⟨j,c,cp,view,t,hit⟩
  obtain ⟨loc,strict⟩ := b.lift j c cp view t y hit
  exact ⟨loc.1,strict⟩

def Bypass (a : Data (N m)) (z : Fin (2*m) → Space) (i : Fin (N m))
    (γ σ : ℝ) (D : ℕ) (S : Set Space) :=
  ∀ x ∈ visits a z γ, x ∉ S ∧ Closest a i x ∧
    ∀ y ∈ visits a z γ, Skips a.1 σ D x y

theorem radius (S : Set Space) (avoid : (0:Space) ∉ closure S)
    (sp : 0 < σ) (D : ℕ) :
    ∃ η > 0, η < min σ (threshold D)/128 ∧ ∀ x ∈ closedBall (0:Space) η, x ∉ S := by
  obtain ⟨r,rp,miss⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isClosed_closure.isOpen_compl.mem_nhds avoid)
  have pp := lt_min sp (positive D)
  let η := min r (min σ (threshold D)/256)
  refine ⟨η,by unfold η; positivity,(min_le_right ..).trans_lt (by linarith only [pp]),?_⟩
  exact fun x hx h => miss (closedBall_subset_closedBall (min_le_left ..) hx) (subset_closure h)

theorem bypass (sp : 0 < σ) (test : Replay (Safe e s d) a B R h δ)
    (b : Routes a z i B R h δ γ) {η : ℝ} (small : (2*(m:ℝ)+2)*h < η)
    (tiny : η < min σ (threshold D)/128) (miss : ∀ x ∈ closedBall (0:Space) η, x ∉ S) :
    Bypass a z i γ σ D S := by
  have info := confined b
  have loc : visits a z γ ⊆ closedBall (0:Space) η :=
    fun _ h => closedBall_subset_closedBall small.le (info h).1
  have low := BranchPairsRayFocusScale.compact (p := a.1)
    (fun x hx => (test.2 x (info hx).1).2.2) loc tiny
  exact fun x hx => ⟨miss _ (loc hx),(info hx).2,
    fun _ hy => BranchPairsRayFocusBypass.all sp low hx hy⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusSheet
