import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscSignal
import Max.Hypotheses.PolyMax.Diagonal.RayFinite

/-! # Flat charts cannot contain a reached contact

At every actual terminal point there are arbitrarily near regular
positions with strictly smaller levels on the same ray. Even if the
limit is on the boundary of the counting ball, the larger complex
disk sees a nonconstant bias. Thus an attained zero complex maximum
is harmless for the reachable count.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscReached

open Electrostatics Diagonal Diagonal.Level Diagonal.RaySurface Diagonal.RayReached
open Diagonal.RayAngle Diagonal.RayIntegral Diagonal.RayChart Diagonal.RayEnd
open BranchPairsRayOscFrame BranchPairsRayOscLift BranchPairsRayOscGraph
open BranchPairsRayOscCount BranchPairsRayOscSignal
open BranchChartLine (radius)
open BranchComplexChart (box)
open Metric Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {n m L J : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {a : Plane} {x y : Space} {δ ρ : ℝ} {s : Sample p q 0 z}

/-- The approach occurs in the physical field itself. -/
theorem before (hy : y ∈ ends s) (dp : 0 < δ) :
    ∃ w : Space, dist w y < δ ∧ ∃ t : ℝ, t < 1 ∧ field p q w = t • field p q y := by
  obtain ⟨domain,j,lim⟩ := (RayReached.iff s).mp hy
  have start : ((0:unitInterval),z j) ∈ locus p q (RayTube.path (field p q y)) := by
    change Regular p q (RayTube.path _ 0) _
    simpa [RayTube.path] using s.reg j
  rw [RayTrace.route,connectedComponentIn_eq_image start] at lim
  let v : locus p q (RayTube.path (field p q y)) := ⟨(0,z j),start⟩
  have arrive : Reaches v 1 y := ⟨domain.1,by simp [RayTube.path],lim⟩
  have near : ∀ᶠ u : RayTube.Point in 𝓝 ((1:unitInterval),y), dist u.2 y < δ :=
    (continuous_snd.continuousAt (x := ((1:unitInterval),y))).eventually
      (show ∀ᶠ w in 𝓝 y, dist w y < δ from ball_mem_nhds y dp)
  obtain ⟨_,⟨b,hb,rfl⟩,inside⟩ := ((mem_closure_iff_frequently.mp lim).and_eventually near).exists
  have ht : time b ∈ Iio (1:unitInterval) := by
    rw [← RayTerminal.times (RayTube.time_cont _) rfl arrive]
    exact ⟨b,hb,rfl⟩
  exact ⟨point b,inside,_,ht,(reg b).value⟩

/-- The center may be any point with field on the same line, including zero. -/
def Base (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (a : Plane) :=
  ∃ t : ℝ, field p q x = t • dir a

theorem along (base : Base p q x a) (hy : y ∈ ends s) (ang : bearing p q y = a) :
    OnLine p q x (dir a) y := by
  obtain ⟨b,e⟩ := base
  obtain ⟨_,t,_,eq⟩ := RayDirection.on_ray ((fiber s).mp ⟨hy,ang⟩)
  exact ⟨t-b,by rw [eq,e,sub_smul]⟩

variable [NeZero n] {C : Frame p q x (dir a) L} (D : Lift C)

theorem live (base : Base p q x a) (hy : y ∈ ends s) (ang : bearing p q y = a)
    (rp : 0 < ρ) (fit : ρ ≤ radius p x L) (close : dist y x ≤ ρ) :
    ¬ Bound D ρ 0 := by
  intro flat
  have same (u : Space) (line : OnLine p q x (dir a) u) (near : dist u x ≤ 2*ρ) :
      field p q u = field p q x := by
    obtain ⟨t,e⟩ := line
    have h := flat (param C u) ((lower C u).trans (by linarith))
    rw [identify D e (by linarith [(room rp fit).2]),Complex.norm_real,Real.norm_eq_abs,
      abs_nonpos_iff] at h
    rw [h,zero_smul] at e
    exact sub_eq_zero.mp e
  have eq := same y (along base hy ang) (by linarith)
  obtain ⟨w,near,t,lt,move⟩ := before hy rp
  obtain ⟨b,bx⟩ := base
  have line : OnLine p q x (dir a) w := ⟨t*b-b,by rw [move,eq,bx,sub_smul,smul_smul]⟩
  have he := same w line (by linarith [dist_triangle w y x])
  have hh := congrArg (fun u : Space => u 0) (move.symm.trans (he.trans eq.symm))
  simp only [PiLp.smul_apply,smul_eq_mul] at hh
  exact (mul_lt_of_lt_one_left hy.1.2 lt).ne hh

theorem reached (base : Base p q x a) (s : Sample p q 0 z)
    (rp : 0 < ρ) (fit : ρ ≤ radius p x L) (ok : Visible D ρ J) :
    ((ends s ∩ bearing p q ⁻¹' {a}) ∩ closedBall x ρ).encard ≤ ↑(J+1) := by
  obtain ⟨u,v,lo,hi,cap⟩ := ok
  by_cases ne : v = u
  · rw [ne,sub_self,abs_zero,mul_zero] at cap
    have none : (ends s ∩ bearing p q ⁻¹' {a}) ∩ closedBall x ρ = ∅ :=
      eq_empty_of_forall_notMem fun _ h => live D base h.1.1 h.1.2 rp fit h.2 cap
    simp [none]
  refine (encard_mono ?_).trans (count D rp fit lo hi ne cap)
  exact fun _ h => ⟨h.2,along base h.1.1 h.1.2,h.1.1.1.1⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscReached
