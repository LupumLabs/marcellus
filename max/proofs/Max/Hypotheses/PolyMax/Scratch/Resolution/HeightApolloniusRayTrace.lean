import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayRate
import Max.Hypotheses.PolyMax.Diagonal.RayReached

/-! # Terminal positions specified by their physical trace

The input consists of actual positions, a bearing and a terminal
closure condition. No regularity of the initial position has to be
assumed separately. A nonempty connected component in the regular
locus already supplies it. The reference frame can be chosen after
the set of terminal positions, even when it is initially infinite.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayTrace

open Electrostatics Diagonal Diagonal.Level Diagonal.RayDirection Diagonal.RayTransverse
open Diagonal.RaySurface Diagonal.RayAngle Diagonal.RayAtlas Diagonal.RayIntegral
open HeightApolloniusOrientation HeightApolloniusRayRate HeightApolloniusRate
open Set Filter Topology

set_option autoImplicit false
noncomputable section
open scoped Classical

variable {n b d m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {F : Frame n b d} {x y : Space} {a : Plane} {S : Set Space}

def Event (p : Fin n → Space) (q : Fin n → ℝ) (a : Plane) (y : Space) :=
  y ∈ Domain p q ∧ bearing p q y = a ∧
    ∃ x, ((1:unitInterval),y) ∈ closure (RayTrace.route p q x (field p q y))

def ValidOn (F : Frame n b d) (p : Fin n → Space) (S : Set Space) :=
  (∀ y ∈ S, Law F p y) ∧ (HeightApolloniusMissing.Primitive F ∨ ∀ y ∈ S, Live F y)

theorem start (hit : ((1:unitInterval),y) ∈ closure (RayTrace.route p q x (field p q y))) :
    Regular p q 0 x := by
  have nonempty : (RayTrace.route p q x (field p q y)).Nonempty :=
    closure_nonempty_iff.mp ⟨_,hit⟩
  have h := connectedComponentIn_nonempty_iff.mp nonempty
  change Regular p q (RayTube.path (field p q y) 0) x at h
  simpa [RayTube.path] using h

theorem arrival (ok : Good p q (dir a)) (ev : Event p q a y) : Arrival p q (dir a) y := by
  obtain ⟨legal,angle,x,hit⟩ := ev
  let s : Sample p q 0 (fun _ : Fin 1 => x) :=
    ⟨fun _ _ _ => Subsingleton.elim ..,fun _ => start hit⟩
  exact ⟨RayAngle.live _,ok _ (position.mpr ⟨legal,angle⟩),_,_,s,
    (RayReached.fiber s).mp
      ⟨(RayReached.iff s).mpr ⟨legal,0,hit⟩,angle⟩⟩

theorem count (ok : Good p q (dir a)) (ev : ∀ y ∈ S, Event p q a y)
    (laws : ValidOn F p S) :
    S.encard ≤ HeightApolloniusRayMissing.bound n b d :=
  HeightApolloniusRayMissing.count (RayAngle.live _)
    (fun y hy => (lane_of_arrival (arrival ok (ev y hy))).2) laws.1 laws.2

theorem rate {D : ℕ → ℕ} (slow : Slow D) (hd : 0 < d) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : Fin n → Space) (q : Fin n → ℝ) (a : Plane),
      Good p q (dir a) → ∀ S : Finset Space, (∀ y ∈ S, Event p q a y) →
      ∀ u, SignSpread.Rates.depth n d/4 ≤ u → u ≤ SignSpread.Rates.depth n d → 2^u < S.card →
      ∀ r ≤ D n, ∀ b : ℕ, ∀ F : Frame n b r, ValidOn F p S → (m-1)*u < m*b := by
  filter_upwards [single slow hd hm] with n high
  intro p q a ok S ev
  exact high p q (dir a) S (fun y hy => arrival ok (ev y hy))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayTrace
