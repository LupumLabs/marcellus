import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayLabels
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayRank
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayLow
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayPositions

/-! # Common control of the selected regular starts

The spatial ball is the same for every direction and every final
bias height. In it all relative comparison tests are strict. The
angular strip fixes the orientation, while the start list has
already been fixed. A terminal on a direction in this strip must
lie in the same small ball with field norm at most δ.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayBasin

open BranchCircleInverse BranchPairsData BranchPairsGeneric BranchPairsRayJet
open BranchPairsRayRegion BranchPairsRayRoute BranchPairsRayStop BranchPairsRayLow
open Diagonal RaySurface RayAngle RayTrace RayTransverse Set Metric

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space} {B R h r δ : ℝ}

def zone (m : ℕ) (h : ℝ) := closedBall (0:Space) ((2*(m:ℝ)+2)*h)

def tube (a : Data (N m)) (h δ : ℝ) :=
  {y ∈ zone m h | ‖evaluate a y‖ ≤ δ ∧ ‖side y‖ ≤ δ}

structure Basin (a : Data (N m)) (z : Fin (2*m) → Space) (B R h δ : ℝ) : Prop where
  sample : Level.Sample a.1 a.2 0 z
  marked : ∀ j, z j ∈ BranchCircleCone.roots a 0 R
  small : δ < 1
  low : ∀ y ∈ zone m h, Low B (a,y)
  rank : ∀ y ∈ zone m h, ∀ d ∈ strip, Transverse a.1 a.2 (dir d) y
  lift : ∀ j c, 0 < c 0 → angle c ∈ strip → ∀ v y,
    (v,y) ∈ closure (route a.1 a.2 (z j) c) → y ∈ tube a h δ
  first : ∀ j, ∀ d ∈ strip, Contact a (z j) d δ

theorem assemble (mp : 0 < m) (hp : 0 < h) (fit : h*(2*(m:ℝ)+1) < r)
    (packet : Packet a R h (1/2)) (wall : Wall a h r δ) (small : δ < 1)
    (pass : ∀ y ∈ zone m h, Low B (a,y) ∧ ∀ d ∈ strip, Transverse a.1 a.2 (dir d) y) :
    ∃ z, Basin a z B R h δ := by
  obtain ⟨z,s,mark⟩ := BranchPairsRayLabels.select mp hp fit packet
  refine ⟨z,s,fun j => (mark j).1,small,fun y hy => (pass y hy).1,
    fun y hy => (pass y hy).2,?_,?_⟩
  · intro j c cp view t y hit
    have up : BranchPairsRayCone.Up c := by
      have e := dilate (cone view) cp.le
      rwa [← recover cp.ne'] at e
    have info := capture wall (mark j).2 up hit
    exact ⟨by simpa [zone] using info.distance,info.force,info.planar⟩
  exact fun j d hd => stop packet.regular.1.inj packet.regular.1.active wall small
    (s.reg j) (mark j).2 hd

theorem arrivals (b : Basin a z B R h δ) {d : Plane} (hd : d ∈ strip) :
    ∃ P : Finset Space, m ≤ P.card ∧
      ∀ y ∈ P, y ∈ RayReached.ends b.sample ∩ tube a h δ ∧
        RayIntegral.bearing a.1 a.2 y = d ∧ Transverse a.1 a.2 (dir d) y := by
  have positive : 0 < dir d 0 := by simp [dir]
  have view : angle (dir d) ∈ strip := by simpa [angle,dir] using hd
  obtain ⟨P,le,all⟩ := BranchPairsRayPositions.many b.sample b.small
    (fun j => b.first j _ hd) (fun j t y hit =>
      b.rank y (b.lift j _ positive view _ _ hit).1 _ hd)
  refine ⟨P,le,fun y hy => ?_⟩
  obtain ⟨e,g,r,j,t,hit⟩ := all y hy
  exact ⟨⟨e,b.lift j _ positive view _ _ hit⟩,g,r⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayBasin
