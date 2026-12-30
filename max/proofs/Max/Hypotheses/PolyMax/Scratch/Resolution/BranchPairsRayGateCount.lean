import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayGateExit
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayDouble

/-! # Counting reached positions by the starts in one chart

We charge the complete union over all original starts in a radius-ρ
ball. At most two reached positions on a transverse direction lie
outside the radius-8ρ ball, with no analytic growth premise. The
others cost only J+1 when the complex bias on radius 48ρ is bounded
by 2^J times its maximum on radius 8ρ. The choice of start may vary
with the position, and no distance bound to that start is assumed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayGateCount

open Electrostatics Diagonal Diagonal.Level Diagonal.RayDirection Diagonal.RayFinite
open Diagonal.RaySurface Diagonal.RayAngle Diagonal.RayReached Diagonal.RayIntegral
open BranchPairsRayOscFrame BranchPairsRayOscLift BranchPairsRayOscReached
open BranchPairsRayGateExit BranchPairsRayDouble
open BranchChartLine (radius)
open Metric Set

set_option autoImplicit false
noncomputable section

variable {n m J : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {a : Plane} {x : Space} {ρ : ℝ} (s : Sample p q 0 z)

def row (s : Sample p q 0 z) (a : Plane) (x : Space) (ρ : ℝ) :=
  {y ∈ ends s ∩ bearing p q ⁻¹' {a} |
    ∃ j R t, dist (z j) x ≤ ρ ∧ 0 < R ∧ hit (dir a) s j R t y}

theorem outside (ok : Good p q (dir a)) :
    (row s a x ρ \ closedBall x (8*ρ)).encard ≤ (exits s (dir a) x ρ).encard := by
  classical
  let U := row s a x ρ \ closedBall x (8*ρ)
  let V := exits s (dir a) x ρ
  have test (y : U) : ∃ j : V, ∃ R t, 0 < R ∧ hit (dir a) s j R t y := by
    obtain ⟨j,R,t,near,pos,h⟩ := y.property.1.2
    have exit : j ∈ V := by
      by_contra e
      exact y.property.2 (stay s near e pos (BranchPairsRayWalk.last h))
    exact ⟨⟨j,exit⟩,R,t,pos,h⟩
  choose j R t pos hits using test
  have inject : Function.Injective j := by
    intro y w eq
    have tr := ok y (on_ray ((fiber s).mp y.property.1.1))
    have h := hits w
    rw [← eq] at h
    exact Subtype.ext (same (RayAngle.live a) tr (pos y) (pos w) (hits y) h)
  letI := Fintype.ofInjective j inject
  change U.encard ≤ V.encard
  rw [← Set.coe_fintypeCard,← Set.coe_fintypeCard]
  exact_mod_cast Fintype.card_le_of_injective j inject

variable [NeZero n]

def Chart (p : Fin n → Space) (q : Fin n → ℝ) (a : Plane) (x : Space) (ρ : ℝ) :=
  Base p q x a ∧ 0 < ρ ∧ ∃ L, Nonempty (Frame p q x (dir a) L) ∧ ρ ≤ radius p x L

def Fits (p : Fin n → Space) (q : Fin n → ℝ) (a : Plane) (x : Space) (ρ : ℝ) (J : ℕ) :=
  Base p q x a ∧ 0 < ρ ∧ ∃ (L : ℕ) (C : Frame p q x (dir a) L) (D : Lift C),
    8*ρ ≤ radius p x L ∧ Slow D (8*ρ) J

theorem far (ok : Good p q (dir a)) (chart : Chart p q a x ρ) :
    (row s a x ρ \ closedBall x (8*ρ)).encard ≤ 2 := by
  obtain ⟨base,rp,L,⟨C⟩,fit⟩ := chart
  obtain ⟨D⟩ := BranchPairsRayOscLift.exists_lift C
  exact (outside s ok).trans (BranchPairsRayGateExit.two s D base rp fit)

theorem all (ok : Good p q (dir a)) (chart : Fits p q a x ρ J) :
    (row s a x ρ).encard ≤ ↑(J+3) := by
  obtain ⟨base,rp,L,C,D,fit,slow⟩ := chart
  let U := row s a x ρ
  let V := closedBall x (8*ρ)
  let W := (ends s ∩ bearing p q ⁻¹' {a}) ∩ V
  have sub : U ⊆ W ∪ (U \ V) := fun y h => by
    by_cases near : y ∈ V
    · exact .inl ⟨h.1,near⟩
    exact .inr ⟨h,near⟩
  have one : W.encard ≤ ↑(J+1) := BranchPairsRayDouble.reached D base s
    (by positivity) fit slow
  have two : (U \ V).encard ≤ 2 := (outside s ok).trans
    (BranchPairsRayGateExit.two s D base rp (by linarith))
  refine ((encard_mono sub).trans (encard_union_le _ _)).trans ?_
  exact (add_le_add one two).trans_eq (by simp [show J+3 = J+1+2 from rfl])

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayGateCount
