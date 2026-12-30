import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayRoute
import Max.Hypotheses.PolyMax.Diagonal.RayTerminal

/-! # First singular contact before a prescribed height

Every trapped regular start reaches a critical position. The
projection of its whole connected component is exactly the
half-open time interval below that contact. No fold assumption
or isolation of the critical position enters the time statement.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayStop

open Electrostatics BranchCircleInverse BranchPairsData BranchPairsRayJet
open BranchPairsRayRegion BranchPairsRayRoute Diagonal Diagonal.RaySurface Diagonal.RayAngle
open Diagonal.RayTrace Diagonal.RayTube Diagonal.RayChart Diagonal.RayEnd Set

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {h r δ : ℝ} {a : Data (N m)} {x : Space} {d : Plane}

def Contact (a : Data (N m)) (x : Space) (d : Plane) (δ : ℝ) :=
  ∃ (t : unitInterval) (y : Space), 0 < (t:ℝ) ∧ (t:ℝ) ≤ δ ∧
    Discriminant.critical a.1 a.2 y ∧ field a.1 a.2 y = path (dir d) t ∧
    (t,y) ∈ closure (route a.1 a.2 x (dir d)) ∧
    Prod.fst '' route a.1 a.2 x (dir d) = Iio t

theorem lower (d : Plane) (t : unitInterval) : (t:ℝ) ≤ ‖path (dir d) t‖ := by
  have h := PiLp.norm_apply_le (path (dir d) t) 0
  simpa [path,dir,Real.norm_eq_abs,abs_of_nonneg (unitInterval.nonneg t)] using h

theorem stop (inj : Function.Injective a.1) (live : ∀ i, a.2 i ≠ 0)
    (wall : Wall a h r δ) (small : δ < 1) (root : Level.Regular a.1 a.2 0 x)
    (start : x ∈ region m h r) (hd : d ∈ strip) : Contact a x d δ := by
  let c := dir d
  have base : ((0:unitInterval),x) ∈ locus a.1 a.2 (path c) := by
    change Level.Regular a.1 a.2 (path c 0) x
    simpa [path] using root
  let b : locus a.1 a.2 (path c) := ⟨(0,x),base⟩
  have eq : route a.1 a.2 x c = arc b := connectedComponentIn_eq_image base
  have all {v y} (hit : (v,y) ∈ closure (arc b)) : Size a h δ y := by
    rw [← eq] at hit
    exact capture wall start (cone hd) hit
  have bad : ¬ IsCompact (arc b) := by
    intro cp
    obtain ⟨w,hw,tw⟩ := top (a := b) (time_cont c) rfl cp
    have bound := (all (v := time w) (y := point w) (subset_closure ⟨w,hw,rfl⟩)).force
    rw [evaluate,(reg w).value,tw] at bound
    exact small.not_ge ((lower d 1).trans bound)
  obtain ⟨t,y,hit⟩ : Stops b := by
    rcases (classify inj live (time_cont c)).mp bad with yes|⟨_,_,escape⟩
    · exact yes
    obtain ⟨v,z,hz,gt⟩ := (escape ((2*(m:ℝ)+2)*h)).exists
    exact (gt.not_ge (all (subset_closure hz)).distance).elim
  have bound := (all hit.2.2).force
  rw [evaluate,hit.2.1] at bound
  have times := RayTerminal.times (time_cont c) (show time b = 0 from rfl) hit
  have init : (0:unitInterval) ∈ Iio t := times ▸ ⟨b,mem_connectedComponent,rfl⟩
  refine ⟨t,y,init,(lower d t).trans bound,hit.1,hit.2.1,?_,?_⟩
  · rw [eq]; exact hit.2.2
  rw [eq,arc,image_image]
  exact times

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayStop
