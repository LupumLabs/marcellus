import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayStop
import Max.Hypotheses.PolyMax.Diagonal.RayReached

/-! # At least m different physical singular arrivals in every direction tested

All 2m selected starts genuinely stop. A transverse location can
serve at most two, even if the limiting critical locus is not
discrete. The count is on positions reached from the same sample,
with the standard angular normalization.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayPositions

open Electrostatics BranchCircleInverse BranchPairsData BranchPairsRayStop Diagonal
open RaySurface RayAngle RayChart RayEnd RayTrace RayCount RayDrop RayTransverse
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space} {δ : ℝ} {d : Plane}

theorem many (s : Level.Sample a.1 a.2 0 z) (small : δ < 1)
    (ends : ∀ j, Contact a (z j) d δ)
    (rank : ∀ j, ∀ t y, (t,y) ∈ closure (route a.1 a.2 (z j) (dir d)) →
      Transverse a.1 a.2 (dir d) y) :
    ∃ P : Finset Space, m ≤ P.card ∧ ∀ y ∈ P, y ∈ RayReached.ends s ∧
      RayIntegral.bearing a.1 a.2 y = d ∧ Transverse a.1 a.2 (dir d) y ∧
      ∃ j t, (t,y) ∈ closure (route a.1 a.2 (z j) (dir d)) := by
  let v := RayDirection.path (dir d) 1
  have line := RayDirection.line (live d) zero_lt_one
  let w := RayDirection.sample (dir d) 1 s
  have eq : RayTube.path (dir d) = v := by funext t; simp [v,RayTube.path,RayDirection.path]
  have re (j) : route a.1 a.2 (z j) (dir d) = arc (starts v w j) := by
    rw [route,eq]
    exact connectedComponentIn_eq_image (show ((0:unitInterval),z j) ∈ locus a.1 a.2 v from
      w.reg j)
  have all (j) : ∃ t y, t ∈ Set.Ioo (0:unitInterval) 1 ∧ Reaches (starts v w j) t y := by
    obtain ⟨t,y,pos,le,crit,val,lim,_⟩ := ends j
    rw [eq] at val
    rw [re] at lim
    exact ⟨t,y,⟨pos,le.trans_lt small⟩,crit,val,lim⟩
  have hit (j) : Stops (starts v w j) := by
    obtain ⟨t,y,_,e⟩ := all j
    exact ⟨t,y,e⟩
  have size : RayZero.events v w = Finset.univ := Finset.filter_true_of_mem fun j _ => hit j
  have empty : exceptions v (dir d) w = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun j hj => (Finset.mem_filter.mp hj).2 ?_
    obtain ⟨t,y,_,e⟩ := all j
    exact ⟨y,rank j t y ((re j).symm ▸ e.2.2),t,e⟩
  obtain ⟨P,le,valid⟩ := selects line w
  rw [size,empty,Finset.card_empty,Finset.card_univ,Fintype.card_fin] at le
  refine ⟨P,by omega,?_⟩
  intro y hy
  obtain ⟨tr,j,t,reach⟩ := valid y hy
  obtain ⟨u,x,interior,prev⟩ := all j
  have e := RayTerminal.unique line.cont rfl prev reach
  have acc : RayDirection.Accessible (dir d) s y := ⟨1,zero_lt_one,j,t,e ▸ interior,reach⟩
  have arr := (RayReached.fiber s).mpr acc
  exact ⟨arr.1,arr.2,tr,j,t,(re j).symm ▸ reach.2.2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayPositions
