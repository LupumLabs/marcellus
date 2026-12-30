import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayGateTwo

/-! # The entire positive walk of a regular start

All positive truncations are allowed. Enlarging a truncation preserves
every earlier regular visit. The closure contains each attained singular
limit even if the parameter time of the limit is omitted by the walk.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWalk

open Electrostatics Diagonal Diagonal.Level Diagonal.RayChart Diagonal.RayCount
open Diagonal.RayDirection Diagonal.RayEnd Diagonal.RayFinite Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {s : Sample p q 0 z} {c y : Space} {R S : ℝ}
  {t : unitInterval} {j : Fin m}

def walk (s : Sample p q 0 z) (c : Space) (R : ℝ) (j : Fin m) :=
  point '' connectedComponent (starts (path c R) (sample c R s) j)

theorem conn (s : Sample p q 0 z) (c : Space) (R : ℝ) (j : Fin m) :
    IsPreconnected (walk s c R j) :=
  isPreconnected_connectedComponent.image _ spatial.continuousOn

theorem first (s : Sample p q 0 z) (c : Space) (R : ℝ) (j : Fin m) :
    z j ∈ walk s c R j :=
  ⟨_,mem_connectedComponent,rfl⟩

theorem last (h : hit c s j R t y) : y ∈ closure (walk s c R j) := by
  let v := starts (path c R) (sample c R s) j
  have sub : MapsTo Prod.snd (arc v) (walk s c R j) := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨u,hu,rfl⟩
  exact sub.closure continuous_snd h.2.2

theorem enlarge (s : Sample p q 0 z) (c : Space) (j : Fin m)
    (rp : 0 < R) (le : R ≤ S) : walk s c R j ⊆ walk s c S j := by
  let U := locus p q (path c R)
  let V := locus p q (path c S)
  let a := starts (path c R) (sample c R s) j
  let b := starts (path c S) (sample c S s) j
  have sp := rp.trans_le le
  let g := RayScale.intervalMap (R/S)
  have align (u : unitInterval) : path c S (g u) = path c R u := by
    have one : ((1:unitInterval):ℝ)*(R/S) ≤ 1 := by
      change 1*(R/S) ≤ 1
      rw [one_mul]
      exact (div_le_one sp).mpr le
    rw [path,path,RayScale.rescale _ (div_pos rp sp) one u (unitInterval.le_one u)]
    congr 1
    field_simp
  let f (u : U) : V := ⟨(g (time u),point u),by
    change Regular p q (path c S (g (time u))) (point u)
    rw [align]
    exact reg u⟩
  have ct : Continuous f :=
    (((RayScale.continuous _).comp cont).prodMk spatial).subtype_mk _
  have start : f a = b := Subtype.ext (Prod.ext (RayScale.initial _) rfl)
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨f u,?_,rfl⟩
  change f u ∈ connectedComponent b
  rw [← start]
  exact (isPreconnected_connectedComponent.image f ct.continuousOn).subset_connectedComponent
    (mem_image_of_mem _ mem_connectedComponent) (mem_image_of_mem _ hu)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWalk
