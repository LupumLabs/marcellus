import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailNamed
import Max.Hypotheses.PolyMax.Scratch.Diagonal.FlowLift

/-! # Pay a reached terminal position at an earlier regular section

A contact can occur at a different height for every start. A regular
contact determines the starting position. Almost every bearing then
determines at most one reached critical position for that start.
Only the physical positions in the charged set are counted.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailSection

open Electrostatics Level RaySurface RayAngle RayTrace RayDirection RayIntegral RayPartition
open RayAtlas RayReached JointTailNamed Set Filter Topology MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {j : Fin m} {y : Space} {S : Set Space} {a : Plane}

def fiber (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space) (a : Plane) :=
  S ∩ field p q ⁻¹' (Set.range fun t : ℝ => t • dir a)

def collects (s : Sample p q 0 z) (S : Set Space) :=
  {y | ∃ j, arrives s j y ∧ ∃ u x, (u,x) ∈ route p q (z j) (field p q y) ∧ x ∈ S}

theorem cross (s : Sample p q 0 z) (arr : arrives s j y) {f : Space → ℝ}
    (cont : Continuous f) (neg : f (z j) < 0) (pos : 0 < f y) :
    ∃ u x, (u,x) ∈ route p q (z j) (field p q y) ∧ f x = 0 := by
  let X := route p q (z j) (field p q y)
  have ct : Continuous (fun w : RayTube.Point => f w.2) := cont.comp continuous_snd
  obtain ⟨w,hw,hi⟩ := ((mem_closure_iff_frequently.mp arr).and_eventually
    (ct.continuousAt.eventually (lt_mem_nhds pos))).exists
  have start : ((0:unitInterval),z j) ∈ X :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨w,hw⟩)
  have conn : IsPreconnected X := isPreconnected_connectedComponentIn
  obtain ⟨⟨u,x⟩,h,e⟩ := conn.intermediate_value start hw ct.continuousOn
    (show 0 ∈ Icc (f (z j)) (f w.2) from ⟨neg.le,hi.le⟩)
  exact ⟨u,x,h,e⟩

theorem inject (s : Sample p q 0 z) (sub : S ⊆ Domain p q)
    (good : Good p q (dir a)) {P : Set Space}
    (h : ∀ y ∈ S, bearing p q y = a → y ∈ collects s P) :
    (S ∩ bearing p q ⁻¹' {a}).encard ≤ (fiber p q P a).encard := by
  let U := S ∩ bearing p q ⁻¹' {a}
  have get (y : Space) : ∃ x, y ∈ U → x ∈ P ∧ ∃ j, arrives s j y ∧
      ∃ u, (u,x) ∈ route p q (z j) (field p q y) := by
    by_cases hy : y ∈ U
    · obtain ⟨i,r,u,x,hx,mem⟩ := h y hy.1 hy.2
      exact ⟨x,fun _ => ⟨mem,i,r,u,hx⟩⟩
    exact ⟨0,fun e => (hy e).elim⟩
  choose g hg using get
  have maps : MapsTo g U (fiber p q P a) := by
    intro y hy
    obtain ⟨mem,j,_,u,hx⟩ := hg y hy
    have eq : angle (field p q y) = a := hy.2
    refine ⟨mem,(u:ℝ) * field p q y 0,?_⟩
    dsimp only
    rw [FlowLift.signed hx,mul_smul,← eq,← recover (sub hy.1).2.ne']
  apply encard_le_encard_of_injOn maps
  intro y hy w hw same
  obtain ⟨_,i,ri,u,hu⟩ := hg y hy
  obtain ⟨_,j,rj,v,hv⟩ := hg w hw
  have dy := sub hy.1
  have dw := sub hw.1
  have ey : bearing p q y = a := hy.2
  have ew : bearing p q w = a := hw.2
  rw [same] at hu
  have eq := s.inj (FlowLift.unique dy.2 dw.2 ey ew hu hv)
  subst j
  exact RayFinite.same (RayAngle.live a) (good y (RayAngle.position.mpr ⟨dy,ey⟩))
    dy.2 dw.2 (hit s dy ey ri) (hit s dw ew rj)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailSection
