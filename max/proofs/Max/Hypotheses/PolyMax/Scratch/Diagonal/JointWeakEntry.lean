import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakWall
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSpatialMass

/-! # Entry through a live signed test or a fitted-cone boundary

A row is exposed on a bearing if it ever loses a cone certificate
on any regular lift with that bearing. The definition includes all
positive terminal heights. A single cone witnessing a loss suffices
for a crossing with all its inequalities. The crossing is regular.
No such claim is made for a point only in the closure of a lift.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakEntry

open Electrostatics RayRationalFrame RayTrace RayAngle JointWeak JointWeakFloor
open JointWeakWall JointWallArea JointSpatialLift RaySurface RayIntegral
open JointSpatialMass Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x y z c : Space} {u : unitInterval} {a : Plane} {τ : ℝ}

def exposed (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (d : ℕ) (x : Space) :=
  {a ∈ RayBudget.square | ∃ c : Space, 0 < c 0 ∧ angle c = a ∧
    ∃ u y, (u,y) ∈ route p q x c ∧ y ∈ weak p q τ d}

abbrev Tag (n : ℕ) := Chart n × Index n

variable [NeZero n]

def sectionAt (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) (d : ℕ) (r : Tag n) :=
  if Live p q (wall p q τ d r.1 r.2) then
    sheet p q (wall p q τ d r.1 r.2) ∩ weak p q τ d else ∅

theorem contact (start : x ∉ weak p q τ d) (cp : 0 < c 0)
    (path : (u,z) ∈ route p q x c) (loss : z ∈ weak p q τ d) :
    ∃ v y f i, (v,y) ∈ route p q x c ∧ y ∈ JointLimited.Above p q ∧
      Live p q (wall p q τ d f i) ∧ JointWall.value p q (wall p q τ d f i) y = 0 ∧
      Dim p q τ d f y := by
  obtain ⟨f,hf⟩ := loss
  have first : ((0:unitInterval),x) ∈ route p q x c :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_,path⟩)
  have empty : ¬ ∀ i, JointWall.value p q (wall p q τ d f i) x ≤ 0 :=
    fun hit => start ⟨f,(JointWeakWall.all (FlowCrossing.regular first).off f).mp hit⟩
  obtain ⟨v,y,i,hy,pos,live,zero,incl⟩ :=
    JointWallCross.hit _ cp path empty
      ((JointWeakWall.all (FlowCrossing.regular path).off f).mpr hf)
  exact ⟨v,y,f,i,hy,pos,live,zero,(JointWeakWall.all pos.1 f).mp incl⟩

theorem cover (start : x ∉ weak p q τ d) :
    exposed p q τ d x ⊆ ⋃ r, view p q (sectionAt p q τ d r) x := by
  rintro a ⟨inside,c,cp,ea,u,z,path,loss⟩
  obtain ⟨v,y,f,i,hy,pos,live,zero,hf⟩ := contact start cp path loss
  refine mem_iUnion.mpr ⟨(f,i),inside,y,⟨?_,pos,c,cp,v,hy⟩,(FlowLift.on hy cp pos.2).trans ea⟩
  rw [sectionAt,if_pos live]
  exact ⟨⟨pos,zero⟩,f,hf⟩

omit [NeZero n] in
theorem all (ha : a ∈ RayBudget.square) (ok : a ∉ exposed p q τ d x)
    (cp : 0 < c 0) (dir : angle c = a) (path : (u,y) ∈ route p q x c) :
    y ∉ weak p q τ d := fun hit => ok ⟨ha,c,cp,dir,u,y,path,hit⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakEntry
