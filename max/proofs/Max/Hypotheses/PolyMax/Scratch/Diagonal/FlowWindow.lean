import Max.Hypotheses.PolyMax.Scratch.Diagonal.FlowCrossing

/-! # Open directions of strict escape for one start

A lift may travel to any positive height in the chosen direction.
If one regular point violates a relative threshold strictly, the
same named start does so in an open neighborhood of this bearing.
The proof perturbs only the target bias.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.FlowWindow

open Electrostatics Level RayTrace RayAngle RaySurface RayTube Resolution.SplitScale
open Set Filter Topology MeasureTheory FlowCrossing
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x c y : Space} {a : Plane} {d : ℕ} {u : unitInterval}

def exposed (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) (x : Space) :=
  {a ∈ RayBudget.square | ∃ r : ℝ, 0 < r ∧ ∃ u y, (u,y) ∈ route p q x (r • dir a) ∧
    0 < contrast p q (1/2^(d+1)) y}

theorem opened (p : Fin n → Space) (q : Fin n → ℝ) (d : ℕ) (x : Space) :
    IsOpen (exposed p q d x) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro a ⟨inside,r,rp,u,y,h,hi⟩
  have op : IsOpen RayBudget.square := isOpen_Ioo.prod isOpen_Ioo
  have h0 : ((0:unitInterval),x) ∈ route p q x (r • dir a) :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_,h⟩)
  have root : Regular p q 0 x := by simpa [path] using regular h0
  have ct : ContinuousAt (fun z : RayTube.Point => contrast p q (1/2^(d+1)) z.2) (u,y) :=
    (FlowCrossing.continuous (regular h).off q (1/2^(d+1))).comp
      (x := (u,y)) (f := Prod.snd) continuousAt_snd
  have near := persist root h {z | 0 < contrast p q (1/2^(d+1)) z.2}
    (ct.eventually (lt_mem_nhds hi))
  have cd : Continuous dir := by unfold dir; fun_prop
  have target : Continuous fun b => r • dir b := continuous_const.smul cd
  filter_upwards [op.eventually_mem inside,(target.continuousAt (x := a)).eventually near]
    with b hb hit
  obtain ⟨⟨v,z⟩,hz,high⟩ := hit
  exact ⟨hb,r,rp,v,z,hz,high⟩

theorem quiet (inside : a ∈ RayBudget.square) (out : a ∉ exposed p q d x)
    (cp : 0 < c 0) (ea : angle c = a) (h : (u,y) ∈ route p q x c) :
    field p q y 0 ≤ 1/2^(d+1) * gap p y * Conditioned.slope p q y := by
  by_contra! high
  apply out
  refine ⟨inside,c 0,cp,u,y,?_,sub_pos.mpr high⟩
  rwa [← ea,← recover cp.ne']

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.FlowWindow
