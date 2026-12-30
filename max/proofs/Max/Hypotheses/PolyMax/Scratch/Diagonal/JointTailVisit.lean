import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailPass

/-! # A measurable class of long excursions on the actual lift

Each visit is quantified on the route to the specified terminal
position. Either order is allowed. The centre is selected after the
route is seen. Its admissible set can be arbitrary. Strictness is
what lets the same centre work on an open set of ray data.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailVisit

open Electrostatics Level RaySurface RayAngle RayTrace RayIntegral Resolution.SplitScale
open JointTailNamed JointTailPlane JointTailChord JointTailPass
open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical

set_option autoImplicit false
noncomputable section

variable {n m L K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x b : Space} {z : Fin m → Space} {U : Set Space}

def travels (p : Fin n → Space) (q : Fin n → ℝ) (x c : Space) (R : ℝ) :=
  {b | (∃ w ∈ route p q x b, dist c w.2 < R / 64) ∧
    (∃ w ∈ route p q x b, 4 * R < dist c w.2)}

omit [NeZero n] in
theorem opened (h : Regular p q 0 x) (c : Space) (R : ℝ) : IsOpen (travels p q x c R) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro b ⟨⟨u,hu,near⟩,v,hv,far⟩
  have ct : Continuous (fun w : RayTube.Point => dist c w.2) := continuous_const.dist continuous_snd
  have small : {w : RayTube.Point | dist c w.2 < R / 64} ∈ 𝓝 u :=
    ct.continuousAt.eventually (gt_mem_nhds near)
  have big : {w : RayTube.Point | 4 * R < dist c w.2} ∈ 𝓝 v :=
    ct.continuousAt.eventually (lt_mem_nhds far)
  filter_upwards [persist h hu _ small,persist h hv _ big] with t ht kt
  exact ⟨ht,kt⟩

def panel (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (U : Set Space) (L K : ℕ) :=
  {w : Plane × Space | ∃ c ∈ U, ∃ e, Chart p q c e w.1 L K ∧
    1 < (2:ℝ)^K * |⟪e,dir w.1⟫| ∧ w.2 ∈ travels p q x c (reach p c (bits L K))}

theorem panel_open (h : Regular p q 0 x) (U : Set Space) (L K : ℕ) :
    IsOpen (panel p q x U L K) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro w ⟨c,mem,e,chart,tilt,path⟩
  have cd : Continuous dir := by unfold dir; fun_prop
  have ct : Continuous (fun w : Plane × Space => (2:ℝ)^K * |⟪e,dir w.1⟫|) := by fun_prop
  have op : IsOpen RayBudget.square := isOpen_Ioo.prod isOpen_Ioo
  filter_upwards [ct.continuousAt.eventually (lt_mem_nhds tilt),
    continuousAt_fst.eventually (op.mem_nhds chart.sq),
    continuousAt_snd.eventually ((opened h c _).mem_nhds path)] with u ht sq tr
  exact ⟨c,mem,e,⟨chart.live,chart.off,chart.trans,chart.weak,sq,le_of_lt ht⟩,ht,tr⟩

def seen (s : Sample p q 0 z) (U : Set Space) (L K : ℕ) :=
  {y | ∃ j, arrives s j y ∧
    (bearing p q y,field p q y) ∈ panel p q (z j) U L K}

theorem measured (s : Sample p q 0 z) (U : Set Space) (L K : ℕ) :
    MeasurableSet (seen s U L K) := by
  have mf := RayReached.field_measurable p q
  have mb : Measurable (bearing p q) := by unfold bearing RayAngle.angle; fun_prop
  let g := fun y => (bearing p q y,field p q y)
  have eq : seen s U L K = ⋃ j, {y | arrives s j y} ∩ g ⁻¹' panel p q (z j) U L K := by
    ext y
    simp only [seen,g,mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_preimage]
  rw [eq]
  exact MeasurableSet.iUnion fun j => (JointTailNamed.measurable s j).inter
    ((panel_open (s.reg j) U L K).measurableSet.preimage (mb.prodMk mf))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailVisit
