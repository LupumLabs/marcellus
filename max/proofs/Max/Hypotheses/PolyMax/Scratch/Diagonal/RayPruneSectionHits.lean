import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionDeep

/-! # A measurable class of actual spherical crossings

The two strict visits need not include the start or the terminal,
and either visit may first be specified in the closure. Tilted
transverse witnesses can be chosen on the whole aperture before
any lifts are tested. No choice of such witnesses has to be measurable.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionHits

open Electrostatics Level RaySurface RayAngle RayTrace RayIntegral
open JointTailPlane JointTailChord JointTailNamed JointTailTally JointTailSection
open JointTailTrace RayPruneSectionWide Metric Set Filter Topology
open scoped RealInnerProductSpace Classical

set_option autoImplicit false
noncomputable section

variable {n m L K : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {c b x y v w : Space} {a : Plane} {R : ℝ} {z : Fin m → Space} {j : Fin m}

def window (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (R : ℝ) (L K : ℕ) :=
  {a : Plane | ∃ x e s, RaySplit.Layout p x c s ∧
    Wide p q c s (bits L K) (dist x c) ∧ Wide p q c s (bits L K) R ∧
      Chart p q x e a L K ∧ 1 < (2:ℝ)^K * |⟪e,dir a⟫|}

theorem open_window (p : Fin n → Space) (q : Fin n → ℝ)
    (c : Space) (R : ℝ) (L K : ℕ) : IsOpen (window p q c R L K) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro a ⟨x,e,s,lay,here,sel,h,gt⟩
  have cd : Continuous dir := by unfold dir; fun_prop
  have ct : Continuous (fun a => (2:ℝ)^K * |⟪e,dir a⟫|) := by fun_prop
  have sq : IsOpen RayBudget.square := isOpen_Ioo.prod isOpen_Ioo
  filter_upwards [ct.continuousAt.eventually (lt_mem_nhds gt),sq.mem_nhds h.sq] with b ht hb
  exact ⟨x,e,s,lay,here,sel,⟨h.live,h.off,h.trans,h.weak,hb,ht.le⟩,ht⟩

def face (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (R : ℝ) (L K : ℕ) (a : Plane) :=
  if a ∈ window p q c R L K then sphere c R else ∅

theorem cap (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (R : ℝ)
    (L K : ℕ) (a : Plane) : Capped p q (face p q c R L K a) a 2 := by
  rw [face]
  split
  next h =>
    obtain ⟨x,e,s,lay,here,sel,test,_⟩ := h
    exact RayPruneSectionExteriorCap.two lay here sel test
  simp [Capped,fiber]

def traverses (p : Fin n → Space) (q : Fin n → ℝ) (x c : Space) (R : ℝ) :=
  {b | (∃ w ∈ route p q x b, dist w.2 c < R) ∧
    (∃ w ∈ route p q x b, R < dist w.2 c)}

theorem opened (h : Regular p q 0 x) (c : Space) (R : ℝ) :
    IsOpen (traverses p q x c R) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro b ⟨⟨u,hu,lo⟩,v,hv,hi⟩
  have ct : Continuous (fun w : RayTube.Point => dist w.2 c) := continuous_snd.dist continuous_const
  have sm : {w : RayTube.Point | dist w.2 c < R} ∈ 𝓝 u :=
    ct.continuousAt.eventually (gt_mem_nhds lo)
  have lg : {w : RayTube.Point | R < dist w.2 c} ∈ 𝓝 v :=
    ct.continuousAt.eventually (lt_mem_nhds hi)
  filter_upwards [persist h hu _ sm,persist h hv _ lg] with t ht kt
  exact ⟨ht,kt⟩

theorem crosses (lo : v ∈ path p q x b) (hi : w ∈ path p q x b)
    (lv : dist v c < R) (hw : R < dist w c) : b ∈ traverses p q x c R := by
  obtain ⟨u,hit,small⟩ := JointTailPivot.far
    ((continuous_id.dist (continuous_const (y := c))).neg) lo (neg_lt_neg lv)
  exact ⟨⟨u,hit,neg_lt_neg_iff.mp small⟩,
    JointTailPivot.far (continuous_id.dist continuous_const) hi hw⟩

def seen (s : Sample p q 0 z) (c : Space) (R : ℝ) (L K : ℕ) :=
  {y | bearing p q y ∈ window p q c R L K ∧
    ∃ j, arrives s j y ∧ field p q y ∈ traverses p q (z j) c R}

theorem measured (s : Sample p q 0 z) (c : Space) (R : ℝ) (L K : ℕ) :
    MeasurableSet (seen s c R L K) := by
  have mf := RayReached.field_measurable p q
  have ma : Measurable (bearing p q) := by unfold bearing angle; fun_prop
  have eq : seen s c R L K = bearing p q ⁻¹' window p q c R L K ∩
      ⋃ j, {y | arrives s j y} ∩ field p q ⁻¹' traverses p q (z j) c R := by
    ext y
    simp [seen]
  rw [eq]
  exact ((open_window ..).measurableSet.preimage ma).inter (MeasurableSet.iUnion fun j =>
    (JointTailNamed.measurable s j).inter ((opened (s.reg j) c R).measurableSet.preimage mf))

theorem collect (s : Sample p q 0 z) (h : y ∈ seen s c R L K) :
    y ∈ collects s (face p q c R L K (bearing p q y)) := by
  obtain ⟨ok,j,arr,⟨u,hu,lo⟩,v,hv,hi⟩ := h
  have ct : Continuous (fun w : RayTube.Point => dist w.2 c) := continuous_snd.dist continuous_const
  obtain ⟨⟨t,r⟩,mem,eq⟩ := isPreconnected_connectedComponentIn.intermediate_value
    hu hv ct.continuousOn (show R ∈ Icc (dist u.2 c) (dist v.2 c) from ⟨lo.le,hi.le⟩)
  rw [face,if_pos ok]
  exact ⟨j,arr,t,r,mem,mem_sphere.mpr eq⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionHits
