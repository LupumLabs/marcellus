import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTube

/-! # Measurable approach to a prescribed position

The property of persistently visiting every neighborhood is locally
constant on the regular solution locus for a fixed target ray. It holds
at the initial zero and therefore throughout its component. This gives
an open relation for visits within a strict tolerance, and a Borel
relation for the closure of the same component.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTrace

open Electrostatics Level RayChart RayTube Set Filter Topology
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {c x : Space} {u v : Point}

/-- The same initial position is used on every ray. -/
def route (p : Fin n → Space) (q : Fin n → ℝ) (x c : Space) :=
  connectedComponentIn (locus p q (path c)) (0,x)

def visits (p : Fin n → Space) (q : Fin n → ℝ) (x c : Space) (u : Point) :=
  ∀ U ∈ 𝓝 u, ∀ᶠ b in 𝓝 c, (route p q x b ∩ U).Nonempty

theorem transfer (B : Tube p q c) (hu : u ∈ B.U)
    (hv : v ∈ B.U ∩ locus p q (path c)) (prev : visits p q x c u) :
    visits p q x c v := by
  obtain ⟨t,ht,rfl⟩ := B.all c (mem_of_mem_nhds B.near) hv
  intro V openV
  filter_upwards [prev B.U (B.op.mem_nhds hu),B.near,
    (B.stable t ht).eventually openV] with b hit hb near
  obtain ⟨w,hw,inside⟩ := hit
  have sub : graph B.g b '' B.T ⊆ route p q x b := by
    unfold route
    rw [connectedComponentIn_eq hw]
    exact (B.connected b hb).subset_connectedComponentIn
      (B.all b hb ⟨inside,connectedComponentIn_subset _ _ hw⟩) (B.sub b hb)
  exact ⟨_,sub (mem_image_of_mem _ ht),near⟩

theorem local_visits (p : Fin n → Space) (q : Fin n → ℝ) (x c : Space) :
    IsLocallyConstant (fun z : locus p q (path c) => visits p q x c z.val) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  obtain ⟨B,hz⟩ := exists_tube z.property
  filter_upwards [continuous_subtype_val.continuousAt.eventually (B.op.mem_nhds hz)] with w hw
  exact propext ⟨transfer B hw ⟨hz,z.property⟩,transfer B hz ⟨hw,w.property⟩⟩

theorem persist (h : Regular p q 0 x) (hu : u ∈ route p q x c) :
    visits p q x c u := by
  have base (b) : ((0:unitInterval),x) ∈ locus p q (path b) := by
    change Regular p q (path b 0) x
    simpa [path] using h
  have init : visits p q x c (0,x) := fun V hv =>
    Eventually.of_forall fun b => ⟨_,mem_connectedComponentIn (base b),mem_of_mem_nhds hv⟩
  rw [route,connectedComponentIn_eq_image (base c)] at hu
  obtain ⟨w,hw,rfl⟩ := hu
  exact (local_visits p q x c).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent mem_connectedComponent hw ▸ init

def hit (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (r : ℝ) :=
  {z : Space × Point | ∃ u ∈ route p q x z.1, dist z.2 u < r}

theorem open_hit (h : Regular p q 0 x) (r : ℝ) : IsOpen (hit p q x r) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨c,v⟩ ⟨u,hu,lt⟩
  obtain ⟨T,ht,U,hu',all⟩ := mem_nhds_prod_iff.mp
    (((continuous_fst.dist continuous_snd).continuousAt (x := (v,u))).eventually
      (gt_mem_nhds lt))
  apply mem_nhds_prod_iff.mpr
  refine ⟨_,persist h hu U hu',T,ht,?_⟩
  rintro ⟨b,w⟩ ⟨⟨y,hy,hy'⟩,hw⟩
  exact ⟨y,hy,all (a := (w,y)) ⟨hw,hy'⟩⟩

theorem measurable (h : Regular p q 0 x) :
    MeasurableSet {z : Space × Point | z.2 ∈ closure (route p q x z.1)} := by
  have eq : {z : Space × Point | z.2 ∈ closure (route p q x z.1)} =
      ⋂ k : ℕ, hit p q x (1 / ((k:ℝ)+1)) := by
    ext z
    rw [mem_iInter,mem_setOf_eq,Metric.mem_closure_iff]
    constructor
    · exact fun h k => h _ (by positivity)
    intro all r pos
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt pos
    obtain ⟨u,hu,lt⟩ := all k
    exact ⟨u,hu,lt.trans hk⟩
  rw [eq]
  exact MeasurableSet.iInter fun k => (open_hit h _).measurableSet

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTrace
