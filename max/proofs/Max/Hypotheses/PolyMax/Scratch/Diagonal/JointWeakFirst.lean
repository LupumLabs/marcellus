import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakEntry

/-! # The earliest regular failure before a specified loss

Parametrize the compact prefix by actual time using injectivity on
the regular component. The weak set cuts out a closed subset of
that prefix, despite all ties in the choice of cone. At the least
time, each witnessing cone has a live equality. Thus a transition
through a new cone cannot skip the boundary accounting.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakFirst

open Electrostatics RayTrace RayTube RayChart JointWeak JointWeakEntry JointWeakWall
open JointWallArea RayRationalFrame Set Filter Topology Function
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x y c : Space} {u : unitInterval} {τ : ℝ}

theorem segment (hit : (u,y) ∈ route p q x c) :
    ∃ g : unitInterval → Space, g 0 = x ∧ g u = y ∧
      ∀ v ≤ u, ContinuousAt g v ∧ ∀ z, (v,z) ∈ route p q x c ↔ g v = z := by
  have base := connectedComponentIn_nonempty_iff.mp (show (route p q x c).Nonempty from ⟨_,hit⟩)
  let a : locus p q (path c) := ⟨(0,x),base⟩
  letI : Nonempty (locus p q (path c)) := ⟨a⟩
  let C := connectedComponent a
  let g := invFunOn time C
  have map := RayChart.chart (p := p) (q := q) (time_cont c)
  have patch : SignSpread.Sheet.Patch time C :=
    ⟨SignSpread.Interval.components map a,isPreconnected_connectedComponent,
      SignSpread.Sheet.injective map a⟩
  have eq : route p q x c = Subtype.val '' C := connectedComponentIn_eq_image base
  have val {v z} (mem : (v,z) ∈ route p q x c) : point (g v) = z := by
    rw [eq] at mem
    obtain ⟨b,hb,e⟩ := mem
    exact (congrArg (point ∘ g) (congrArg Prod.fst e).symm).trans
      ((congrArg point (patch.inj.leftInvOn_invFunOn hb)).trans (congrArg Prod.snd e))
  refine ⟨point ∘ g,val (mem_connectedComponentIn base),val hit,?_⟩
  rw [eq] at hit
  obtain ⟨b,hb,e⟩ := hit
  intro v le
  have t : v ∈ time '' C :=
    isPreconnected_connectedComponent.intermediate_value mem_connectedComponent hb
      cont.continuousOn (show v ∈ Icc (time a) (time b) from
        ⟨unitInterval.nonneg _,le.trans_eq (congrArg Prod.fst e).symm⟩)
  have ct : ContinuousAt g v := (SignSpread.Sheet.inverse map patch).continuousAt
    ((map.isOpenMap _ patch.op).mem_nhds t)
  refine ⟨spatial.continuousAt.comp ct,fun z => ⟨val,fun h => ?_⟩⟩
  have hm := invFunOn_pos t
  rw [eq]
  exact ⟨g v,hm.1,Prod.ext hm.2 h⟩

variable [NeZero n]

theorem closed (g : unitInterval → Space)
    (ok : ∀ v ≤ u, ContinuousAt g v ∧ ∀ i, g v ≠ p i) :
    IsClosed {v ∈ Iic u | g v ∈ weak p q τ d} := by
  have eq : {v ∈ Iic u | g v ∈ weak p q τ d} =
      ⋃ f, ⋂ i, {v ∈ Iic u | JointWall.value p q (wall p q τ d f i) (g v) ≤ 0} := by
    ext v
    simp only [mem_setOf_eq,mem_iUnion,mem_iInter]
    constructor
    · rintro ⟨hv,f,weak⟩
      exact ⟨f,fun i => ⟨hv,(JointWeakWall.all (ok v hv).2 f).mpr weak i⟩⟩
    rintro ⟨f,hi⟩
    have hv := (hi (.inl (.inl 0))).1
    exact ⟨hv,f,(JointWeakWall.all (ok v hv).2 f).mp fun i => (hi i).2⟩
  rw [eq]
  refine isClosed_iUnion_of_finite fun f => isClosed_iInter fun i =>
    isClosed_Iic.isClosed_le ?_ continuousOn_const
  intro v hv
  exact (((JointWall.analytic p q _ _ (fun ⟨j,e⟩ =>
    (ok v hv).2 j e.symm)).continuousAt).comp (ok v hv).1).continuousWithinAt

theorem first (start : x ∉ weak p q τ d) (hit : (u,y) ∈ route p q x c)
    (loss : y ∈ weak p q τ d) :
    ∃ v z, 0 < v ∧ v ≤ u ∧ (v,z) ∈ route p q x c ∧ z ∈ weak p q τ d ∧
      (∀ t < v, ∀ w, (t,w) ∈ route p q x c → w ∉ weak p q τ d) ∧
      ∀ f, Dim p q τ d f z → ∃ i, Live p q (wall p q τ d f i) ∧
        JointWall.value p q (wall p q τ d f i) z = 0 := by
  obtain ⟨g,base,last,ok⟩ := segment hit
  have mem (v) (h : v ≤ u) := ((ok v h).2 _).mpr rfl
  have off (v) (h : v ≤ u) := (FlowCrossing.regular (mem v h)).off
  obtain ⟨v,⟨hv,weak⟩,min⟩ :=
    (closed (q := q) (τ := τ) (d := d) g fun t h => ⟨(ok t h).1,off t h⟩).isCompact.exists_isLeast
      ⟨u,by simp,by rwa [last]⟩
  have vp : 0 < v := lt_of_le_of_ne (unitInterval.nonneg _) fun eq =>
    start (by simpa [← eq,base] using weak)
  refine ⟨v,g v,vp,hv,mem v hv,weak,?_,?_⟩
  · intro t lt w hw bad
    exact lt.not_ge (min (show t ∈ {t ∈ Iic u | g t ∈ JointWeak.weak p q τ d} from
      ⟨lt.le.trans hv,((ok t (lt.le.trans hv)).2 w |>.mp hw).symm ▸ bad⟩))
  intro f dim
  by_contra! miss
  have valid (i) : ∀ᶠ t in 𝓝 v, JointWall.value p q (wall p q τ d f i) (g t) ≤ 0 := by
    have away : g v ∈ (range p)ᶜ := fun ⟨j,e⟩ => off v hv j e.symm
    by_cases live : Live p q (wall p q τ d f i)
    · have lt := lt_of_le_of_ne ((JointWeakWall.all (off v hv) f).mpr dim i) (miss i live)
      exact ((((JointWall.analytic p q _ _ away).continuousAt).comp (ok v hv).1).eventually
        (gt_mem_nhds lt)).mono fun _ h => h.le
    filter_upwards [(ok v hv).1.eventually
      ((finite_range p).isClosed.isOpen_compl.mem_nhds away)] with t ht
    exact le_of_eq (Classical.byContradiction fun ne => live ⟨_,ht,ne⟩)
  letI := nhdsLT_neBot_of_exists_lt ⟨_,vp⟩
  obtain ⟨t,lt,all⟩ := ((frequently_lt_nhds v).and_eventually (eventually_all.mpr valid)).exists
  have tu := lt.le.trans hv
  exact lt.not_ge (min ⟨tu,f,(JointWeakWall.all (off t tu) f).mp all⟩)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakFirst
