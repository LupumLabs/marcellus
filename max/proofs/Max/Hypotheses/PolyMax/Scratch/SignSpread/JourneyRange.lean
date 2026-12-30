import Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyPath

/-! # A compact trace and a neighborhood protecting the entire incoming lift

The protected set is an arbitrary open subset of physical space.
Each connected regular path is kept all the way to the moving tip.
Neither a global clearance nor a bound on path length is assumed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyRange

open Electrostatics Challenge Set Filter Topology Component Graph StableChart JourneyPath StableTip

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)

variable {n : ℕ} {A : P n} {i : Fin n} {x : Space} {y : Tip} {U : Set Space}

def route (A : P n) (i : Fin n) (x : Space) (y : Tip) := Prod.snd '' track A i x y

theorem select (e : EndMap.Ends A.1 A.2 i x y.1 y.2.1) (s : Iic y.1) :
    ∃ z, (s.val,z) ∈ track A i x y := by
  obtain ⟨u,hu,eq⟩ := (times (A := A) (y := y) e).symm.subset s.property
  exact ⟨u.2,by rwa [← eq,Prod.mk.eta]⟩

theorem path (g : Good i A y) (e : EndMap.Ends A.1 A.2 i x y.1 y.2.1) :
    ∃ f : Iic y.1 → Space, Continuous f ∧ ∀ s z, (s.val,z) ∈ track A i x y ↔ f s = z := by
  choose f hf using select (A := A) (y := y) e
  refine ⟨f,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro s V near
    have c : Continuous (fun r : Iic y.1 => (((A,x),y),r.val)) := by fun_prop
    change ∀ᶠ r in 𝓝 s, f r ∈ V
    filter_upwards [(c.tendsto s).eventually (stable g e (hf s) near)] with u mem
    exact mem _ (hf u) e.2.choose
  intro s z
  refine ⟨fun h => ?_,fun eq' => eq' ▸ hf s⟩
  by_contra bad
  have near := isClosed_singleton.isOpen_compl.mem_nhds
    (show f s ∈ ({z} : Set Space)ᶜ from bad)
  exact (stable g e (hf s) near).self_of_nhds z h e.2.choose rfl

theorem compact (g : Good i A y) (e : EndMap.Ends A.1 A.2 i x y.1 y.2.1) :
    IsCompact (route A i x y) ∧ IsPreconnected (route A i x y) ∧
      x ∈ route A i x y ∧ y.2.1 ∈ route A i x y ∧ ∀ z ∈ route A i x y, ∀ l, z ≠ A.1 l := by
  obtain ⟨f,c,hf⟩ := path g e
  have ran : route A i x y = range f := by
    ext z
    constructor
    · rintro ⟨⟨s,u⟩,h,rfl⟩
      have le : s ∈ Iic y.1 := (times (A := A) (y := y) e).subset ⟨_,h,rfl⟩
      exact ⟨⟨s,le⟩,(hf _ _).mp h⟩
    rintro ⟨s,rfl⟩
    exact ⟨_,(hf s _).mpr rfl,rfl⟩
  letI : CompactSpace (Iic y.1) := isCompact_iff_compactSpace.mp isClosed_Iic.isCompact
  letI : PreconnectedSpace (Iic y.1) := Subtype.preconnectedSpace isPreconnected_Iic
  refine ⟨by rw [ran]; exact isCompact_range c,by rw [ran]; exact isPreconnected_range c,
    ?_,?_,?_⟩
  · exact ⟨(0,x),by rw [eq e.2.choose]; exact .inr (initial _ i),rfl⟩
  · exact ⟨(y.1,y.2.1),.inl rfl,rfl⟩
  rintro _ ⟨⟨s,z⟩,hz,rfl⟩
  exact (inside (A := A) e hz).2.1

theorem robust (g : Good i A y) (e : EndMap.Ends A.1 A.2 i x y.1 y.2.1)
    (op : IsOpen U) (mem : route A i x y ⊆ U) :
    ∀ᶠ w : (P n × Space) × Tip in 𝓝 ((A,x),y),
      EndMap.Ends w.1.1.1 w.1.1.2 i w.1.2 w.2.1 w.2.2.1 → route w.1.1 i w.1.2 w.2 ⊆ U := by
  let test := fun w : ((P n × Space) × Tip) × unitInterval =>
    EndMap.Ends w.1.1.1.1 w.1.1.1.2 i w.1.1.2 w.1.2.1 w.1.2.2.1 →
      ∀ u, (w.2,u) ∈ track w.1.1.1 i w.1.1.2 w.1.2 → u ∈ U
  have h (s : unitInterval) : ∀ᶠ w in 𝓝 (((A,x),y),s), test w := by
    rcases le_or_gt s y.1 with le|gt
    · obtain ⟨z,hz⟩ := select (A := A) (y := y) e ⟨s,le⟩
      have near : U ∈ 𝓝 z := op.mem_nhds (mem ⟨_,hz,rfl⟩)
      exact (stable g e hz near).mono fun _ stays endpt u hu => stays u hu endpt.2.choose
    have later : ∀ᶠ w : ((P n × Space) × Tip) × unitInterval in 𝓝 (((A,x),y),s),
        w.1.2.1 < w.2 := continuousAt_fst.snd.fst.eventually_lt continuousAt_snd gt
    filter_upwards [later] with w hw endpt u hu
    exact (hw.not_ge ((times (A := w.1.1.1) (y := w.1.2) endpt).subset ⟨_,hu,rfl⟩)).elim
  filter_upwards [StableCompact.uniform (test := test) isCompact_univ (fun s _ => h s)]
    with w hw hit z hz
  obtain ⟨u,hu,rfl⟩ := hz
  exact hw u.1 trivial hit u.2 hu

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyRange
