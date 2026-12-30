import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedEnds

/-! # A simple fiber stays simple

Consider a compact relation over a connected base. Every point of
the relation persists as a locally unique continuous section.
A single one-point fiber then gives a unique lift over the whole base.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderLift

open Set Topology Filter

set_option autoImplicit false
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]

theorem lift [PreconnectedSpace X] (R : X → Y → Prop)
    (cp : IsCompact {w : X × Y | R w.1 w.2})
    (extend : ∀ x y, R x y → ∃ f : X → Y, f x = y ∧ ContinuousAt f x ∧
      (∀ᶠ z in 𝓝 x, R z (f z)) ∧ ∀ᶠ w in 𝓝 (x,y), R w.1 w.2 → f w.1 = w.2)
    (a : X) (first : ∃! y, R a y) :
    ∃ g : X → Y, Continuous g ∧ ∀ x y, R x y ↔ g x = y := by
  let S := {x | ∃! y, R x y}
  have cl : IsClosed S := by
    apply isClosed_iff_frequently.mpr
    intro x freq
    have mem : x ∈ Prod.fst '' {w : X × Y | R w.1 w.2} :=
      isClosed_iff_frequently.mp (cp.image continuous_fst).isClosed x
        (freq.mono fun z hz => ⟨(z,hz.choose),hz.choose_spec.1,rfl⟩)
    obtain ⟨⟨z,y⟩,hy,rfl⟩ := mem
    refine ⟨y,hy,?_⟩
    intro u hu
    obtain ⟨f,fy,cf,hf,_⟩ := extend z y hy
    obtain ⟨g,gu,cg,hg,_⟩ := extend z u hu
    have same : ∃ᶠ v in 𝓝 z, g v = f v :=
      (freq.and_eventually (hg.and hf)).mono fun _ h => h.1.unique h.2.1 h.2.2
    exact gu.symm.trans ((tendsto_nhds_unique_of_frequently_eq cg cf same).trans fy)
  have op : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨y,hy,only⟩
    obtain ⟨f,_,_,hf,near⟩ := extend x y hy
    let U := interior {w : X × Y | R w.1 w.2 → f w.1 = w.2}
    have hit : (x,y) ∈ U := mem_interior_iff_mem_nhds.mpr near
    let B := Prod.fst '' ({w : X × Y | R w.1 w.2} ∩ Uᶜ)
    have closed : IsClosed B :=
      ((cp.inter_right isOpen_interior.isClosed_compl).image continuous_fst).isClosed
    have miss : x ∉ B := by
      rintro ⟨⟨z,u⟩,⟨h,no⟩,e⟩
      change z = x at e
      subst z
      exact no ((only u h).symm ▸ hit)
    filter_upwards [hf,closed.isOpen_compl.mem_nhds miss] with z hz good
    refine ⟨f z,hz,fun u hu => Eq.symm ?_⟩
    have inside : (z,u) ∈ U := by_contra fun h => good ⟨(z,u),⟨hu,h⟩,rfl⟩
    exact interior_subset inside hu
  have all : ∀ x, ∃! y, R x y := fun x =>
    (show x ∈ S by rw [(show IsClopen S from ⟨cl,op⟩).eq_univ ⟨a,first⟩]; trivial)
  choose g hg using fun x => (all x).exists
  refine ⟨g,continuous_iff_continuousAt.mpr ?_,fun x y =>
    ⟨fun hy => (all x).unique (hg x) hy,fun e => e ▸ hg x⟩⟩
  intro x
  obtain ⟨f,_,cf,hf,_⟩ := extend x (g x) (hg x)
  exact cf.congr (hf.mono fun z hz => (all z).unique hz (hg z))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderLift
