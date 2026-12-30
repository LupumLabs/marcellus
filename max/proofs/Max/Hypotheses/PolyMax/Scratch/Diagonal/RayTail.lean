import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCapacity

/-! # Every final part of the initial component is connected

If one component approaches two different spatial limits at its first
terminal time, it crosses every intermediate level of a separating
continuous function arbitrarily late. A finite level set precludes this.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTail

open RayChart RayEnd Set Filter Topology Function
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {v : unitInterval → Space} {a : locus p q v} {x y : Space} {s t : unitInterval}
  {F : unitInterval × Space → ℝ} {r : ℝ}

def tail (a : locus p q v) (s : unitInterval) :=
  {b ∈ connectedComponent a | s < time b}

theorem connected (cv : Continuous v) (zero : time a = 0) (hit : Reaches a t x)
    (s : unitInterval) : IsPreconnected (tail a s) := by
  letI : Nonempty (locus p q v) := ⟨a⟩
  let C := connectedComponent a
  let g := invFunOn time C
  have map := RayChart.chart (p := p) (q := q) cv
  have patch : SignSpread.Sheet.Patch time C :=
    ⟨SignSpread.Interval.components map a,isPreconnected_connectedComponent,
      SignSpread.Sheet.injective map a⟩
  have times : time '' C = Iio t := RayTerminal.times cv zero hit
  have sub : Ioo s t ⊆ time '' C := fun _ h => times.symm ▸ (show _ ∈ Iio t from h.2)
  have eq : tail a s = g '' Ioo s t := by
    ext b
    constructor
    · rintro ⟨hb,lt⟩
      have before : time b ∈ Iio t := times ▸ mem_image_of_mem time hb
      exact ⟨time b,⟨lt,before⟩,patch.inj.leftInvOn_invFunOn hb⟩
    rintro ⟨u,hu,rfl⟩
    have h := invFunOn_pos (sub hu)
    exact ⟨h.1,hu.1.trans_eq h.2.symm⟩
  rw [eq]
  exact isPreconnected_Ioo.image g ((SignSpread.Sheet.inverse map patch).mono sub)

theorem frequent (h : Reaches a t x) (lt : s < t) (U : Set (unitInterval × Space))
    (mem : U ∈ 𝓝 (t,x)) :
    ∃ b ∈ tail a s, b.val ∈ U := by
  have late : ∀ᶠ z : unitInterval × Space in 𝓝 (t,x), s < z.1 :=
    continuousAt_fst.eventually (lt_mem_nhds lt)
  obtain ⟨_,⟨b,hb,rfl⟩,near,after⟩ :=
    ((mem_closure_iff_frequently.mp h.2.2).and_eventually (inter_mem mem late)).exists
  exact ⟨b,⟨hb,after⟩,near⟩

theorem infinite (cv : Continuous v) (zero : time a = 0)
    (first : Reaches a t x) (second : Reaches a t y)
    (ct : Continuous F) (lo : F (t,x) < r) (hi : r < F (t,y)) :
    {b ∈ connectedComponent a | F b.val = r}.Infinite := by
  have before (b) (hb : b ∈ connectedComponent a) : time b < t := by
    change time b ∈ Iio t
    rw [← RayTerminal.times cv zero first]
    exact mem_image_of_mem time hb
  have late (s) (hs : s < t) : ∃ b ∈ connectedComponent a, F b.val = r ∧ s < time b := by
    obtain ⟨b,hb,low⟩ := frequent first hs _ (ct.continuousAt.eventually (gt_mem_nhds lo))
    obtain ⟨d,hd,high⟩ := frequent second hs _ (ct.continuousAt.eventually (lt_mem_nhds hi))
    obtain ⟨e,he,eq⟩ := (connected cv zero first s).intermediate_value hb hd
      (ct.comp continuous_subtype_val).continuousOn
      (show r ∈ Icc (F b.val) (F d.val) from ⟨le_of_lt low,le_of_lt high⟩)
    exact ⟨e,he.1,eq,he.2⟩
  intro fin
  obtain ⟨b,hb,eq,_⟩ := late _ (before a mem_connectedComponent)
  obtain ⟨d,hd,best⟩ := Finset.exists_max_image fin.toFinset time
    ⟨b,fin.mem_toFinset.mpr ⟨hb,eq⟩⟩
  obtain ⟨e,he,equal,lt⟩ := late _ (before d (fin.mem_toFinset.mp hd).1)
  exact lt.not_ge (best e (fin.mem_toFinset.mpr ⟨he,equal⟩))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTail
