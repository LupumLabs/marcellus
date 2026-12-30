import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayEnd

/-! # Exact first terminal times

Along the component issuing from an initial regular solution, the time
domain is exactly the half-open interval before any reachable singularity.
Hence the time is unique even when no isolation of critical points is assumed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTerminal

open Electrostatics RayChart RayEnd Set Filter Topology SignSpread Function
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v : unitInterval → Space}
  {a : locus p q v} {s t : unitInterval} {x y : Space}

theorem absent (cv : Continuous v) (hit : Reaches a t x) :
    t ∉ time '' connectedComponent a := by
  letI : Nonempty (locus p q v) := ⟨a⟩
  let C := connectedComponent a
  let g := invFunOn time C
  have map := chart (p := p) (q := q) cv
  have patch : SignSpread.Sheet.Patch time C :=
    ⟨Interval.components map a,isPreconnected_connectedComponent,SignSpread.Sheet.injective map a⟩
  intro inTime
  have near := (map.isOpenMap _ patch.op).mem_nhds inTime
  have ct : ContinuousAt g t := (SignSpread.Sheet.inverse map patch).continuousAt near
  have xy : point (g t) ≠ x := by
    intro eq
    have nz := live (g t)
    unfold volume at nz
    rw [eq] at nz
    exact nz hit.1.2
  have nearG : ContinuousAt (fun z : unitInterval × Space => point (g z.1)) (t,x) :=
    (spatial.continuousAt.comp ct).comp (f := Prod.fst) (x := (t,x)) continuousAt_fst
  have sep : ∀ᶠ z : unitInterval × Space in 𝓝 (t,x), point (g z.1) ≠ z.2 :=
    (nearG.ne_iff_eventually_ne continuousAt_snd).mp xy
  obtain ⟨_,⟨b,hb,rfl⟩,ne⟩ := ((mem_closure_iff_frequently.mp hit.2.2).and_eventually sep).exists
  exact ne (congrArg point (patch.inj.leftInvOn_invFunOn hb))

theorem times (cv : Continuous v) (zero : time a = 0) (hit : Reaches a t x) :
    time '' connectedComponent a = Iio t := by
  have between (b) (hb : b ∈ connectedComponent a) (u) (le : u ≤ time b) :
      u ∈ time '' connectedComponent a :=
    isPreconnected_connectedComponent.intermediate_value mem_connectedComponent hb
      cont.continuousOn (show u ∈ Icc (time a) (time b) from
        ⟨zero.trans_le (unitInterval.nonneg _),le⟩)
  ext u
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact lt_of_not_ge fun le => absent cv hit (between b hb t le)
  intro lt
  have near : ∀ᶠ z : unitInterval × Space in 𝓝 (t,x), u < z.1 :=
    continuousAt_fst.eventually (lt_mem_nhds lt)
  obtain ⟨_,⟨b,hb,rfl⟩,later⟩ :=
    ((mem_closure_iff_frequently.mp hit.2.2).and_eventually near).exists
  exact between b hb u (le_of_lt later)

theorem unique (cv : Continuous v) (zero : time a = 0) (first : Reaches a s x)
    (second : Reaches a t y) : s = t :=
  Iio_injective ((times cv zero first).symm.trans (times cv zero second))

theorem inside (cv : Continuous v) (zero : time a = 0) (top : LevelGeneric.Good p q (v 1))
    (hit : Reaches a t x) : t ∈ Ioo (0 : unitInterval) 1 := by
  constructor
  · change (0 : unitInterval) ∈ Iio t
    rw [← times cv zero hit]
    exact ⟨_,mem_connectedComponent,zero⟩
  refine lt_of_le_of_ne (unitInterval.le_one _) ?_
  rintro rfl
  exact (det_ne_iff_bijective _).mpr (top x hit.1.1 hit.2.1).bij hit.1.2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTerminal
