import Max.Hypotheses.PolyMax.Challenge.Gluing.Basic

/-! # Persistence at the two scales of a cluster substitution -/

namespace Max.Hypotheses.PolyMax.Challenge.Gluing

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin (n+1) → Space} {q : Fin (n+1) → ℝ}
  {b : Fin m → Space} {r : Fin m → ℝ} {t : ℝ} {x y : Space}

theorem partial_smooth {ι : Type*} [Fintype ι] {u : ℝ → ι → Space} {s : Finset ι}
    (w : ι → ℝ) (smooth : ∀ i, ContDiff ℝ 1 (fun t => u t i))
    (away : ∀ i ∈ s, x ≠ u 0 i) :
    ContDiffAt ℝ 1 (fun z : ℝ × Space =>
      ∑ i ∈ s, weight (u z.1) w z.2 i • (z.2 - u z.1 i)) (0,x) := by
  apply ContDiffAt.sum
  intro i hi
  have pos : ContDiffAt ℝ 1 (fun z : ℝ × Space => u z.1 i) (0,x) :=
    (smooth i).contDiffAt.comp _ contDiffAt_fst
  exact (contDiffAt_const.div ((contDiffAt_snd.dist ℝ pos (away i hi)).pow 3)
    (pow_ne_zero _ (dist_ne_zero.mpr (away i hi)))).smul (contDiffAt_snd.sub pos)

theorem outer_smooth (q : Fin (n+1) → ℝ) (b : Fin m → Space) (r : Fin m → ℝ)
    (away : ∀ i, x ≠ p i) :
    ContDiffAt ℝ 1 (Function.uncurry fun t => field (place p b t) (charge q r)) (0,x) := by
  refine partial_smooth (x := x) (u := place p b) (s := Finset.univ)
    (charge q r) (place_smooth p b) ?_
  rintro (i|i) _
  · exact away i.succ
  · simpa [place] using away 0

theorem static_smooth {ι : Type*} [Fintype ι] {a : ι → Space}
    (w : ι → ℝ) (away : ∀ i, x ≠ a i) : ContDiffAt ℝ 1 (field a w) x := by
  apply ContDiffAt.sum
  intro i _
  exact (contDiffAt_const.div ((contDiffAt_id.dist ℝ contDiffAt_const (away i)).pow 3)
    (pow_ne_zero _ (dist_ne_zero.mpr (away i)))).smul (contDiffAt_id.sub contDiffAt_const)

theorem inner_smooth (q : Fin (n+1) → ℝ) (r : Fin m → ℝ) (hp : Function.Injective p)
    (away : ∀ i, y ≠ b i) :
    ContDiffAt ℝ 1 (Function.uncurry (micro p q b r)) (0,y) := by
  have rest_smooth : ContDiffAt ℝ 1 (field (rest p) (rest q)) (zoom p 0 y) := by
    rw [zoom_zero]
    exact static_smooth _ (anchor_away hp)
  have coord : ContDiffAt ℝ 1 (fun z : ℝ × Space => zoom p z.1 z.2) (0,y) :=
    contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_snd)
  exact ((static_smooth r away).comp (0,y) contDiffAt_snd).add
    ((contDiffAt_fst.pow 2).smul (rest_smooth.comp (0,y) coord))

private theorem transfer (ht : 0 < t) (away : ∀ i, zoom p t y ≠ place p b t i)
    (zero : micro p q b r t y = 0) (reg : Function.Bijective (fderiv ℝ (micro p q b r t) y)) :
    Nondegenerate (place p b t) (charge q r) (zoom p t y) := by
  rw [micro_eq p q b r ht] at zero reg
  refine ⟨⟨away, (smul_eq_zero.mp zero).resolve_left (pow_ne_zero _ ht.ne')⟩, ?_⟩
  have hz : HasFDerivAt (zoom p t) (t • ContinuousLinearMap.id ℝ Space) y :=
    ((hasFDerivAt_id y).const_smul t).const_add (p 0)
  have hf := (hasStrictFDerivAt_field (q := charge q r) away).hasFDerivAt
  have hd := ((hf.comp y hz).const_smul (t^2)).fderiv
  rw [hf.fderiv]
  have onto : Function.Surjective (jacobian (place p b t) (charge q r) (zoom p t y)) := by
    intro v
    obtain ⟨u,hu⟩ := reg.2 v
    refine ⟨t^2 • (t • u), ?_⟩
    rw [map_smul]
    exact (congrArg (fun L : Space →L[ℝ] Space => L u) hd.symm).trans hu
  exact ⟨LinearMap.injective_iff_surjective.mpr onto, onto⟩

/-- A branch includes the local uniqueness used to exhaust the roots. -/
structure Branch (F : ℝ → Space → Space) (z : Space) (g : ℝ → Space) : Prop where
  start : g 0 = z
  cont : ContinuousAt g 0
  unique : ∀ᶠ a : ℝ × Space in 𝓝 (0,z), F a.1 a.2 = 0 → g a.1 = a.2

theorem outer_branch (b : Fin m → Space) (mass : ∑ i, r i = q 0)
    (hx : Nondegenerate p q x) :
    ∃ g : ℝ → Space, Branch (fun t => field (place p b t) (charge q r)) x g ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Nondegenerate (place p b t) (charge q r) (g t) := by
  obtain ⟨g,base,hg,reg,uniq⟩ := JetPersistence.persistence_unique_at
    (F := fun t => field (place p b t) (charge q r)) (outer_smooth q b r hx.1.1)
    (by rw [field_zero p b mass]; exact hx.1.2)
    (by rw [field_zero p b mass]; exact hx.2)
  have away : ∀ᶠ t in 𝓝 0, ∀ i, g t ≠ place p b t i := by
    refine eventually_all.mpr fun i =>
      (hg.ne_iff_eventually_ne (place_smooth p b i).continuous.continuousAt).mp ?_
    rw [base]
    cases i with
    | inl i => exact hx.1.1 i.succ
    | inr i => simpa [place] using hx.1.1 0
  refine ⟨g,⟨base,hg,uniq.mono fun _ h => h.mp⟩, ?_⟩
  filter_upwards [(away.and reg).filter_mono nhdsWithin_le_nhds] with t ht
  exact ⟨⟨ht.1,ht.2.1⟩,ht.2.2⟩

theorem inner_branch (q : Fin (n+1) → ℝ) (hp : Function.Injective p)
    (hy : Nondegenerate b r y) :
    ∃ g : ℝ → Space, Branch (micro p q b r) y g ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Nondegenerate (place p b t) (charge q r) (zoom p t (g t)) := by
  obtain ⟨g,base,hg,reg,uniq⟩ := JetPersistence.persistence_unique_at
    (F := micro p q b r) (inner_smooth q r hp hy.1.1)
    (by rw [micro_zero]; exact hy.1.2) (by rw [micro_zero]; exact hy.2)
  have hc : ContinuousAt (fun t => zoom p t (g t)) 0 :=
    continuousAt_const.add (continuousAt_id.smul hg)
  have outer : ∀ᶠ t in 𝓝 0, ∀ i, zoom p t (g t) ≠ rest p i := by
    refine eventually_all.mpr fun i => (hc.ne_iff_eventually_ne continuousAt_const).mp ?_
    simpa only [zoom_zero] using anchor_away hp i
  have inner : ∀ᶠ t in 𝓝 0, ∀ i, g t ≠ b i := by
    refine eventually_all.mpr fun i => (hg.ne_iff_eventually_ne continuousAt_const).mp ?_
    simpa only [base] using hy.1.1 i
  refine ⟨g,⟨base,hg,uniq.mono fun _ h => h.mp⟩, ?_⟩
  filter_upwards [((outer.and inner).and reg).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t h ht
  refine transfer ht ?_ h.2.1 h.2.2
  rintro (i|i)
  · exact h.1.1 i
  · exact (zoom_injective p ht).ne (h.1.2 i)

end
end Max.Hypotheses.PolyMax.Challenge.Gluing
