import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependRays

/-! # Rational points whose distances to two fixed centres are rational

Pythagorean directions give a dense set of such points. The centres need
only have rational coordinates. Their mutual distance can be irrational.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependGrid

open Jet DependRays Filter Topology Set

set_option autoImplicit false
noncomputable section

/-- Real scalars in the image of the rationals. -/
def K : Subfield ℝ := (Rat.castHom ℝ).fieldRange

theorem mem_iff (t : ℝ) : t ∈ K ↔ ∃ r : ℚ, (r : ℝ) = t := Iff.rfl

/-- Points with rational coordinates. -/
def Grid (z : V) : Prop := z.1 ∈ K ∧ z.2 ∈ K

/-- A point of the grid whose two observation distances are rational. -/
def Good (a b z : V) : Prop := Grid z ∧ radius (z - a) ∈ K ∧ radius (z - b) ∈ K

variable {a b x y u v : V} {t : ℝ}

theorem two : (2 : ℝ) ∈ K := by simp

theorem Grid.add (h : Grid a) (g : Grid b) : Grid (a + b) :=
  ⟨K.add_mem h.1 g.1, K.add_mem h.2 g.2⟩

theorem Grid.sub (h : Grid a) (g : Grid b) : Grid (a - b) :=
  ⟨K.sub_mem h.1 g.1, K.sub_mem h.2 g.2⟩

theorem Grid.smul (h : Grid a) (ht : t ∈ K) : Grid (t • a) :=
  ⟨K.mul_mem ht h.1, K.mul_mem ht h.2⟩

theorem Grid.area_mem (h : Grid a) (g : Grid b) : area a b ∈ K :=
  K.sub_mem (K.mul_mem h.1 g.2) (K.mul_mem h.2 g.1)

theorem Grid.ray_mem (h : Grid a) : Grid (ray a) :=
  ⟨K.sub_mem (K.pow_mem h.1 2) (K.pow_mem h.2 2), K.mul_mem (K.mul_mem two h.1) h.2⟩

theorem Grid.size_mem (h : Grid a) : size a ∈ K :=
  K.add_mem (K.pow_mem h.1 2) (K.pow_mem h.2 2)

theorem radius_mul (t : ℝ) (v : V) : radius (t • v) = |t| * radius v := by
  have h : 0 ≤ radius (t • v) := Real.sqrt_nonneg _
  have g : 0 ≤ |t| * radius v := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  apply (sq_eq_sq₀ h g).mp
  rw [radius_sq, mul_pow, sq_abs, radius_sq]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem segment (hu : Grid u) (ht : t ∈ K) :
    radius (a + t • ray u - a) ∈ K := by
  rw [add_sub_cancel_left, radius_mul, length]
  apply K.mul_mem _ hu.size_mem
  rcases abs_choice t with h | h
  · exact h.symm ▸ ht
  exact h.symm ▸ K.neg_mem ht

theorem good_meet (ha : Grid a) (hb : Grid b) (hu : Grid u) (hv : Grid v)
    (h : denom u v ≠ 0) : Good a b (meet a b u v) := by
  have den := hu.ray_mem.area_mem hv.ray_mem
  have s : fstScale a b u v ∈ K := K.div_mem ((hb.sub ha).area_mem hv.ray_mem) den
  have t : sndScale a b u v ∈ K := K.div_mem ((hb.sub ha).area_mem hu.ray_mem) den
  exact ⟨ha.add (hu.ray_mem.smul s), segment hu s, by rw [other h]; exact segment hv t⟩

def embed (z : ℚ × ℚ) : V := (z.1, z.2)

theorem embed_grid (z : ℚ × ℚ) : Grid (embed z) :=
  ⟨(mem_iff _).mpr ⟨_, rfl⟩, (mem_iff _).mpr ⟨_, rfl⟩⟩

theorem dense : DenseRange embed := Rat.denseRange_cast.prodMap Rat.denseRange_cast

theorem cont {T : Type*} [TopologicalSpace T] {o : T} {A B U W : T → V}
    (ca : ContinuousAt A o) (cb : ContinuousAt B o)
    (cu : ContinuousAt U o) (cw : ContinuousAt W o) (h : denom (U o) (W o) ≠ 0) :
    ContinuousAt (fun t => meet (A t) (B t) (U t) (W t)) o := by
  unfold meet fstScale
  have hd : ContinuousAt (fun t => denom (U t) (W t)) o := by
    unfold denom area ray
    fun_prop
  refine ca.add (ContinuousAt.smul (ContinuousAt.div ?_ hd h) ?_)
  · unfold area ray
    fun_prop
  unfold ray
  fun_prop

/-- Approximate a point off the marked line, preserving rational distances. -/
theorem frequent_off (ha : Grid a) (hb : Grid b) (off : area (x - a) (x - b) ≠ 0) :
    ∃ᶠ z in 𝓝 x, Good a b z := by
  obtain ⟨u,v,h,_,_,eq⟩ := choose off
  have freq := mem_closure_iff_frequently.mp ((dense.prodMap dense) (u,v))
  have cd : Continuous (fun p : V × V => denom p.1 p.2) := by
    unfold denom area ray
    fun_prop
  have cm := cont (A := fun _ : V × V => a) (B := fun _ => b) (o := (u,v))
    continuousAt_const continuousAt_const continuousAt_fst continuousAt_snd h
  intro bad
  rw [← eq] at bad
  obtain ⟨p,⟨⟨r,s⟩,rfl⟩,ne,fail⟩ :=
    (freq.and_eventually ((cd.continuousAt.eventually_ne h).and (cm.eventually bad))).exists
  exact fail (good_meet ha hb (embed_grid r) (embed_grid s) ne)

/-- The marked line imposes no restriction on the density assertion. -/
theorem good_dense (ha : Grid a) (hb : Grid b) (ab : a ≠ b) :
    Dense {z | Good a b z} := by
  intro p
  by_cases off : area (p - a) (p - b) ≠ 0
  · exact mem_closure_iff_frequently.mpr (frequent_off ha hb off)
  have line := not_ne_iff.mp off
  let d := b - a
  let w : V := (-d.2, d.1)
  let z (t : ℝ) := p + t • w
  have lim : Tendsto z (𝓝[>] 0) (𝓝 p) := by
    have h : Continuous z := by unfold z; fun_prop
    simpa [z] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply isClosed_closure.mem_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have pos : 0 < t := ht
  have h : area (z t - a) (z t - b) = area (p - a) (p - b) + t * size d := by
    simp [z, w, d, size, area]
    ring
  rw [line, zero_add] at h
  exact mem_closure_iff_frequently.mpr (frequent_off ha hb
    (h.trans_ne (mul_pos pos (size_pos (sub_ne_zero.mpr ab.symm))).ne'))

/-- Only test sources with rational coordinates and both distances rational. -/
theorem source_test (ha : Grid a) (hb : Grid b) (ab : a ≠ b) (L : Module.Dual ℝ Two)
    (h : ∀ z, Good a b z → z ≠ a → z ≠ b → 0 ≤ L (source a b z)) :
    Limits.Nonnegative a b L := by
  intro z za zb
  have cont := ((LinearMap.toContinuousLinearMap L).continuous.continuousAt.comp
    (Limits.continuous_source za zb)).tendsto
  have near := (mem_closure_iff_frequently.mp (good_dense ha hb ab z)).and_eventually
    ((continuousAt_id.eventually_ne za).and (continuousAt_id.eventually_ne zb))
  exact le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds cont
    (near.mono fun w hw => h w hw.1 hw.2.1 hw.2.2)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependGrid
