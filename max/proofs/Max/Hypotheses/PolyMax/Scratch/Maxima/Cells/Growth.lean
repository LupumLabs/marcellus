import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Birth

/-! # A quantitative lower bound along concentric spheres

An uninterrupted family of upper hemispheres has strictly decreasing vertical moment
and potential exceeding the second-order prediction at its centre. The hypothesis
is existence at each radius, with no chosen branch or regularity up to radius zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Growth

open Chart Plane Cell Section Birth Filter Topology Set Challenge

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n}
  {x : Param} {r s a b t : ℝ} {w : ℝ → Param} {X : Space}

/-- Existence on every upper hemisphere up to and including radius r. -/
def Run (p : Fin n → Space) (q : Fin n → ℝ) (x : Param) (r : ℝ) : Prop :=
  ∀ d ∈ Ioc 0 r, ∃ X, Maximum (potential q p) (A x) (B x) (level x d) X

theorem restrict (h : Run p q x r) (hs : s ≤ r) : Run p q x s :=
  fun d hd => h d ⟨hd.1, hd.2.trans hs⟩

theorem small_run (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hx : snap x ∉ range p) (hy : 0 < x.2)
    (mx : Local.NondegenerateLocalMax (Contact.physical p q) x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Run p q x r := by
  obtain ⟨b, hb, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (small hp hq hx hy mx)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hb)]
    with r hr d hd
  obtain ⟨X, m, _⟩ := h (show d ∈ Ioo 0 b from ⟨hd.1, hd.2.trans_lt hr⟩)
  exact ⟨X, m⟩

theorem moment (hp : Marks p k l) (hx : snap x ∉ range p) (hy : 0 < x.2)
    (mx : Local.NondegenerateLocalMax (Contact.physical p q) x) :
    Contact.moment p q x = x.2 * Contact.lap (Contact.physical p q) x ∧
      Contact.moment p q x < 0 := by
  have h := Contact.vertical hp.plane hx q
  rw [mx.1.fderiv_eq_zero, zero_apply] at h
  have e := sub_eq_zero.mp h.symm
  have neg := Local.hess_neg (Contact.physical_smooth hp.plane hx q) mx
  refine ⟨e, e.symm ▸ mul_neg_of_pos_of_neg hy ?_⟩
  exact add_neg (neg (1, 0) (by simp)) (neg (0, 1) (by simp))

theorem far_source (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hm : Contact.moment p q x < 0) : ∃ i, 0 < q i ∧ p i 1 < 0 := by
  by_contra! h
  refine hm.not_ge (Finset.sum_nonneg fun i _ => ?_)
  rw [← Variation.height_weight hp]
  have h₀ := weights_nonneg hp hq i
  have h₁ : 0 ≤ weight q k l i * p i 1 := by
    rcases h₀.eq_or_lt with e | g
    · rw [← e, zero_mul]
    have hk : i ≠ k := by rintro rfl; simp [weight, distinct hp] at g
    have hl : i ≠ l := by rintro rfl; simp [weight, (distinct hp).symm] at g
    exact mul_nonneg h₀ (h i (by simpa [weight, hk, hl] using g))
  exact mul_nonneg h₁ (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) 3)

theorem levels (hy : 0 < x.2) (hr : 0 ≤ r) (ht : t ∈ Ico (level x r) (C x)) :
    ∃ d ∈ Ioc 0 r, level x d = t := by
  let v := (C x - t) * (2 * x.2)
  have hv : 0 < v := mul_pos (sub_pos.mpr ht.2) (by positivity)
  have hv' : v ≤ r ^ 2 := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * x.2)).mp
    unfold level at ht
    linarith [ht.1]
  refine ⟨Real.sqrt v, ⟨Real.sqrt_pos.mpr hv, (Real.sqrt_le_iff.mpr ⟨hr, hv'⟩)⟩, ?_⟩
  rw [level, Real.sq_sqrt hv.le]
  unfold v
  field_simp
  ring

/-- At radius zero the planar maximum supplies a regular maximum of the profile.
At positive radii use only the genuine upper hemispheres. -/
theorem selection (hp : Marks p k l) (hx : snap x ∉ range p) (hy : 0 < x.2)
    (mx : Local.NondegenerateLocalMax (Contact.physical p q) x)
    (hr : 0 < r) (run : Run p q x r) :
    ∃ w : ℝ → Param, ∀ t ∈ Icc (level x r) (C x), Sweep.Peak p q k l (A x) (B x) t (w t) := by
  classical
  have h (t) (ht : t ∈ Icc (level x r) (C x)) :
      ∃ z, Sweep.Peak p q k l (A x) (B x) t z := by
    rcases ht.2.eq_or_lt with e | lt
    · exact ⟨u x, e.symm ▸ initial hp hx hy mx⟩
    obtain ⟨d, hd, rfl⟩ := levels hy hr.le ⟨ht.1, lt⟩
    obtain ⟨X, m⟩ := run d hd
    exact ⟨coord X, Section.regular p m.1, profile_max hp m⟩
  choose! w hw using h
  exact ⟨w, hw⟩

/-- Strict bound from the tangent at the right endpoint of an intercept interval. -/
theorem tangent (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (ha : Variation.Active p q) (st : s < t)
    (hw : ∀ d ∈ Icc s t, Sweep.Peak p q k l a b d (w d)) :
    profile p q k l a b t (w t) - Variation.flux p q k l a b t (w t) * (t - s) <
      profile p q k l a b s (w s) := by
  obtain ⟨d, hd, he⟩ := exists_hasDerivAt_eq_slope
    (fun v => profile p q k l a b v (w v)) (fun v => Variation.flux p q k l a b v (w v)) st
    (fun v hv => (Variation.smooth q k l (hw v hv).1).continuousAt.comp_continuousWithinAt
      (f := fun s => (s, w s)) (continuousWithinAt_id.prodMk
        (Sweep.continuous_selection hp hq hw v hv)))
    (fun v hv => Sweep.derivative hp hq hw (by rwa [interior_Icc]))
  have lt := Sweep.strict_slope hp hq ha (convex_Icc ..) hw
    (Ioo_subset_Icc_self hd) (right_mem_Icc.mpr st.le) hd.2
  dsimp only at lt
  rw [he, div_lt_iff₀ (sub_pos.mpr st)] at lt
  linarith

/-- A genuine spatial endpoint obeys two strict inequalities, regardless of the choice
of maxima in between. The initial moment is negative at a planar maximum. -/
theorem growth (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hx : snap x ∉ range p) (hy : 0 < x.2)
    (mx : Local.NondegenerateLocalMax (Contact.physical p q) x)
    (hr : 0 < r) (run : Run p q x r)
    (m : Maximum (potential q p) (A x) (B x) (level x r) X) :
    (∑ i, q i * p i 1 * (dist X (p i))⁻¹ ^ 3) < Contact.moment p q x ∧
      Contact.physical p q x - Contact.lap (Contact.physical p q) x * r ^ 2 / 2 <
        potential q p X := by
  have hm := moment hp hx hy mx
  obtain ⟨i, hi, ht⟩ := far_source hp hq hm.2
  have ha : Variation.Active p q := ⟨i, hi, ht.ne⟩
  obtain ⟨w, hw⟩ := selection hp hx hy mx hr run
  have st := lower hy hr
  have hs := left_mem_Icc.mpr st.le
  have ht := right_mem_Icc.mpr st.le
  have es := Sweep.unique hp hq (hw _ hs)
    (show Sweep.Peak _ _ _ _ _ _ _ (coord X) from ⟨Section.regular p m.1, profile_max hp m⟩)
  have et := Sweep.unique hp hq (hw _ ht) (initial hp hx hy mx)
  have h₁ := Sweep.strict_slope hp hq ha (convex_Icc ..) hw hs ht st
  have h₂ := tangent hp hq ha st hw
  dsimp only at h₁
  rw [es, et, Variation.flux_spatial hp q m.1, Rim.flux_eq hp q (contact hy)] at h₁
  rw [es, et, profile_eq hp q m.1, Rim.profile_eq hp q (contact hy),
    Rim.flux_eq hp q (contact hy), hm.1] at h₂
  have e : x.2 * Contact.lap (Contact.physical p q) x * (C x - level x r) =
      Contact.lap (Contact.physical p q) x * r ^ 2 / 2 := by
    unfold level
    field_simp
    ring
  exact ⟨h₁, e ▸ h₂⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Growth
