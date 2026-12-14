import Mhd.Frontiers.RankOneKypQuartic

/-! A singleton positive contact at a minimum forces both design derivatives to vanish. -/

namespace Mhd.RankOneKypQuartic

open Filter Set Topology

noncomputable section

/-- Homogenize the determinant at s = u / v. -/
private def homogeneous (A B t u v : ℝ) : ℝ :=
  (g*v*(A*v-u)^2 - u*v^2 - A*v^3 + t*(u*(A*v-u+v)^2 + B*v*(A*v-u)^2)) *
    (g*v + t*(B*v+u)) - t^2*B*u*v*(2*(A*v-u)+v)^2

private theorem homogeneous_eq (A B t u v : ℝ) (hv : 0 < v) :
    homogeneous A B t u v = v^4 * D A B t (u/v) := by
  unfold homogeneous D m₁₁ m₂₂
  field_simp

/-- Compactify the half-line. At infinity the homogenized determinant is t². -/
private theorem uniform_pos {a b p : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hp : Continuous p) (ht : 0 < p 0)
    (h : ∀ s : ℝ, 0 ≤ s → ∀ᶠ z : ℝ × ℝ in 𝓝 (0,s),
      0 < z.1 → 0 ≤ z.2 → 0 < D (a z.1) (b z.1) (p z.1) z.2) :
    ∀ᶠ e in 𝓝 (0 : ℝ), 0 < e → ∀ s : ℝ, 0 ≤ s → 0 < D (a e) (b e) (p e) s := by
  let P (e u : ℝ) :=
    0 < e → 0 ≤ u → u < 1 → 0 < D (a e) (b e) (p e) (u/(1-u))
  have hw : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, P e u := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    rcases hu.2.lt_or_eq with hu' | rfl
    · have htend : Tendsto (fun z : ℝ × ℝ => (z.1,z.2/(1-z.2))) (𝓝 (0,u))
          (𝓝 (0,u/(1-u))) := by
        exact (show ContinuousAt (fun z : ℝ × ℝ => (z.1,z.2/(1-z.2))) (0,u) by
          fun_prop (disch := exact (sub_pos.mpr hu').ne')).tendsto
      filter_upwards [htend.eventually (h _ (div_nonneg hu.1 (sub_nonneg.mpr hu'.le)))]
        with z hz he hz₀ hz₁
      exact hz he (div_nonneg hz₀ (sub_nonneg.mpr hz₁.le))
    · have hc : Continuous (fun z : ℝ × ℝ =>
          homogeneous (a z.1) (b z.1) (p z.1) z.2 (1-z.2)) := by
        unfold homogeneous
        fun_prop
      have hi : 0 < homogeneous (a 0) (b 0) (p 0) 1 (1-1) := by
        simpa [homogeneous] using mul_pos ht ht
      filter_upwards [hc.continuousAt.tendsto.eventually
        (eventually_gt_nhds hi)] with z hz _ _ hz₁
      rw [homogeneous_eq _ _ _ _ _ (sub_pos.mpr hz₁)] at hz
      exact pos_of_mul_pos_right hz (by positivity)
  filter_upwards [hw] with e he he' s hs
  have hden : 0 < 1 + s := by positivity
  have h₀ := div_nonneg hs hden.le
  have h₁ : s/(1+s) < 1 := (div_lt_one hden).mpr (by linarith)
  have heq : s/(1+s)/(1-s/(1+s)) = s := by
    rw [div_eq_iff (sub_pos.mpr h₁).ne']
    field_simp
    ring
  simpa only [heq] using he _ ⟨h₀, h₁.le⟩ he' h₀ h₁

variable {A B t : ℝ}

/-- A strictly positive determinant would allow a lower price. -/
private theorem probe (hA : 0 < A) (hB : 0 < B) (ht : 0 < t)
    (hmin : ∀ a b u : ℝ, 0 < a → 0 < b → 0 < u → Feasible a b u → t ≤ u) :
    ∃ s : ℝ, 0 ≤ s ∧ D A B t s ≤ 0 := by
  by_contra! h
  have hu := uniform_pos (a := fun _ => A) (b := fun _ => B) (p := fun e => t-e)
    continuous_const continuous_const (by fun_prop) (by simpa using ht) (by
      intro s hs
      have hc : Continuous (fun z : ℝ × ℝ => D A B (t-z.1) z.2) := by
        unfold D m₁₁ m₂₂
        fun_prop
      have he : 0 < D A B (t-0) s := by simpa using h s hs
      filter_upwards [hc.continuousAt.tendsto.eventually (eventually_gt_nhds he)] with z hz _ _
      exact hz)
  obtain ⟨e,⟨he,he'⟩,he''⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (hu.and (eventually_lt_nhds ht)) (s := Ioi 0)).and self_mem_nhdsWithin).exists
  have hp : 0 < e := he''
  exact (sub_lt_self t hp).not_ge (hmin A B (t-e) hA hB (sub_pos.mpr he')
    fun s hs => (he hp s hs).le)

/-- An exact continuous divided difference suffices, including for a fourth-order contact. -/
private theorem singleton {a b : ℝ → ℝ} {r x : ℝ} (ha : Continuous a) (hb : Continuous b)
    (hA : 0 < a r) (hB : 0 < b r) (ht : 0 < t) (hf : Feasible (a r) (b r) t)
    (hmin : ∀ a b u : ℝ, 0 < a → 0 < b → 0 < u → Feasible a b u → t ≤ u)
    (hx : ∀ s : ℝ, 0 ≤ s → D (a r) (b r) t s = 0 → s = x)
    (d : ℝ → ℝ → ℝ) (hd : Continuous (fun z : ℝ × ℝ => d z.1 z.2))
    (heq : ∀ q s : ℝ, D (a q) (b q) t s = D (a r) (b r) t s + (q-r)*d q s) :
    HasDerivAt (fun q => D (a q) (b q) t x) 0 r := by
  let w (e : ℝ) := r + e*d r x
  have hw : Continuous w := by unfold w; fun_prop
  have hw₀ : w 0 = r := by simp [w]
  have hz : d r x = 0 := by
    by_contra hn
    have hu := uniform_pos (ha.comp hw) (hb.comp hw) (p := fun _ => t) continuous_const ht (by
      intro s hs
      rcases (hf s hs).eq_or_lt with h | h
      · obtain rfl := hx s hs h.symm
        have hc : Continuous (fun z : ℝ × ℝ => d r s * d (w z.1) z.2) :=
          continuous_const.mul (hd.comp ((hw.comp continuous_fst).prodMk continuous_snd))
        have hi : 0 < d r s * d (w 0) s := by rw [hw₀]; exact mul_self_pos.mpr hn
        filter_upwards [hc.continuousAt.tendsto.eventually (eventually_gt_nhds hi)]
          with z hz he hs'
        change 0 < D (a (w z.1)) (b (w z.1)) t z.2
        rw [heq, show w z.1 - r = z.1*d r s by unfold w; ring, mul_assoc]
        exact add_pos_of_nonneg_of_pos (hf _ hs') (mul_pos he hz)
      · have hc : Continuous (fun z : ℝ × ℝ => D (a (w z.1)) (b (w z.1)) t z.2) := by
          unfold D m₁₁ m₂₂
          fun_prop
        have hi : 0 < D (a (w 0)) (b (w 0)) t s := by rwa [hw₀]
        filter_upwards [hc.continuousAt.tendsto.eventually (eventually_gt_nhds hi)]
          with z hz _ _
        exact hz)
    have hpos : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < a (w e) ∧ 0 < b (w e) := by
      apply Filter.Eventually.and
      · exact (ha.comp hw).continuousAt.tendsto.eventually
          (eventually_gt_nhds (show 0 < a (w 0) by rwa [hw₀]))
      · exact (hb.comp hw).continuousAt.tendsto.eventually
          (eventually_gt_nhds (show 0 < b (w 0) by rwa [hw₀]))
    obtain ⟨e,⟨h₁,h₂,h₃⟩,he⟩ := ((eventually_nhdsWithin_of_eventually_nhds
      (hu.and hpos) (s := Ioi 0)).and self_mem_nhdsWithin).exists
    obtain ⟨s,hs,hs'⟩ := probe h₂ h₃ ht hmin
    exact hs'.not_gt (h₁ he s hs)
  have hc : Continuous (fun q => d q x) := hd.comp (continuous_id.prodMk continuous_const)
  rw [hasDerivAt_iff_tendsto_slope, ← hz]
  apply (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [slope_def_field,heq,add_sub_cancel_left,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hq)]

/-- At a positive minimum with no static contact, a single active frequency
must be stationary in both design variables. -/
theorem contacts_or_stationary (hA : 0 < A) (hB : 0 < B) (ht : 0 < t)
    (hf : Feasible A B t) (h0 : 0 < D A B t 0)
    (hmin : ∀ a b u : ℝ, 0 < a → 0 < b → 0 < u → Feasible a b u → t ≤ u) :
    (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ D A B t x = 0 ∧ D A B t y = 0) ∨
    ∃ x : ℝ, 0 < x ∧ D A B t x = 0 ∧ HasDerivAt (fun a => D a B t x) 0 A ∧
      HasDerivAt (fun b => D A b t x) 0 B := by
  obtain ⟨x,hx,hx'⟩ := probe hA hB ht hmin
  have hz := le_antisymm hx' (hf x hx)
  have hp : 0 < x := hx.lt_of_ne (by rintro rfl; exact h0.ne' hz)
  by_cases hu : ∀ s : ℝ, 0 ≤ s → D A B t s = 0 → s = x
  · right
    refine ⟨x,hp,hz,?_,?_⟩
    · apply singleton (a := id) (b := fun _ => B) continuous_id continuous_const hA hB ht hf
        hmin hu (fun q s => ((g+t*B)*(q+A-2*s) - 1 + t*s*(q+A-2*s+2)) * m₂₂ B t s -
          4*t^2*B*s*(q+A-2*s+1))
      · unfold m₂₂
        fun_prop
      · intro q s
        simp only [id,D,m₁₁,m₂₂]
        ring
    · apply singleton (a := fun _ => A) (b := id) continuous_const continuous_id hA hB ht hf
        hmin hu (fun q s => t*(A-s)^2*m₂₂ q t s + t*m₁₁ A B t s - t^2*s*(2*(A-s)+1)^2)
      · unfold m₁₁ m₂₂
        fun_prop
      · intro q s
        simp only [id,D,m₁₁,m₂₂]
        ring
  · push Not at hu
    obtain ⟨y,hy,hy',hne⟩ := hu
    exact Or.inl ⟨x,y,hp,hy.lt_of_ne (by rintro rfl; exact h0.ne' hy'),hne.symm,hz,hy'⟩

end
end Mhd.RankOneKypQuartic
