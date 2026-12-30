import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Variation

/-! # A strictly convex sweep by parallel lifted planes

On any interval on which every intercept admits a nondegenerate maximum, the unique
maximum moves continuously and is C¹ in the interior. The maximal value is strictly convex
and the vertical moment increases strictly if any positive source lies off the marked
line. No smoothness of the selected points is assumed. The result applies both to extended
profiles and to actual maxima restricted to the open upper sections of space.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Sweep

open Chart Section Envelope Variation Filter Set Topology Challenge

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l : Fin n}
  {A B s t : ℝ} {z w : Param} {u : ℝ → Param} {I : Set ℝ}

/-- A nondegenerate maximum of a regular continued profile. -/
def Peak (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (A B t : ℝ) (z : Param) : Prop :=
  Regular p A B (t, z) ∧ Local.NondegenerateLocalMax (profile p q k l A B t) z

theorem unique (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hz : Peak p q k l A B t z) (hw : Peak p q k l A B t w) : z = w :=
  Cone.unique (weights_nonneg hp hq) hz.1 hw.1 hz.2 hw.2.1

/-- Local continuation through a regular nondegenerate profile maximum. -/
theorem branch (hz : Peak p q k l A B t z) :
    ∃ u : ℝ → Param, u t = z ∧ ContDiffAt ℝ 1 u t ∧
      ∀ᶠ s in 𝓝 t, Peak p q k l A B s (u s) := by
  obtain ⟨f, hf, hc, hm⟩ := Envelope.persist (smooth q k l hz.1) hz.2
  have lim : Tendsto (fun s => (s, f s)) (𝓝 t) (𝓝 (t, z)) := by
    rw [← hf]
    exact tendsto_id.prodMk_nhds hc.continuousAt.tendsto
  refine ⟨f, hf, hc, ?_⟩
  filter_upwards [hm, lim.eventually (regular_near hz.1)] with s h g using ⟨g, h⟩

theorem open_parameters (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (A B : ℝ) :
    IsOpen {t | ∃ z, Peak p q k l A B t z} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨z, hz⟩
  obtain ⟨f, _, _, h⟩ := branch hz
  filter_upwards [h] with s hs using ⟨f s, hs⟩

theorem continuous_selection (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hu : ∀ t ∈ I, Peak p q k l A B t (u t)) : ContinuousOn u I := by
  intro t ht
  obtain ⟨f, hf, hc, h⟩ := branch (hu t ht)
  refine hc.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ hf.symm
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds h] with s hs hm
  exact unique hp hq (hu s hs) hm

theorem smooth_selection (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hu : ∀ t ∈ I, Peak p q k l A B t (u t)) (ht : t ∈ interior I) : ContDiffAt ℝ 1 u t := by
  obtain ⟨f, _, hc, h⟩ := branch (hu t (interior_subset ht))
  apply hc.congr_of_eventuallyEq
  filter_upwards [mem_interior_iff_mem_nhds.mp ht, h] with s hs hm
  exact unique hp hq (hu s hs) hm

theorem derivative (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (hu : ∀ t ∈ I, Peak p q k l A B t (u t)) (ht : t ∈ interior I) :
    HasDerivAt (fun s => profile p q k l A B s (u s)) (flux p q k l A B t (u t)) t := by
  have h := hu t (interior_subset ht)
  rw [← rate_eq q k l h.1]
  exact value_deriv (smooth q k l h.1)
    ((smooth_selection hp hq hu ht).differentiableAt one_ne_zero) h.2.1.fderiv_eq_zero

/-- Strict slope over the whole interval, including any finite endpoints. -/
theorem strict_slope (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (ha : Active p q) (cv : Convex ℝ I) (hu : ∀ t ∈ I, Peak p q k l A B t (u t)) :
    StrictMonoOn (fun t => flux p q k l A B t (u t)) I := by
  let F := family p q k l A B
  have eq : EqOn (fun t => rate F t (u t)) (fun t => flux p q k l A B t (u t)) I :=
    fun t ht => rate_eq q k l (hu t ht).1
  refine StrictMonoOn.congr (strictMonoOn_of_deriv_pos cv ?_ ?_) eq
  · intro t ht
    have h : ContinuousAt (fun r => fderiv ℝ F r axis) (t, u t) :=
      ((smooth q k l (hu t ht).1).fderiv_right (m := 1) (by decide)).continuousAt.clm_apply
        continuousAt_const
    exact h.comp_continuousWithinAt (f := fun s => (s, u s))
      (continuousWithinAt_id.prodMk (continuous_selection hp hq hu t ht))
  intro t ht
  have h := hu t (interior_subset ht)
  have stat : ∀ᶠ s in 𝓝 t, station F (s, u s) = 0 := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s hs using (hu s hs).2.1.fderiv_eq_zero
  refine rate_pos (smooth q k l h.1)
    ((smooth_selection hp hq hu ht).differentiableAt one_ne_zero) stat h.2.1 ?_
  rw [hess_time q k l h.1]
  exact curvature_pos hp hq ha h.1

/-- The maximum value as a function of the intercept is strictly convex. -/
theorem strict_value (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (ha : Active p q) (cv : Convex ℝ I) (hu : ∀ t ∈ I, Peak p q k l A B t (u t)) :
    StrictConvexOn ℝ I (fun t => profile p q k l A B t (u t)) := by
  refine StrictMonoOn.strictConvexOn_of_deriv cv ?_ ?_
  · intro t ht
    exact (smooth q k l (hu t ht).1).continuousAt.comp_continuousWithinAt
      (f := fun s => (s, u s)) (continuousWithinAt_id.prodMk (continuous_selection hp hq hu t ht))
  exact ((strict_slope hp hq ha cv hu).mono interior_subset).congr
    (fun _ ht => (derivative hp hq hu ht).deriv.symm)

/-- Equal or reversed slopes at two maxima force a parameter between them with
no nondegenerate regular maximum. No intervening selection is required as input. -/
theorem missing_between (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (ha : Active p q) (st : s < t) (hs : Peak p q k l A B s z) (ht : Peak p q k l A B t w)
    (rev : flux p q k l A B t w ≤ flux p q k l A B s z) :
    ∃ r ∈ Ioo s t, ¬∃ y, Peak p q k l A B r y := by
  classical
  by_contra! cover
  have full : ∀ r ∈ Icc s t, ∃ y, Peak p q k l A B r y := by
    intro r hr
    rcases hr.1.eq_or_lt with e | h
    · exact ⟨z, e ▸ hs⟩
    rcases hr.2.eq_or_lt with e | g
    · exact ⟨w, e.symm ▸ ht⟩
    exact cover r ⟨h, g⟩
  let f (r : ℝ) := if h : ∃ y, Peak p q k l A B r y then h.choose else 0
  have hf (r : ℝ) (hr : r ∈ Icc s t) : Peak p q k l A B r (f r) := by
    unfold f
    rw [dif_pos (full r hr)]
    exact (full r hr).choose_spec
  have h₁ := left_mem_Icc.mpr st.le
  have h₂ := right_mem_Icc.mpr st.le
  have h := strict_slope hp hq ha (convex_Icc ..) hf h₁ h₂ st
  change flux p q k l A B s (f s) < flux p q k l A B t (f t) at h
  rw [unique hp hq (hf s h₁) hs, unique hp hq (hf t h₂) ht] at h
  exact h.not_ge rev

/-- Actual space potential on the open upper sections. The selected maxima need
no regularity assumption as functions of the intercept. -/
theorem spatial (hp : Marks p k l) (hq : ∀ i, i ≠ k → i ≠ l → 0 ≤ q i)
    (ha : Active p q) (cv : Convex ℝ I) {X : ℝ → Space}
    (mx : ∀ t ∈ I, Maximum (potential q p) A B t (X t)) :
    StrictMonoOn (fun t => ∑ i, q i * p i 1 * (dist (X t) (p i))⁻¹ ^ 3) I ∧
      StrictConvexOn ℝ I (fun t => potential q p (X t)) := by
  have h (t) (ht : t ∈ I) : Peak p q k l A B t (coord (X t)) :=
    ⟨regular p (mx t ht).1, profile_max hp (mx t ht)⟩
  exact ⟨(strict_slope hp hq ha cv (u := coord ∘ X) h).congr
    (fun t ht => flux_spatial hp q (mx t ht).1),
    (strict_value hp hq ha cv (u := coord ∘ X) h).congr
      (fun t ht => profile_eq hp q (mx t ht).1)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Sweep
