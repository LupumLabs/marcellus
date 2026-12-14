import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable

/-! # Slab minimizers of the Euclidean action

In the flattened chart the action is `∫ |w'|²`. A slab path is admissible in a state set `Ω` on
`[t₀, t₁]`, `t₀ ≤ t₁`, if it is absolutely continuous, stays in `Ω`, has forward rates almost
everywhere and finite action; it is minimal if no admissible path with its endpoints has smaller
action. Splicing an admissible path into a minimizer on `[s₁, s₂]` with matching endpoints gives an
admissible path, so a minimizer is no worse than any admissible replacement on a subinterval. The
chord from `w(s₁)` to `w(s₂)` is admissible when the segment lies in `Ω`, and the defect identity
`∫ |w'|² = |Δ|²/d + ∫ |w' - Δ/d|²` then makes `w` affine on `[s₁, s₂]`. Consequences: a minimizer
mapping a subinterval into a convex subset of `Ω` is affine there; it is affine on every interval of
times spent in the interior of `Ω`; and a point of `Ω` through which no forward line passes inside
`Ω`, but near which `Ω` is convex, is visited at an interior time only by a constant slab.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable

open PotentialLower (Coord rate AC)
open StopCalibration (integral_defect defect_integrable affine_of_ae_deriv)

noncomputable section

/-- Euclidean action density. -/
def energy (w : ℝ → Coord) (t : ℝ) : ℝ := (rate w t).1 ^ 2 + (rate w t).2 ^ 2

/-- Admissible slab paths in `Ω` on `[t₀, t₁]`, `t₀ ≤ t₁`. -/
structure Admissible (Ω : Set Coord) (t₀ t₁ : ℝ) (w : ℝ → Coord) : Prop where
  ac : AC w t₀ t₁
  mem : ∀ t ∈ Icc t₀ t₁, w t ∈ Ω
  forward : ∀ᵐ t ∂volume.restrict (Ioc t₀ t₁), 0 ≤ (rate w t).1 ∧ 0 ≤ (rate w t).2
  finite : IntegrableOn (energy w) (Ioc t₀ t₁)
  ordered : t₀ ≤ t₁

/-- `w` minimizes the action among admissible paths with its endpoints. -/
def Minimal (Ω : Set Coord) (t₀ t₁ : ℝ) (w : ℝ → Coord) : Prop :=
  Admissible Ω t₀ t₁ w ∧ ∀ w', Admissible Ω t₀ t₁ w' → w' t₀ = w t₀ → w' t₁ = w t₁ →
    ∫ t in t₀..t₁, energy w t ≤ ∫ t in t₀..t₁, energy w' t

/-! ## Absolute continuity across a seam -/

theorem ac_union {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : AbsolutelyContinuousOnInterval f a b) (h₂ : AbsolutelyContinuousOnInterval f b c) :
    AbsolutelyContinuousOnInterval f a c := by
  have gi : IntervalIntegrable (deriv f) volume a c :=
    h₁.intervalIntegrable_deriv.trans h₂.intervalIntegrable_deriv
  have F := gi.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have K : AbsolutelyContinuousOnInterval (fun _ => f a) a c :=
    (LipschitzWith.const (f a)).lipschitzOnWith.absolutelyContinuousOnInterval
  refine ac_congr (K.fun_add F) fun x hx => ?_
  rw [uIcc_of_le (hab.trans hbc)] at hx
  rcases le_total x b with hxb | hxb
  · have := (h₁.mono (show uIcc a x ⊆ uIcc a b by
      rw [uIcc_of_le hx.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hxb)).integral_deriv_eq_sub
    show f a + (∫ t in a..x, deriv f t) = f x
    rw [this]
    ring
  · have i₁ := (h₁.integral_deriv_eq_sub)
    have i₂ := (h₂.mono (show uIcc b x ⊆ uIcc b c by
      rw [uIcc_of_le hxb, uIcc_of_le hbc]; exact Icc_subset_Icc le_rfl hx.2)).integral_deriv_eq_sub
    show f a + (∫ t in a..x, deriv f t) = f x
    rw [← intervalIntegral.integral_add_adjacent_intervals h₁.intervalIntegrable_deriv
      (h₂.intervalIntegrable_deriv.mono_set (by
        rw [uIcc_of_le hxb, uIcc_of_le hbc]; exact Icc_subset_Icc le_rfl hx.2)), i₁, i₂]
    ring

/-- `γ` on `[s₁, s₂]`, `w` elsewhere. -/
def splice (w γ : ℝ → Coord) (s₁ s₂ t : ℝ) : Coord := if t ∈ Icc s₁ s₂ then γ t else w t

private theorem rate_eq_of_eventually {f g : ℝ → Coord} {t : ℝ} (h : f =ᶠ[𝓝 t] g) :
    rate f t = rate g t := by
  have e₁ : (fun u => (f u).1) =ᶠ[𝓝 t] fun u => (g u).1 := h.mono fun s hs => congrArg Prod.fst hs
  have e₂ : (fun u => (f u).2) =ᶠ[𝓝 t] fun u => (g u).2 := h.mono fun s hs => congrArg Prod.snd hs
  simp only [rate]
  rw [e₁.deriv_eq, e₂.deriv_eq]

theorem splice_rate_out {w γ : ℝ → Coord} {s₁ s₂ t : ℝ} (ht : t < s₁ ∨ s₂ < t) :
    rate (splice w γ s₁ s₂) t = rate w t := by
  refine rate_eq_of_eventually ?_
  rcases ht with ht | ht
  · filter_upwards [gt_mem_nhds ht] with u hu
    simp [splice, not_le.2 hu]
  · filter_upwards [lt_mem_nhds ht] with u hu
    simp only [splice]
    rw [if_neg fun h => absurd h.2 (not_le.2 hu)]

theorem splice_rate_in {w γ : ℝ → Coord} {s₁ s₂ t : ℝ} (ht : t ∈ Ioo s₁ s₂) :
    rate (splice w γ s₁ s₂) t = rate γ t := by
  refine rate_eq_of_eventually ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  simp [splice, hu.1.le, hu.2.le]

theorem splice_ac {w γ : ℝ → Coord} {t₀ s₁ s₂ t₁ : ℝ} (h₀ : t₀ ≤ s₁) (hs : s₁ ≤ s₂)
    (h₁ : s₂ ≤ t₁) (hw : AC w t₀ t₁) (hγ : AC γ s₁ s₂) (e₁ : γ s₁ = w s₁) (e₂ : γ s₂ = w s₂) :
    AC (splice w γ s₁ s₂) t₀ t₁ := by
  have L (t : ℝ) (ht : t ∈ uIcc t₀ s₁) : w t = splice w γ s₁ s₂ t := by
    rw [uIcc_of_le h₀] at ht
    rcases ht.2.lt_or_eq with h | h
    · simp [splice, not_le.2 h]
    · subst h
      simp [splice, hs, e₁]
  have M (t : ℝ) (ht : t ∈ uIcc s₁ s₂) : γ t = splice w γ s₁ s₂ t := by
    rw [uIcc_of_le hs] at ht
    simp [splice, ht.1, ht.2]
  have R (t : ℝ) (ht : t ∈ uIcc s₂ t₁) : w t = splice w γ s₁ s₂ t := by
    rw [uIcc_of_le h₁] at ht
    rcases ht.1.lt_or_eq with h | h
    · simp only [splice]
      rw [if_neg fun h' => absurd h'.2 (not_le.2 h)]
    · subst h
      simp [splice, hs, e₂]
  have sL : uIcc t₀ s₁ ⊆ uIcc t₀ t₁ := by
    rw [uIcc_of_le h₀, uIcc_of_le (h₀.trans (hs.trans h₁))]
    exact Icc_subset_Icc le_rfl (hs.trans h₁)
  have sR : uIcc s₂ t₁ ⊆ uIcc t₀ t₁ := by
    rw [uIcc_of_le h₁, uIcc_of_le (h₀.trans (hs.trans h₁))]
    exact Icc_subset_Icc (h₀.trans hs) le_rfl
  constructor
  · refine ac_union (h₀.trans hs) h₁ (ac_union h₀ hs ?_ ?_) ?_
    · exact ac_congr (hw.first.mono sL) fun t ht => congrArg Prod.fst (L t ht)
    · exact ac_congr hγ.first fun t ht => congrArg Prod.fst (M t ht)
    · exact ac_congr (hw.first.mono sR) fun t ht => congrArg Prod.fst (R t ht)
  · refine ac_union (h₀.trans hs) h₁ (ac_union h₀ hs ?_ ?_) ?_
    · exact ac_congr (hw.second.mono sL) fun t ht => congrArg Prod.snd (L t ht)
    · exact ac_congr hγ.second fun t ht => congrArg Prod.snd (M t ht)
    · exact ac_congr (hw.second.mono sR) fun t ht => congrArg Prod.snd (R t ht)

private theorem intervalIntegrable_of_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (h : ∀ t ∈ Ioo a b, g t = f t) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hf ⊢
  exact hf.congr_fun (fun t ht => (h t ht).symm) measurableSet_Ioo

theorem Admissible.intervalIntegrable {Ω : Set Coord} {t₀ t₁ : ℝ} {w : ℝ → Coord}
    (hw : Admissible Ω t₀ t₁ w) (ht : t₀ ≤ t₁) :
    IntervalIntegrable (energy w) volume t₀ t₁ :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 hw.finite

theorem Admissible.weaken {Ω Ω' : Set Coord} {t₀ t₁ : ℝ} {w : ℝ → Coord}
    (hw : Admissible Ω t₀ t₁ w) (h : Ω ⊆ Ω') : Admissible Ω' t₀ t₁ w :=
  ⟨hw.ac, fun t ht => h (hw.mem t ht), hw.forward, hw.finite, hw.ordered⟩

/-- Splicing `γ` into `w` on `[s₁, s₂] ⊆ [t₀, t₁]` with matching endpoints keeps absolute
continuity, forward rates and finite action, keeps the ends, and replaces the action on `[s₁, s₂]`.
-/
theorem splice_core {w γ : ℝ → Coord} {t₀ s₁ s₂ t₁ : ℝ} (h₀ : t₀ ≤ s₁) (hs : s₁ ≤ s₂)
    (h₁ : s₂ ≤ t₁) (adm : Admissible univ t₀ t₁ w) (hγ : Admissible univ s₁ s₂ γ)
    (e₁ : γ s₁ = w s₁) (e₂ : γ s₂ = w s₂) :
    Admissible univ t₀ t₁ (splice w γ s₁ s₂) ∧ splice w γ s₁ s₂ t₀ = w t₀ ∧
      splice w γ s₁ s₂ t₁ = w t₁ ∧
      ∫ t in t₀..t₁, energy (splice w γ s₁ s₂) t =
        (∫ t in t₀..t₁, energy w t) - (∫ t in s₁..s₂, energy w t) + ∫ t in s₁..s₂, energy γ t := by
  set w' := splice w γ s₁ s₂
  have iw := adm.intervalIntegrable (h₀.trans (hs.trans h₁))
  have sub (a b : ℝ) (ha : t₀ ≤ a) (hb : b ≤ t₁) (hab : a ≤ b) :
      IntervalIntegrable (energy w) volume a b :=
    iw.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le (h₀.trans (hs.trans h₁))]
      exact Icc_subset_Icc ha hb)
  have iL := sub t₀ s₁ le_rfl (hs.trans h₁) h₀
  have iM := sub s₁ s₂ h₀ h₁ hs
  have iR := sub s₂ t₁ (h₀.trans hs) le_rfl h₁
  have iγ := hγ.intervalIntegrable hs
  have eL (t : ℝ) (ht : t ∈ Ioo t₀ s₁) : energy w' t = energy w t := by
    simp only [energy, w', splice_rate_out (Or.inl ht.2)]
  have eM (t : ℝ) (ht : t ∈ Ioo s₁ s₂) : energy w' t = energy γ t := by
    simp only [energy, w', splice_rate_in ht]
  have eR (t : ℝ) (ht : t ∈ Ioo s₂ t₁) : energy w' t = energy w t := by
    simp only [energy, w', splice_rate_out (Or.inr ht.1)]
  have jL := intervalIntegrable_of_Ioo h₀ iL eL
  have jM := intervalIntegrable_of_Ioo hs iγ eM
  have jR := intervalIntegrable_of_Ioo h₁ iR eR
  refine ⟨⟨splice_ac h₀ hs h₁ adm.ac hγ.ac e₁ e₂, fun _ _ => trivial, ?_, ?_,
    h₀.trans (hs.trans h₁)⟩, ?_, ?_, ?_⟩
  · have fγ := (ae_restrict_iff' measurableSet_Ioc).1 hγ.forward
    filter_upwards [adm.forward, ae_restrict_of_ae fγ, ae_restrict_of_ae
      ((volume : Measure ℝ).ae_ne s₁), ae_restrict_of_ae ((volume : Measure ℝ).ae_ne s₂)]
      with t hf hg n₁ n₂
    rcases lt_or_gt_of_ne n₁ with h | h
    · rw [splice_rate_out (Or.inl h)]
      exact hf
    rcases lt_or_gt_of_ne n₂ with h' | h'
    · rw [splice_rate_in ⟨h, h'⟩]
      exact hg ⟨h, h'.le⟩
    · rw [splice_rate_out (Or.inr h')]
      exact hf
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (h₀.trans (hs.trans h₁))).1
      ((jL.trans jM).trans jR)
  · by_cases h : t₀ ∈ Icc s₁ s₂
    · have : t₀ = s₁ := le_antisymm h₀ h.1
      simp only [w', splice, h, if_true]
      rw [this, e₁]
    · simp only [w', splice, h, if_false]
  · by_cases h : t₁ ∈ Icc s₁ s₂
    · have : t₁ = s₂ := le_antisymm h.2 h₁
      simp only [w', splice, h, if_true]
      rw [this, e₂]
    · simp only [w', splice, h, if_false]
  · rw [← intervalIntegral.integral_add_adjacent_intervals (iL.trans iM) iR,
      ← intervalIntegral.integral_add_adjacent_intervals iL iM,
      ← intervalIntegral.integral_add_adjacent_intervals (jL.trans jM) jR,
      ← intervalIntegral.integral_add_adjacent_intervals jL jM,
      intervalIntegral.integral_congr_Ioo_of_le h₀ eL,
      intervalIntegral.integral_congr_Ioo_of_le hs eM,
      intervalIntegral.integral_congr_Ioo_of_le h₁ eR]
    ring

theorem splice_mem {w γ : ℝ → Coord} {s₁ s₂ t : ℝ} {Ω Ω' : Set Coord}
    (hγ : t ∈ Icc s₁ s₂ → γ t ∈ Ω) (hw : t ∉ Icc s₁ s₂ → w t ∈ Ω') :
    splice w γ s₁ s₂ t ∈ Ω ∪ Ω' := by
  by_cases h : t ∈ Icc s₁ s₂
  · simp only [splice, h, if_true]
    exact Or.inl (hγ h)
  · simp only [splice, h, if_false]
    exact Or.inr (hw h)

/-- A minimizer costs no more on `[s₁, s₂]` than any admissible replacement with its endpoints. -/
theorem Minimal.replace {Ω : Set Coord} {t₀ t₁ : ℝ} {w : ℝ → Coord} (hw : Minimal Ω t₀ t₁ w)
    {s₁ s₂ : ℝ} (h₀ : t₀ ≤ s₁) (hs : s₁ ≤ s₂) (h₁ : s₂ ≤ t₁) {γ : ℝ → Coord}
    (hγ : Admissible Ω s₁ s₂ γ) (e₁ : γ s₁ = w s₁) (e₂ : γ s₂ = w s₂) :
    ∫ t in s₁..s₂, energy w t ≤ ∫ t in s₁..s₂, energy γ t := by
  obtain ⟨adm, min⟩ := hw
  obtain ⟨core, start, finish, split⟩ := splice_core h₀ hs h₁ (adm.weaken (subset_univ _))
    (hγ.weaken (subset_univ _)) e₁ e₂
  have adm' : Admissible Ω t₀ t₁ (splice w γ s₁ s₂) :=
    ⟨core.ac, fun t ht => by
      simpa using splice_mem (Ω := Ω) (Ω' := Ω) (hγ.mem t) fun _ => adm.mem t ht,
      core.forward, core.finite, core.ordered⟩
  have key := min _ adm' start finish
  rw [split] at key
  linarith

/-! ## The timed problem -/

/-- Paths on `[t₀, t₁]`, `t₀ ≤ τ ≤ t₁`, in `Ω₁` up to `τ` and in `Ω₂` after it, meeting `Z` at `τ`,
with forward rates and finite action. -/
structure TwoSlab (Ω₁ Ω₂ Z : Set Coord) (t₀ τ t₁ : ℝ) (w : ℝ → Coord) : Prop where
  ac : AC w t₀ t₁
  first : ∀ t ∈ Icc t₀ τ, w t ∈ Ω₁
  second : ∀ t ∈ Icc τ t₁, w t ∈ Ω₂
  contact : w τ ∈ Z
  forward : ∀ᵐ t ∂volume.restrict (Ioc t₀ t₁), 0 ≤ (rate w t).1 ∧ 0 ≤ (rate w t).2
  finite : IntegrableOn (energy w) (Ioc t₀ t₁)
  before : t₀ ≤ τ
  after : τ ≤ t₁

/-- A minimizer of the timed problem is a slab minimizer on each slab. -/
theorem TwoSlab.minimal {Ω₁ Ω₂ Z : Set Coord} {t₀ τ t₁ : ℝ} {w : ℝ → Coord}
    (hw : TwoSlab Ω₁ Ω₂ Z t₀ τ t₁ w)
    (min : ∀ w', TwoSlab Ω₁ Ω₂ Z t₀ τ t₁ w' → w' t₀ = w t₀ → w' t₁ = w t₁ →
      ∫ t in t₀..t₁, energy w t ≤ ∫ t in t₀..t₁, energy w' t) :
    Minimal Ω₁ t₀ τ w ∧ Minimal Ω₂ τ t₁ w := by
  have h₀ := hw.before
  have h₁ := hw.after
  have full : Admissible univ t₀ t₁ w :=
    ⟨hw.ac, fun _ _ => trivial, hw.forward, hw.finite, h₀.trans h₁⟩
  have sub₁ : uIcc t₀ τ ⊆ uIcc t₀ t₁ := by
    rw [uIcc_of_le h₀, uIcc_of_le (h₀.trans h₁)]; exact Icc_subset_Icc le_rfl h₁
  have sub₂ : uIcc τ t₁ ⊆ uIcc t₀ t₁ := by
    rw [uIcc_of_le h₁, uIcc_of_le (h₀.trans h₁)]; exact Icc_subset_Icc h₀ le_rfl
  have a₁ : Admissible Ω₁ t₀ τ w := ⟨hw.ac.mono sub₁, hw.first,
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl h₁) hw.forward,
    hw.finite.mono_set (Ioc_subset_Ioc le_rfl h₁), h₀⟩
  have a₂ : Admissible Ω₂ τ t₁ w := ⟨hw.ac.mono sub₂, hw.second,
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc h₀ le_rfl) hw.forward,
    hw.finite.mono_set (Ioc_subset_Ioc h₀ le_rfl), h₁⟩
  refine ⟨⟨a₁, fun γ hγ e₁ e₂ => ?_⟩, ⟨a₂, fun γ hγ e₁ e₂ => ?_⟩⟩
  · obtain ⟨core, start, finish, split⟩ := splice_core le_rfl h₀ h₁ full
      (hγ.weaken (subset_univ _)) e₁ e₂
    have two : TwoSlab Ω₁ Ω₂ Z t₀ τ t₁ (splice w γ t₀ τ) := by
      refine ⟨core.ac, fun t ht => ?_, fun t ht => ?_, ?_, core.forward, core.finite, h₀, h₁⟩
      · simp only [splice, ht, if_true]
        exact hγ.mem t ht
      · rcases ht.1.eq_or_lt with h | h
        · subst h
          simp only [splice, mem_Icc, le_refl, h₀, and_self, if_true, e₂]
          exact hw.second _ ⟨le_rfl, h₁⟩
        · simp only [splice, mem_Icc, not_le.2 h, and_false, if_false]
          exact hw.second t ht
      · simp only [splice, mem_Icc, le_refl, h₀, and_self, if_true, e₂]
        exact hw.contact
    have key := min _ two start finish
    rw [split] at key
    linarith
  · obtain ⟨core, start, finish, split⟩ := splice_core h₀ h₁ le_rfl full
      (hγ.weaken (subset_univ _)) e₁ e₂
    have two : TwoSlab Ω₁ Ω₂ Z t₀ τ t₁ (splice w γ τ t₁) := by
      refine ⟨core.ac, fun t ht => ?_, fun t ht => ?_, ?_, core.forward, core.finite, h₀, h₁⟩
      · rcases ht.2.eq_or_lt with h | h
        · subst h
          simp only [splice, mem_Icc, le_refl, h₁, and_self, if_true, e₁]
          exact hw.first _ ⟨h₀, le_rfl⟩
        · simp only [splice, mem_Icc, not_le.2 h, false_and, if_false]
          exact hw.first t ht
      · simp only [splice, ht, if_true]
        exact hγ.mem t ht
      · simp only [splice, mem_Icc, le_refl, h₁, and_self, if_true, e₁]
        exact hw.contact
    have key := min _ two start finish
    rw [split] at key
    linarith

/-! ## Monotone coordinates -/

theorem Admissible.mono {Ω : Set Coord} {t₀ t₁ : ℝ} {w : ℝ → Coord} (hw : Admissible Ω t₀ t₁ w)
    {s s' : ℝ} (h₀ : t₀ ≤ s) (hss : s ≤ s') (h₁ : s' ≤ t₁) :
    (w s).1 ≤ (w s').1 ∧ (w s).2 ≤ (w s').2 := by
  have sub : uIcc s s' ⊆ uIcc t₀ t₁ := by
    rw [uIcc_of_le hss, uIcc_of_le (h₀.trans (hss.trans h₁))]
    exact Icc_subset_Icc h₀ h₁
  have fw := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc h₀ h₁) hw.forward
  have f₁ := (hw.ac.first.mono sub).integral_deriv_eq_sub
  have f₂ := (hw.ac.second.mono sub).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hss] at f₁ f₂
  have n₁ : 0 ≤ ∫ t in Ioc s s', deriv (fun u => (w u).1) t :=
    setIntegral_nonneg_of_ae_restrict (fw.mono fun t ht => ht.1)
  have n₂ : 0 ≤ ∫ t in Ioc s s', deriv (fun u => (w u).2) t :=
    setIntegral_nonneg_of_ae_restrict (fw.mono fun t ht => ht.2)
  constructor <;> linarith

/-- A forward path with equal values at two times is constant between them. -/
theorem Admissible.const_of_eq {Ω : Set Coord} {t₀ t₁ : ℝ} {w : ℝ → Coord}
    (hw : Admissible Ω t₀ t₁ w) {s s' : ℝ} (h₀ : t₀ ≤ s) (h₁ : s' ≤ t₁)
    (heq : w s = w s') : ∀ t ∈ Icc s s', w t = w s := by
  intro t ht
  have a := hw.mono h₀ ht.1 (ht.2.trans h₁)
  have b := hw.mono (h₀.trans ht.1) ht.2 h₁
  rw [heq] at a ⊢
  exact Prod.ext (le_antisymm b.1 a.1) (le_antisymm b.2 a.2)

theorem Admissible.continuousOn {Ω : Set Coord} {t₀ t₁ : ℝ} {w : ℝ → Coord}
    (hw : Admissible Ω t₀ t₁ w) (ht : t₀ ≤ t₁) : ContinuousOn w (Icc t₀ t₁) := by
  have c₁ := hw.ac.first.continuousOn
  have c₂ := hw.ac.second.continuousOn
  rw [uIcc_of_le ht] at c₁ c₂
  exact c₁.prodMk c₂

/-! ## The chord -/

private theorem affine_hasDerivAt (c m s₁ d t : ℝ) :
    HasDerivAt (fun u => c + (u - s₁) / d * m) (m / d) t := by
  have := ((((hasDerivAt_id t).sub_const s₁).div_const d).mul_const m).const_add c
  refine this.congr_deriv ?_
  simp only [one_div]
  ring

/-- A minimizer is affine on `[s₁, s₂]` when the segment from `w(s₁)` to `w(s₂)` lies in `Ω`. -/
theorem Minimal.chord {Ω : Set Coord} {t₀ t₁ : ℝ} {w : ℝ → Coord} (hw : Minimal Ω t₀ t₁ w)
    {s₁ s₂ : ℝ} (h₀ : t₀ ≤ s₁) (hs : s₁ < s₂) (h₁ : s₂ ≤ t₁)
    (seg : ∀ θ ∈ Icc (0 : ℝ) 1, w s₁ + θ • (w s₂ - w s₁) ∈ Ω) :
    ∀ t ∈ Icc s₁ s₂, w t = w s₁ + ((t - s₁) / (s₂ - s₁)) • (w s₂ - w s₁) := by
  set d := s₂ - s₁ with hd
  have dpos : 0 < d := sub_pos.2 hs
  set Δ := w s₂ - w s₁ with hΔ
  set γ : ℝ → Coord := fun t => w s₁ + ((t - s₁) / d) • Δ with hγ
  have c₁ : (fun u => (γ u).1) = fun u => (w s₁).1 + (u - s₁) / d * Δ.1 := by
    funext u
    simp [γ, smul_eq_mul]
  have c₂ : (fun u => (γ u).2) = fun u => (w s₁).2 + (u - s₁) / d * Δ.2 := by
    funext u
    simp [γ, smul_eq_mul]
  have rγ (t : ℝ) : rate γ t = (Δ.1 / d, Δ.2 / d) := by
    simp only [rate]
    rw [c₁, c₂, (affine_hasDerivAt _ _ _ _ t).deriv, (affine_hasDerivAt _ _ _ _ t).deriv]
  obtain ⟨m₁, m₂⟩ := hw.1.mono h₀ hs.le h₁
  have Δ₁ : 0 ≤ Δ.1 := by simp only [hΔ, Prod.fst_sub]; linarith
  have Δ₂ : 0 ≤ Δ.2 := by simp only [hΔ, Prod.snd_sub]; linarith
  have adm : Admissible Ω s₁ s₂ γ := by
    refine ⟨⟨?_, ?_⟩, fun t ht => ?_, ae_of_all _ fun t => ?_, ?_, hs.le⟩
    · rw [c₁]
      exact (ContDiff.contDiffOn (by fun_prop)).absolutelyContinuousOnInterval
    · rw [c₂]
      exact (ContDiff.contDiffOn (by fun_prop)).absolutelyContinuousOnInterval
    · refine seg _ ⟨div_nonneg (by linarith [ht.1]) dpos.le, ?_⟩
      rw [div_le_one dpos]
      linarith [ht.2]
    · rw [rγ]
      exact ⟨div_nonneg Δ₁ dpos.le, div_nonneg Δ₂ dpos.le⟩
    · have : energy γ = fun _ => (Δ.1 / d) ^ 2 + (Δ.2 / d) ^ 2 := by
        funext t
        simp only [energy, rγ]
      rw [this]
      exact integrableOn_const measure_Ioc_lt_top.ne
  have e₂ : γ s₂ = w s₂ := by
    show w s₁ + ((s₂ - s₁) / d) • Δ = w s₂
    rw [← hd, div_self dpos.ne', one_smul, hΔ]
    abel
  have rep := hw.replace h₀ hs.le h₁ adm (by simp [γ]) e₂
  have Eγ : ∫ t in s₁..s₂, energy γ t = (Δ.1 ^ 2 + Δ.2 ^ 2) / d := by
    simp only [energy, rγ, intervalIntegral.integral_const, smul_eq_mul]
    rw [← hd]
    field_simp
  rw [Eγ] at rep
  -- Square integrability of the rates of `w` on `[s₁, s₂]`.
  have sub : uIcc s₁ s₂ ⊆ uIcc t₀ t₁ := by
    rw [uIcc_of_le hs.le, uIcc_of_le (h₀.trans (hs.le.trans h₁))]
    exact Icc_subset_Icc h₀ h₁
  have ie : IntervalIntegrable (energy w) volume s₁ s₂ :=
    (hw.1.intervalIntegrable (h₀.trans (hs.le.trans h₁))).mono_set sub
  have sq₁ : IntervalIntegrable (fun t => deriv (fun u => (w u).1) t ^ 2) volume s₁ s₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le] at ie ⊢
    refine ie.mono' ((measurable_deriv _).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [energy, rate]
    nlinarith [sq_nonneg (deriv (fun u => (w u).2) t)]
  have sq₂ : IntervalIntegrable (fun t => deriv (fun u => (w u).2) t ^ 2) volume s₁ s₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le] at ie ⊢
    refine ie.mono' ((measurable_deriv _).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [energy, rate]
    nlinarith [sq_nonneg (deriv (fun u => (w u).1) t)]
  have a₁ := hw.1.ac.first.mono sub
  have a₂ := hw.1.ac.second.mono sub
  have d₁ := integral_defect (Δ.1 / d) a₁ sq₁
  have d₂ := integral_defect (Δ.2 / d) a₂ sq₂
  have whole : ∫ t in s₁..s₂, energy w t = (∫ t in s₁..s₂, deriv (fun u => (w u).1) t ^ 2) +
      ∫ t in s₁..s₂, deriv (fun u => (w u).2) t ^ 2 := by
    simp only [energy, rate]
    exact intervalIntegral.integral_add sq₁ sq₂
  have n₁ : 0 ≤ ∫ t in s₁..s₂, (deriv (fun u => (w u).1) t - Δ.1 / d) ^ 2 :=
    intervalIntegral.integral_nonneg hs.le fun t _ => sq_nonneg _
  have n₂ : 0 ≤ ∫ t in s₁..s₂, (deriv (fun u => (w u).2) t - Δ.2 / d) ^ 2 :=
    intervalIntegral.integral_nonneg hs.le fun t _ => sq_nonneg _
  have dw₁ : (w s₂).1 - (w s₁).1 = Δ.1 := by simp [hΔ]
  have dw₂ : (w s₂).2 - (w s₁).2 = Δ.2 := by simp [hΔ]
  rw [dw₁] at d₁
  rw [dw₂] at d₂
  have z₁ : ∫ t in s₁..s₂, (deriv (fun u => (w u).1) t - Δ.1 / d) ^ 2 = 0 := by
    have : (Δ.1 / d) ^ 2 * d = Δ.1 ^ 2 / d := by field_simp
    have : 2 * (Δ.1 / d) * Δ.1 = 2 * (Δ.1 ^ 2 / d) := by ring
    have : (Δ.2 / d) ^ 2 * d = Δ.2 ^ 2 / d := by field_simp
    have : 2 * (Δ.2 / d) * Δ.2 = 2 * (Δ.2 ^ 2 / d) := by ring
    have : (Δ.1 ^ 2 + Δ.2 ^ 2) / d = Δ.1 ^ 2 / d + Δ.2 ^ 2 / d := add_div _ _ _
    nlinarith
  have z₂ : ∫ t in s₁..s₂, (deriv (fun u => (w u).2) t - Δ.2 / d) ^ 2 = 0 := by
    have : (Δ.1 / d) ^ 2 * d = Δ.1 ^ 2 / d := by field_simp
    have : 2 * (Δ.1 / d) * Δ.1 = 2 * (Δ.1 ^ 2 / d) := by ring
    have : (Δ.2 / d) ^ 2 * d = Δ.2 ^ 2 / d := by field_simp
    have : 2 * (Δ.2 / d) * Δ.2 = 2 * (Δ.2 ^ 2 / d) := by ring
    have : (Δ.1 ^ 2 + Δ.2 ^ 2) / d = Δ.1 ^ 2 / d + Δ.2 ^ 2 / d := add_div _ _ _
    nlinarith
  have ae (f : ℝ → ℝ) (c : ℝ) (hsq : IntervalIntegrable (fun t => (deriv f t - c) ^ 2) volume s₁ s₂)
      (hz : ∫ t in s₁..s₂, (deriv f t - c) ^ 2 = 0) :
      ∀ᵐ t ∂volume.restrict (Ioc s₁ s₂), deriv f t = c := by
    have := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hs.le
      (ae_of_all _ fun t => sq_nonneg _) hsq).1 hz
    filter_upwards [this] with t ht
    simp only [Pi.zero_apply] at ht
    nlinarith [sq_nonneg (deriv f t - c)]
  have l₁ := affine_of_ae_deriv hs.le a₁ (ae _ _ (defect_integrable _ a₁ sq₁) z₁)
  have l₂ := affine_of_ae_deriv hs.le a₂ (ae _ _ (defect_integrable _ a₂ sq₂) z₂)
  intro t ht
  refine Prod.ext ?_ ?_
  · rw [l₁ t ht]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring
  · rw [l₂ t ht]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring

/-- A minimizer mapping `[s₁, s₂]` into a convex subset of `Ω` is affine there. -/
theorem Minimal.affine_of_convex {Ω : Set Coord} {t₀ t₁ : ℝ} {w : ℝ → Coord}
    (hw : Minimal Ω t₀ t₁ w) {s₁ s₂ : ℝ} (h₀ : t₀ ≤ s₁) (hs : s₁ < s₂) (h₁ : s₂ ≤ t₁)
    {C : Set Coord} (hC : Convex ℝ C) (hCΩ : C ⊆ Ω) (maps : ∀ t ∈ Icc s₁ s₂, w t ∈ C) :
    ∀ t ∈ Icc s₁ s₂, w t = w s₁ + ((t - s₁) / (s₂ - s₁)) • (w s₂ - w s₁) := by
  refine hw.chord h₀ hs h₁ fun θ hθ => hCΩ ?_
  have e : w s₁ + θ • (w s₂ - w s₁) = (1 - θ) • w s₁ + θ • w s₂ := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [e]
  exact hC (maps s₁ ⟨le_rfl, hs.le⟩) (maps s₂ ⟨hs.le, le_rfl⟩) (by linarith [hθ.2]) hθ.1
    (by ring)

/-! ## Local straightness -/

/-- Near an interior time a path stays close on a window inside `(t₀, t₁)`. -/
theorem Admissible.near {Ω : Set Coord} {t₀ t₁ : ℝ} {w : ℝ → Coord} (hw : Admissible Ω t₀ t₁ w)
    {t : ℝ} (ht : t ∈ Ioo t₀ t₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, Icc (t - δ) (t + δ) ⊆ Ioo t₀ t₁ ∧ ∀ s ∈ Icc (t - δ) (t + δ), dist (w s) (w t) < ε := by
  have ca : ContinuousAt w t :=
    (hw.continuousOn (ht.1.trans ht.2).le).continuousAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 ca ε hε
  set δ := min (η / 2) (min (t - t₀) (t₁ - t) / 2) with hδ
  have p₁ : 0 < t - t₀ := by linarith [ht.1]
  have p₂ : 0 < t₁ - t := by linarith [ht.2]
  have δpos : 0 < δ := lt_min (by linarith) (by positivity)
  have δη : δ < η := (min_le_left _ _).trans_lt (by linarith)
  have δ₀ : δ < t - t₀ := (min_le_right _ _).trans_lt (by
    have := min_le_left (t - t₀) (t₁ - t); linarith)
  have δ₁ : δ < t₁ - t := (min_le_right _ _).trans_lt (by
    have := min_le_right (t - t₀) (t₁ - t); linarith)
  refine ⟨δ, δpos, fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩, fun s hs => hη' ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hs.1, hs.2]

private theorem locally_affine {f : ℝ → ℝ} {s₁ s₂ : ℝ} (hs : s₁ < s₂)
    (hc : ContinuousOn f (Icc s₁ s₂))
    (loc : ∀ t ∈ Ioo s₁ s₂, ∃ δ > 0, ∃ m c : ℝ, ∀ u ∈ Ioo (t - δ) (t + δ), f u = c + m * u) :
    ∀ t ∈ Icc s₁ s₂, f t = f s₁ + (t - s₁) / (s₂ - s₁) * (f s₂ - f s₁) := by
  -- `f` is differentiable on the open interval with locally constant derivative.
  have hd (t : ℝ) (ht : t ∈ Ioo s₁ s₂) : ∃ m, HasDerivAt f m t ∧ ∀ᶠ u in 𝓝 t, deriv f u = m := by
    obtain ⟨δ, hδ, m, c, h⟩ := loc t ht
    have ev : ∀ᶠ u in 𝓝 t, f u = c + m * u :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) h
    have lin (u : ℝ) : HasDerivAt (fun u => c + m * u) m u :=
      ((hasDerivAt_id u).const_mul m |>.const_add c).congr_deriv (mul_one m)
    refine ⟨m, (lin t).congr_of_eventuallyEq ev, ?_⟩
    filter_upwards [eventually_eventually_nhds.2 ev] with u hu
    exact ((lin u).congr_of_eventuallyEq hu).deriv
  have diff : DifferentiableOn ℝ f (Ioo s₁ s₂) := fun t ht =>
    (hd t ht).choose_spec.1.differentiableAt.differentiableWithinAt
  have ddiff : DifferentiableOn ℝ (deriv f) (Ioo s₁ s₂) := fun t ht => by
    obtain ⟨m, -, ev⟩ := hd t ht
    exact ((hasDerivAt_const t m).congr_of_eventuallyEq ev).differentiableAt.differentiableWithinAt
  have dzero : (Ioo s₁ s₂).EqOn (deriv (deriv f)) 0 := fun t ht => by
    obtain ⟨m, -, ev⟩ := hd t ht
    exact ((hasDerivAt_const t m).congr_of_eventuallyEq ev).deriv
  set mid := (s₁ + s₂) / 2
  have hmid : mid ∈ Ioo s₁ s₂ := ⟨by simp only [mid]; linarith, by simp only [mid]; linarith⟩
  have const (u : ℝ) (hu : u ∈ Ioo s₁ s₂) : deriv f u = deriv f mid :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo ddiff dzero hu hmid
  have slope (t : ℝ) (ht : t ∈ Ioc s₁ s₂) : f t - f s₁ = deriv f mid * (t - s₁) := by
    obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope f (deriv f) ht.1
      (hc.mono (Icc_subset_Icc le_rfl ht.2)) fun x hx =>
        (diff x ⟨hx.1, hx.2.trans_le ht.2⟩).differentiableAt
          (Ioo_mem_nhds hx.1 (hx.2.trans_le ht.2)) |>.hasDerivAt
    rw [const ξ ⟨hξ.1, hξ.2.trans_le ht.2⟩] at e
    have : t - s₁ ≠ 0 := (sub_pos.2 ht.1).ne'
    rw [e]
    field_simp
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · subst h
    simp
  · have e₁ := slope t ⟨h, ht.2⟩
    have e₂ := slope s₂ ⟨hs, le_rfl⟩
    have : s₂ - s₁ ≠ 0 := (sub_pos.2 hs).ne'
    rw [e₂]
    field_simp
    linarith

/-- A minimizer is affine on every interval of times spent in the interior of `Ω`. -/
theorem Minimal.affine_of_interior {Ω : Set Coord} {t₀ t₁ : ℝ} {w : ℝ → Coord}
    (hw : Minimal Ω t₀ t₁ w) {s₁ s₂ : ℝ} (h₀ : t₀ ≤ s₁) (hs : s₁ < s₂) (h₁ : s₂ ≤ t₁)
    (free : ∀ t ∈ Ioo s₁ s₂, ∃ ε > 0, Metric.ball (w t) ε ⊆ Ω) :
    ∀ t ∈ Icc s₁ s₂, w t = w s₁ + ((t - s₁) / (s₂ - s₁)) • (w s₂ - w s₁) := by
  have window (t : ℝ) (ht : t ∈ Ioo s₁ s₂) : ∃ δ > 0, Icc (t - δ) (t + δ) ⊆ Ioo t₀ t₁ ∧
      ∀ u ∈ Icc (t - δ) (t + δ), w u = w (t - δ) +
        ((u - (t - δ)) / ((t + δ) - (t - δ))) • (w (t + δ) - w (t - δ)) := by
    obtain ⟨ε, hε, hball⟩ := free t ht
    have ht' : t ∈ Ioo t₀ t₁ := ⟨h₀.trans_lt ht.1, ht.2.trans_le h₁⟩
    obtain ⟨δ, hδ, sub, close⟩ := hw.1.near ht' hε
    refine ⟨δ, hδ, sub, hw.affine_of_convex (sub ⟨by linarith, by linarith⟩).1.le
      (by linarith) (sub ⟨by linarith, by linarith⟩).2.le (convex_ball _ _) hball
      fun u hu => Metric.mem_ball.2 (close u hu)⟩
  have hc := (hw.1.continuousOn (h₀.trans (hs.le.trans h₁))).mono (Icc_subset_Icc h₀ h₁)
  have l₁ := locally_affine hs (continuous_fst.comp_continuousOn hc) fun t ht => by
    obtain ⟨δ, hδ, -, h⟩ := window t ht
    refine ⟨δ, hδ, (w (t + δ) - w (t - δ)).1 / (2 * δ),
      (w (t - δ)).1 - (t - δ) * ((w (t + δ) - w (t - δ)).1 / (2 * δ)), fun u hu => ?_⟩
    have e := congrArg Prod.fst (h u ⟨hu.1.le, hu.2.le⟩)
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Function.comp] at e ⊢
    rw [show t + δ - (t - δ) = 2 * δ by ring] at e
    have hδ' : δ ≠ 0 := hδ.ne'
    rw [e]
    field_simp
    ring
  have l₂ := locally_affine hs (continuous_snd.comp_continuousOn hc) fun t ht => by
    obtain ⟨δ, hδ, -, h⟩ := window t ht
    refine ⟨δ, hδ, (w (t + δ) - w (t - δ)).2 / (2 * δ),
      (w (t - δ)).2 - (t - δ) * ((w (t + δ) - w (t - δ)).2 / (2 * δ)), fun u hu => ?_⟩
    have e := congrArg Prod.snd (h u ⟨hu.1.le, hu.2.le⟩)
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Function.comp] at e ⊢
    rw [show t + δ - (t - δ) = 2 * δ by ring] at e
    have hδ' : δ ≠ 0 := hδ.ne'
    rw [e]
    field_simp
    ring
  intro t ht
  refine Prod.ext ?_ ?_
  · have := l₁ t ht
    simp only [Function.comp] at this
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub]
    rw [this]
  · have := l₂ t ht
    simp only [Function.comp] at this
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub]
    rw [this]

/-- Near a visit at an interior time to a point `p` of `Ω` where `Ω` is locally convex and through
which no forward line passes inside `Ω`, a minimizer is stopped at `p`. -/
private theorem Minimal.stopped {Ω : Set Coord} {t₀ t₁ : ℝ} {w : ℝ → Coord}
    (hw : Minimal Ω t₀ t₁ w) {σ : ℝ} (hσ : σ ∈ Ioo t₀ t₁) {C : Set Coord} (hC : Convex ℝ C)
    (hCΩ : C ⊆ Ω) {ε : ℝ} (hε : 0 < ε) (near : ∀ q ∈ Ω, dist q (w σ) < ε → q ∈ C)
    (noLine : ∀ V : Coord, 0 ≤ V.1 → 0 ≤ V.2 → V ≠ 0 → ∀ δ : ℝ, 0 < δ →
      ∃ s ∈ Ioo (-δ) δ, w σ + s • V ∉ Ω) :
    ∃ δ > 0, Icc (σ - δ) (σ + δ) ⊆ Ioo t₀ t₁ ∧ ∀ s ∈ Icc (σ - δ) (σ + δ), w s = w σ := by
  obtain ⟨δ, hδ, sub, close⟩ := hw.1.near hσ hε
  have inΩ (s : ℝ) (hs : s ∈ Icc (σ - δ) (σ + δ)) : w s ∈ Ω :=
    hw.1.mem s (Ioo_subset_Icc_self (sub hs))
  have aff := hw.affine_of_convex (sub ⟨le_rfl, by linarith⟩).1.le (by linarith)
    (sub ⟨by linarith, le_rfl⟩).2.le hC hCΩ fun s hs => near _ (inΩ s hs) (close s hs)
  set V : Coord := (1 / (2 * δ)) • (w (σ + δ) - w (σ - δ))
  have line (s : ℝ) (hs : s ∈ Icc (σ - δ) (σ + δ)) : w s = w σ + (s - σ) • V := by
    have a1 := aff s hs
    have a2 := aff σ ⟨by linarith, by linarith⟩
    have hδ' : δ ≠ 0 := hδ.ne'
    refine Prod.ext ?_ ?_
    · have b1 := congrArg Prod.fst a1
      have b2 := congrArg Prod.fst a2
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, V] at b1 b2 ⊢
      rw [b1, b2, show σ + δ - (σ - δ) = 2 * δ by ring]
      field_simp
      ring
    · have b1 := congrArg Prod.snd a1
      have b2 := congrArg Prod.snd a2
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, V] at b1 b2 ⊢
      rw [b1, b2, show σ + δ - (σ - δ) = 2 * δ by ring]
      field_simp
      ring
  obtain ⟨m₁, m₂⟩ := hw.1.mono (sub ⟨le_rfl, by linarith⟩).1.le (by linarith)
    (sub ⟨by linarith, le_rfl⟩).2.le
  have V₁ : 0 ≤ V.1 := by
    simp only [V, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    exact mul_nonneg (by positivity) (by linarith)
  have V₂ : 0 ≤ V.2 := by
    simp only [V, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    exact mul_nonneg (by positivity) (by linarith)
  by_cases hV : V = 0
  · refine ⟨δ, hδ, sub, fun s hs => ?_⟩
    rw [line s hs, hV, smul_zero, add_zero]
  · obtain ⟨s, hs, hout⟩ := noLine V V₁ V₂ hV δ hδ
    have hmem : σ + s ∈ Icc (σ - δ) (σ + δ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have := inΩ (σ + s) hmem
    rw [line (σ + s) hmem, show σ + s - σ = s by ring] at this
    exact absurd this hout

/-- A minimizer that visits, at an interior time, a point `p` of `Ω` near which `Ω` is convex and
through which no forward line passes inside `Ω`, is at `p` at both ends of the slab. -/
theorem Minimal.pinned {Ω : Set Coord} {t₀ t₁ : ℝ} {w : ℝ → Coord} (hw : Minimal Ω t₀ t₁ w)
    {t : ℝ} (ht : t ∈ Ioo t₀ t₁) {p : Coord} (hp : w t = p) {C : Set Coord} (hC : Convex ℝ C)
    (hCΩ : C ⊆ Ω) {ε : ℝ} (hε : 0 < ε) (near : ∀ q ∈ Ω, dist q p < ε → q ∈ C)
    (noLine : ∀ V : Coord, 0 ≤ V.1 → 0 ≤ V.2 → V ≠ 0 → ∀ δ : ℝ, 0 < δ →
      ∃ s ∈ Ioo (-δ) δ, p + s • V ∉ Ω) :
    w t₀ = p ∧ w t₁ = p := by
  have hle : t₀ ≤ t₁ := (ht.1.trans ht.2).le
  set S := Icc t₀ t₁ ∩ w ⁻¹' {p}
  have closed : IsClosed S :=
    (hw.1.continuousOn hle).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have tS : t ∈ S := ⟨Ioo_subset_Icc_self ht, hp⟩
  have above : BddAbove S := ⟨t₁, fun s hs => hs.1.2⟩
  have below : BddBelow S := ⟨t₀, fun s hs => hs.1.1⟩
  have stop (σ : ℝ) (hσ : σ ∈ Ioo t₀ t₁) (hwσ : w σ = p) :
      ∃ δ > 0, Icc (σ - δ) (σ + δ) ⊆ Ioo t₀ t₁ ∧ ∀ s ∈ Icc (σ - δ) (σ + δ), w s = w σ :=
    hw.stopped hσ hC hCΩ hε (by rw [hwσ]; exact near) (by rw [hwσ]; exact noLine)
  constructor
  · have mem := closed.csInf_mem ⟨t, tS⟩ below
    have le_t := csInf_le below tS
    rcases mem.1.1.eq_or_lt with h | h
    · rw [h]
      exact mem.2
    · obtain ⟨δ, hδ, sub, hconst⟩ := stop (sInf S) ⟨h, le_t.trans_lt ht.2⟩ mem.2
      have inS : sInf S - δ ∈ S := ⟨Ioo_subset_Icc_self (sub ⟨le_rfl, by linarith⟩),
        by rw [Set.mem_preimage, hconst _ ⟨le_rfl, by linarith⟩]; exact mem.2⟩
      linarith [csInf_le below inS]
  · have mem := closed.csSup_mem ⟨t, tS⟩ above
    have t_le := le_csSup above tS
    rcases mem.1.2.eq_or_lt with h | h
    · rw [← h]
      exact mem.2
    · obtain ⟨δ, hδ, sub, hconst⟩ := stop (sSup S) ⟨ht.1.trans_le t_le, h⟩ mem.2
      have inS : sSup S + δ ∈ S := ⟨Ioo_subset_Icc_self (sub ⟨by linarith, le_rfl⟩),
        by rw [Set.mem_preimage, hconst _ ⟨by linarith, le_rfl⟩]; exact mem.2⟩
      linarith [le_csSup above inS]

end

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.Minimal.replace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minimal.replace

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.TwoSlab.minimal'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TwoSlab.minimal

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.Minimal.chord'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minimal.chord

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.Minimal.affine_of_convex'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minimal.affine_of_convex

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.Minimal.pinned'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minimal.pinned

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable
