import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-! # Comparison by continuation in the moving endpoint

`z d` is a route to the moving end `d ∈ (a, b]` minus the arc, on `[a, d]`, with slope `z' d`; it
vanishes at both ends. The family is continuous in `C¹`: `z d` and `z' d`, read at
`s = a + t (d - a)`, are jointly continuous on `(a, b] × [0, 1]`. A member is good when it is
negative inside and transverse at both ends: `z' d a < 0 < z' d d`.

The tangency rule is the analysis input: where `z d` and its slope both vanish, `z d` is positive
on a punctured neighbourhood in `[a, d]`. It holds at a tangency near which `F` is `C²` and the
route is twice differentiable and satisfies the Euler equation, with `F_ww > 0` and `R_g > 0`:
the chain rule expands the equation and gives `z'' = R_g / F_ww > 0`.

* `good_open`: the transverse ends persist by continuity of slopes, and a compact margin inside
  persists by continuity of values (tube lemma).
* `good_closed`: a limit of good members is nonpositive inside with signed end slopes; a zero
  inside is a local maximum, hence a tangency, and so is a flat end; the rule forbids both.
* `comparison`: one good member and connectedness of `(a, b]` make every member good.
* `comparison_neg`: the mirrored statement for the other sign.
-/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison

open Set Filter Topology

/-- Route minus arc between the fixed left end `a` and a moving right end `d ∈ (a, b]`. -/
structure Family (a b : ℝ) where
  /-- `z d s`: the route to `d` minus the arc, at progress `s ∈ [a, d]`. -/
  z : ℝ → ℝ → ℝ
  /-- The slope of `z d` at `s`. -/
  z' : ℝ → ℝ → ℝ
  hasDeriv : ∀ d ∈ Ioc a b, ∀ s ∈ Icc a d, HasDerivWithinAt (z d) (z' d s) (Icc a d) s
  left : ∀ d ∈ Ioc a b, z d a = 0
  right : ∀ d ∈ Ioc a b, z d d = 0
  /-- Values are jointly continuous in the endpoint and the rescaled progress `t ∈ [0, 1]`. -/
  cont : ContinuousOn (fun p : ℝ × ℝ => z p.1 (a + p.2 * (p.1 - a))) (Ioc a b ×ˢ Icc 0 1)
  /-- So are slopes. -/
  cont' : ContinuousOn (fun p : ℝ × ℝ => z' p.1 (a + p.2 * (p.1 - a))) (Ioc a b ×ˢ Icc 0 1)

/-- A sign of a function continuous within `S` at `x` persists on a box around `x` in `S`. -/
theorem neg_near {S : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hc : ContinuousWithinAt φ S x) (hx : φ x < 0) :
    ∃ ε > 0, ∀ e t, (e, t) ∈ S → |e - x.1| < ε → |t - x.2| < ε → φ (e, t) < 0 := by
  obtain ⟨ε, hε, h⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hc.tendsto.eventually_lt_const hx))
  refine ⟨ε, hε, fun e t hS he ht => h ?_ hS⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨he, ht⟩

theorem pos_near {S : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hc : ContinuousWithinAt φ S x) (hx : 0 < φ x) :
    ∃ ε > 0, ∀ e t, (e, t) ∈ S → |e - x.1| < ε → |t - x.2| < ε → 0 < φ (e, t) := by
  obtain ⟨ε, hε, h⟩ := neg_near hc.neg (by simpa using hx)
  exact ⟨ε, hε, fun e t hS he ht => by simpa using h e t hS he ht⟩

/-- `s = a + t (e - a)` at `t = (s - a) / (e - a)`. -/
theorem rescale_eq {a e s : ℝ} (h : a < e) : a + (s - a) / (e - a) * (e - a) = s := by
  rw [div_mul_cancel₀ _ (sub_ne_zero.2 h.ne')]
  ring

theorem rescale_mem {a e t : ℝ} (h : a < e) (ht : t ∈ Ioo (0 : ℝ) 1) :
    a + t * (e - a) ∈ Ioo a e := by
  have := sub_pos.2 h
  constructor <;> nlinarith [ht.1, ht.2]

theorem rescale_unit {a e s : ℝ} (h : a < e) (hs : s ∈ Ioo a e) :
    (s - a) / (e - a) ∈ Ioo (0 : ℝ) 1 := by
  have he := sub_pos.2 h
  constructor
  · exact div_pos (by linarith [hs.1]) he
  · rw [div_lt_one he]; linarith [hs.2]

namespace Family

variable {a b : ℝ} (F : Family a b)

/-- Negative inside, transverse at both ends. -/
def Good (d : ℝ) : Prop :=
  (∀ s ∈ Ioo a d, F.z d s < 0) ∧ F.z' d a < 0 ∧ 0 < F.z' d d

theorem continuousOn {d : ℝ} (hd : d ∈ Ioc a b) : ContinuousOn (F.z d) (Icc a d) :=
  fun s hs => (F.hasDeriv d hd s hs).continuousWithinAt

theorem strictAntiOn {d l r : ℝ} (hd : d ∈ Ioc a b) (hl : a ≤ l) (hr : r ≤ d)
    (h : ∀ x ∈ Ioo l r, F.z' d x < 0) : StrictAntiOn (F.z d) (Icc l r) := by
  have sub : Icc l r ⊆ Icc a d := Icc_subset_Icc hl hr
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := F.z' d) (convex_Icc l r)
    ((F.continuousOn hd).mono sub)
    (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Icc] at hx ⊢
    exact (F.hasDeriv d hd x (sub (Ioo_subset_Icc_self hx))).mono
      (Ioo_subset_Icc_self.trans sub)
  · rw [interior_Icc] at hx
    exact h x hx

theorem strictMonoOn {d l r : ℝ} (hd : d ∈ Ioc a b) (hl : a ≤ l) (hr : r ≤ d)
    (h : ∀ x ∈ Ioo l r, 0 < F.z' d x) : StrictMonoOn (F.z d) (Icc l r) := by
  have sub : Icc l r ⊆ Icc a d := Icc_subset_Icc hl hr
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := F.z' d) (convex_Icc l r)
    ((F.continuousOn hd).mono sub)
    (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Icc] at hx ⊢
    exact (F.hasDeriv d hd x (sub (Ioo_subset_Icc_self hx))).mono
      (Ioo_subset_Icc_self.trans sub)
  · rw [interior_Icc] at hx
    exact h x hx

/-- Openness: the members near a good member are good. -/
theorem good_open {d : ℝ} (hd : d ∈ Ioc a b)
    (hg : (∀ s ∈ Ioo a d, F.z d s < 0) ∧ F.z' d a < 0 ∧ 0 < F.z' d d) :
    ∃ ε > 0, ∀ e ∈ Ioc a b, |e - d| < ε →
      (∀ s ∈ Ioo a e, F.z e s < 0) ∧ F.z' e a < 0 ∧ 0 < F.z' e e := by
  obtain ⟨hin, hl, hr⟩ := hg
  have had : a < d := hd.1
  -- Slopes keep their signs near both ends.
  have hW0 : F.z' (d, (0 : ℝ)).1 (a + (d, (0 : ℝ)).2 * ((d, (0 : ℝ)).1 - a)) < 0 := by
    simpa using hl
  have hW1 : 0 < F.z' (d, (1 : ℝ)).1 (a + (d, (1 : ℝ)).2 * ((d, (1 : ℝ)).1 - a)) := by
    simpa using hr
  obtain ⟨δ₁, hδ₁, h₁⟩ := neg_near (F.cont' (d, 0) ⟨hd, by simp⟩) hW0
  obtain ⟨δ₂, hδ₂, h₂⟩ := pos_near (F.cont' (d, 1) ⟨hd, by simp⟩) hW1
  -- A compact margin inside.
  set τ := min (min δ₁ δ₂) (1 / 2) / 2 with hτ
  have hm : 0 < min (min δ₁ δ₂) (1 / 2) := lt_min (lt_min hδ₁ hδ₂) (by norm_num)
  have hτ0 : 0 < τ := by positivity
  have hτδ₁ : τ < δ₁ :=
    lt_of_lt_of_le (half_lt_self hm) ((min_le_left _ _).trans (min_le_left _ _))
  have hτδ₂ : τ < δ₂ :=
    lt_of_lt_of_le (half_lt_self hm) ((min_le_left _ _).trans (min_le_right _ _))
  have hτ1 : τ ≤ 1 / 4 := by
    have := min_le_right (min δ₁ δ₂) (1 / 2 : ℝ)
    rw [hτ]; linarith
  have hK : ∀ᶠ e in 𝓝 d, ∀ t ∈ Icc τ (1 - τ), e ∈ Ioc a b → F.z e (a + t * (e - a)) < 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hneg : F.z (d, t).1 (a + (d, t).2 * ((d, t).1 - a)) < 0 := hin _ (rescale_mem had ht01)
    have h1 := eventually_nhdsWithin_iff.1
      ((F.cont (d, t) ⟨hd, Ioo_subset_Icc_self ht01⟩).tendsto.eventually_lt_const hneg)
    have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (d, t), p.2 ∈ Icc (0 : ℝ) 1 :=
      (continuous_snd.tendsto (d, t)).eventually (Icc_mem_nhds ht01.1 ht01.2)
    filter_upwards [h1, h2] with p hp1 hp2 hpe
    exact hp1 ⟨hpe, hp2⟩
  obtain ⟨δ₃, hδ₃, h₃⟩ := Metric.eventually_nhds_iff.1 hK
  refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃, fun e he hed => ?_⟩
  have hed₁ : |e - d| < δ₁ := lt_of_lt_of_le hed ((min_le_left _ _).trans (min_le_left _ _))
  have hed₂ : |e - d| < δ₂ := lt_of_lt_of_le hed ((min_le_left _ _).trans (min_le_right _ _))
  have hed₃ : dist e d < δ₃ := by rw [Real.dist_eq]; exact lt_of_lt_of_le hed (min_le_right _ _)
  have hae : a < e := he.1
  have hea := sub_pos.2 hae
  -- Slope signs on the two end strips of width `τ`.
  have hs₁ : ∀ x ∈ Ioo a (a + τ * (e - a)), F.z' e x < 0 := by
    intro x hx
    have ht := h₁ e ((x - a) / (e - a)) ⟨he, ?_⟩ hed₁ ?_
    · simpa [rescale_eq hae] using ht
    · constructor
      · exact div_nonneg (by linarith [hx.1]) hea.le
      · rw [div_le_one hea]; nlinarith [hx.2]
    · have : (x - a) / (e - a) < τ := by rw [div_lt_iff₀ hea]; linarith [hx.2]
      rw [abs_lt]; constructor
      · have := div_nonneg (by linarith [hx.1] : (0 : ℝ) ≤ x - a) hea.le
        simp only [sub_zero]; linarith
      · simp only [sub_zero]; linarith
  have hs₂ : ∀ x ∈ Ioo (a + (1 - τ) * (e - a)) e, 0 < F.z' e x := by
    intro x hx
    have ht := h₂ e ((x - a) / (e - a)) ⟨he, ?_⟩ hed₂ ?_
    · simpa [rescale_eq hae] using ht
    · constructor
      · exact div_nonneg (by nlinarith [hx.1]) hea.le
      · rw [div_le_one hea]; linarith [hx.2]
    · have hlt : (x - a) / (e - a) < 1 := by rw [div_lt_one hea]; linarith [hx.2]
      have hgt : 1 - τ < (x - a) / (e - a) := by rw [lt_div_iff₀ hea]; linarith [hx.1]
      rw [abs_lt]; constructor <;> linarith
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · set t := (s - a) / (e - a) with ht
    have hst : a + t * (e - a) = s := rescale_eq hae
    have ht01 := rescale_unit hae hs
    by_cases hlo : t < τ
    · have hsm : s ≤ a + τ * (e - a) := by
        rw [← hst]; nlinarith
      have hanti := F.strictAntiOn he le_rfl (by nlinarith) hs₁
      have := hanti (left_mem_Icc.2 (by nlinarith)) ⟨hs.1.le, hsm⟩ hs.1
      rwa [F.left e he] at this
    by_cases hhi : 1 - τ < t
    · have hsm : a + (1 - τ) * (e - a) ≤ s := by
        rw [← hst]; nlinarith
      have hmono := F.strictMonoOn he (by nlinarith) le_rfl hs₂
      have := hmono ⟨hsm, hs.2.le⟩ (right_mem_Icc.2 (by nlinarith)) hs.2
      rwa [F.right e he] at this
    · have := h₃ hed₃ t ⟨not_lt.1 hlo, not_lt.1 hhi⟩ he
      rwa [hst] at this
  · have := h₁ e 0 ⟨he, by simp⟩ hed₁ (by simpa using hδ₁)
    simpa using this
  · have := h₂ e 1 ⟨he, by simp⟩ hed₂ (by simpa using hδ₂)
    simpa using this

/-- Closedness: a member that is a limit of good members is good, under the tangency rule. -/
theorem good_closed
    (tangency : ∀ d ∈ Ioc a b, ∀ s ∈ Icc a d, F.z d s = 0 → F.z' d s = 0 →
      ∃ ε > 0, ∀ u ∈ Icc a d, u ≠ s → |u - s| < ε → 0 < F.z d u)
    {d : ℝ} (hd : d ∈ Ioc a b)
    (h : ∀ ε > 0, ∃ e ∈ Ioc a b, |e - d| < ε ∧
      ((∀ s ∈ Ioo a e, F.z e s < 0) ∧ F.z' e a < 0 ∧ 0 < F.z' e e)) :
    (∀ s ∈ Ioo a d, F.z d s < 0) ∧ F.z' d a < 0 ∧ 0 < F.z' d d := by
  have had : a < d := hd.1
  -- The limit is nonpositive.
  have hle : ∀ s ∈ Icc a d, F.z d s ≤ 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h1 | h1
    · rw [← h1, F.left d hd]
    rcases eq_or_lt_of_le hs.2 with h2 | h2
    · rw [h2, F.right d hd]
    by_contra hpos
    replace hpos := not_le.1 hpos
    set t := (s - a) / (d - a)
    have ht := rescale_unit had ⟨h1, h2⟩
    have hpos' : 0 < F.z (d, t).1 (a + (d, t).2 * ((d, t).1 - a)) := by
      simpa [t, rescale_eq had] using hpos
    obtain ⟨δ, hδ, hn⟩ := pos_near (F.cont (d, t) ⟨hd, Ioo_subset_Icc_self ht⟩) hpos'
    obtain ⟨e, he, hed, hg⟩ := h δ hδ
    have h3 := hn e t ⟨he, Ioo_subset_Icc_self ht⟩ hed (by simpa using hδ)
    have h4 := hg.1 _ (rescale_mem he.1 ht)
    simp only at h3
    linarith
  have hl0 : F.z' d a ≤ 0 := by
    by_contra hpos
    replace hpos := not_le.1 hpos
    have hp : 0 < F.z' (d, (0 : ℝ)).1 (a + (d, (0 : ℝ)).2 * ((d, (0 : ℝ)).1 - a)) := by
      simpa using hpos
    obtain ⟨δ, hδ, hn⟩ := pos_near (F.cont' (d, 0) ⟨hd, by simp⟩) hp
    obtain ⟨e, he, hed, hg⟩ := h δ hδ
    have h3 := hn e 0 ⟨he, by simp⟩ hed (by simpa using hδ)
    simp only [zero_mul, add_zero] at h3
    linarith [hg.2.1]
  have hr0 : 0 ≤ F.z' d d := by
    by_contra hneg
    replace hneg := not_le.1 hneg
    have hp : F.z' (d, (1 : ℝ)).1 (a + (d, (1 : ℝ)).2 * ((d, (1 : ℝ)).1 - a)) < 0 := by
      simpa using hneg
    obtain ⟨δ, hδ, hn⟩ := neg_near (F.cont' (d, 1) ⟨hd, by simp⟩) hp
    obtain ⟨e, he, hed, hg⟩ := h δ hδ
    have h3 := hn e 1 ⟨he, by simp⟩ hed (by simpa using hδ)
    simp only [one_mul, add_sub_cancel] at h3
    linarith [hg.2.2]
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · refine lt_of_le_of_ne (hle s (Ioo_subset_Icc_self hs)) fun h0 => ?_
    have hmax : IsLocalMax (F.z d) s := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
      rw [h0]
      exact hle u hu
    have hder : HasDerivAt (F.z d) (F.z' d s) s :=
      (F.hasDeriv d hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    obtain ⟨ε, hε, hp⟩ := tangency d hd s (Ioo_subset_Icc_self hs) h0
      (hmax.hasDerivAt_eq_zero hder)
    have hm : 0 < min ε (d - s) := lt_min hε (by linarith [hs.2])
    have hu1 : s + min ε (d - s) / 2 ≤ d := by linarith [min_le_right ε (d - s)]
    have hu2 : |s + min ε (d - s) / 2 - s| < ε := by
      rw [add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith [min_le_left ε (d - s)]
    have hmem : s + min ε (d - s) / 2 ∈ Icc a d := ⟨by linarith [hs.1], hu1⟩
    have := hp _ hmem (by linarith) hu2
    linarith [hle _ hmem]
  · refine lt_of_le_of_ne hl0 fun h0 => ?_
    obtain ⟨ε, hε, hp⟩ := tangency d hd a (left_mem_Icc.2 had.le) (F.left d hd) h0
    have hm : 0 < min ε (d - a) := lt_min hε (by linarith)
    have hu2 : |a + min ε (d - a) / 2 - a| < ε := by
      rw [add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith [min_le_left ε (d - a)]
    have hmem : a + min ε (d - a) / 2 ∈ Icc a d :=
      ⟨by linarith, by linarith [min_le_right ε (d - a)]⟩
    have := hp _ hmem (by linarith) hu2
    linarith [hle _ hmem]
  · refine lt_of_le_of_ne hr0 fun h0 => ?_
    obtain ⟨ε, hε, hp⟩ := tangency d hd d (right_mem_Icc.2 had.le) (F.right d hd) h0.symm
    have hm : 0 < min ε (d - a) := lt_min hε (by linarith)
    have hu2 : |d - min ε (d - a) / 2 - d| < ε := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
      linarith [min_le_left ε (d - a)]
    have hmem : d - min ε (d - a) / 2 ∈ Icc a d :=
      ⟨by linarith [min_le_right ε (d - a)], by linarith⟩
    have := hp _ hmem (by linarith) hu2
    linarith [hle _ hmem]

/-- The signed comparison theorem as a continuation principle: under the tangency rule, one good
member makes every member good. -/
theorem comparison
    (tangency : ∀ d ∈ Ioc a b, ∀ s ∈ Icc a d, F.z d s = 0 → F.z' d s = 0 →
      ∃ ε > 0, ∀ u ∈ Icc a d, u ≠ s → |u - s| < ε → 0 < F.z d u)
    (start : ∃ d ∈ Ioc a b, (∀ s ∈ Ioo a d, F.z d s < 0) ∧ F.z' d a < 0 ∧ 0 < F.z' d d) :
    ∀ d ∈ Ioc a b, (∀ s ∈ Ioo a d, F.z d s < 0) ∧ F.z' d a < 0 ∧ 0 < F.z' d d := by
  intro d hd
  let T : Set (Ioc a b) := {x | F.Good x.1}
  have hopen : IsOpen T := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨ε, hε, h⟩ := F.good_open x.2 hx
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hy
    exact h y.1 y.2 hy
  have hclosed : IsClosed T := by
    refine isClosed_of_closure_subset fun x hx => ?_
    rw [Metric.mem_closure_iff] at hx
    refine F.good_closed tangency x.2 fun ε hε => ?_
    obtain ⟨y, hy, hxy⟩ := hx ε hε
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] at hxy
    exact ⟨y.1, y.2, hxy, hy⟩
  haveI : PreconnectedSpace (Ioc a b) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioc
  rcases isClopen_iff.1 ⟨hclosed, hopen⟩ with h | h
  · obtain ⟨d₀, hd₀, hg₀⟩ := start
    have : (⟨d₀, hd₀⟩ : Ioc a b) ∈ T := hg₀
    rw [h] at this
    exact absurd this (Set.notMem_empty _)
  · have : (⟨d, hd⟩ : Ioc a b) ∈ T := by rw [h]; trivial
    exact this

/-- The family with the opposite sign. -/
def neg : Family a b where
  z d s := -F.z d s
  z' d s := -F.z' d s
  hasDeriv d hd s hs := (F.hasDeriv d hd s hs).neg
  left d hd := by simp [F.left d hd]
  right d hd := by simp [F.right d hd]
  cont := F.cont.neg
  cont' := F.cont'.neg

/-- The mirrored comparison: with negativity at tangencies, one member positive inside with
`z' d a > 0 > z' d d` makes every member so. -/
theorem comparison_neg
    (tangency : ∀ d ∈ Ioc a b, ∀ s ∈ Icc a d, F.z d s = 0 → F.z' d s = 0 →
      ∃ ε > 0, ∀ u ∈ Icc a d, u ≠ s → |u - s| < ε → F.z d u < 0)
    (start : ∃ d ∈ Ioc a b, (∀ s ∈ Ioo a d, 0 < F.z d s) ∧ 0 < F.z' d a ∧ F.z' d d < 0) :
    ∀ d ∈ Ioc a b, (∀ s ∈ Ioo a d, 0 < F.z d s) ∧ 0 < F.z' d a ∧ F.z' d d < 0 := by
  have h := F.neg.comparison (fun d hd s hs h0 h0' => by
      obtain ⟨ε, hε, hp⟩ := tangency d hd s hs (neg_eq_zero.1 h0) (neg_eq_zero.1 h0')
      exact ⟨ε, hε, fun u hu hus hlt => neg_pos.2 (hp u hu hus hlt)⟩)
    (by
      obtain ⟨d, hd, hin, hl, hr⟩ := start
      exact ⟨d, hd, fun s hs => neg_neg_of_pos (hin s hs), neg_neg_of_pos hl, neg_pos.2 hr⟩)
  intro d hd
  obtain ⟨hin, hl, hr⟩ := h d hd
  exact ⟨fun s hs => neg_neg_iff_pos.1 (hin s hs), neg_neg_iff_pos.1 hl, neg_pos.1 hr⟩

end Family

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison
