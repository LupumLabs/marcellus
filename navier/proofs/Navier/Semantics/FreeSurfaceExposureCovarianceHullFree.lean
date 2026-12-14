import Navier.Semantics.FreeSurfaceExposureCovarianceHull

/-! Ladder D without a retained bound. D1: extrema of `a² - (a + b)²` on a rectangle. D2:
`freeLower` and `freeUpper`, the minimum and maximum of `ΔV` over the relaxation `Closed`
(the box and `t ≥ 0`, Cauchy-Schwarz dropped), with `B' = B ∩ [-√d₁, √d₁]` and the
candidates `± √d₀`. Under `Nondegenerate` they are the infimum and supremum of the image of
`K` (`free_hull`); on the zero stratum they are not. Emptiness of `K` by a root-free test.
`freeHullDecision` uses `[0, 0]` on the zero stratum; at `eps ≥ 0` it rejects exactly the
witnesses no source fits and accepts exactly when every fitting source is within `eps`;
Violation is sound and misses only an unattained end at `± eps`. -/

namespace Navier.Semantics.FreeSurfaceExposureCovarianceHull

open Set FreeSurfaceExposureCovariance

set_option autoImplicit false

noncomputable section

/-! ### D1: `g(a, b) = a² - (a + b)²` on a rectangle -/

def g (a b : ℝ) : ℝ := a ^ 2 - (a + b) ^ 2

def clampTo (l u x : ℝ) : ℝ := max l (min x u)

theorem g_eq (a b : ℝ) : g a b = -2 * a * b - b ^ 2 := by unfold g; ring

theorem clampTo_mem {l u : ℝ} (hlu : l ≤ u) (x : ℝ) : clampTo l u x ∈ Icc l u :=
  ⟨le_max_left _ _, max_le hlu (min_le_right _ _)⟩

theorem clampTo_cases (l u x : ℝ) : clampTo l u x = l ∨ clampTo l u x = x ∨ clampTo l u x = u := by
  unfold clampTo
  rcases le_total x u with h | h
  · rw [min_eq_left h]
    rcases le_total l x with h' | h'
    · exact Or.inr (Or.inl (max_eq_right h'))
    · exact Or.inl (max_eq_left h')
  · rw [min_eq_right h]
    rcases le_total l u with h' | h'
    · exact Or.inr (Or.inr (max_eq_right h'))
    · exact Or.inl (max_eq_left h')

/-- For fixed `a`, `b ↦ g a b` peaks at the clamp of `-a`. -/
theorem g_le_clamp {l u a b : ℝ} (hlu : l ≤ u) (hb : b ∈ Icc l u) :
    g a b ≤ g a (clampTo l u (-a)) := by
  unfold g clampTo
  rcases le_total (-a) u with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total l (-a) with h2 | h2
    · rw [max_eq_right h2]; nlinarith [sq_nonneg (a + b)]
    · rw [max_eq_left h2]; nlinarith [hb.1]
  · rw [min_eq_right h1, max_eq_right hlu]; nlinarith [hb.2]

/-- An affine function of `a` on `[a₀, a₁]` is below its larger end. -/
theorem affine_le_max {a0 a1 a k c : ℝ} (ha : a ∈ Icc a0 a1) :
    c + k * a ≤ max (c + k * a0) (c + k * a1) := by
  rcases le_total 0 k with hk | hk
  · exact le_max_of_le_right (by nlinarith [ha.2])
  · exact le_max_of_le_left (by nlinarith [ha.1])

theorem min_le_affine {a0 a1 a k c : ℝ} (ha : a ∈ Icc a0 a1) :
    min (c + k * a0) (c + k * a1) ≤ c + k * a := by
  rcases le_total 0 k with hk | hk
  · exact min_le_of_left_le (by nlinarith [ha.1])
  · exact min_le_of_right_le (by nlinarith [ha.2])

/-- A concave quadratic `c + k z - z²` on `[l, u]` is above its smaller end. -/
theorem min_le_concave {l u z k c : ℝ} (hz : z ∈ Icc l u) :
    min (c + k * l - l ^ 2) (c + k * u - u ^ 2) ≤ c + k * z - z ^ 2 := by
  obtain ⟨h1, h2⟩ := hz
  rcases le_total (c + k * l - l ^ 2) (c + k * u - u ^ 2) with h | h
  · rw [min_eq_left h]
    rcases h1.lt_or_eq with hlt | heq
    · have hlu : l < u := lt_of_lt_of_le hlt h2
      have hk : 0 ≤ k - u - l := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) hk, mul_nonneg (sub_nonneg.mpr h1)
        (sub_nonneg.mpr h2)]
    · rw [heq]
  · rw [min_eq_right h]
    rcases h2.lt_or_eq with hlt | heq
    · have hlu : l < u := lt_of_le_of_lt h1 hlt
      have hk : k - u - l ≤ 0 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : 0 ≤ -(k - u - l)),
        mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
    · rw [heq]

/-- D1, maximum: at `a ∈ {a₀, a₁}` with `b = clamp(-a)`. -/
theorem g_le_max {a0 a1 l u a b : ℝ} (hlu : l ≤ u) (ha : a ∈ Icc a0 a1) (hb : b ∈ Icc l u) :
    g a b ≤ max (g a0 (clampTo l u (-a0))) (g a1 (clampTo l u (-a1))) := by
  set β := clampTo l u (-a)
  have hβ := clampTo_mem hlu (-a)
  have h1 := g_le_clamp (a := a) hlu hb
  have e : ∀ x, g x β = -β ^ 2 + -2 * β * x := fun x => by unfold g; ring
  have h2 : g a β ≤ max (g a0 β) (g a1 β) := by
    rw [e, e, e]; exact affine_le_max ha
  have h3 := g_le_clamp (a := a0) hlu hβ
  have h4 := g_le_clamp (a := a1) hlu hβ
  exact h1.trans (h2.trans (max_le_max h3 h4))

/-- D1, minimum: at the four vertices. -/
theorem min_vertices_le_g {a0 a1 l u a b : ℝ} (ha : a ∈ Icc a0 a1) (hb : b ∈ Icc l u) :
    min (min (g a0 l) (g a0 u)) (min (g a1 l) (g a1 u)) ≤ g a b := by
  have hrow (x : ℝ) : min (g x l) (g x u) ≤ g x b := by
    have e : ∀ z, g x z = 0 + -2 * x * z - z ^ 2 := fun z => by unfold g; ring
    rw [e, e, e]; exact min_le_concave hb
  have hcol : min (g a0 b) (g a1 b) ≤ g a b := by
    have e : ∀ x, g x b = -b ^ 2 + -2 * b * x := fun x => by unfold g; ring
    rw [e, e, e]; exact min_le_affine ha
  refine le_trans ?_ hcol
  exact min_le_min ((min_le_min le_rfl le_rfl).trans (hrow a0))
    ((min_le_min le_rfl le_rfl).trans (hrow a1))

theorem g_le_max_attained {a0 a1 l u : ℝ} (hlu : l ≤ u) :
    ∃ a ∈ ({a0, a1} : Set ℝ), ∃ b ∈ Icc l u,
      g a b = max (g a0 (clampTo l u (-a0))) (g a1 (clampTo l u (-a1))) := by
  rcases max_choice (g a0 (clampTo l u (-a0))) (g a1 (clampTo l u (-a1))) with h | h
  · exact ⟨a0, by simp, _, clampTo_mem hlu _, h.symm⟩
  · exact ⟨a1, by simp, _, clampTo_mem hlu _, h.symm⟩

/-! ### The cut `B'` and the relaxation `Closed` -/

namespace Witness

variable (w : Witness)

def Ordered : Prop := w.aLo ≤ w.aHi ∧ w.bLo ≤ w.bHi ∧ w.cLo ≤ w.cHi ∧ w.dLo ≤ w.dHi

/-- The point of `B` nearest to `0`. -/
def bNear : ℝ := max w.bLo (min 0 w.bHi)

/-- A relaxation of `K` without `V`: the box and `t ≥ 0`. It drops Cauchy-Schwarz
`m² ≤ v t`, so on `t = 0` it keeps every `m`, where `K` forces `m = 0` (D3). It contains `K`
(`Consistent.closed`); its points with `t > 0` lie in `K` (`Closed.consistent_of_pos`). -/
def Closed (a b c d : ℝ) : Prop := w.InBox a b c d ∧ b ^ 2 ≤ d

def cutLo : ℝ := max w.bLo (-Real.sqrt w.dHi)

def cutHi : ℝ := min w.bHi (Real.sqrt w.dHi)

def clampCut (x : ℝ) : ℝ := clampTo w.cutLo w.cutHi x

/-- Upper candidate at `a`: `2 c₁ + d₁ + g(a, clamp(-a))`. -/
def upperAt (a : ℝ) : ℝ := 2 * w.cHi + w.dHi + g a (w.clampCut (-a))

/-- The maximum of `ΔV` over `Closed` (`Closed.change_le_upper`, `upper_attained`). It is
the supremum of the image of `K` only under `Nondegenerate` (`free_hull`). -/
def freeUpper : ℝ := max (w.upperAt w.aLo) (w.upperAt w.aHi)

/-- `max(d₀, b²) - b² - 2 a b`, the lower integrand at `c = c₀`, `d = max(d₀, b²)`. -/
def phi (a b : ℝ) : ℝ := max (w.dLo - b ^ 2) 0 - 2 * a * b

def lowerAt (a : ℝ) : ℝ :=
  min (min (w.phi a w.cutLo) (w.phi a w.cutHi))
    (min (w.phi a (w.clampCut (Real.sqrt w.dLo))) (w.phi a (w.clampCut (-Real.sqrt w.dLo))))

/-- The minimum of `ΔV` over `Closed` (`Closed.lower_le_change`, `lower_attained`). It is
the infimum of the image of `K` only under `Nondegenerate` (`free_hull`). -/
def freeLower : ℝ := 2 * w.cLo + min (w.lowerAt w.aLo) (w.lowerAt w.aHi)

variable {w}

theorem bNear_mem (hB : w.bLo ≤ w.bHi) : w.bNear ∈ Icc w.bLo w.bHi :=
  ⟨le_max_left _ _, max_le hB (min_le_right _ _)⟩

theorem bNear_sq_le {b : ℝ} (hb : b ∈ Icc w.bLo w.bHi) : w.bNear ^ 2 ≤ b ^ 2 := by
  unfold bNear
  rcases le_total 0 w.bHi with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total w.bLo 0 with h2 | h2
    · rw [max_eq_right h2]; nlinarith [sq_nonneg b]
    · rw [max_eq_left h2]; nlinarith [hb.1]
  · rw [min_eq_right h1, max_eq_right (hb.1.trans hb.2)]; nlinarith [hb.2]

theorem eq_bNear_of_sq_eq {b : ℝ} (hb : b ∈ Icc w.bLo w.bHi) (h : b ^ 2 = w.bNear ^ 2) :
    b = w.bNear := by
  unfold bNear at h ⊢
  rcases le_total 0 w.bHi with h1 | h1
  · rw [min_eq_left h1] at h ⊢
    rcases le_total w.bLo 0 with h2 | h2
    · rw [max_eq_right h2] at h ⊢; nlinarith [sq_nonneg b]
    · rw [max_eq_left h2] at h ⊢
      have : (b - w.bLo) * (b + w.bLo) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.mp this with h3 | h3
      · linarith
      · nlinarith [hb.1]
  · rw [min_eq_right h1, max_eq_right (hb.1.trans hb.2)] at h ⊢
    have : (b - w.bHi) * (b + w.bHi) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h3 | h3
    · linarith
    · nlinarith [hb.2]

theorem cut_mem {b : ℝ} (hb : b ∈ Icc w.bLo w.bHi) (hbd : b ^ 2 ≤ w.dHi) :
    b ∈ Icc w.cutLo w.cutHi :=
  ⟨max_le hb.1 (Real.neg_sqrt_le_of_sq_le hbd), le_min hb.2 (Real.le_sqrt_of_sq_le hbd)⟩

theorem cut_subset {b : ℝ} (hb : b ∈ Icc w.cutLo w.cutHi) : b ∈ Icc w.bLo w.bHi :=
  ⟨(le_max_left _ _).trans hb.1, hb.2.trans (min_le_left _ _)⟩

theorem cut_sq_le (hd : 0 ≤ w.dHi) {b : ℝ} (hb : b ∈ Icc w.cutLo w.cutHi) : b ^ 2 ≤ w.dHi :=
  (Real.sq_le hd).mpr ⟨(le_max_right _ _).trans hb.1, hb.2.trans (min_le_right _ _)⟩

theorem Consistent.closed {a b c d v : ℝ} (h : w.Consistent a b c d v) : w.Closed a b c d :=
  ⟨h.1, by linarith [h.2.omitted]⟩

theorem Closed.consistent_of_pos {a b c d : ℝ} (h : w.Closed a b c d) (ht : b ^ 2 < d) :
    w.Consistent a b c d ((c - a * b) ^ 2 / (d - b ^ 2)) := by
  refine ⟨h.1, div_nonneg (sq_nonneg _) (by linarith), by linarith, ?_⟩
  rw [div_mul_cancel₀ _ (by linarith)]

theorem Closed.consistent_of_cross {a b c d : ℝ} (h : w.Closed a b c d) (hm : c = a * b) :
    w.Consistent a b c d 0 :=
  ⟨h.1, le_rfl, by linarith [h.2], by rw [hm]; simp⟩

theorem Closed.cut {a b c d : ℝ} (h : w.Closed a b c d) : b ∈ Icc w.cutLo w.cutHi :=
  cut_mem h.1.2.1 (h.2.trans h.1.2.2.2.2)

/-! ### D2, upper end -/

theorem Closed.change_le_upper {a b c d : ℝ} (h : w.Closed a b c d) :
    change a b c d ≤ w.freeUpper := by
  have hb := h.cut
  obtain ⟨⟨ha, _, hc, hd⟩, _⟩ := h
  have hlu : w.cutLo ≤ w.cutHi := hb.1.trans hb.2
  have hg := g_le_max (a0 := w.aLo) (a1 := w.aHi) hlu ha hb
  have : change a b c d = 2 * c + d + g a b := by rw [change_eq_square_form]; unfold g; ring
  rw [this]
  unfold freeUpper upperAt
  rw [← add_max]
  simp only [clampCut]
  linarith [hc.2, hd.2]

theorem upper_attained (hO : w.Ordered) (hn : w.bNear ^ 2 ≤ w.dHi) :
    ∃ a b, a ∈ Icc w.aLo w.aHi ∧ b ∈ Icc w.cutLo w.cutHi ∧ w.Closed a b w.cHi w.dHi ∧
      change a b w.cHi w.dHi = w.freeUpper := by
  obtain ⟨hA, hB, hC, hD⟩ := hO
  have hd : 0 ≤ w.dHi := (sq_nonneg _).trans hn
  have hlu : w.cutLo ≤ w.cutHi := by
    have := cut_mem (bNear_mem hB) hn; exact this.1.trans this.2
  have hpt (a : ℝ) (ha : a ∈ Icc w.aLo w.aHi) :
      w.Closed a (w.clampCut (-a)) w.cHi w.dHi ∧
        change a (w.clampCut (-a)) w.cHi w.dHi = w.upperAt a := by
    have hm := clampTo_mem hlu (-a)
    refine ⟨⟨⟨ha, cut_subset hm, ⟨hC, le_rfl⟩, ⟨hD, le_rfl⟩⟩, cut_sq_le hd hm⟩, ?_⟩
    rw [change_eq_square_form]; unfold upperAt g; ring
  rcases max_choice (w.upperAt w.aLo) (w.upperAt w.aHi) with h | h
  · obtain ⟨h1, h2⟩ := hpt w.aLo ⟨le_rfl, hA⟩
    exact ⟨w.aLo, w.clampCut (-w.aLo), ⟨le_rfl, hA⟩, clampTo_mem hlu _, h1,
      by rw [h2, freeUpper, h]⟩
  · obtain ⟨h1, h2⟩ := hpt w.aHi ⟨hA, le_rfl⟩
    exact ⟨w.aHi, w.clampCut (-w.aHi), ⟨hA, le_rfl⟩, clampTo_mem hlu _, h1,
      by rw [h2, freeUpper, h]⟩

/-! ### D2, lower end -/

theorem phi_eq_of_le {a b : ℝ} (h : w.dLo ≤ b ^ 2) : w.phi a b = -2 * a * b := by
  unfold phi; rw [max_eq_right (by linarith)]; ring

theorem phi_eq_of_ge {a b : ℝ} (h : b ^ 2 ≤ w.dLo) : w.phi a b = w.dLo - b ^ 2 - 2 * a * b := by
  unfold phi; rw [max_eq_left (by linarith)]

/-- For fixed `a`, `phi a` on `B'` is above its value at an end or at `± √d₀`. -/
theorem lowerAt_le_phi {a b : ℝ} (hb : b ∈ Icc w.cutLo w.cutHi) : w.lowerAt a ≤ w.phi a b := by
  have hlu : w.cutLo ≤ w.cutHi := hb.1.trans hb.2
  set l := w.cutLo
  set u := w.cutHi
  set s := Real.sqrt w.dLo
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hss : w.dLo ≤ s ^ 2 := by rw [Real.sq_sqrt']; exact le_max_left _ _
  set n := w.clampCut (-s)
  set p := w.clampCut s
  have hn : n ∈ Icc l u := clampTo_mem hlu _
  have hp : p ∈ Icc l u := clampTo_mem hlu _
  have hnp : n ≤ p := max_le_max le_rfl (min_le_min (by linarith) le_rfl)
  have e1 : w.lowerAt a ≤ w.phi a l := min_le_of_left_le (min_le_left _ _)
  have e2 : w.lowerAt a ≤ w.phi a u := min_le_of_left_le (min_le_right _ _)
  have e3 : w.lowerAt a ≤ w.phi a p := min_le_of_right_le (min_le_left _ _)
  have e4 : w.lowerAt a ≤ w.phi a n := min_le_of_right_le (min_le_right _ _)
  rcases le_total b n with hbn | hbn
  · -- left piece: `b ≤ n`
    rcases hn.1.lt_or_eq with hln | hln
    · have hn' : n = min (-s) u := by
        have : n = max l (min (-s) u) := rfl
        rcases le_total l (min (-s) u) with h | h
        · rw [this, max_eq_right h]
        · rw [this, max_eq_left h] at hln; exact absurd hln (lt_irrefl _)
      have hns : n ≤ -s := by rw [hn']; exact min_le_left _ _
      have hb2 : w.dLo ≤ b ^ 2 := hss.trans (by nlinarith)
      have hl2 : w.dLo ≤ l ^ 2 := hss.trans (by nlinarith [hb.1])
      have hn2 : w.dLo ≤ n ^ 2 := hss.trans (by nlinarith)
      have := min_le_affine (c := 0) (k := -2 * a) (⟨hb.1, hbn⟩ : b ∈ Icc l n)
      rw [phi_eq_of_le hb2]
      rw [phi_eq_of_le hl2] at e1
      rw [phi_eq_of_le hn2] at e4
      have h' : min (-2 * a * l) (-2 * a * n) ≤ -2 * a * b := by
        simpa only [zero_add] using this
      exact (le_min e1 e4).trans h'
    · have : b = l := le_antisymm (hbn.trans hln.symm.le) hb.1
      rw [this]; exact e1
  rcases le_total p b with hpb | hpb
  · -- right piece: `p ≤ b`
    rcases hp.2.lt_or_eq with hpu | hpu
    · have hp' : p = max l s := by
        have : p = max l (min s u) := rfl
        rcases le_total s u with h | h
        · rw [this, min_eq_left h]
        · rw [this, min_eq_right h, max_eq_right hlu] at hpu; exact absurd hpu (lt_irrefl _)
      have hps : s ≤ p := by rw [hp']; exact le_max_right _ _
      have hb2 : w.dLo ≤ b ^ 2 := hss.trans (by nlinarith)
      have hu2 : w.dLo ≤ u ^ 2 := hss.trans (by nlinarith [hb.2])
      have hp2 : w.dLo ≤ p ^ 2 := hss.trans (by nlinarith)
      have := min_le_affine (c := 0) (k := -2 * a) (⟨hpb, hb.2⟩ : b ∈ Icc p u)
      rw [phi_eq_of_le hb2]
      rw [phi_eq_of_le hu2] at e2
      rw [phi_eq_of_le hp2] at e3
      have h' : min (-2 * a * p) (-2 * a * u) ≤ -2 * a * b := by
        simpa only [zero_add] using this
      exact (le_min e3 e2).trans h'
    · have : b = u := le_antisymm hb.2 (hpu ▸ hpb)
      rw [this]; exact e2
  -- middle piece: `n ≤ b ≤ p`
  rcases hnp.lt_or_eq with hlt | heq
  · have hn' : -s ≤ n := by
      have : n = max l (min (-s) u) := rfl
      rcases le_total (-s) u with h | h
      · rw [this, min_eq_left h]; exact le_max_right _ _
      · rw [this, min_eq_right h, max_eq_right hlu] at hlt; linarith [hp.2]
    have hp' : p ≤ s := by
      have : p = max l (min s u) := rfl
      rcases le_total l (min s u) with h | h
      · rw [this, max_eq_right h]; exact min_le_left _ _
      · rw [this, max_eq_left h] at hlt; linarith [hn.1]
    have hd0 : 0 ≤ w.dLo := by
      by_contra hneg
      push Not at hneg
      have : s = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
      linarith
    have hs2 : s ^ 2 = w.dLo := Real.sq_sqrt hd0
    have hb2 : b ^ 2 ≤ w.dLo := hs2 ▸ (by nlinarith)
    have hn2 : n ^ 2 ≤ w.dLo := hs2 ▸ (by nlinarith)
    have hp2 : p ^ 2 ≤ w.dLo := hs2 ▸ (by nlinarith)
    rw [phi_eq_of_ge hb2]
    rw [phi_eq_of_ge hn2] at e4
    rw [phi_eq_of_ge hp2] at e3
    have := min_le_concave (c := w.dLo) (k := -2 * a) (⟨hbn, hpb⟩ : b ∈ Icc n p)
    have e : ∀ z, w.dLo - z ^ 2 - 2 * a * z = w.dLo + -2 * a * z - z ^ 2 := fun z => by ring
    have h' : min (w.dLo - n ^ 2 - 2 * a * n) (w.dLo - p ^ 2 - 2 * a * p) ≤
        w.dLo - b ^ 2 - 2 * a * b := by
      rw [e, e, e]; exact this
    exact (le_min e4 e3).trans h'
  · have : b = n := le_antisymm (heq ▸ hpb) hbn
    rw [this]; exact e4

theorem Closed.lower_le_change {a b c d : ℝ} (h : w.Closed a b c d) :
    w.freeLower ≤ change a b c d := by
  have hb := h.cut
  obtain ⟨⟨ha, _, hc, hd⟩, hbd⟩ := h
  have hphi : w.phi a b ≤ d - b ^ 2 - 2 * a * b := by
    unfold phi; have := max_le (by linarith [hd.1] : w.dLo - b ^ 2 ≤ d - b ^ 2)
      (by linarith : (0 : ℝ) ≤ d - b ^ 2); linarith
  have hcol : min (w.phi w.aLo b) (w.phi w.aHi b) ≤ w.phi a b := by
    have e : ∀ x, w.phi x b = max (w.dLo - b ^ 2) 0 + -2 * b * x := fun x => by unfold phi; ring
    rw [e, e, e]; exact min_le_affine ha
  have h1 : min (w.lowerAt w.aLo) (w.lowerAt w.aHi) ≤ w.phi a b :=
    (min_le_min (lowerAt_le_phi hb) (lowerAt_le_phi hb)).trans hcol
  unfold freeLower change
  linarith [hc.1]

theorem lower_attained (hO : w.Ordered) (hn : w.bNear ^ 2 ≤ w.dHi) :
    ∃ a b, a ∈ Icc w.aLo w.aHi ∧ b ∈ Icc w.cutLo w.cutHi ∧
      w.Closed a b w.cLo (max w.dLo (b ^ 2)) ∧ change a b w.cLo (max w.dLo (b ^ 2)) = w.freeLower := by
  obtain ⟨hA, hB, hC, hD⟩ := hO
  have hd : 0 ≤ w.dHi := (sq_nonneg _).trans hn
  have hlu : w.cutLo ≤ w.cutHi := by
    have := cut_mem (bNear_mem hB) hn; exact this.1.trans this.2
  have hpt (a b : ℝ) (ha : a ∈ Icc w.aLo w.aHi) (hb : b ∈ Icc w.cutLo w.cutHi) :
      w.Closed a b w.cLo (max w.dLo (b ^ 2)) ∧
        change a b w.cLo (max w.dLo (b ^ 2)) = 2 * w.cLo + w.phi a b := by
    refine ⟨⟨⟨ha, cut_subset hb, ⟨le_rfl, hC⟩, ⟨le_max_left _ _, max_le hD (cut_sq_le hd hb)⟩⟩,
      le_max_right _ _⟩, ?_⟩
    unfold change phi
    rw [← max_sub_sub_right, sub_self]
    ring
  have hl := (⟨le_rfl, hlu⟩ : w.cutLo ∈ Icc w.cutLo w.cutHi)
  have hu := (⟨hlu, le_rfl⟩ : w.cutHi ∈ Icc w.cutLo w.cutHi)
  have hp := clampTo_mem hlu (Real.sqrt w.dLo)
  have hm := clampTo_mem hlu (-Real.sqrt w.dLo)
  have key (a : ℝ) (ha : a ∈ Icc w.aLo w.aHi) :
      ∃ b ∈ Icc w.cutLo w.cutHi, w.lowerAt a = w.phi a b := by
    unfold lowerAt
    rcases min_choice (min (w.phi a w.cutLo) (w.phi a w.cutHi))
      (min (w.phi a (w.clampCut (Real.sqrt w.dLo))) (w.phi a (w.clampCut (-Real.sqrt w.dLo))))
      with h | h <;> rw [h]
    · rcases min_choice (w.phi a w.cutLo) (w.phi a w.cutHi) with h' | h' <;> rw [h']
      · exact ⟨_, hl, rfl⟩
      · exact ⟨_, hu, rfl⟩
    · rcases min_choice (w.phi a (w.clampCut (Real.sqrt w.dLo)))
        (w.phi a (w.clampCut (-Real.sqrt w.dLo))) with h' | h' <;> rw [h']
      · exact ⟨_, hp, rfl⟩
      · exact ⟨_, hm, rfl⟩
  rcases min_choice (w.lowerAt w.aLo) (w.lowerAt w.aHi) with h | h
  · obtain ⟨b, hb, hbe⟩ := key w.aLo ⟨le_rfl, hA⟩
    obtain ⟨h1, h2⟩ := hpt w.aLo b ⟨le_rfl, hA⟩ hb
    exact ⟨_, _, ⟨le_rfl, hA⟩, hb, h1, by rw [h2, freeLower, h, hbe]⟩
  · obtain ⟨b, hb, hbe⟩ := key w.aHi ⟨hA, le_rfl⟩
    obtain ⟨h1, h2⟩ := hpt w.aHi b ⟨hA, le_rfl⟩ hb
    exact ⟨_, _, ⟨hA, le_rfl⟩, hb, h1, by rw [h2, freeLower, h, hbe]⟩

/-! ### The image of `K` under `Nondegenerate`: open interval inside, closed interval outside -/

theorem seg_mem {lo hi x y θ : ℝ} (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    x + θ * (y - x) ∈ Icc lo hi := by
  obtain ⟨h0, h1⟩ := hθ
  constructor
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr hy.1), mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hx.1)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr hy.2), mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hx.2)]

/-- `t = d - b²` is concave, so the segment from a point of `Closed` to a point with `t > 0`
keeps `t > 0` off its first end. -/
theorem Closed.segment {a b c d a' b' c' d' θ : ℝ} (h : w.Closed a b c d)
    (h' : w.Closed a' b' c' d') (ht' : b' ^ 2 < d') (hθ : θ ∈ Ioc (0 : ℝ) 1) :
    w.Closed (a + θ * (a' - a)) (b + θ * (b' - b)) (c + θ * (c' - c)) (d + θ * (d' - d)) ∧
      (b + θ * (b' - b)) ^ 2 < d + θ * (d' - d) := by
  have hθ' : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
  obtain ⟨⟨ha, hb, hc, hd⟩, ht⟩ := h
  obtain ⟨⟨ha', hb', hc', hd'⟩, -⟩ := h'
  have hlt : (b + θ * (b' - b)) ^ 2 < d + θ * (d' - d) := by
    have e : d + θ * (d' - d) - (b + θ * (b' - b)) ^ 2 =
        (1 - θ) * (d - b ^ 2) + θ * (d' - b' ^ 2) + θ * (1 - θ) * (b - b') ^ 2 := by ring
    have h1 : 0 ≤ (1 - θ) * (d - b ^ 2) := mul_nonneg (by linarith [hθ.2]) (by linarith)
    have h2 : 0 < θ * (d' - b' ^ 2) := mul_pos hθ.1 (by linarith)
    have h3 : 0 ≤ θ * (1 - θ) * (b - b') ^ 2 :=
      mul_nonneg (mul_nonneg hθ.1.le (by linarith [hθ.2])) (sq_nonneg _)
    linarith
  exact ⟨⟨⟨seg_mem ha ha' hθ', seg_mem hb hb' hθ', seg_mem hc hc' hθ', seg_mem hd hd' hθ'⟩,
    hlt.le⟩, hlt⟩

theorem Closed.path_subset_range {a b c d a' b' c' d' : ℝ} (h : w.Closed a b c d)
    (h' : w.Closed a' b' c' d') (ht' : b' ^ 2 < d') :
    Ioc (change a b c d) (change a' b' c' d') ⊆ w.range ∧
      Ico (change a' b' c' d') (change a b c d) ⊆ w.range := by
  set f : ℝ → ℝ := fun θ =>
    change (a + θ * (a' - a)) (b + θ * (b' - b)) (c + θ * (c' - c)) (d + θ * (d' - d))
  have hf : ContinuousOn f (Icc 0 1) := by
    apply Continuous.continuousOn
    simp only [f, change]
    fun_prop
  have f0 : f 0 = change a b c d := by simp [f]
  have f1 : f 1 = change a' b' c' d' := by simp [f]
  have himg : f '' Ioc 0 1 ⊆ w.range := by
    rintro _ ⟨θ, hθ, rfl⟩
    obtain ⟨hcl, hpos⟩ := h.segment h' ht' hθ
    exact ⟨_, _, _, _, _, hcl.consistent_of_pos hpos, rfl⟩
  refine ⟨?_, ?_⟩
  · have := intermediate_value_Ioc zero_le_one hf
    rw [f0, f1] at this
    exact this.trans himg
  · have := intermediate_value_Ioc' zero_le_one hf
    rw [f0, f1] at this
    exact this.trans himg

def Nondegenerate (w : Witness) : Prop := w.Ordered ∧ w.bNear ^ 2 < w.dHi

theorem Nondegenerate.point (hn : w.Nondegenerate) :
    w.Closed w.aLo w.bNear w.cLo w.dHi ∧ w.bNear ^ 2 < w.dHi := by
  obtain ⟨⟨hA, hB, hC, hD⟩, h⟩ := hn
  exact ⟨⟨⟨⟨le_rfl, hA⟩, bNear_mem hB, ⟨le_rfl, hC⟩, ⟨hD, le_rfl⟩⟩, h.le⟩, h⟩

theorem range_subset_Icc (w : Witness) : w.range ⊆ Icc w.freeLower w.freeUpper := by
  rintro _ ⟨a, b, c, d, v, h, rfl⟩
  exact ⟨h.closed.lower_le_change, h.closed.change_le_upper⟩

/-- D2: under `Nondegenerate` the image of `K` contains `(freeLower, freeUpper)`. -/
theorem Ioo_subset_range (hn : w.Nondegenerate) : Ioo w.freeLower w.freeUpper ⊆ w.range := by
  obtain ⟨hQ, hQt⟩ := hn.point
  obtain ⟨a1, b1, -, -, h1, e1⟩ := upper_attained hn.1 hn.2.le
  obtain ⟨a0, b0, -, -, h0, e0⟩ := lower_attained hn.1 hn.2.le
  have hup := (h1.path_subset_range hQ hQt).2
  have hlo := (h0.path_subset_range hQ hQt).1
  rw [e1] at hup
  rw [e0] at hlo
  intro x hx
  rcases le_or_gt x (change w.aLo w.bNear w.cLo w.dHi) with h | h
  · exact hlo ⟨hx.1, h⟩
  · exact hup ⟨h.le, hx.2⟩

theorem bounds_of_between {S : Set ℝ} {L U : ℝ} (hne : S.Nonempty) (h1 : Ioo L U ⊆ S)
    (h2 : S ⊆ Icc L U) : IsGLB S L ∧ IsLUB S U := by
  obtain ⟨x0, hx0⟩ := hne
  rcases (h2 hx0).1.trans (h2 hx0).2 |>.lt_or_eq with hLU | hLU
  · refine ⟨⟨fun x hx => (h2 hx).1, fun y hy => (isGLB_Ioo hLU).2 fun x hx => hy (h1 hx)⟩,
      ⟨fun x hx => (h2 hx).2, fun y hy => (isLUB_Ioo hLU).2 fun x hx => hy (h1 hx)⟩⟩
  · have hx : x0 = L := le_antisymm (hLU ▸ (h2 hx0).2) (h2 hx0).1
    refine ⟨⟨fun x hx => (h2 hx).1, fun y hy => hx ▸ hy hx0⟩,
      ⟨fun x hx => (h2 hx).2, fun y hy => hLU ▸ hx ▸ hy hx0⟩⟩

/-- D2: under `Nondegenerate`, `freeLower` and `freeUpper` are the infimum and supremum of
the corrections of `K`. Off it they bound only the relaxation `Closed`. -/
theorem free_hull (hn : w.Nondegenerate) :
    Ioo w.freeLower w.freeUpper ⊆ w.range ∧ w.range ⊆ Icc w.freeLower w.freeUpper ∧
      IsGLB w.range w.freeLower ∧ IsLUB w.range w.freeUpper := by
  obtain ⟨hQ, hQt⟩ := hn.point
  have hne : w.range.Nonempty := ⟨_, _, _, _, _, _, hQ.consistent_of_pos hQt, rfl⟩
  obtain ⟨h3, h4⟩ := bounds_of_between hne (Ioo_subset_range hn) w.range_subset_Icc
  exact ⟨Ioo_subset_range hn, w.range_subset_Icc, h3, h4⟩

/-- D2, attainment of the upper end: at `c = c₁`, `d = d₁` and a maximizer `(a, b)` with
`t > 0` or `m = 0`. -/
theorem freeUpper_mem_range_iff (hO : w.Ordered) :
    w.freeUpper ∈ w.range ↔ ∃ a b, a ∈ Icc w.aLo w.aHi ∧ b ∈ Icc w.bLo w.bHi ∧
      b ^ 2 ≤ w.dHi ∧ change a b w.cHi w.dHi = w.freeUpper ∧ (b ^ 2 < w.dHi ∨ w.cHi = a * b) := by
  obtain ⟨hA, hB, hC, hD⟩ := hO
  constructor
  · rintro ⟨a, b, c, d, v, h, he⟩
    obtain ⟨⟨ha, hb, hc, hd⟩, hadm⟩ := h
    have ht := hadm.omitted
    have hcl : w.Closed a b w.cHi w.dHi := ⟨⟨ha, hb, ⟨hC, le_rfl⟩, ⟨hD, le_rfl⟩⟩, by linarith [hd.2]⟩
    have hle := hcl.change_le_upper
    have hcc : c = w.cHi := by unfold change at he hle; linarith [hc.2, hd.2]
    have hdd : d = w.dHi := by unfold change at he hle; linarith [hc.2, hd.2]
    subst hcc hdd
    refine ⟨a, b, ha, hb, by linarith, he, ?_⟩
    rcases (by linarith : b ^ 2 ≤ w.dHi).lt_or_eq with h1 | h1
    · exact Or.inl h1
    · right
      have := cross_eq_zero_of_omitted_zero hadm (by rw [h1]; ring)
      linarith
  · rintro ⟨a, b, ha, hb, hbd, he, hpos | hm⟩
    · have hcl : w.Closed a b w.cHi w.dHi := ⟨⟨ha, hb, ⟨hC, le_rfl⟩, ⟨hD, le_rfl⟩⟩, hbd⟩
      exact ⟨_, _, _, _, _, hcl.consistent_of_pos hpos, he⟩
    · have hcl : w.Closed a b w.cHi w.dHi := ⟨⟨ha, hb, ⟨hC, le_rfl⟩, ⟨hD, le_rfl⟩⟩, hbd⟩
      exact ⟨_, _, _, _, _, hcl.consistent_of_cross hm, he⟩

/-- D2, attainment of the lower end: at `c = c₀`, `d = max(d₀, b²)` and a minimizer `(a, b)`
with `b² < d₀` or `m = 0`. -/
theorem freeLower_mem_range_iff (hO : w.Ordered) :
    w.freeLower ∈ w.range ↔ ∃ a b, a ∈ Icc w.aLo w.aHi ∧ b ∈ Icc w.bLo w.bHi ∧
      b ^ 2 ≤ w.dHi ∧ change a b w.cLo (max w.dLo (b ^ 2)) = w.freeLower ∧
        (b ^ 2 < w.dLo ∨ w.cLo = a * b) := by
  obtain ⟨hA, hB, hC, hD⟩ := hO
  constructor
  · rintro ⟨a, b, c, d, v, h, he⟩
    obtain ⟨⟨ha, hb, hc, hd⟩, hadm⟩ := h
    have ht := hadm.omitted
    have hbd : b ^ 2 ≤ w.dHi := by linarith [hd.2]
    have hcl : w.Closed a b w.cLo (max w.dLo (b ^ 2)) :=
      ⟨⟨ha, hb, ⟨le_rfl, hC⟩, ⟨le_max_left _ _, max_le hD hbd⟩⟩, le_max_right _ _⟩
    have hge := hcl.lower_le_change
    have hmd : max w.dLo (b ^ 2) ≤ d := max_le hd.1 (by linarith)
    have hcc : c = w.cLo := by unfold change at he hge; linarith [hc.1]
    have hdd : d = max w.dLo (b ^ 2) := by unfold change at he hge; linarith [hc.1]
    subst hcc
    refine ⟨a, b, ha, hb, hbd, hdd ▸ he, ?_⟩
    rcases lt_or_ge (b ^ 2) w.dLo with h1 | h1
    · exact Or.inl h1
    · right
      have := cross_eq_zero_of_omitted_zero hadm (by rw [hdd, max_eq_right h1]; ring)
      linarith
  · rintro ⟨a, b, ha, hb, hbd, he, hpos | hm⟩
    · have hcl : w.Closed a b w.cLo (max w.dLo (b ^ 2)) :=
        ⟨⟨ha, hb, ⟨le_rfl, hC⟩, ⟨le_max_left _ _, max_le hD hbd⟩⟩, le_max_right _ _⟩
      exact ⟨_, _, _, _, _, hcl.consistent_of_pos (by rw [max_eq_left hpos.le]; exact hpos), he⟩
    · have hcl : w.Closed a b w.cLo (max w.dLo (b ^ 2)) :=
        ⟨⟨ha, hb, ⟨le_rfl, hC⟩, ⟨le_max_left _ _, max_le hD hbd⟩⟩, le_max_right _ _⟩
      exact ⟨_, _, _, _, _, hcl.consistent_of_cross hm, he⟩

/-! ### Emptiness without `V`, root-free -/

theorem range_subset_zero_of_degenerate (h : w.dHi ≤ w.bNear ^ 2) : w.range ⊆ {0} := by
  rintro _ ⟨a, b, c, d, v, hk, rfl⟩
  have h1 := bNear_sq_le hk.1.2.1
  have h2 := hk.1.2.2.2.2
  have h3 := hk.2.omitted
  exact hk.change_eq_zero (by linarith)

theorem consistent_iff_of_degenerate (hO : w.Ordered) (h : w.dHi = w.bNear ^ 2) :
    (∃ a b c d v, w.Consistent a b c d v) ↔
      w.crossLow w.bNear ≤ 0 ∧ 0 ≤ w.crossHigh w.bNear := by
  obtain ⟨hA, hB, hC, hD⟩ := hO
  constructor
  · rintro ⟨a, b, c, d, v, hk⟩
    have h1 := bNear_sq_le hk.1.2.1
    have h2 := hk.1.2.2.2.2
    have h3 := hk.2.omitted
    have hbb : b = w.bNear := eq_bNear_of_sq_eq hk.1.2.1 (by linarith)
    have hm := cross_eq_zero_of_omitted_zero hk.2 (by linarith)
    obtain ⟨hm', -⟩ := (w.slice_iff (b := b) hA hC).mp
      ⟨a, c, d, hk.1.1, hk.1.2.2.1, hk.1.2.2.2, hm, rfl⟩
    rw [← hbb]
    exact hm'
  · rintro ⟨h1, h2⟩
    obtain ⟨a, c, d, ha, hc, hd, hm, ht⟩ := (w.slice_iff (b := w.bNear) (m := 0) (t := 0) hA hC).mpr
      ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩
    exact ⟨a, w.bNear, c, d, 0, ⟨ha, bNear_mem hB, hc, hd⟩, le_rfl, by rw [ht], by rw [hm, ht]; simp⟩

/-- `K` is empty (`exists_consistent_iff`): a reversed interval, `d₁ < b_near²`, or the zero
stratum with `0` outside the slice of `m`. Only products and comparisons of the witness. -/
def FreeEmpty (w : Witness) : Prop :=
  ¬ w.Ordered ∨ w.dHi < w.bNear ^ 2 ∨
    (w.dHi = w.bNear ^ 2 ∧ (0 < w.crossLow w.bNear ∨ w.crossHigh w.bNear < 0))

/-- The refusal contract without `V`: `K` is nonempty iff the root-free test passes. -/
theorem exists_consistent_iff (w : Witness) :
    (∃ a b c d v, w.Consistent a b c d v) ↔ ¬ w.FreeEmpty := by
  constructor
  · rintro hk
    obtain ⟨a, b, c, d, v, hp⟩ := hk
    have hO : w.Ordered := ⟨hp.1.1.1.trans hp.1.1.2, hp.1.2.1.1.trans hp.1.2.1.2,
      hp.1.2.2.1.1.trans hp.1.2.2.1.2, hp.1.2.2.2.1.trans hp.1.2.2.2.2⟩
    have h1 := bNear_sq_le hp.1.2.1
    have h2 := hp.1.2.2.2.2
    have h3 := hp.2.omitted
    rintro (h | h | ⟨h, h'⟩)
    · exact h hO
    · linarith
    · have := (consistent_iff_of_degenerate hO h).mp ⟨a, b, c, d, v, hp⟩
      rcases h' with h' | h' <;> linarith [this.1, this.2]
  · intro hne
    simp only [FreeEmpty, not_or, not_and_or, not_lt, not_not] at hne
    obtain ⟨hO, hd, hz⟩ := hne
    rcases hd.lt_or_eq with hlt | heq
    · obtain ⟨hQ, hQt⟩ := (show w.Nondegenerate from ⟨hO, hlt⟩).point
      exact ⟨_, _, _, _, _, hQ.consistent_of_pos hQt⟩
    · rcases hz with hz | hz
      · exact absurd heq.symm hz
      · exact (consistent_iff_of_degenerate hO heq.symm).mpr hz

theorem sourceChanges_eq_empty_iff (w : Witness) : w.sourceChanges = ∅ ↔ w.FreeEmpty := by
  rw [sourceChanges_eq_range, ← not_nonempty_iff_eq_empty, range_nonempty_iff,
    exists_consistent_iff, not_not]

/-! ### The decision and its exactness -/

open Classical in
/-- The infimum of the image of `K` when `K` is nonempty (`hull_bounds`): `freeLower` under
`Nondegenerate`, `0` on the zero stratum. -/
def hullLower (w : Witness) : ℝ := if w.bNear ^ 2 < w.dHi then w.freeLower else 0

open Classical in
/-- The supremum of the image of `K` when `K` is nonempty (`hull_bounds`): `freeUpper` under
`Nondegenerate`, `0` on the zero stratum. -/
def hullUpper (w : Witness) : ℝ := if w.bNear ^ 2 < w.dHi then w.freeUpper else 0

theorem range_subset_hull (w : Witness) : w.range ⊆ Icc w.hullLower w.hullUpper := by
  unfold hullLower hullUpper
  split_ifs with h
  · exact w.range_subset_Icc
  · push Not at h
    intro x hx
    rw [range_subset_zero_of_degenerate h hx]
    exact ⟨le_rfl, le_rfl⟩

theorem hull_bounds (hne : ¬ w.FreeEmpty) :
    IsGLB w.range w.hullLower ∧ IsLUB w.range w.hullUpper := by
  have hk := (exists_consistent_iff w).mpr hne
  have hR : w.range.Nonempty := (range_nonempty_iff w).mpr hk
  unfold hullLower hullUpper
  split_ifs with h
  · simp only [FreeEmpty, not_or] at hne
    exact ⟨(free_hull ⟨not_not.mp hne.1, h⟩).2.2.1, (free_hull ⟨not_not.mp hne.1, h⟩).2.2.2⟩
  · push Not at h
    have hs := range_subset_zero_of_degenerate h
    exact bounds_of_between hR (by rw [Ioo_self]; exact empty_subset _)
      (fun x hx => by rw [hs hx]; exact ⟨le_rfl, le_rfl⟩)

open Classical in
/-- Rejects when `K` is empty (`FreeEmpty`); otherwise the rule on `[hullLower, hullUpper]`,
the infimum and supremum of the image of `K`. The rule also rejects `eps < 0`. At `eps ≥ 0`
it rejects exactly the witnesses no source fits (`freeHullDecision_rejected_iff`). -/
def freeHullDecision (w : Witness) (eps : ℝ) : Verdict :=
  if w.FreeEmpty then .rejected else verdict w.hullLower w.hullUpper eps

theorem freeHullDecision_of_nonempty {eps : ℝ} (hne : ¬ w.FreeEmpty) :
    w.freeHullDecision eps = verdict w.hullLower w.hullUpper eps := by
  unfold freeHullDecision; rw [if_neg hne]

theorem hullLower_le_hullUpper (hne : ¬ w.FreeEmpty) : w.hullLower ≤ w.hullUpper := by
  obtain ⟨x, hx⟩ := (range_nonempty_iff w).mpr ((exists_consistent_iff w).mpr hne)
  exact (w.range_subset_hull hx).1.trans (w.range_subset_hull hx).2

/-- The lane rule, both ways: at `eps ≥ 0`, rejected iff no source fits the witness. -/
theorem freeHullDecision_rejected_iff {eps : ℝ} (he : 0 ≤ eps) :
    w.freeHullDecision eps = .rejected ↔ w.sourceChanges = ∅ := by
  rw [sourceChanges_eq_empty_iff]
  by_cases hne : w.FreeEmpty
  · simp [freeHullDecision, hne]
  · rw [freeHullDecision_of_nonempty hne, verdict_rejected_iff]
    exact iff_of_false (fun h => h ⟨hullLower_le_hullUpper hne, he⟩) hne

/-- Exactness of Accept: accept iff some source fits and every fitting source has
`|ΔV| ≤ eps`. -/
theorem freeHullDecision_accept_iff {eps : ℝ} (he : 0 ≤ eps) :
    w.freeHullDecision eps = .accept ↔
      w.sourceChanges.Nonempty ∧ ∀ x ∈ w.sourceChanges, |x| ≤ eps := by
  rw [sourceChanges_eq_range]
  constructor
  · intro h
    have hne : ¬ w.FreeEmpty := by
      intro hf; simp [freeHullDecision, hf] at h
    rw [freeHullDecision_of_nonempty hne] at h
    exact ⟨(range_nonempty_iff w).mpr ((exists_consistent_iff w).mpr hne),
      fun x hx => accept_sound h x (w.range_subset_hull hx)⟩
  · rintro ⟨hR, hall⟩
    have hne : ¬ w.FreeEmpty := (exists_consistent_iff w).mp ((range_nonempty_iff w).mp hR)
    rw [freeHullDecision_of_nonempty hne]
    obtain ⟨hL, hU⟩ := hull_bounds hne
    exact accept_complete_on_hull hR hL hU he hall

theorem freeHullDecision_accept_sound {eps : ℝ} (h : w.freeHullDecision eps = .accept)
    {ι : Type*} [Fintype ι] (p : Weights ι) (r s : ι → ℝ) (hs : w.Admits p r s) :
    |p.change r s| ≤ eps := by
  have hne : ¬ w.FreeEmpty := by
    intro hf; simp [freeHullDecision, hf] at h
  rw [freeHullDecision_of_nonempty hne] at h
  exact accept_sound h _ (w.range_subset_hull hs.change_mem)

theorem freeHullDecision_violation_sound {eps : ℝ} (h : w.freeHullDecision eps = .violation)
    {ι : Type*} [Fintype ι] (p : Weights ι) (r s : ι → ℝ) (hs : w.Admits p r s) :
    eps < |p.change r s| := by
  have hne : ¬ w.FreeEmpty := by
    intro hf; simp [freeHullDecision, hf] at h
  rw [freeHullDecision_of_nonempty hne] at h
  exact violation_sound h _ (w.range_subset_hull hs.change_mem)

/-- What Violation misses: if every source violates and the verdict is not Violation, an end
of `[hullLower, hullUpper]` equals `± eps` and no source attains it. -/
theorem freeHullDecision_violation_gap {eps : ℝ} (he : 0 ≤ eps)
    (hR : w.sourceChanges.Nonempty) (hall : ∀ x ∈ w.sourceChanges, eps < |x|)
    (hnv : w.freeHullDecision eps ≠ .violation) :
    (w.hullUpper = -eps ∧ w.hullUpper ∉ w.sourceChanges) ∨
      (w.hullLower = eps ∧ w.hullLower ∉ w.sourceChanges) := by
  rw [sourceChanges_eq_range] at hR hall ⊢
  have hne : ¬ w.FreeEmpty := (exists_consistent_iff w).mp ((range_nonempty_iff w).mp hR)
  rw [freeHullDecision_of_nonempty hne] at hnv
  have hLU := hullLower_le_hullUpper hne
  have hnot : -eps ≤ w.hullUpper ∧ w.hullLower ≤ eps := by
    by_contra hc
    rw [not_and_or] at hc
    push Not at hc
    exact hnv (verdict_violation_iff.mpr ⟨⟨hLU, he⟩, hc⟩)
  by_cases hU : w.hullUpper = -eps
  · by_cases hUm : w.hullUpper ∈ w.range
    · have := hall _ hUm; rw [hU, abs_neg, abs_of_nonneg he] at this; exact absurd this (lt_irrefl _)
    · exact Or.inl ⟨hU, hUm⟩
  by_cases hL : w.hullLower = eps
  · by_cases hLm : w.hullLower ∈ w.range
    · have := hall _ hLm; rw [hL, abs_of_nonneg he] at this; exact absurd this (lt_irrefl _)
    · exact Or.inr ⟨hL, hLm⟩
  exfalso
  have hU' : -eps < w.hullUpper := lt_of_le_of_ne hnot.1 (Ne.symm hU)
  have hL' : w.hullLower < eps := lt_of_le_of_ne hnot.2 hL
  by_cases hdeg : w.bNear ^ 2 < w.dHi
  · have hn : w.Nondegenerate := by
      simp only [FreeEmpty, not_or] at hne; exact ⟨not_not.mp hne.1, hdeg⟩
    have hIoo := Ioo_subset_range hn
    simp only [hullLower, hullUpper, if_pos hdeg] at hU' hL' hLU
    rcases hLU.lt_or_eq with hlt | heq
    · set lo := max w.freeLower (-eps)
      set hi := min w.freeUpper eps
      by_cases hgap : lo < hi
      · have hx : (lo + hi) / 2 ∈ w.range := hIoo
          ⟨by linarith [le_max_left w.freeLower (-eps)], by linarith [min_le_left w.freeUpper eps]⟩
        have := hall _ hx
        have hb : |(lo + hi) / 2| < eps := abs_lt.mpr ⟨by linarith [le_max_right w.freeLower (-eps)],
          by linarith [min_le_right w.freeUpper eps]⟩
        linarith
      · push Not at hgap
        have hL0 : w.freeLower < 0 := by
          by_contra h0; push Not at h0
          have e1 : lo = w.freeLower := max_eq_left (by linarith)
          have e2 : w.freeLower < hi := lt_min hlt hL'
          linarith
        have hU0 : 0 < w.freeUpper := by
          by_contra h0; push Not at h0
          have e1 : hi = w.freeUpper := min_eq_left (by linarith)
          have e2 : lo < w.freeUpper := max_lt hlt hU'
          linarith
        have h0 : (0 : ℝ) ∈ w.range := hIoo ⟨hL0, hU0⟩
        have := hall _ h0
        rw [abs_zero] at this
        linarith
    · obtain ⟨x, hx⟩ := hR
      have hx' := w.range_subset_Icc hx
      have hxL : x = w.freeLower := le_antisymm (heq ▸ hx'.2) hx'.1
      have := hall _ hx
      rw [hxL] at this
      rcases lt_abs.mp this with h | h
      · linarith
      · linarith
  · push Not at hdeg
    obtain ⟨x, hx⟩ := hR
    have := hall _ hx
    rw [range_subset_zero_of_degenerate hdeg hx, abs_zero] at this
    linarith

theorem freeHullDecision_violation_of_attained {eps : ℝ} (he : 0 ≤ eps)
    (hall : ∀ x ∈ w.sourceChanges, eps < |x|) (hlo : w.hullLower ∈ w.sourceChanges)
    (hhi : w.hullUpper ∈ w.sourceChanges) : w.freeHullDecision eps = .violation := by
  by_contra hnv
  rcases freeHullDecision_violation_gap he ⟨_, hlo⟩ hall hnv with h | h
  · exact h.2 hhi
  · exact h.2 hlo

end Witness

end
end Navier.Semantics.FreeSurfaceExposureCovarianceHull

-- axiom guards (generated)

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.g_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.g_eq

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.clampTo_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.clampTo_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.clampTo_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.clampTo_cases

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.g_le_clamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.g_le_clamp

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.affine_le_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.affine_le_max

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.min_le_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.min_le_affine

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.min_le_concave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.min_le_concave

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.g_le_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.g_le_max

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.min_vertices_le_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.min_vertices_le_g

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.g_le_max_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.g_le_max_attained

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.bNear_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.bNear_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.bNear_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.bNear_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.eq_bNear_of_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.eq_bNear_of_sq_eq

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.cut_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.cut_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.cut_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.cut_subset

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.cut_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.cut_sq_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Consistent.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Consistent.closed

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Closed.consistent_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Closed.consistent_of_pos

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Closed.consistent_of_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Closed.consistent_of_cross

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Closed.cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Closed.cut

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Closed.change_le_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Closed.change_le_upper

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.upper_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.upper_attained

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.phi_eq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.phi_eq_of_le

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.phi_eq_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.phi_eq_of_ge

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.lowerAt_le_phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.lowerAt_le_phi

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Closed.lower_le_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Closed.lower_le_change

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.lower_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.lower_attained

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.seg_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.seg_mem

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Closed.segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Closed.segment

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Closed.path_subset_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Closed.path_subset_range

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Nondegenerate.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Nondegenerate.point

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.range_subset_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.range_subset_Icc

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Ioo_subset_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.Ioo_subset_range

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.bounds_of_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.bounds_of_between

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.free_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.free_hull

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeUpper_mem_range_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeUpper_mem_range_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeLower_mem_range_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeLower_mem_range_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.range_subset_zero_of_degenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.range_subset_zero_of_degenerate

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.consistent_iff_of_degenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.consistent_iff_of_degenerate

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.exists_consistent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.exists_consistent_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.sourceChanges_eq_empty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.sourceChanges_eq_empty_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.range_subset_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.range_subset_hull

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.hull_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.hull_bounds

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeHullDecision_of_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeHullDecision_of_nonempty

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.hullLower_le_hullUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.hullLower_le_hullUpper

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeHullDecision_rejected_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeHullDecision_rejected_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeHullDecision_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeHullDecision_accept_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeHullDecision_accept_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeHullDecision_accept_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeHullDecision_violation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeHullDecision_violation_sound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeHullDecision_violation_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeHullDecision_violation_gap

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeHullDecision_violation_of_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceHull.Witness.freeHullDecision_violation_of_attained
