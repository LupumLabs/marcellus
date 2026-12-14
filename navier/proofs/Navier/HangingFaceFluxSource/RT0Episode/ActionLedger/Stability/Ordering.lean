import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Family
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Route

/-! # Ordered routes and the position question

Two routes to the endpoint, two answers.

One-coordinate class (`StopCalibration`, metric `[[a, b], [b, c]](x₁)`), for momenta admissible
in the sense of `Route.Admissible`. The calibrated slope
`u_s = max 0 (root s)` is monotone in the momentum `s`, strictly where it is positive, since
`root` inverts the strictly increasing `F_u`. So the calibrated graphs `Y_s(x₁) = ∫₀^{x₁} u_s`
are ordered, their gap is nondecreasing in `x₁`, and it never exceeds the gap of the end
ordinates: the graph ordinate is `1`-Lipschitz in the end ordinate, whatever the derivative of
the momentum-to-endpoint map `s ↦ Y_s(1)`. That map is strictly increasing wherever it is
positive; where it starts to be positive a free piece is born, possibly at a critical point of
the threshold, and the gap bound holds there as well. The landed uniqueness identifies a
calibrated route with the minimizer at unit rise only.

Abstract non-crossing. If admissible graphs are closed under pointwise `min` and `max`, the
length satisfies the cut-and-paste identity `len (min f g) + len (max f g) = len f + len g`,
and minimizers are unique, then minimizing graphs with ordered end values at both ends are
ordered. If moreover vertical translation preserves admissibility and length and minimizers
are unique for all end values, then at a fixed start value graph ordinates are `1`-Lipschitz
in the end ordinate. Without translation invariance ordering gives no rate.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability

open StopCalibration StopCalibration.Slope StopCalibration.Route

noncomputable section

variable {a b c : ℝ → ℝ} {s₁ s₂ : ℝ}

theorem root_mono {a b c : ℝ} (h : Elliptic a b c) {s₁ s₂ : ℝ} (h₁ : s₁ ^ 2 < c) (h₂ : s₂ ^ 2 < c)
    (le : s₁ ≤ s₂) : root a b c s₁ ≤ root a b c s₂ := by
  by_contra hlt
  push Not at hlt
  have := h.momentum_strictMono hlt
  rw [h.momentum_root h₁, h.momentum_root h₂] at this
  linarith

theorem root_strictMono {a b c : ℝ} (h : Elliptic a b c) {s₁ s₂ : ℝ} (h₁ : s₁ ^ 2 < c)
    (h₂ : s₂ ^ 2 < c) (lt : s₁ < s₂) : root a b c s₁ < root a b c s₂ := by
  rcases (root_mono h h₁ h₂ lt.le).lt_or_eq with p | p
  · exact p
  · have := congrArg (momentum a b c) p
    rw [h.momentum_root h₁, h.momentum_root h₂] at this
    linarith

/-- The calibrated slope is monotone in the momentum. -/
theorem slopeAt_mono (h₁ : Route.Admissible a b c s₁) (h₂ : Route.Admissible a b c s₂)
    (le : s₁ ≤ s₂)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : slopeAt a b c s₁ x ≤ slopeAt a b c s₂ x :=
  max_le_max le_rfl (root_mono (h₁.elliptic x hx) (h₁.below x hx) (h₂.below x hx) le)

/-- S7 (a), graph form. For admissible momenta `s₁ ≤ s₂` the calibrated graphs are ordered and
their gap is nondecreasing, so on `[0, 1]`
`0 ≤ Y_{s₂}(x) - Y_{s₁}(x) ≤ Y_{s₂}(1) - Y_{s₁}(1)`. -/
theorem height_gap (h₁ : Route.Admissible a b c s₁) (h₂ : Route.Admissible a b c s₂) (le : s₁ ≤ s₂)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ height a b c s₂ x - height a b c s₁ x ∧
      height a b c s₂ x - height a b c s₁ x ≤ height a b c s₂ 1 - height a b c s₁ 1 := by
  have clamp (y : ℝ) : max 0 (min 1 y) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have f₁ := frozen_continuous h₁.slope_continuousOn
  have f₂ := frozen_continuous h₂.slope_continuousOn
  have pt (y : ℝ) : 0 ≤ frozen (slopeAt a b c s₂) y - frozen (slopeAt a b c s₁) y :=
    sub_nonneg.2 (slopeAt_mono h₁ h₂ le (clamp y))
  have gap (z : ℝ) : height a b c s₂ z - height a b c s₁ z =
      ∫ y in (0 : ℝ)..z, (frozen (slopeAt a b c s₂) y - frozen (slopeAt a b c s₁) y) := by
    rw [intervalIntegral.integral_sub (f₂.intervalIntegrable _ _) (f₁.intervalIntegrable _ _)]
    rfl
  have i := (f₂.sub f₁).intervalIntegrable (μ := volume)
  refine ⟨?_, ?_⟩
  · rw [gap]
    exact intervalIntegral.integral_nonneg hx.1 fun y _ => pt y
  · rw [gap, gap, ← intervalIntegral.integral_add_adjacent_intervals (i 0 x) (i x 1)]
    have : 0 ≤ ∫ y in x..1, (frozen (slopeAt a b c s₂) y - frozen (slopeAt a b c s₁) y) :=
      intervalIntegral.integral_nonneg hx.2 fun y _ => pt y
    linarith

/-- S7 (b). The momentum-to-endpoint map `s ↦ Y_s(1) = ∫₀¹ u_s` is strictly increasing wherever
its value is positive: if `s₁ < s₂` and `Y_{s₂}(1) > 0` then `Y_{s₁}(1) < Y_{s₂}(1)`. -/
theorem rise_strict (h₁ : Route.Admissible a b c s₁) (h₂ : Route.Admissible a b c s₂) (lt : s₁ < s₂)
    (pos : 0 < ∫ x in (0 : ℝ)..1, slopeAt a b c s₂ x) :
    ∫ x in (0 : ℝ)..1, slopeAt a b c s₁ x < ∫ x in (0 : ℝ)..1, slopeAt a b c s₂ x := by
  -- Some point carries a positive slope.
  obtain ⟨x₀, hx₀, p₀⟩ : ∃ x₀ ∈ Icc (0 : ℝ) 1, 0 < slopeAt a b c s₂ x₀ := by
    by_contra hno
    push Not at hno
    have : ∫ x in (0 : ℝ)..1, slopeAt a b c s₂ x ≤ 0 := by
      have := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        (h₂.slope_continuousOn.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
        (intervalIntegrable_const (c := (0 : ℝ))) fun x hx => hno x hx
      simpa using this
    linarith
  have r₂ : 0 < root (a x₀) (b x₀) (c x₀) s₂ := by
    rcases le_or_gt (root (a x₀) (b x₀) (c x₀) s₂) 0 with q | q
    · have : slopeAt a b c s₂ x₀ = 0 := max_eq_left q
      linarith
    · exact q
  have strict : slopeAt a b c s₁ x₀ < slopeAt a b c s₂ x₀ := by
    have := root_strictMono (h₁.elliptic x₀ hx₀) (h₁.below x₀ hx₀) (h₂.below x₀ hx₀) lt
    simp only [slopeAt, Slope.slope]
    rw [max_eq_right r₂.le]
    exact max_lt r₂ this
  have i₁ := (h₁.slope_continuousOn.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
    (μ := volume) (a := 0) (b := 1)
  have i₂ := (h₂.slope_continuousOn.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
    (μ := volume) (a := 0) (b := 1)
  have p := intervalIntegral.integral_pos zero_lt_one
    (h₂.slope_continuousOn.sub h₁.slope_continuousOn)
    (fun x hx => sub_nonneg.2 (slopeAt_mono h₁ h₂ lt.le (Ioc_subset_Icc_self hx)))
    ⟨x₀, hx₀, sub_pos.2 strict⟩
  rw [intervalIntegral.integral_sub i₂ i₁] at p
  linarith

/-! ## Abstract non-crossing -/

/-- `y` minimizes `len` over admissible graphs with end values `p` at `a` and `q` at `d`. -/
def MinimizesBetween (adm : (ℝ → ℝ) → Prop) (len : (ℝ → ℝ) → ℝ) (a d p q : ℝ)
    (y : ℝ → ℝ) : Prop :=
  adm y ∧ y a = p ∧ y d = q ∧ ∀ z, adm z → z a = p → z d = q → len y ≤ len z

/-- Minimizers for the end values `p, q` are unique on `[a, d]`. -/
def UniqueBetween (adm : (ℝ → ℝ) → Prop) (len : (ℝ → ℝ) → ℝ) (a d p q : ℝ) : Prop :=
  ∀ y z, MinimizesBetween adm len a d p q y → MinimizesBetween adm len a d p q z →
    ∀ s ∈ Icc a d, y s = z s

/-- S8. With `min`/`max` closure, the cut-and-paste identity and uniqueness for the lower end
values, minimizing graphs with ordered end values are ordered on `[a, d]`. -/
theorem non_crossing {adm : (ℝ → ℝ) → Prop} {len : (ℝ → ℝ) → ℝ} {a d p₁ q₁ p₂ q₂ : ℝ}
    (closed : ∀ f g, adm f → adm g →
      adm (fun s => min (f s) (g s)) ∧ adm (fun s => max (f s) (g s)))
    (paste : ∀ f g, adm f → adm g →
      len (fun s => min (f s) (g s)) + len (fun s => max (f s) (g s)) = len f + len g)
    (unique : UniqueBetween adm len a d p₁ q₁) (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂)
    {y₁ y₂ : ℝ → ℝ} (h₁ : MinimizesBetween adm len a d p₁ q₁ y₁)
    (h₂ : MinimizesBetween adm len a d p₂ q₂ y₂) : ∀ s ∈ Icc a d, y₁ s ≤ y₂ s := by
  obtain ⟨a₁, s₁, e₁, m₁⟩ := h₁
  obtain ⟨a₂, s₂, e₂, m₂⟩ := h₂
  obtain ⟨amin, amax⟩ := closed y₁ y₂ a₁ a₂
  have lo := m₁ _ amin (by simp [s₁, s₂, hp]) (by simp [e₁, e₂, hq])
  have hi := m₂ _ amax (by simp [s₁, s₂, hp]) (by simp [e₁, e₂, hq])
  have sum := paste y₁ y₂ a₁ a₂
  have minimizer : MinimizesBetween adm len a d p₁ q₁ (fun s => min (y₁ s) (y₂ s)) :=
    ⟨amin, by simp [s₁, s₂, hp], by simp [e₁, e₂, hq], fun z hz za zd => by
      linarith [m₁ z hz za zd]⟩
  intro s hs
  have := unique _ _ ⟨a₁, s₁, e₁, m₁⟩ minimizer s hs
  rw [this]
  exact min_le_right _ _

/-- S8, consequence. If vertical translation preserves admissibility and length and minimizers
are unique for all end values, then minimizing graphs from the same start value `p` to end
values `q₁ ≤ q₂` satisfy `0 ≤ y₂ - y₁ ≤ q₂ - q₁` on `[a, d]`. -/
theorem translation_lipschitz {adm : (ℝ → ℝ) → Prop} {len : (ℝ → ℝ) → ℝ} {a d p q₁ q₂ : ℝ}
    (closed : ∀ f g, adm f → adm g →
      adm (fun s => min (f s) (g s)) ∧ adm (fun s => max (f s) (g s)))
    (paste : ∀ f g, adm f → adm g →
      len (fun s => min (f s) (g s)) + len (fun s => max (f s) (g s)) = len f + len g)
    (shift : ∀ f (k : ℝ), adm f → adm (fun s => f s + k) ∧ len (fun s => f s + k) = len f)
    (unique : ∀ p q, UniqueBetween adm len a d p q) (hq : q₁ ≤ q₂)
    {y₁ y₂ : ℝ → ℝ} (h₁ : MinimizesBetween adm len a d p q₁ y₁)
    (h₂ : MinimizesBetween adm len a d p q₂ y₂) :
    ∀ s ∈ Icc a d, 0 ≤ y₂ s - y₁ s ∧ y₂ s - y₁ s ≤ q₂ - q₁ := by
  set k := q₂ - q₁
  have k0 : 0 ≤ k := sub_nonneg.2 hq
  -- The translate of `y₁` minimizes for the end values `p + k, q₂`.
  have back : ∀ f, adm f → adm (fun s => f s - k) ∧ len (fun s => f s - k) = len f := by
    intro f hf
    have := shift f (-k) hf
    simpa only [← sub_eq_add_neg] using this
  have hk : MinimizesBetween adm len a d (p + k) q₂ (fun s => y₁ s + k) := by
    obtain ⟨a₁, s₁, e₁, m₁⟩ := h₁
    refine ⟨(shift y₁ k a₁).1, by simp [s₁], by simp [e₁, k], fun z hz za zd => ?_⟩
    have := m₁ (fun s => z s - k) (back z hz).1 (by simp [za]) (by simp [zd, k])
    rw [(shift y₁ k a₁).2, ← (back z hz).2]
    exact this
  have lo := non_crossing closed paste (unique p q₁) le_rfl hq h₁ h₂
  have hi := non_crossing closed paste (unique p q₂) (by linarith) le_rfl h₂ hk
  intro s hs
  constructor
  · linarith [lo s hs]
  · have := hi s hs
    linarith

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability
