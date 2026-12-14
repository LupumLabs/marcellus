import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.Polygon

/-! # From the separable problem to the flattened one

For `a`, `c` continuous and positive on `[0, 1]`, a minimizer of `∫ a(x₁) x₁'² + c(x₂) x₂'²` over
absolutely continuous forward paths with integrable action in a state set `D` of the unit square,
with fixed ends, flattens to a slab minimizer of `∫ |w'|²` in the flattened set: flattening
preserves the action and the rate signs (`flatten_action`), and every flattened competitor pulls
back (`unflatten_path`). For a polygon the flattened set is the region between the flattened chains,
so `polygon_pieces` counts the pieces of the original minimizer: on each piece its flattening is
affine and it is interior at interior times, or on a wall, or it is stopped, or it stays on one face
line.
-/

open Polynomial MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable

open PotentialLower (Coord rate AC)

noncomputable section

/-- The flattening is injective on the unit square. -/
theorem flatten_injective {a c : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1))
    (hc : ContinuousOn c (Icc 0 1)) (pa : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a x)
    (pc : ∀ x ∈ Icc (0 : ℝ) 1, 0 < c x) {x y : Coord}
    (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (h : ((∫ z in (0 : ℝ)..x.1, Real.sqrt (a z)), ∫ z in (0 : ℝ)..x.2, Real.sqrt (c z)) =
      ((∫ z in (0 : ℝ)..y.1, Real.sqrt (a z)), ∫ z in (0 : ℝ)..y.2, Real.sqrt (c z))) : x = y := by
  have Pa := positive_sqrt ha pa
  have Pc := positive_sqrt hc pc
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only at h₁ h₂
  rw [← flat_eq hx.1, ← flat_eq hy.1] at h₁
  rw [← flat_eq hx.2, ← flat_eq hy.2] at h₂
  exact Prod.ext (Pa.strictMono.injective h₁) (Pc.strictMono.injective h₂)

/-- Headline (flattened minimizers). Let `a`, `c` be continuous and positive on `[0, 1]`, `D` a
subset of the unit square, and `Ω` a subset of `[0, F_a(1)] × [0, F_c(1)]` containing exactly the
flattenings of the points of `D`. If `r` minimizes `∫ a(x₁) x₁'² + c(x₂) x₂'²` among absolutely
continuous forward paths in `D` with integrable action and its ends, then its flattening is a slab
minimizer in `Ω`. -/
theorem flatten_minimal {a c : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1))
    (hc : ContinuousOn c (Icc 0 1)) (pa : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a x)
    (pc : ∀ x ∈ Icc (0 : ℝ) 1, 0 < c x) {D Ω : Set Coord}
    (hD : D ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hΩ : Ω ⊆ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)) ×ˢ
      Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (c y)))
    (hDΩ : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (x ∈ D ↔ ((∫ z in (0 : ℝ)..x.1, Real.sqrt (a z)), ∫ z in (0 : ℝ)..x.2, Real.sqrt (c z)) ∈ Ω))
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {r : ℝ → Coord} (hr : AC r t₀ t₁) (inD : ∀ t ∈ Icc t₀ t₁, r t ∈ D)
    (fwd : ∀ᵐ t ∂volume.restrict (Ioc t₀ t₁), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (fin : IntegrableOn (fun t => a (r t).1 * (rate r t).1 ^ 2 + c (r t).2 * (rate r t).2 ^ 2)
      (Ioc t₀ t₁))
    (min : ∀ r' : ℝ → Coord, AC r' t₀ t₁ → (∀ t ∈ Icc t₀ t₁, r' t ∈ D) →
      (∀ᵐ t ∂volume.restrict (Ioc t₀ t₁), 0 ≤ (rate r' t).1 ∧ 0 ≤ (rate r' t).2) →
      IntegrableOn (fun t => a (r' t).1 * (rate r' t).1 ^ 2 + c (r' t).2 * (rate r' t).2 ^ 2)
        (Ioc t₀ t₁) → r' t₀ = r t₀ → r' t₁ = r t₁ →
      ∫ t in t₀..t₁, (a (r t).1 * (rate r t).1 ^ 2 + c (r t).2 * (rate r t).2 ^ 2) ≤
        ∫ t in t₀..t₁, (a (r' t).1 * (rate r' t).1 ^ 2 + c (r' t).2 * (rate r' t).2 ^ 2))
    {w : ℝ → Coord} (hw : ∀ t ∈ Icc t₀ t₁, w t =
      ((∫ y in (0 : ℝ)..(r t).1, Real.sqrt (a y)), ∫ y in (0 : ℝ)..(r t).2, Real.sqrt (c y))) :
    Minimal Ω t₀ t₁ w := by
  have sq (t : ℝ) (h : t ∈ Icc t₀ t₁) := hD (inD t h)
  obtain ⟨acw, pt, iff, eq⟩ := flatten_action ha hc pa pc ht hr sq hw
  have adm : Admissible Ω t₀ t₁ w := by
    refine ⟨acw, fun t h => ?_, ?_, iff.1 fin, ht⟩
    · rw [hw t h]
      exact (hDΩ _ (sq t h)).1 (inD t h)
    · filter_upwards [pt, fwd] with t h₁ h₂
      exact ⟨h₁.2.1.2 h₂.1, h₁.2.2.1.2 h₂.2⟩
  refine ⟨adm, fun w' hw' e₀ e₁ => ?_⟩
  obtain ⟨r', acr', squ, hwu⟩ := unflatten_path ha hc pa pc hw'.ac fun t h =>
    hΩ (hw'.mem t (by rwa [uIcc_of_le ht] at h))
  have sq' (t : ℝ) (h : t ∈ Icc t₀ t₁) := squ t (by rwa [uIcc_of_le ht])
  have hw'r (t : ℝ) (h : t ∈ Icc t₀ t₁) := hwu t (by rwa [uIcc_of_le ht])
  obtain ⟨-, pt', iff', eq'⟩ := flatten_action ha hc pa pc ht acr' sq' hw'r
  have inD' (t : ℝ) (h : t ∈ Icc t₀ t₁) : r' t ∈ D := by
    refine (hDΩ _ (sq' t h)).2 ?_
    rw [← hw'r t h]
    exact hw'.mem t h
  have end₀ : r' t₀ = r t₀ := flatten_injective ha hc pa pc (sq' t₀ ⟨le_rfl, ht⟩)
    (sq t₀ ⟨le_rfl, ht⟩) (by rw [← hw'r _ ⟨le_rfl, ht⟩, ← hw _ ⟨le_rfl, ht⟩, e₀])
  have end₁ : r' t₁ = r t₁ := flatten_injective ha hc pa pc (sq' t₁ ⟨ht, le_rfl⟩)
    (sq t₁ ⟨ht, le_rfl⟩) (by rw [← hw'r _ ⟨ht, le_rfl⟩, ← hw _ ⟨ht, le_rfl⟩, e₁])
  have fwd' : ∀ᵐ t ∂volume.restrict (Ioc t₀ t₁), 0 ≤ (rate r' t).1 ∧ 0 ≤ (rate r' t).2 := by
    filter_upwards [pt', hw'.forward] with t h₁ h₂
    exact ⟨h₁.2.1.1 h₂.1, h₁.2.2.1.1 h₂.2⟩
  have key := min r' acr' inD' fwd' (iff'.2 hw'.finite) end₀ end₁
  rw [eq, eq'] at key
  exact key

/-- The timed version of `flatten_minimal`. If `r` minimizes `∫ a(x₁) x₁'² + c(x₂) x₂'²` among
absolutely continuous forward paths with integrable action and its ends that lie in `D₁` up to `τ`,
in `D₂` after it, and meet `Z` at `τ`, then its flattening minimizes `∫ |w'|²` over the flattened
timed class, so (`TwoSlab.minimal`) it is a slab minimizer on each slab. -/
theorem flatten_timed_minimal {a c : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 1))
    (hc : ContinuousOn c (Icc 0 1)) (pa : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a x)
    (pc : ∀ x ∈ Icc (0 : ℝ) 1, 0 < c x) {D₁ D₂ Z Ω₁ Ω₂ Z' : Set Coord}
    (hD₁ : D₁ ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (hD₂ : D₂ ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hΩ₁ : Ω₁ ⊆ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)) ×ˢ
      Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (c y)))
    (hΩ₂ : Ω₂ ⊆ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)) ×ˢ
      Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (c y)))
    (h₁ : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (x ∈ D₁ ↔
        ((∫ z in (0 : ℝ)..x.1, Real.sqrt (a z)), ∫ z in (0 : ℝ)..x.2, Real.sqrt (c z)) ∈ Ω₁))
    (h₂ : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (x ∈ D₂ ↔
        ((∫ z in (0 : ℝ)..x.1, Real.sqrt (a z)), ∫ z in (0 : ℝ)..x.2, Real.sqrt (c z)) ∈ Ω₂))
    (hZ : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (x ∈ Z ↔ ((∫ z in (0 : ℝ)..x.1, Real.sqrt (a z)), ∫ z in (0 : ℝ)..x.2, Real.sqrt (c z)) ∈ Z'))
    {t₀ τ t₁ : ℝ} (h₀ : t₀ ≤ τ) (h₁' : τ ≤ t₁) {r : ℝ → Coord} (hr : AC r t₀ t₁)
    (in₁ : ∀ t ∈ Icc t₀ τ, r t ∈ D₁) (in₂ : ∀ t ∈ Icc τ t₁, r t ∈ D₂) (hit : r τ ∈ Z)
    (fwd : ∀ᵐ t ∂volume.restrict (Ioc t₀ t₁), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (fin : IntegrableOn (fun t => a (r t).1 * (rate r t).1 ^ 2 + c (r t).2 * (rate r t).2 ^ 2)
      (Ioc t₀ t₁))
    (min : ∀ r' : ℝ → Coord, AC r' t₀ t₁ → (∀ t ∈ Icc t₀ τ, r' t ∈ D₁) →
      (∀ t ∈ Icc τ t₁, r' t ∈ D₂) → r' τ ∈ Z →
      (∀ᵐ t ∂volume.restrict (Ioc t₀ t₁), 0 ≤ (rate r' t).1 ∧ 0 ≤ (rate r' t).2) →
      IntegrableOn (fun t => a (r' t).1 * (rate r' t).1 ^ 2 + c (r' t).2 * (rate r' t).2 ^ 2)
        (Ioc t₀ t₁) → r' t₀ = r t₀ → r' t₁ = r t₁ →
      ∫ t in t₀..t₁, (a (r t).1 * (rate r t).1 ^ 2 + c (r t).2 * (rate r t).2 ^ 2) ≤
        ∫ t in t₀..t₁, (a (r' t).1 * (rate r' t).1 ^ 2 + c (r' t).2 * (rate r' t).2 ^ 2))
    {w : ℝ → Coord} (hw : ∀ t ∈ Icc t₀ t₁, w t =
      ((∫ y in (0 : ℝ)..(r t).1, Real.sqrt (a y)), ∫ y in (0 : ℝ)..(r t).2, Real.sqrt (c y))) :
    Minimal Ω₁ t₀ τ w ∧ Minimal Ω₂ τ t₁ w := by
  have ht : t₀ ≤ t₁ := h₀.trans h₁'
  have sq (t : ℝ) (h : t ∈ Icc t₀ t₁) : r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rcases le_total t τ with h' | h'
    · exact hD₁ (in₁ t ⟨h.1, h'⟩)
    · exact hD₂ (in₂ t ⟨h', h.2⟩)
  obtain ⟨acw, pt, iff, eq⟩ := flatten_action ha hc pa pc ht hr sq hw
  have two : TwoSlab Ω₁ Ω₂ Z' t₀ τ t₁ w := by
    refine ⟨acw, fun t h => ?_, fun t h => ?_, ?_, ?_, iff.1 fin, h₀, h₁'⟩
    · rw [hw t ⟨h.1, h.2.trans h₁'⟩]
      exact (h₁ _ (sq t ⟨h.1, h.2.trans h₁'⟩)).1 (in₁ t h)
    · rw [hw t ⟨h₀.trans h.1, h.2⟩]
      exact (h₂ _ (sq t ⟨h₀.trans h.1, h.2⟩)).1 (in₂ t h)
    · rw [hw τ ⟨h₀, h₁'⟩]
      exact (hZ _ (sq τ ⟨h₀, h₁'⟩)).1 hit
    · filter_upwards [pt, fwd] with t p₁ p₂
      exact ⟨p₁.2.1.2 p₂.1, p₁.2.2.1.2 p₂.2⟩
  refine TwoSlab.minimal two fun w' hw' e₀ e₁ => ?_
  have box (t : ℝ) (h : t ∈ Icc t₀ t₁) :
      w' t ∈ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)) ×ˢ
        Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (c y)) := by
    rcases le_total t τ with h' | h'
    · exact hΩ₁ (hw'.first t ⟨h.1, h'⟩)
    · exact hΩ₂ (hw'.second t ⟨h', h.2⟩)
  obtain ⟨r', acr', squ, hwu⟩ := unflatten_path ha hc pa pc hw'.ac fun t h =>
    box t (by rwa [uIcc_of_le ht] at h)
  have sq' (t : ℝ) (h : t ∈ Icc t₀ t₁) := squ t (by rwa [uIcc_of_le ht])
  have hw'r (t : ℝ) (h : t ∈ Icc t₀ t₁) := hwu t (by rwa [uIcc_of_le ht])
  obtain ⟨-, pt', iff', eq'⟩ := flatten_action ha hc pa pc ht acr' sq' hw'r
  have end₀ : r' t₀ = r t₀ := flatten_injective ha hc pa pc (sq' t₀ ⟨le_rfl, ht⟩)
    (sq t₀ ⟨le_rfl, ht⟩) (by rw [← hw'r _ ⟨le_rfl, ht⟩, ← hw _ ⟨le_rfl, ht⟩, e₀])
  have end₁ : r' t₁ = r t₁ := flatten_injective ha hc pa pc (sq' t₁ ⟨ht, le_rfl⟩)
    (sq t₁ ⟨ht, le_rfl⟩) (by rw [← hw'r _ ⟨ht, le_rfl⟩, ← hw _ ⟨ht, le_rfl⟩, e₁])
  have fwd' : ∀ᵐ t ∂volume.restrict (Ioc t₀ t₁), 0 ≤ (rate r' t).1 ∧ 0 ≤ (rate r' t).2 := by
    filter_upwards [pt', hw'.forward] with t p₁ p₂
    exact ⟨p₁.2.1.1 p₂.1, p₁.2.2.1.1 p₂.2⟩
  have key := min r' acr'
    (fun t h => (h₁ _ (sq' t ⟨h.1, h.2.trans h₁'⟩)).2 (by
      rw [← hw'r t ⟨h.1, h.2.trans h₁'⟩]; exact hw'.first t h))
    (fun t h => (h₂ _ (sq' t ⟨h₀.trans h.1, h.2⟩)).2 (by
      rw [← hw'r t ⟨h₀.trans h.1, h.2⟩]; exact hw'.second t h))
    ((hZ _ (sq' τ ⟨h₀, h₁'⟩)).2 (by rw [← hw'r τ ⟨h₀, h₁'⟩]; exact hw'.contact))
    fwd' (iff'.2 hw'.finite) end₀ end₁
  rw [eq, eq'] at key
  exact key

/-- The refined cut bound is within the report's piece count `3(f + 1)(4n + 1) + 1` with
`f = |U| + |L|` and any `n ≥ max(1, n₁ + n₂)`. -/
theorem report_bound {a b n₁ n₂ n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : n₁ + n₂ ≤ n)
    (hn : 1 ≤ n) :
    4 * (2 + 2 * a + a * (2 * n₁ + 2 * n₂ - 2)) + 4 * (2 + 2 * b + b * (2 * n₁ + 2 * n₂ - 2)) + 4 +
      1 ≤ 3 * (a + b + 1) * (4 * n + 1) + 1 := by
  have key (x : ℕ) : 2 * x + x * (2 * n₁ + 2 * n₂ - 2) ≤ 2 * x * n := by
    rcases Nat.eq_zero_or_pos (n₁ + n₂) with h | h
    · have : 2 * n₁ + 2 * n₂ - 2 = 0 := by omega
      rw [this, mul_zero, add_zero]
      nlinarith
    · have e : 2 * n₁ + 2 * n₂ - 2 + 2 = 2 * (n₁ + n₂) := by omega
      have : x * (2 * n₁ + 2 * n₂ - 2) + x * 2 = x * (2 * (n₁ + n₂)) := by rw [← mul_add, e]
      nlinarith [Nat.mul_le_mul_left x hm]
  have ka := key a
  have kb := key b
  nlinarith

/-- Headline (pieces of a separable route). Let `a = P₁/Q₁` and `c = P₂/Q₂` on `[0, 1]` with
positive polynomials of degrees at most `n₁`, `n₂`, let `ψ` invert `F_a = ∫₀ √a`, and let
`D = {x : x₁ ∈ [p, q], max_{i ∈ L} ℓ'_i(x₁) ≤ x₂ ≤ min_{j ∈ U} ℓ_j(x₁)}` lie in the unit square with
`max < min` on `(p, q)`. Let `r` minimize `∫ a(x₁) x₁'² + c(x₂) x₂'²` among absolutely continuous
forward paths in `D` on `[t₀, t₁]` with integrable action and its ends, which differ. Then at most
`4 (2 + 2|U| + |U|(2n₁ + 2n₂ - 2)) + 4 (2 + 2|L| + |L|(2n₁ + 2n₂ - 2)) + 4` interior times
(subtraction truncated at zero) cut `[t₀, t₁]` into pieces of four kinds: the flattening
`(F_a(x₁), F_c(x₂))` of `r` is affine and `r` is in the interior of `D` at interior times; the
flattening is affine and `r` is on a wall `x₁ = p` or `x₁ = q` at interior times; `r` is stopped; or
`r` stays on one upper line `ℓ_j` or one lower line `ℓ'_i`. The number of pieces is at most
`3(f + 1)(4n + 1) + 1` for `f = |U| + |L|` and every `n ≥ max(1, n₁ + n₂)`. -/
theorem separable_route_pieces {a c : ℝ → ℝ} {P₁ Q₁ P₂ Q₂ : ℝ[X]} {n₁ n₂ : ℕ}
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, a x = P₁.eval x / Q₁.eval x)
    (hc : ∀ y ∈ Icc (0 : ℝ) 1, c y = P₂.eval y / Q₂.eval y)
    (pos₁ : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P₁.eval x ∧ 0 < Q₁.eval x)
    (pos₂ : ∀ y ∈ Icc (0 : ℝ) 1, 0 < P₂.eval y ∧ 0 < Q₂.eval y)
    (dP₁ : P₁.natDegree ≤ n₁) (dQ₁ : Q₁.natDegree ≤ n₁) (dP₂ : P₂.natDegree ≤ n₂)
    (dQ₂ : Q₂.natDegree ≤ n₂) {ψ : ℝ → ℝ}
    (hψ : ∀ u ∈ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)),
      ψ u ∈ Icc (0 : ℝ) 1 ∧ ∫ y in (0 : ℝ)..ψ u, Real.sqrt (a y) = u)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1)
    {ι κ : Type*} {U : Finset ι} {L : Finset κ} (hU : U.Nonempty) (hL : L.Nonempty)
    (k b : ι → ℝ) (k' b' : κ → ℝ)
    (inside : ∀ x ∈ Icc p q, 0 ≤ lowerChain hL k' b' x ∧ upperChain hU k b x ≤ 1)
    (strict : ∀ x ∈ Ioo p q, lowerChain hL k' b' x < upperChain hU k b x)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {r : ℝ → Coord} (hr : AC r t₀ t₁)
    (inD : ∀ t ∈ Icc t₀ t₁, (r t).1 ∈ Icc p q ∧ lowerChain hL k' b' (r t).1 ≤ (r t).2 ∧
      (r t).2 ≤ upperChain hU k b (r t).1)
    (fwd : ∀ᵐ t ∂volume.restrict (Ioc t₀ t₁), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)
    (fin : IntegrableOn (fun t => a (r t).1 * (rate r t).1 ^ 2 + c (r t).2 * (rate r t).2 ^ 2)
      (Ioc t₀ t₁))
    (min : ∀ r' : ℝ → Coord, AC r' t₀ t₁ →
      (∀ t ∈ Icc t₀ t₁, (r' t).1 ∈ Icc p q ∧ lowerChain hL k' b' (r' t).1 ≤ (r' t).2 ∧
        (r' t).2 ≤ upperChain hU k b (r' t).1) →
      (∀ᵐ t ∂volume.restrict (Ioc t₀ t₁), 0 ≤ (rate r' t).1 ∧ 0 ≤ (rate r' t).2) →
      IntegrableOn (fun t => a (r' t).1 * (rate r' t).1 ^ 2 + c (r' t).2 * (rate r' t).2 ^ 2)
        (Ioc t₀ t₁) → r' t₀ = r t₀ → r' t₁ = r t₁ →
      ∫ t in t₀..t₁, (a (r t).1 * (rate r t).1 ^ 2 + c (r t).2 * (rate r t).2 ^ 2) ≤
        ∫ t in t₀..t₁, (a (r' t).1 * (rate r' t).1 ^ 2 + c (r' t).2 * (rate r' t).2 ^ 2))
    (moving : r t₀ ≠ r t₁) :
    ∃ E : Finset ℝ,
      E.card ≤ 4 * (2 + 2 * U.card + U.card * (2 * n₁ + 2 * n₂ - 2)) +
        4 * (2 + 2 * L.card + L.card * (2 * n₁ + 2 * n₂ - 2)) + 4 ∧
      (∀ n : ℕ, n₁ + n₂ ≤ n → 1 ≤ n → E.card + 1 ≤ 3 * (U.card + L.card + 1) * (4 * n + 1) + 1) ∧
      (∀ e ∈ E, e ∈ Ioo t₀ t₁) ∧
      ∀ s₁ s₂, (s₁ = t₀ ∨ s₁ ∈ E) → (s₂ = t₁ ∨ s₂ ∈ E) → s₁ < s₂ →
        (∀ e ∈ E, e ∉ Ioo s₁ s₂) →
        ((∃ V : Coord, ∀ t ∈ Icc s₁ s₂,
          ((∫ y in (0 : ℝ)..(r t).1, Real.sqrt (a y)), ∫ y in (0 : ℝ)..(r t).2, Real.sqrt (c y)) =
          ((∫ y in (0 : ℝ)..(r s₁).1, Real.sqrt (a y)), ∫ y in (0 : ℝ)..(r s₁).2, Real.sqrt (c y)) +
            (t - s₁) • V) ∧
          ((∀ t ∈ Ioo s₁ s₂, (r t).1 ∈ Ioo p q ∧ lowerChain hL k' b' (r t).1 < (r t).2 ∧
              (r t).2 < upperChain hU k b (r t).1) ∨
            (∀ t ∈ Ioo s₁ s₂, (r t).1 = p) ∨ (∀ t ∈ Ioo s₁ s₂, (r t).1 = q) ∨
            ∀ t ∈ Icc s₁ s₂, r t = r s₁)) ∨
        (∃ j ∈ U, ∀ t ∈ Icc s₁ s₂, (r t).2 = k j * (r t).1 + b j) ∨
        (∃ i ∈ L, ∀ t ∈ Icc s₁ s₂, (r t).2 = k' i * (r t).1 + b' i) := by
  have cA := ratio_continuousOn ha pos₁
  have cC := ratio_continuousOn hc pos₂
  have pA (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < a x := by
    rw [ha x hx]; exact div_pos (pos₁ x hx).1 (pos₁ x hx).2
  have pC (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : 0 < c y := by
    rw [hc y hy]; exact div_pos (pos₂ y hy).1 (pos₂ y hy).2
  have Pa := positive_sqrt cA pA
  have Pc := positive_sqrt cC pC
  have pqI (x : ℝ) (hx : x ∈ Icc p q) : x ∈ Icc (0 : ℝ) 1 := ⟨hp.trans hx.1, hx.2.trans hq⟩
  have order : ∀ x ∈ Icc p q, lowerChain hL k' b' x ≤ upperChain hU k b x := by
    have cl : IsClosed {x | lowerChain hL k' b' x ≤ upperChain hU k b x} :=
      isClosed_le (lowerChain_continuous hL k' b') (upperChain_continuous hU k b)
    have := cl.closure_subset_iff.2 fun x hx => (strict x hx).le
    rw [closure_Ioo hpq.ne] at this
    exact this
  have upI (x : ℝ) (hx : x ∈ Icc p q) : upperChain hU k b x ∈ Icc (0 : ℝ) 1 :=
    ⟨(inside x hx).1.trans (order x hx), (inside x hx).2⟩
  have loI (x : ℝ) (hx : x ∈ Icc p q) : lowerChain hL k' b' x ∈ Icc (0 : ℝ) 1 :=
    ⟨(inside x hx).1, (order x hx).trans (inside x hx).2⟩
  set D : Set Coord := {x | x.1 ∈ Icc p q ∧ lowerChain hL k' b' x.1 ≤ x.2 ∧
    x.2 ≤ upperChain hU k b x.1}
  set Fa : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, Real.sqrt (a y)
  set Fc : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, Real.sqrt (c y)
  set Ω := between (Fa p) (Fa q) (fun u => Fc (lowerChain hL k' b' (ψ u)))
    (fun u => Fc (upperChain hU k b (ψ u)))
  have mono {g : ℝ → ℝ} (P : Positive 0 1 fun x => Real.sqrt (g x)) {x y : ℝ}
      (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
      (∫ z in (0 : ℝ)..x, Real.sqrt (g z)) ≤ ∫ z in (0 : ℝ)..y, Real.sqrt (g z) ↔ x ≤ y := by
    rw [← flat_eq hx, ← flat_eq hy]
    exact P.strictMono.le_iff_le
  have ψF (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ψ (Fa x) = x := by
    have bx : Fa x ∈ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)) :=
      ⟨by have := (mono Pa ⟨le_rfl, zero_le_one⟩ hx).2 hx.1; simpa using this,
        (mono Pa hx ⟨zero_le_one, le_rfl⟩).2 hx.2⟩
    obtain ⟨hm, he⟩ := hψ _ bx
    apply Pa.strictMono.injective
    change flat a _ = flat a _
    rw [flat_eq hm, he, flat_eq hx]
  have sq (x : Coord) (hx : x ∈ D) : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨pqI _ hx.1, (loI _ hx.1).1.trans hx.2.1, hx.2.2.trans (upI _ hx.1).2⟩
  have pI : p ∈ Icc (0 : ℝ) 1 := ⟨hp, hpq.le.trans hq⟩
  have qI : q ∈ Icc (0 : ℝ) 1 := ⟨hp.trans hpq.le, hq⟩
  -- Membership in `D` is membership of the flattening in the flattened region.
  have hDΩ (x : Coord) (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
      x ∈ D ↔ (Fa x.1, Fc x.2) ∈ Ω := by
    simp only [Ω, between, mem_setOf_eq, ψF x.1 hx.1]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨⟨(mono Pa pI hx.1).2 h₁.1, (mono Pa hx.1 qI).2 h₁.2⟩,
        (mono Pc (loI _ h₁) hx.2).2 h₂, (mono Pc hx.2 (upI _ h₁)).2 h₃⟩
    · rintro ⟨⟨h₁, h₁'⟩, h₂, h₃⟩
      have m : x.1 ∈ Icc p q := ⟨(mono Pa pI hx.1).1 h₁, (mono Pa hx.1 qI).1 h₁'⟩
      exact ⟨m, (mono Pc (loI _ m) hx.2).1 h₂, (mono Pc hx.2 (upI _ m)).1 h₃⟩
  have hΩ : Ω ⊆ Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (a y)) ×ˢ
      Icc (0 : ℝ) (∫ y in (0 : ℝ)..1, Real.sqrt (c y)) := by
    rintro ⟨u, v⟩ ⟨⟨h₁, h₁'⟩, h₂, h₃⟩
    simp only at h₁ h₁' h₂ h₃
    have hu : u ∈ Icc (Fa p) (Fa q) := ⟨h₁, h₁'⟩
    have Fp0 : 0 ≤ Fa p := by have := (mono Pa ⟨le_rfl, zero_le_one⟩ pI).2 hp; simpa using this
    have Fq1 : Fa q ≤ ∫ y in (0 : ℝ)..1, Real.sqrt (a y) := (mono Pa qI ⟨zero_le_one, le_rfl⟩).2 hq
    obtain ⟨hm, he⟩ := hψ u ⟨Fp0.trans h₁, h₁'.trans Fq1⟩
    have mpq : ψ u ∈ Icc p q := by
      refine ⟨(mono Pa pI hm).1 ?_, (mono Pa hm qI).1 ?_⟩
      · change Fa p ≤ Fa (ψ u); rw [show Fa (ψ u) = u from he]; exact h₁
      · change Fa (ψ u) ≤ Fa q; rw [show Fa (ψ u) = u from he]; exact h₁'
    refine ⟨⟨Fp0.trans h₁, h₁'.trans Fq1⟩, ?_, ?_⟩
    · have := (mono Pc ⟨le_rfl, zero_le_one⟩ (loI _ mpq)).2 (loI _ mpq).1
      simp only [intervalIntegral.integral_same] at this
      linarith
    · have := (mono Pc (upI _ mpq) ⟨zero_le_one, le_rfl⟩).2 (upI _ mpq).2
      exact h₃.trans this
  set w : ℝ → Coord := fun t => (Fa (r t).1, Fc (r t).2)
  have hm := flatten_minimal cA cC pA pC (D := D) (Ω := Ω) (fun x hx => sq x hx) hΩ hDΩ ht hr inD
    fwd fin min (w := w) fun t _ => rfl
  have movw : w t₀ ≠ w t₁ := fun h => moving (flatten_injective cA cC pA pC
    (sq _ (inD t₀ ⟨le_rfl, ht⟩)) (sq _ (inD t₁ ⟨ht, le_rfl⟩)) h)
  obtain ⟨E, hE, hEI, pieces⟩ := polygon_pieces ha hc pos₁ pos₂ dP₁ dQ₁ dP₂ dQ₂ hψ hp hpq hq hU hL
    k b k' b' inside strict hm movw
  refine ⟨E, hE, fun n hm hn => (Nat.add_le_add_right hE 1).trans
    (report_bound (Finset.card_pos.2 hU) (Finset.card_pos.2 hL) hm hn), hEI,
    fun s₁ s₂ h₁ h₂ hs hgap => ?_⟩
  have hs₁ : t₀ ≤ s₁ := by
    rcases h₁ with h | h
    · exact h.ge
    · exact (hEI s₁ h).1.le
  have hs₂ : s₂ ≤ t₁ := by
    rcases h₂ with h | h
    · exact h.le
    · exact (hEI s₂ h).2.le
  have inI (t : ℝ) (htI : t ∈ Icc s₁ s₂) : t ∈ Icc t₀ t₁ := ⟨hs₁.trans htI.1, htI.2.trans hs₂⟩
  have smono {g : ℝ → ℝ} (P : Positive 0 1 fun x => Real.sqrt (g x)) {x y : ℝ}
      (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
      (∫ z in (0 : ℝ)..x, Real.sqrt (g z)) < ∫ z in (0 : ℝ)..y, Real.sqrt (g z) ↔ x < y := by
    rw [← flat_eq hx, ← flat_eq hy]
    exact P.strictMono.lt_iff_lt
  have cr : ContinuousOn r (Icc s₁ s₂) := by
    have c₁ := hr.first.continuousOn
    have c₂ := hr.second.continuousOn
    rw [uIcc_of_le ht] at c₁ c₂
    exact (c₁.prodMk c₂).mono fun t h => inI t h
  -- A piece riding one active face lies on that face's line.
  have line (g : ℝ → ℝ) (gI : ∀ x ∈ Icc p q, g x ∈ Icc (0 : ℝ) 1) (m b₀ : ℝ)
      (act : ∀ t ∈ Ioo s₁ s₂, g (ψ (w t).1) = m * ψ (w t).1 + b₀)
      (hon : ∀ t ∈ Icc s₁ s₂, (w t).2 = Fc (g (ψ (w t).1))) :
      ∀ t ∈ Icc s₁ s₂, (r t).2 = m * (r t).1 + b₀ := by
    refine EqOn.of_subset_closure (fun t htI => ?_) (continuous_snd.comp_continuousOn cr)
      (((continuous_const.mul continuous_id).add continuous_const).comp_continuousOn
        (continuous_fst.comp_continuousOn cr)) Ioo_subset_Icc_self (closure_Ioo hs.ne).ge
    have m' := inD t (inI t (Ioo_subset_Icc_self htI))
    have sqt := sq _ m'
    have e := hon t (Ioo_subset_Icc_self htI)
    have a' := act t htI
    simp only [w] at e a'
    rw [ψF _ sqt.1] at e a'
    have : (r t).2 = g (r t).1 := Pc.strictMono.injective (by
      change flat c _ = flat c _
      rw [flat_eq sqt.2, flat_eq (gI _ m'.1)]
      exact e)
    show (r t).2 = m * (r t).1 + b₀
    rw [this, a']
  rcases pieces s₁ s₂ h₁ h₂ hs hgap with ⟨aff, kind⟩ | ⟨j, hj, act, hon⟩ | ⟨i, hi, act, hon⟩
  · refine Or.inl ⟨⟨(1 / (s₂ - s₁)) • (w s₂ - w s₁), fun t htI => by
      show w t = w s₁ + (t - s₁) • ((1 / (s₂ - s₁)) • (w s₂ - w s₁))
      rw [aff t htI, smul_smul]
      congr 2
      ring⟩, ?_⟩
    rcases kind with ball | wp | wq | stop
    · refine Or.inl fun t htI => ?_
      obtain ⟨ε, hε, hb⟩ := ball t htI
      have m := inD t (inI t (Ioo_subset_Icc_self htI))
      have sqt := sq _ m
      have near (δ η : ℝ) (hδ : |δ| < ε) (hη : |η| < ε) :
          (Fa (r t).1 + δ, Fc (r t).2 + η) ∈ Ω := hb (by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [w, add_sub_cancel_left]
        exact max_lt hδ hη)
      have half : |ε / 2| < ε := by rw [abs_of_pos (by linarith)]; linarith
      have half' : |-(ε / 2)| < ε := by rw [abs_neg]; exact half
      have zero : |(0 : ℝ)| < ε := by rw [abs_zero]; exact hε
      obtain ⟨⟨-, hq'⟩, -, -⟩ := near (ε / 2) 0 half zero
      obtain ⟨⟨hp', -⟩, -, -⟩ := near (-(ε / 2)) 0 half' zero
      obtain ⟨-, -, hu⟩ := near 0 (ε / 2) zero half
      obtain ⟨-, hl, -⟩ := near 0 (-(ε / 2)) zero half'
      simp only [add_zero, ψF _ sqt.1] at hq' hp' hu hl
      refine ⟨⟨(smono Pa pI sqt.1).1 (by linarith), (smono Pa sqt.1 qI).1 (by linarith)⟩,
        (smono Pc (loI _ m.1) sqt.2).1 (by linarith), (smono Pc sqt.2 (upI _ m.1)).1 (by linarith)⟩
    · refine Or.inr (Or.inl fun t htI => ?_)
      have sqt := sq _ (inD t (inI t (Ioo_subset_Icc_self htI)))
      exact Pa.strictMono.injective (by
        change flat a _ = flat a _
        rw [flat_eq sqt.1, flat_eq pI]
        exact wp t htI)
    · refine Or.inr (Or.inr (Or.inl fun t htI => ?_))
      have sqt := sq _ (inD t (inI t (Ioo_subset_Icc_self htI)))
      exact Pa.strictMono.injective (by
        change flat a _ = flat a _
        rw [flat_eq sqt.1, flat_eq qI]
        exact wq t htI)
    · refine Or.inr (Or.inr (Or.inr fun t htI => ?_))
      exact flatten_injective cA cC pA pC (sq _ (inD t (inI t htI)))
        (sq _ (inD s₁ (inI s₁ ⟨le_rfl, hs.le⟩))) (stop t htI)
  · exact Or.inr (Or.inl ⟨j, hj, line _ upI _ _ act hon⟩)
  · exact Or.inr (Or.inr ⟨i, hi, line _ loI _ _ act hon⟩)

end

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.flatten_minimal'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatten_minimal

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.flatten_timed_minimal'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatten_timed_minimal

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.report_bound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms report_bound

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.separable_route_pieces'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms separable_route_pieces

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable
