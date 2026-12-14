import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate.Glue

/-! # The face-free costate, consumed as a hypothesis

`FaceFreeCostate` (I3) is the step proved by the sibling threshold slice: on a bounded open
interval where the transfer inequality holds for `H i = M i - Φ i`, `Φ` a primitive of `f`, some
constant `k` makes `Φ + k` satisfy the cone condition. It is stated here, not proved, so that
the two statements can be joined later without editing either.

The remaining parts of the I3 shape follow from the form `Φ + k`: the derivative is `f`
(`primitive_hasDerivAt`), the Lipschitz constant is a bound for `|f|` (`len_primitive_le`), a
coordinate that moves pins its constant (`cone_forced`), a first coordinate frozen on `I` admits
exactly the constants below every value of `H 1` (`cone_frozen_iff`), and the infima of the
`H i` are admissible and largest (`cone_level`).
-/

open Set MeasureTheory Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate

open PotentialLower (Coord dot)

noncomputable section

/-- The cone condition: `P ≤ M` coordinatewise, with equality on positive rates. For `v` in the
closed positive quadrant `C` this is `P - M ∈ N_C(v)`; `Cone` does not require `v ∈ C`, so
forward feasibility of `v` is a separate hypothesis wherever it is needed. -/
def Cone (M v P : Coord) : Prop :=
  P.1 ≤ M.1 ∧ P.2 ≤ M.2 ∧ v.1 * (P.1 - M.1) = 0 ∧ v.2 * (P.2 - M.2) = 0

/-- The primitive `∫_{t₀}^t f`, coordinatewise. -/
def primitive (f : ℝ → Coord) (t₀ t : ℝ) : Coord :=
  (∫ u in t₀..t, (f u).1, ∫ u in t₀..t, (f u).2)

/-- The same-mass transfer inequality for one coordinate on `I`: `0 ≤ ∫_α^β H (z - w)` for every
`[α, β] ⊆ I` and every measurable `z`, bounded and nonnegative on `[α, β]`, with
`∫_α^β z = ∫_α^β w`. -/
def Transfer (I : Set ℝ) (H w : ℝ → ℝ) : Prop :=
  ∀ α β, α ≤ β → Icc α β ⊆ I → ∀ z : ℝ → ℝ, Measurable z → (∃ C, ∀ t ∈ Icc α β, |z t| ≤ C) →
    (∀ t ∈ Icc α β, 0 ≤ z t) → ∫ t in α..β, z t = ∫ t in α..β, w t →
    0 ≤ ∫ t in α..β, H t * (z t - w t)

/-- I3, the face-free costate (sibling threshold slice). -/
def FaceFreeCostate : Prop :=
  ∀ (I : Set ℝ) (M f v : ℝ → Coord) (t₀ : ℝ), IsOpen I → I.OrdConnected →
    Bornology.IsBounded I → t₀ ∈ I →
    ContinuousOn M I → ContinuousOn f I → ContinuousOn v I →
    Bornology.IsBounded (M '' I) → Bornology.IsBounded (f '' I) →
    (∀ t ∈ I, 0 ≤ (v t).1 ∧ 0 ≤ (v t).2) →
    Transfer I (fun t => (M t).1 - (primitive f t₀ t).1) (fun t => (v t).1) →
    Transfer I (fun t => (M t).2 - (primitive f t₀ t).2) (fun t => (v t).2) →
    ∃ k : Coord, ∀ t ∈ I, Cone (M t) (v t) (primitive f t₀ t + k)

/-! ## The primitive -/

theorem intervalIntegrable_fst {f : ℝ → Coord} {S : Set ℝ} (hS : S.OrdConnected)
    (hf : ContinuousOn f S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    IntervalIntegrable (fun u => (f u).1) volume a b :=
  (hf.fst.mono (hS.uIcc_subset ha hb)).intervalIntegrable

theorem intervalIntegrable_snd {f : ℝ → Coord} {S : Set ℝ} (hS : S.OrdConnected)
    (hf : ContinuousOn f S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    IntervalIntegrable (fun u => (f u).2) volume a b :=
  (hf.snd.mono (hS.uIcc_subset ha hb)).intervalIntegrable

theorem primitive_sub {f : ℝ → Coord} {S : Set ℝ} (hS : S.OrdConnected) (hf : ContinuousOn f S)
    {t₀ s t : ℝ} (h₀ : t₀ ∈ S) (hs : s ∈ S) (ht : t ∈ S) :
    primitive f t₀ t - primitive f t₀ s = primitive f s t := by
  refine Prod.ext ?_ ?_
  · exact intervalIntegral.integral_interval_sub_left (intervalIntegrable_fst hS hf h₀ ht)
      (intervalIntegrable_fst hS hf h₀ hs)
  · exact intervalIntegral.integral_interval_sub_left (intervalIntegrable_snd hS hf h₀ ht)
      (intervalIntegrable_snd hS hf h₀ hs)

theorem dot_primitive {f : ℝ → Coord} {S : Set ℝ} (hS : S.OrdConnected) (hf : ContinuousOn f S)
    {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (e : Coord) :
    dot e (primitive f s t) = ∫ u in s..t, dot e (f u) := by
  simp only [dot, primitive]
  rw [intervalIntegral.integral_add ((intervalIntegrable_fst hS hf hs ht).const_mul _)
    ((intervalIntegrable_snd hS hf hs ht).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- A primitive is Lipschitz with any bound for the length of the integrand. -/
theorem len_primitive_le {f : ℝ → Coord} {S : Set ℝ} (hS : S.OrdConnected)
    (hf : ContinuousOn f S) {F : ℝ} (hF : ∀ u ∈ S, len (f u) ≤ F) {s t : ℝ} (hs : s ∈ S)
    (ht : t ∈ S) : len (primitive f s t) ≤ F * |t - s| := by
  have hF0 : 0 ≤ F := (len_nonneg _).trans (hF s hs)
  refine len_le_of_dot (mul_nonneg hF0 (abs_nonneg _)) fun e => ?_
  rw [dot_primitive hS hf hs ht]
  have hb : ∀ x ∈ uIoc s t, ‖dot e (f x)‖ ≤ len e * F := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left
      (hF x (hS.uIcc_subset hs ht (uIoc_subset_uIcc hx))) (len_nonneg _))
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, mul_assoc] at this
  exact (le_abs_self _).trans this

/-- The primitive has derivative `f` inside an open interval where `f` is continuous. -/
theorem primitive_hasDerivAt {f : ℝ → Coord} {I : Set ℝ} (hI : IsOpen I) (hI' : I.OrdConnected)
    (hf : ContinuousOn f I) {t₀ t : ℝ} (h₀ : t₀ ∈ I) (ht : t ∈ I) :
    HasDerivAt (primitive f t₀) (f t) t := by
  have h1 : HasDerivAt (fun u => ∫ x in t₀..u, (f x).1) (f t).1 t :=
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_fst hI' hf h₀ ht)
      (hf.fst.stronglyMeasurableAtFilter hI t ht) (hf.fst.continuousAt (hI.mem_nhds ht))
  have h2 : HasDerivAt (fun u => ∫ x in t₀..u, (f x).2) (f t).2 t :=
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_snd hI' hf h₀ ht)
      (hf.snd.stronglyMeasurableAtFilter hI t ht) (hf.snd.continuousAt (hI.mem_nhds ht))
  exact h1.prodMk h2

/-! ## The constants -/

/-- A coordinate with positive rate pins its constant. -/
theorem cone_forced {M v Φ k : Coord} (h : Cone M v (Φ + k)) :
    (0 < v.1 → k.1 = M.1 - Φ.1) ∧ (0 < v.2 → k.2 = M.2 - Φ.2) := by
  obtain ⟨-, -, h3, h4⟩ := h
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · have := (mul_eq_zero.1 h3).resolve_left hv.ne'
    simp only [Prod.fst_add] at this; linarith
  · have := (mul_eq_zero.1 h4).resolve_left hv.ne'
    simp only [Prod.snd_add] at this; linarith

/-- In a first coordinate frozen on `I`, given one admissible constant vector `k`, the admissible
first constants (with `k.2` kept) are exactly those below every value of `M₁ - Φ₁` on `I`. -/
theorem cone_frozen_iff {I : Set ℝ} {M v Φ : ℝ → Coord} {k : Coord} (κ : ℝ)
    (hfrozen : ∀ t ∈ I, (v t).1 = 0) (hk : ∀ t ∈ I, Cone (M t) (v t) (Φ t + k)) :
    (∀ t ∈ I, Cone (M t) (v t) (Φ t + (κ, k.2))) ↔ ∀ t ∈ I, κ ≤ (M t).1 - (Φ t).1 := by
  constructor
  · intro H t ht
    have := (H t ht).1
    simp only [Prod.fst_add] at this; linarith
  · intro H t ht
    obtain ⟨-, h2, -, h4⟩ := hk t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Prod.fst_add]; linarith [H t ht]
    · simpa using h2
    · rw [hfrozen t ht, zero_mul]
    · simpa using h4

/-- The largest constants: the infima of `M i - Φ i` over `I`. -/
def level (M Φ : ℝ → Coord) (I : Set ℝ) : Coord :=
  (sInf ((fun t => (M t).1 - (Φ t).1) '' I), sInf ((fun t => (M t).2 - (Φ t).2) '' I))

/-- If some constant gives the cone condition on a nonempty `I`, the infimum level does, and it
dominates every such constant. -/
theorem cone_level {I : Set ℝ} {M v Φ : ℝ → Coord} {κ : Coord} (hI : I.Nonempty)
    (hκ : ∀ t ∈ I, Cone (M t) (v t) (Φ t + κ)) (hv : ∀ t ∈ I, 0 ≤ (v t).1 ∧ 0 ≤ (v t).2) :
    (∀ t ∈ I, Cone (M t) (v t) (Φ t + level M Φ I)) ∧ κ.1 ≤ (level M Φ I).1 ∧
      κ.2 ≤ (level M Φ I).2 := by
  have low1 : ∀ t ∈ I, κ.1 ≤ (M t).1 - (Φ t).1 := fun t ht => by
    have := (hκ t ht).1; simp only [Prod.fst_add] at this; linarith
  have low2 : ∀ t ∈ I, κ.2 ≤ (M t).2 - (Φ t).2 := fun t ht => by
    have := (hκ t ht).2.1; simp only [Prod.snd_add] at this; linarith
  have bdd1 : BddBelow ((fun t => (M t).1 - (Φ t).1) '' I) :=
    ⟨κ.1, by rintro _ ⟨t, ht, rfl⟩; exact low1 t ht⟩
  have bdd2 : BddBelow ((fun t => (M t).2 - (Φ t).2) '' I) :=
    ⟨κ.2, by rintro _ ⟨t, ht, rfl⟩; exact low2 t ht⟩
  have ge1 : κ.1 ≤ (level M Φ I).1 :=
    le_csInf (hI.image _) (by rintro _ ⟨t, ht, rfl⟩; exact low1 t ht)
  have ge2 : κ.2 ≤ (level M Φ I).2 :=
    le_csInf (hI.image _) (by rintro _ ⟨t, ht, rfl⟩; exact low2 t ht)
  have le1 : ∀ t ∈ I, (level M Φ I).1 ≤ (M t).1 - (Φ t).1 := fun t ht =>
    csInf_le bdd1 ⟨t, ht, rfl⟩
  have le2 : ∀ t ∈ I, (level M Φ I).2 ≤ (M t).2 - (Φ t).2 := fun t ht =>
    csInf_le bdd2 ⟨t, ht, rfl⟩
  refine ⟨fun t ht => ⟨?_, ?_, ?_, ?_⟩, ge1, ge2⟩
  · simp only [Prod.fst_add]; linarith [le1 t ht]
  · simp only [Prod.snd_add]; linarith [le2 t ht]
  · rcases eq_or_lt_of_le (hv t ht).1 with h0 | hpos
    · rw [← h0, zero_mul]
    · have := (cone_forced (hκ t ht)).1 hpos
      have : (level M Φ I).1 = (M t).1 - (Φ t).1 := le_antisymm (le1 t ht) (by linarith)
      simp only [Prod.fst_add, this, sub_self, add_sub_cancel, mul_zero]
  · rcases eq_or_lt_of_le (hv t ht).2 with h0 | hpos
    · rw [← h0, zero_mul]
    · have := (cone_forced (hκ t ht)).2 hpos
      have : (level M Φ I).2 = (M t).2 - (Φ t).2 := le_antisymm (le2 t ht) (by linarith)
      simp only [Prod.snd_add, this, sub_self, add_sub_cancel, mul_zero]

/-- The full I3 shape follows from `FaceFreeCostate`: the costate `Φ + k` has derivative `f`
and Lipschitz constant any bound for `|f|`. -/
theorem FaceFreeCostate.shape (hI3 : FaceFreeCostate) {I : Set ℝ} {M f v : ℝ → Coord} {t₀ : ℝ}
    (hI : IsOpen I) (hI' : I.OrdConnected) (hIb : Bornology.IsBounded I) (h₀ : t₀ ∈ I)
    (hM : ContinuousOn M I) (hf : ContinuousOn f I) (hv : ContinuousOn v I)
    (hMb : Bornology.IsBounded (M '' I)) (hfb : Bornology.IsBounded (f '' I))
    (hvc : ∀ t ∈ I, 0 ≤ (v t).1 ∧ 0 ≤ (v t).2)
    (hT₁ : Transfer I (fun t => (M t).1 - (primitive f t₀ t).1) (fun t => (v t).1))
    (hT₂ : Transfer I (fun t => (M t).2 - (primitive f t₀ t).2) (fun t => (v t).2)) :
    ∃ k : Coord, (∀ t ∈ I, Cone (M t) (v t) (primitive f t₀ t + k)) ∧
      (∀ t ∈ I, HasDerivAt (fun s => primitive f t₀ s + k) (f t) t) ∧
      ∀ F, (∀ t ∈ I, len (f t) ≤ F) → ∀ s ∈ I, ∀ t ∈ I,
        len ((primitive f t₀ t + k) - (primitive f t₀ s + k)) ≤ F * |t - s| := by
  obtain ⟨k, hk⟩ := hI3 I M f v t₀ hI hI' hIb h₀ hM hf hv hMb hfb hvc hT₁ hT₂
  refine ⟨k, hk, fun t ht => (primitive_hasDerivAt hI hI' hf h₀ ht).add_const k,
    fun F hF s hs t ht => ?_⟩
  rw [add_sub_add_right_eq_sub, primitive_sub hI' hf h₀ hs ht]
  exact len_primitive_le hI' hf hF hs ht

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Costate
