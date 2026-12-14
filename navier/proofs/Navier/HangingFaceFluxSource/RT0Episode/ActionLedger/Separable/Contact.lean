import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.Chord

/-! # Contacts with a convex side of the boundary

Let `h` be `C²` on an open interval and `w = (u, v)` an absolutely continuous path with `u' ≥ 0`
from `(u₁, h(u₁))` to `(u₂, h(u₂))`, with `u ∈ [u₁, u₂]` and `h''(u)(h(u) - v) ≥ 0`: below a
convex arc or above a concave one. With `ρ = √(1 + h'²)`, `B = h'/ρ`, `Ψ' = ρ` and
`Φ = Ψ(u) + B(u)(v - h(u))`, almost everywhere
`|w'|² - 2μΦ' + μ² = (u' - μ/ρ)² + (v' - μh'/ρ)² + 2μ h''(h - v) u'/ρ³ ≥ 0`.
Integrating with `μ = L/d`, `L = ∫ ρ` the arc length and `d` the duration, gives
`∫ |w'|² ≥ L²/d`, and equality forces `v' = h'(u) u'`, so `v = h(u)`: the path follows the arc.
The arc run at constant speed `L/d` costs exactly `L²/d` and is forward when `h' ≥ 0`. Hence a
slab minimizer that touches such an arc at two times follows it in between, provided the arc
between the two contacts lies in `Ω` and has `h' ≥ 0` when the contacts have distinct abscissas.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable

open PotentialLower (Coord rate AC)
open StopCalibration (affine_of_ae_deriv)

noncomputable section

/-- A Lipschitz function on a set containing the values of an absolutely continuous function
composes to an absolutely continuous function. -/
theorem ac_comp_lipschitzOn {g : ℝ → ℝ} {K : ℝ≥0} {s : Set ℝ} (hg : LipschitzOnWith K g s)
    {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hs : ∀ t ∈ uIcc a b, f t ∈ s) : AbsolutelyContinuousOnInterval (fun t => g (f t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf (ε / (K + 1)) (by positivity)
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  have bound := h E hE hlen
  calc ∑ i ∈ Finset.range E.1, dist (g (f (E.2 i).1)) (g (f (E.2 i).2))
      ≤ ∑ i ∈ Finset.range E.1, K * dist (f (E.2 i).1) (f (E.2 i).2) :=
        Finset.sum_le_sum fun i hi =>
          hg.dist_le_mul _ (hs _ (hE.1 i hi).1) _ (hs _ (hE.1 i hi).2)
    _ = K * ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) := by rw [Finset.mul_sum]
    _ ≤ K * (ε / (K + 1)) := by gcongr
    _ < (K + 1) * (ε / (K + 1)) := by gcongr; linarith
    _ = ε := by field_simp

/-- A function with continuous derivative on a compact interval is Lipschitz there. -/
theorem lipschitzOn_Icc {g g' : ℝ → ℝ} {u₁ u₂ : ℝ}
    (hd : ∀ z ∈ Icc u₁ u₂, HasDerivAt g (g' z) z) (hc : ContinuousOn g' (Icc u₁ u₂)) :
    ∃ K : ℝ≥0, LipschitzOnWith K g (Icc u₁ u₂) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨M.toNNReal, (convex_Icc u₁ u₂).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun z hz => (hd z hz).hasDerivWithinAt) fun z hz => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
  exact (hM z hz).trans (le_max_left _ _)

/-! ## The calibration -/

/-- `ρ = √(1 + h'²)`. -/
def arcSpeed (h₁ : ℝ → ℝ) (z : ℝ) : ℝ := Real.sqrt (1 + h₁ z ^ 2)

theorem arcSpeed_pos (h₁ : ℝ → ℝ) (z : ℝ) : 0 < arcSpeed h₁ z :=
  Real.sqrt_pos.2 (by positivity)

theorem arcSpeed_sq (h₁ : ℝ → ℝ) (z : ℝ) : arcSpeed h₁ z ^ 2 = 1 + h₁ z ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The data of a `C²` arc on an open set `J`. -/
structure Arc (J : Set ℝ) (h h₁ h₂ : ℝ → ℝ) : Prop where
  open_ : IsOpen J
  d₁ : ∀ z ∈ J, HasDerivAt h (h₁ z) z
  d₂ : ∀ z ∈ J, HasDerivAt h₁ (h₂ z) z
  c₂ : ContinuousOn h₂ J

namespace Arc

variable {J : Set ℝ} {h h₁ h₂ : ℝ → ℝ}

theorem cont₁ (A : Arc J h h₁ h₂) : ContinuousOn h₁ J := fun z hz =>
  (A.d₂ z hz).continuousAt.continuousWithinAt

theorem speed_hasDerivAt (A : Arc J h h₁ h₂) {z : ℝ} (hz : z ∈ J) :
    HasDerivAt (arcSpeed h₁) (h₁ z * h₂ z / arcSpeed h₁ z) z := by
  have d := (((A.d₂ z hz).pow 2).const_add 1).sqrt (by positivity : (1 + h₁ z ^ 2) ≠ 0)
  simp only [Pi.pow_apply] at d
  refine d.congr_deriv ?_
  simp only [arcSpeed]
  field_simp
  norm_num
  ring

/-- `B = h'/ρ` has derivative `h''/ρ³`. -/
theorem tilt_hasDerivAt (A : Arc J h h₁ h₂) {z : ℝ} (hz : z ∈ J) :
    HasDerivAt (fun z => h₁ z / arcSpeed h₁ z) (h₂ z / arcSpeed h₁ z ^ 3) z := by
  have d := (A.d₂ z hz).div (A.speed_hasDerivAt hz) (arcSpeed_pos h₁ z).ne'
  refine d.congr_deriv ?_
  have s := arcSpeed_sq h₁ z
  have p := arcSpeed_pos h₁ z
  field_simp
  rw [s]
  ring

theorem speed_continuousOn (A : Arc J h h₁ h₂) : ContinuousOn (arcSpeed h₁) J :=
  Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add (A.cont₁.pow 2))

end Arc

/-- Headline-ready calibration. Let `h` be `C²` on an open `J`, and let `w = (u, v)` be absolutely
continuous on `[s₁, s₂]` with `u' ≥ 0`, finite action, `u ∈ [u(s₁), u(s₂)] ⊆ J`, endpoints on the
graph of `h`, and `h''(u)(h(u) - v) ≥ 0`. With `L = ∫_{u(s₁)}^{u(s₂)} √(1 + h'²)`, the action is at
least `L²/(s₂ - s₁)`, and at most that only if `v = h(u)` on `[s₁, s₂]`. -/
theorem calibration {J : Set ℝ} {h h₁ h₂ : ℝ → ℝ} (A : Arc J h h₁ h₂) {w : ℝ → Coord}
    {s₁ s₂ : ℝ} (hs : s₁ < s₂) (hw : AC w s₁ s₂)
    (fwd : ∀ᵐ t ∂volume.restrict (Ioc s₁ s₂), 0 ≤ (rate w t).1)
    (fin : IntegrableOn (energy w) (Ioc s₁ s₂))
    (range : ∀ t ∈ Icc s₁ s₂, (w t).1 ∈ Icc (w s₁).1 (w s₂).1)
    (sub : Icc (w s₁).1 (w s₂).1 ⊆ J)
    (on₁ : (w s₁).2 = h (w s₁).1) (on₂ : (w s₂).2 = h (w s₂).1)
    (side : ∀ t ∈ Icc s₁ s₂, 0 ≤ h₂ (w t).1 * (h (w t).1 - (w t).2)) :
    (∫ z in (w s₁).1..(w s₂).1, arcSpeed h₁ z) ^ 2 / (s₂ - s₁) ≤ ∫ t in s₁..s₂, energy w t ∧
      (∫ t in s₁..s₂, energy w t ≤ (∫ z in (w s₁).1..(w s₂).1, arcSpeed h₁ z) ^ 2 / (s₂ - s₁) →
        ∀ t ∈ Icc s₁ s₂, (w t).2 = h (w t).1) := by
  set u₁ := (w s₁).1
  set u₂ := (w s₂).1
  have hu : u₁ ≤ u₂ := (range s₁ ⟨le_rfl, hs.le⟩).2
  have hus : uIcc s₁ s₂ = Icc s₁ s₂ := uIcc_of_le hs.le
  -- The arclength primitive, frozen outside `[u₁, u₂]`.
  have P : Positive u₁ u₂ (arcSpeed h₁) :=
    ⟨hu, A.speed_continuousOn.mono sub, fun z _ => arcSpeed_pos h₁ z⟩
  set L := ∫ z in u₁..u₂, arcSpeed h₁ z with hL
  have L₀ : 0 ≤ L := intervalIntegral.integral_nonneg hu fun z _ => (arcSpeed_pos h₁ z).le
  have hPu₂ : prim u₁ u₂ (arcSpeed h₁) u₂ = L := prim_eq ⟨hu, le_rfl⟩
  set B : ℝ → ℝ := fun z => h₁ z / arcSpeed h₁ z
  set Φ : ℝ → ℝ := fun t =>
    prim u₁ u₂ (arcSpeed h₁) (w t).1 + B (w t).1 * ((w t).2 - h (w t).1)
  have rmem (t : ℝ) (ht : t ∈ uIcc s₁ s₂) : (w t).1 ∈ Icc u₁ u₂ := range t (hus ▸ ht)
  have hcB : ContinuousOn (fun z => h₂ z / arcSpeed h₁ z ^ 3) (Icc u₁ u₂) :=
    (A.c₂.mono sub).div ((A.speed_continuousOn.mono sub).pow 3) fun z _ =>
      (pow_pos (arcSpeed_pos h₁ z) 3).ne'
  obtain ⟨KB, hKB⟩ := lipschitzOn_Icc (fun z hz => A.tilt_hasDerivAt (sub hz)) hcB
  obtain ⟨Kh, hKh⟩ := lipschitzOn_Icc (fun z hz => A.d₁ z (sub hz)) (A.cont₁.mono sub)
  obtain ⟨KP, hKP⟩ := P.lipschitz
  have acB := ac_comp_lipschitzOn hKB hw.first rmem
  have ach := ac_comp_lipschitzOn hKh hw.first rmem
  have acP := StopCalibration.ac_comp_lipschitz hKP hw.first
  have acΦ : AbsolutelyContinuousOnInterval Φ s₁ s₂ :=
    acP.fun_add (acB.fun_mul (hw.second.fun_sub ach))
  -- The derivative of `Φ` almost everywhere.
  set u' := fun t => (rate w t).1
  set v' := fun t => (rate w t).2
  have dΦ : ∀ᵐ t ∂volume.restrict (Ioc s₁ s₂), deriv Φ t =
      arcSpeed h₁ (w t).1 * u' t +
        h₂ (w t).1 / arcSpeed h₁ (w t).1 ^ 3 * u' t * ((w t).2 - h (w t).1) +
        B (w t).1 * (v' t - h₁ (w t).1 * u' t) := by
    have d₁ := (ae_restrict_iff' measurableSet_Ioc).2 (hw.first.ae_differentiableAt.mono
      fun t h' hmem => h' (by rw [hus]; exact Ioc_subset_Icc_self hmem))
    have d₂ := (ae_restrict_iff' measurableSet_Ioc).2 (hw.second.ae_differentiableAt.mono
      fun t h' hmem => h' (by rw [hus]; exact Ioc_subset_Icc_self hmem))
    filter_upwards [d₁, d₂, ae_restrict_mem measurableSet_Ioc] with t h₁t h₂t hmem
    have hr := rmem t (by rw [hus]; exact Ioc_subset_Icc_self hmem)
    have hJ := sub hr
    have du := h₁t.hasDerivAt
    have dv := h₂t.hasDerivAt
    have dP := (P.hasDerivAt (w t).1).comp t du
    rw [freeze_eq hr] at dP
    have dB := (A.tilt_hasDerivAt hJ).comp t du
    have dh := (A.d₁ _ hJ).comp t du
    have total := dP.add (dB.mul (dv.sub dh))
    refine total.deriv.trans ?_
    simp only [u', v', rate, Function.comp, Pi.sub_apply]
    ring
  -- The pointwise defect.
  set μ := L / (s₂ - s₁)
  have μ₀ : 0 ≤ μ := div_nonneg L₀ (sub_pos.2 hs).le
  set D := fun t => energy w t - 2 * μ * deriv Φ t + μ ^ 2
  have Deq : ∀ᵐ t ∂volume.restrict (Ioc s₁ s₂), D t =
      (u' t - μ / arcSpeed h₁ (w t).1) ^ 2 + (v' t - μ * h₁ (w t).1 / arcSpeed h₁ (w t).1) ^ 2 +
        2 * μ * (h₂ (w t).1 * (h (w t).1 - (w t).2)) * u' t / arcSpeed h₁ (w t).1 ^ 3 := by
    filter_upwards [dΦ] with t ht
    simp only [D, energy, ht, B, u', v']
    set ρ := arcSpeed h₁ (w t).1
    set a := (rate w t).1
    have s := arcSpeed_sq h₁ (w t).1
    have hι : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ (arcSpeed_pos h₁ (w t).1).ne'
    linear_combination (μ ^ 2 * ρ⁻¹ ^ 2 - 2 * μ * a * ρ⁻¹) * s +
      (2 * μ * ρ * a - μ ^ 2 * (1 + ρ * ρ⁻¹)) * hι
  have Dnn : ∀ᵐ t ∂volume.restrict (Ioc s₁ s₂), 0 ≤ D t := by
    filter_upwards [Deq, fwd, ae_restrict_mem measurableSet_Ioc] with t ht hf hmem
    rw [ht]
    have hsd := side t (Ioc_subset_Icc_self hmem)
    have p := arcSpeed_pos h₁ (w t).1
    have : 0 ≤ 2 * μ * (h₂ (w t).1 * (h (w t).1 - (w t).2)) * u' t / arcSpeed h₁ (w t).1 ^ 3 :=
      div_nonneg (mul_nonneg (mul_nonneg (by positivity) hsd) hf) (by positivity)
    positivity
  have ie : IntervalIntegrable (energy w) volume s₁ s₂ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).2 fin
  have iΦ := acΦ.intervalIntegrable_deriv
  have iD : IntervalIntegrable D volume s₁ s₂ :=
    (ie.sub (iΦ.const_mul _)).add intervalIntegrable_const
  have intD : ∫ t in s₁..s₂, D t = (∫ t in s₁..s₂, energy w t) - 2 * μ * L + μ ^ 2 * (s₂ - s₁) := by
    simp only [D]
    rw [intervalIntegral.integral_add (ie.sub (iΦ.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub ie (iΦ.const_mul _), intervalIntegral.integral_const_mul,
      acΦ.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul]
    have e₂ : Φ s₂ = L := by
      simp only [Φ]
      rw [← on₂, sub_self, mul_zero, add_zero]
      exact hPu₂
    have e₁ : Φ s₁ = 0 := by
      simp only [Φ]
      rw [← on₁, sub_self, mul_zero, add_zero]
      exact prim_self _ _ _
    rw [e₂, e₁]
    ring
  have Dint : 0 ≤ ∫ t in s₁..s₂, D t := by
    rw [intervalIntegral.integral_of_le hs.le]
    exact setIntegral_nonneg_of_ae_restrict Dnn
  have dpos : 0 < s₂ - s₁ := sub_pos.2 hs
  have key : L ^ 2 / (s₂ - s₁) = 2 * μ * L - μ ^ 2 * (s₂ - s₁) := by
    simp only [μ]
    field_simp
    ring
  refine ⟨by linarith, fun hle => ?_⟩
  -- Equality: the defect vanishes, so `v' = h'(u) u'` almost everywhere.
  have zero : ∫ t in s₁..s₂, D t = 0 := le_antisymm (by linarith) Dint
  have Dz := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hs.le Dnn iD).1 zero
  have slope : ∀ᵐ t ∂volume.restrict (Ioc s₁ s₂),
      deriv (fun t => (w t).2 - h (w t).1) t = 0 := by
    have d₁ := (ae_restrict_iff' measurableSet_Ioc).2 (hw.first.ae_differentiableAt.mono
      fun t h' hmem => h' (by rw [hus]; exact Ioc_subset_Icc_self hmem))
    have d₂ := (ae_restrict_iff' measurableSet_Ioc).2 (hw.second.ae_differentiableAt.mono
      fun t h' hmem => h' (by rw [hus]; exact Ioc_subset_Icc_self hmem))
    filter_upwards [Dz, Deq, fwd, d₁, d₂, ae_restrict_mem measurableSet_Ioc]
      with t hz ht hf h₁t h₂t hmem
    have hr := rmem t (by rw [hus]; exact Ioc_subset_Icc_self hmem)
    simp only [Pi.zero_apply] at hz
    rw [hz] at ht
    have hsd := side t (Ioc_subset_Icc_self hmem)
    have p := arcSpeed_pos h₁ (w t).1
    have t₃ : 0 ≤ 2 * μ * (h₂ (w t).1 * (h (w t).1 - (w t).2)) * u' t / arcSpeed h₁ (w t).1 ^ 3 :=
      div_nonneg (mul_nonneg (mul_nonneg (by positivity) hsd) hf) (by positivity)
    have a : u' t - μ / arcSpeed h₁ (w t).1 = 0 := by
      nlinarith [sq_nonneg (u' t - μ / arcSpeed h₁ (w t).1),
        sq_nonneg (v' t - μ * h₁ (w t).1 / arcSpeed h₁ (w t).1)]
    have b : v' t - μ * h₁ (w t).1 / arcSpeed h₁ (w t).1 = 0 := by
      nlinarith [sq_nonneg (u' t - μ / arcSpeed h₁ (w t).1),
        sq_nonneg (v' t - μ * h₁ (w t).1 / arcSpeed h₁ (w t).1)]
    have dg := h₂t.hasDerivAt.sub ((A.d₁ _ (sub hr)).comp t h₁t.hasDerivAt)
    rw [show (fun t => (w t).2 - h (w t).1) = (fun t => (w t).2) - h ∘ fun t => (w t).1 from rfl,
      dg.deriv]
    show v' t - h₁ (w t).1 * u' t = 0
    rw [show u' t = μ / arcSpeed h₁ (w t).1 by linarith,
      show v' t = μ * h₁ (w t).1 / arcSpeed h₁ (w t).1 by linarith]
    ring
  have acg : AbsolutelyContinuousOnInterval (fun t => (w t).2 - h (w t).1) s₁ s₂ :=
    hw.second.fun_sub ach
  have aff := affine_of_ae_deriv hs.le acg slope
  intro t ht
  have := aff t ht
  simp only [zero_mul, add_zero] at this
  rw [← on₁, sub_self] at this
  linarith

/-! ## The arc at constant speed -/

/-- The arc of `h` from `u₁` to `u₂` run at constant speed `L/(s₂ - s₁)`: absolutely continuous, on
the graph, forward when `h' ≥ 0` on `[u₁, u₂]`, with action `L²/(s₂ - s₁)`. -/
theorem arc_competitor {J : Set ℝ} {h h₁ h₂ : ℝ → ℝ} (A : Arc J h h₁ h₂) {u₁ u₂ : ℝ}
    (hu : u₁ ≤ u₂) (sub : Icc u₁ u₂ ⊆ J) (up : u₁ < u₂ → ∀ z ∈ Icc u₁ u₂, 0 ≤ h₁ z) {s₁ s₂ : ℝ}
    (hs : s₁ < s₂) :
    ∃ γ : ℝ → Coord, AC γ s₁ s₂ ∧ γ s₁ = (u₁, h u₁) ∧ γ s₂ = (u₂, h u₂) ∧
      (∀ t ∈ Icc s₁ s₂, (γ t).1 ∈ Icc u₁ u₂ ∧ (γ t).2 = h (γ t).1) ∧
      (∀ t ∈ Icc s₁ s₂, 0 ≤ (rate γ t).1 ∧ 0 ≤ (rate γ t).2) ∧
      IntegrableOn (energy γ) (Ioc s₁ s₂) ∧
      ∫ t in s₁..s₂, energy γ t = (∫ z in u₁..u₂, arcSpeed h₁ z) ^ 2 / (s₂ - s₁) := by
  have P : Positive u₁ u₂ (arcSpeed h₁) :=
    ⟨hu, A.speed_continuousOn.mono sub, fun z _ => arcSpeed_pos h₁ z⟩
  set L := ∫ z in u₁..u₂, arcSpeed h₁ z with hL
  have L₀ : 0 ≤ L := intervalIntegral.integral_nonneg hu fun z _ => (arcSpeed_pos h₁ z).le
  have hPu₂ : prim u₁ u₂ (arcSpeed h₁) u₂ = L := prim_eq ⟨hu, le_rfl⟩
  set d := s₂ - s₁ with hd
  have dpos : 0 < d := sub_pos.2 hs
  set U : ℝ → ℝ := fun t => P.iso.symm (L * (t - s₁) / d) with hU
  have one (z : ℝ) : 1 ≤ freeze u₁ u₂ (arcSpeed h₁) z := by
    simp only [freeze, arcSpeed]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (h₁ (max u₁ (min u₂ z)))])
  have dU (t : ℝ) : HasDerivAt U ((freeze u₁ u₂ (arcSpeed h₁) (U t))⁻¹ * (L / d)) t := by
    have lin : HasDerivAt (fun t => L * (t - s₁) / d) (L / d) t := by
      have := (((hasDerivAt_id t).sub_const s₁).const_mul L).div_const d
      simpa using this
    exact (P.symm_hasDerivAt _).comp t lin
  have U₁ : U s₁ = u₁ := by
    have := P.symm_prim u₁
    rw [prim_self] at this
    simp only [hU, sub_self, mul_zero, zero_div]
    exact this
  have U₂ : U s₂ = u₂ := by
    have := P.symm_prim u₂
    rw [hPu₂] at this
    simp only [hU, ← hd, mul_div_assoc, div_self dpos.ne', mul_one]
    exact this
  have Umono : Monotone U := fun t t' htt => P.iso.symm.monotone
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) L₀) dpos.le)
  have Umem (t : ℝ) (ht : t ∈ Icc s₁ s₂) : U t ∈ Icc u₁ u₂ :=
    ⟨U₁ ▸ Umono ht.1, U₂ ▸ Umono ht.2⟩
  have dU' (t : ℝ) (ht : t ∈ Icc s₁ s₂) : HasDerivAt U (L / d / arcSpeed h₁ (U t)) t := by
    refine (dU t).congr_deriv ?_
    rw [freeze_eq (Umem t ht)]
    field_simp
  have dhU (t : ℝ) (ht : t ∈ Icc s₁ s₂) :
      HasDerivAt (fun t => h (U t)) (h₁ (U t) * (L / d / arcSpeed h₁ (U t))) t :=
    (A.d₁ _ (sub (Umem t ht))).comp t (dU' t ht)
  set γ : ℝ → Coord := fun t => (U t, h (U t)) with hγ
  have rγ (t : ℝ) (ht : t ∈ Icc s₁ s₂) :
      rate γ t = (L / d / arcSpeed h₁ (U t), h₁ (U t) * (L / d / arcSpeed h₁ (U t))) := by
    simp only [rate, γ]
    rw [(dU' t ht).deriv, (dhU t ht).deriv]
  have eγ (t : ℝ) (ht : t ∈ Icc s₁ s₂) : energy γ t = (L / d) ^ 2 := by
    simp only [energy, rγ t ht]
    have p := arcSpeed_pos h₁ (U t)
    have s := arcSpeed_sq h₁ (U t)
    field_simp
    rw [s]
  -- Absolute continuity: `U` is globally Lipschitz, `h ∘ U` Lipschitz on `[s₁, s₂]`.
  have acU : AbsolutelyContinuousOnInterval U s₁ s₂ := by
    refine (lipschitzWith_of_nnnorm_deriv_le (C := (L / d).toNNReal)
      (fun t => (dU t).differentiableAt) fun t => ?_).lipschitzOnWith.absolutelyContinuousOnInterval
    rw [(dU t).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (div_nonneg L₀ dpos.le),
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.2 (by linarith [one (U t)]))
        (div_nonneg L₀ dpos.le))]
    have := one (U t)
    calc (freeze u₁ u₂ (arcSpeed h₁) (U t))⁻¹ * (L / d) ≤ 1 * (L / d) :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ this) (div_nonneg L₀ dpos.le)
      _ = L / d := one_mul _
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (A.cont₁.mono sub)
  have achU : AbsolutelyContinuousOnInterval (fun t => h (U t)) s₁ s₂ := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := (M * (L / d)).toNNReal) ?_
    rw [uIcc_of_le hs.le]
    refine (convex_Icc s₁ s₂).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (dhU t ht).hasDerivWithinAt) fun t ht => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    refine le_trans ?_ (le_max_left _ _)
    have p := arcSpeed_pos h₁ (U t)
    have s1 : 1 ≤ arcSpeed h₁ (U t) := by
      have := one (U t)
      rwa [freeze_eq (Umem t ht)] at this
    rw [norm_mul]
    refine mul_le_mul (hM _ (Umem t ht)) ?_ (norm_nonneg _)
      ((norm_nonneg _).trans (hM _ (Umem t ht)))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (div_nonneg L₀ dpos.le) p.le)]
    exact div_le_self (div_nonneg L₀ dpos.le) s1
  refine ⟨γ, ⟨acU, achU⟩, ?_, ?_, fun t ht => ⟨Umem t ht, rfl⟩, fun t ht => ?_, ?_, ?_⟩
  · simp only [γ, U₁]
  · simp only [γ, U₂]
  · rw [rγ t ht]
    have p := arcSpeed_pos h₁ (U t)
    have q : 0 ≤ L / d / arcSpeed h₁ (U t) := div_nonneg (div_nonneg L₀ dpos.le) p.le
    refine ⟨q, ?_⟩
    rcases hu.lt_or_eq with hlt | heq
    · exact mul_nonneg (up hlt _ (Umem t ht)) q
    · have : L = 0 := by rw [hL, heq, intervalIntegral.integral_same]
      simp [this]
  · refine (integrableOn_const (C := (L / d) ^ 2) measure_Ioc_lt_top.ne).congr_fun
      (fun t ht => (eγ t (Ioc_subset_Icc_self ht)).symm) measurableSet_Ioc
  · rw [intervalIntegral.integral_congr (g := fun _ => (L / d) ^ 2) fun t ht =>
      eγ t (by rwa [uIcc_of_le hs.le] at ht), intervalIntegral.integral_const, smul_eq_mul, ← hd]
    field_simp

/-- Headline-ready contact lemma. A slab minimizer that meets the graph of a `C²` function `h` at
times `s₁ < s₂`, with the graph over `[u(s₁), u(s₂)]` inside `Ω`, `h''(u)(h(u) - v) ≥ 0` in
between and `h' ≥ 0` on `[u(s₁), u(s₂)]` when `u(s₁) < u(s₂)`, follows the graph on `[s₁, s₂]`. -/
theorem Minimal.follow {Ω : Set Coord} {t₀ t₁ : ℝ} {w : ℝ → Coord} (hw : Minimal Ω t₀ t₁ w)
    {J : Set ℝ} {h h₁ h₂ : ℝ → ℝ} (A : Arc J h h₁ h₂) {s₁ s₂ : ℝ} (h₀ : t₀ ≤ s₁) (hs : s₁ < s₂)
    (hs₁ : s₂ ≤ t₁) (sub : Icc (w s₁).1 (w s₂).1 ⊆ J)
    (graph : ∀ z ∈ Icc (w s₁).1 (w s₂).1, (z, h z) ∈ Ω)
    (on₁ : (w s₁).2 = h (w s₁).1) (on₂ : (w s₂).2 = h (w s₂).1)
    (side : ∀ t ∈ Icc s₁ s₂, 0 ≤ h₂ (w t).1 * (h (w t).1 - (w t).2))
    (up : (w s₁).1 < (w s₂).1 → ∀ z ∈ Icc (w s₁).1 (w s₂).1, 0 ≤ h₁ z) :
    ∀ t ∈ Icc s₁ s₂, (w t).2 = h (w t).1 := by
  have hu : (w s₁).1 ≤ (w s₂).1 := (hw.1.mono h₀ hs.le hs₁).1
  have range (t : ℝ) (ht : t ∈ Icc s₁ s₂) : (w t).1 ∈ Icc (w s₁).1 (w s₂).1 :=
    ⟨(hw.1.mono h₀ ht.1 (ht.2.trans hs₁)).1, (hw.1.mono (h₀.trans ht.1) ht.2 hs₁).1⟩
  obtain ⟨γ, acγ, γ₁, γ₂, γon, γfwd, γfin, γE⟩ := arc_competitor A hu sub up hs
  have adm : Admissible Ω s₁ s₂ γ := by
    refine ⟨acγ, fun t ht => ?_, ?_, γfin, hs.le⟩
    · have e : γ t = ((γ t).1, h (γ t).1) := Prod.ext rfl (γon t ht).2
      rw [e]
      exact graph _ (γon t ht).1
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hmem
      exact γfwd t (Ioc_subset_Icc_self hmem)
  have e₁ : γ s₁ = w s₁ := by rw [γ₁]; exact Prod.ext rfl on₁.symm
  have e₂ : γ s₂ = w s₂ := by rw [γ₂]; exact Prod.ext rfl on₂.symm
  have rep := hw.replace h₀ hs.le hs₁ adm e₁ e₂
  rw [γE] at rep
  have sub' : uIcc s₁ s₂ ⊆ uIcc t₀ t₁ := by
    rw [uIcc_of_le hs.le, uIcc_of_le (h₀.trans (hs.le.trans hs₁))]
    exact Icc_subset_Icc h₀ hs₁
  have fwd := (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc h₀ hs₁) hw.1.forward).mono
    fun t ht => ht.1
  exact (calibration A hs (hw.1.ac.mono sub') fwd (hw.1.finite.mono_set (Ioc_subset_Ioc h₀ hs₁))
    range sub on₁ on₂ side).2 rep

end

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.calibration'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms calibration

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.arc_competitor'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms arc_competitor

/-- info: 'Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable.Minimal.follow'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minimal.follow

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Separable
