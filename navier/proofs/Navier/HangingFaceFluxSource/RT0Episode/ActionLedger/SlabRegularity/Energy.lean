import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity.Class

/-! # Constant energy on a slab

For an elliptic metric and `a < b` the energy density of a slab minimizer on `[a, b]` is constant
almost everywhere, `f(r, r') = L² / h²` with `L` its metric length and `h = b - a`. For `ε > 0` the
clock with density proportional to `l + ε` on `[a, b]`, `l = √f`, normalized to map `[a, b]` onto
itself, runs `r` through the same states with forward rates; the reparametrized path is Lipschitz
on `[a, b]`, and the change of variables `integral_image_eq_integral_abs_deriv_smul` gives action
at most `L (L + ε h) / h`, with no derivative of `r` assumed beyond the absolutely continuous
class. Minimality compares `r` with these paths, so its action `E` is at most `L (L + ε h) / h`
for every `ε > 0`, hence `E ≤ L² / h`. Cauchy and Schwarz give `L² ≤ h E`, so `E = L² / h`, and
the metric speed equals `L / h` almost everywhere. For convex `K` the endpoint chord is
admissible, since the increments of `r` are nonnegative, and minimality gives
`E ≤ Λ |Δr|² / h`; with constant energy and ellipticity this bounds the speed almost everywhere:
`|r'|² ≤ (Λ/λ) |Δr|² / h²`, and `|r'| ≤ √(2Λ/λ) / h` when `K` is convex and lies in the unit
square.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity

open PotentialLower (Coord rate AC Cell)
open Navier.Semantics.MeanOscillation (sqNorm)

noncomputable section

section Energy

variable {G : SlabMetric} {K : Set Coord} {lam Lam : ℝ} {r : ℝ → Coord} {a b : ℝ}

/-- For a metric elliptic on `K` and an admissible `r`, each component of `rate r t` has absolute
value at most `√(f / λ)`, `f` the energy density at `(r t, rate r t)`, at every `t ∈ [a, b]`. The
components of `rate r t` are the classical derivatives of the coordinates wherever those exist. -/
theorem abs_rate_le (hG : Elliptic G K lam Lam) (hr : Admissible G K a b r) {t : ℝ}
    (ht : t ∈ Icc a b) :
    |(rate r t).1| ≤ speed G r t / Real.sqrt lam ∧
      |(rate r t).2| ≤ speed G r t / Real.sqrt lam := by
  have h := hG.lower _ (hr.mem t ht) (rate r t)
  simp only [sqNorm] at h
  have e : speed G r t / Real.sqrt lam =
      Real.sqrt (G.energy (r t) (rate r t) / lam) := by
    rw [speed, Real.sqrt_div' _ hG.pos.le]
  rw [e]
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hG.pos]
    nlinarith [mul_nonneg hG.pos.le (sq_nonneg (rate r t).2)]
  · rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hG.pos]
    nlinarith [mul_nonneg hG.pos.le (sq_nonneg (rate r t).1)]

/-- For a metric elliptic on `K` and an admissible `r`, each coordinate moves on
`[t, t'] ⊆ [a, b]` by at most the metric length on `[t, t']` over `√λ`. -/
theorem abs_sub_le_length (hG : Elliptic G K lam Lam) (hr : Admissible G K a b r) {t t' : ℝ}
    (ht : a ≤ t) (htt : t ≤ t') (ht' : t' ≤ b) :
    |(r t').1 - (r t).1| ≤ length G r t t' / Real.sqrt lam ∧
      |(r t').2 - (r t).2| ≤ length G r t t' / Real.sqrt lam := by
  have sub : uIcc t t' ⊆ uIcc a b := by
    rw [uIcc_of_le htt, uIcc_of_le (ht.trans (htt.trans ht'))]
    exact Icc_subset_Icc ht ht'
  have ac := PotentialLower.AC.mono hr.ac sub
  have hab : a ≤ b := ht.trans (htt.trans ht')
  have lint := (speed_intervalIntegrable hG hab hr).mono_set sub
  have sq : 0 < Real.sqrt lam := Real.sqrt_pos.2 hG.pos
  have bound (i : Fin 2) (f : ℝ → ℝ) (hf : AbsolutelyContinuousOnInterval f t t')
      (hle : ∀ u ∈ Icc t t', |deriv f u| ≤ speed G r u / Real.sqrt lam) :
      |f t' - f t| ≤ length G r t t' / Real.sqrt lam := by
    rw [← hf.integral_deriv_eq_sub, length, ← intervalIntegral.integral_div]
    refine (intervalIntegral.abs_integral_le_integral_abs htt).trans ?_
    exact intervalIntegral.integral_mono_on htt hf.intervalIntegrable_deriv.abs
      (lint.div_const _) hle
  exact ⟨bound 0 _ ac.first fun u hu =>
      (abs_rate_le hG hr ⟨ht.trans hu.1, hu.2.trans ht'⟩).1,
    bound 1 _ ac.second fun u hu => (abs_rate_le hG hr ⟨ht.trans hu.1, hu.2.trans ht'⟩).2⟩

/-- **Reparametrization.** For `a < b`, a metric elliptic on `K`, an admissible `r` and `ε > 0`
there is an admissible path with the same endpoints and action at most `L (L + ε h) / h`; the proof
runs `r` with the clock of density proportional to `l + ε` on `[a, b]`, `l` the metric speed,
normalized to map `[a, b]` onto itself. -/
theorem exists_reparam (hab : a < b) (hG : Elliptic G K lam Lam) (hr : Admissible G K a b r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ → Coord, Admissible G K a b ρ ∧ ρ a = r a ∧ ρ b = r b ∧
      G.action ρ a b ≤ length G r a b * (length G r a b + ε * (b - a)) / (b - a) := by
  set h := b - a with hh
  have hpos : 0 < h := sub_pos.2 hab
  set l := speed G r with hl
  set L := length G r a b with hL
  have l0 : ∀ t, 0 ≤ l t := fun t => speed_nonneg t
  have lint := speed_intervalIntegrable hG hab.le hr
  have L0 : 0 ≤ L := intervalIntegral.integral_nonneg hab.le fun t _ => l0 t
  set c := h / (L + ε * h) with hcdef
  have den : 0 < L + ε * h := by positivity
  have hc : 0 < c := div_pos hpos den
  -- The clock density `ι = l + ε` on the slab, `ε` outside.
  set ι : ℝ → ℝ := fun t => (Ioc a b).indicator l t + ε with hι
  have ind : Integrable ((Ioc a b).indicator l) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 lint
  have ιint : ∀ x y, IntervalIntegrable ι volume x y := fun x y =>
    ind.intervalIntegrable.add intervalIntegrable_const
  have ιge : ∀ t, ε ≤ ι t := fun t => by
    have := indicator_nonneg (fun t _ => l0 t) t (s := Ioc a b)
    simp only [ι]
    linarith
  have ιslab : ∀ t ∈ Ioc a b, ι t = l t + ε := fun t ht => by
    simp only [ι, indicator_of_mem ht]
  set φ : ℝ → ℝ := fun t => a + c * ∫ u in a..t, ι u with hφ
  have φsub : ∀ t t', φ t' - φ t = c * ∫ u in t..t', ι u := by
    intro t t'
    simp only [φ]
    rw [← intervalIntegral.integral_interval_sub_left (ιint a t') (ιint a t)]
    ring
  have φgrow : ∀ t t', t ≤ t' → c * ε * (t' - t) ≤ φ t' - φ t := by
    intro t t' htt
    rw [φsub]
    have := intervalIntegral.integral_mono_on htt intervalIntegrable_const (ιint t t')
      fun u _ => ιge u
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    nlinarith
  have φmono : StrictMono φ := fun t t' htt => by
    have := φgrow t t' htt.le
    nlinarith [mul_pos (mul_pos hc hε) (sub_pos.2 htt)]
  have φcont : Continuous φ :=
    continuous_const.add (continuous_const.mul (intervalIntegral.continuous_primitive ιint a))
  have φa : φ a = a := by simp [φ]
  have φsurj : Function.Surjective φ := by
    intro y
    set M := |y - a| / (c * ε) + 1
    have hM : c * ε * M = |y - a| + c * ε := by
      simp only [M]
      field_simp
    have lo : φ (a - M) ≤ y := by
      have := φgrow (a - M) a (by
        have : 0 ≤ M := by positivity
        linarith)
      rw [φa, show a - (a - M) = M by ring, hM] at this
      linarith [neg_abs_le (y - a), mul_pos hc hε]
    have hi : y ≤ φ (a + M) := by
      have := φgrow a (a + M) (by
        have : 0 ≤ M := by positivity
        linarith)
      rw [φa, show a + M - a = M by ring, hM] at this
      linarith [le_abs_self (y - a), mul_pos hc hε]
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (lo.trans hi |> fun _ => (by
      have : 0 ≤ M := by positivity
      linarith : a - M ≤ a + M)) φcont.continuousOn ⟨lo, hi⟩
    exact ⟨t, ht⟩
  have Iab : ∫ u in a..b, ι u = L + ε * h := by
    rw [intervalIntegral.integral_add ind.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_of_le hab.le,
      setIntegral_indicator measurableSet_Ioc, inter_self, ← intervalIntegral.integral_of_le hab.le,
      hh, hL, length, hl]
    ring
  have φb : φ b = b := by
    simp only [φ]
    rw [Iab, hcdef]
    field_simp
    ring
  -- The inverse clock.
  set e := StrictMono.orderIsoOfSurjective φ φmono φsurj
  set ψ : ℝ → ℝ := fun s => e.symm s with hψ
  have φψ : ∀ s, φ (ψ s) = s := fun s => by
    have := e.apply_symm_apply s
    rwa [StrictMono.coe_orderIsoOfSurjective] at this
  have ψφ : ∀ t, ψ (φ t) = t := fun t => by
    have := e.symm_apply_apply t
    rwa [StrictMono.coe_orderIsoOfSurjective] at this
  have ψcont : Continuous ψ := e.symm.continuous
  have ψmono : Monotone ψ := e.symm.monotone
  have ψa : ψ a = a := by
    have := ψφ a
    rwa [φa] at this
  have ψb : ψ b = b := by
    have := ψφ b
    rwa [φb] at this
  have ψmem : ∀ s ∈ Icc a b, ψ s ∈ Icc a b := fun s hs => by
    have h1 := ψmono hs.1
    have h2 := ψmono hs.2
    rw [ψa] at h1
    rw [ψb] at h2
    exact ⟨h1, h2⟩
  -- A measurable full-measure set of good times.
  have dpos : ∀ t, 0 < c * (l t + ε) := fun t => mul_pos hc (by linarith [l0 t])
  have ιloc : LocallyIntegrable ι := ind.locallyIntegrable.add (locallyIntegrable_const ε)
  have good : ∀ᵐ t, t ∈ Ioo a b → HasDerivAt φ (c * (l t + ε)) t ∧
      DifferentiableAt ℝ (fun u => (r u).1) t ∧ DifferentiableAt ℝ (fun u => (r u).2) t ∧
      0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2 := by
    have fw := (ae_restrict_iff' measurableSet_Ioc).1 hr.forward
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral ιloc, hr.ac.first.ae_differentiableAt,
      hr.ac.second.ae_differentiableAt, fw] with t d d₁ d₂ f ht
    have htI : t ∈ uIcc a b := by
      rw [uIcc_of_le hab.le]
      exact Ioo_subset_Icc_self ht
    refine ⟨?_, d₁ htI, d₂ htI, f (Ioo_subset_Ioc_self ht)⟩
    have := ((d a).const_mul c).const_add a
    rwa [ιslab t (Ioo_subset_Ioc_self ht)] at this
  set N := {t | ¬ (t ∈ Ioo a b → HasDerivAt φ (c * (l t + ε)) t ∧
      DifferentiableAt ℝ (fun u => (r u).1) t ∧ DifferentiableAt ℝ (fun u => (r u).2) t ∧
      0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2)}
  have hN : volume N = 0 := ae_iff.1 good
  set S := Ioo a b \ toMeasurable volume N
  have Smeas : MeasurableSet S := measurableSet_Ioo.diff (measurableSet_toMeasurable _ _)
  have Ssub : ∀ t ∈ S, t ∈ Ioo a b ∧ HasDerivAt φ (c * (l t + ε)) t ∧
      DifferentiableAt ℝ (fun u => (r u).1) t ∧ DifferentiableAt ℝ (fun u => (r u).2) t ∧
      0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2 := by
    intro t ht
    refine ⟨ht.1, ?_⟩
    by_contra hn
    exact ht.2 (subset_toMeasurable _ _ (show t ∈ N from fun h' => hn (h' ht.1)))
  have Snull : volume (Ioo a b \ S) = 0 := by
    refine measure_mono_null (fun t ht => ?_) ((measure_toMeasurable N).trans hN)
    by_contra h'
    exact ht.2 ⟨ht.1, h'⟩
  have S_ae : S =ᵐ[volume] Ioc a b := by
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · rw [sdiff_eq_empty.2 fun t ht => Ioo_subset_Ioc_self (Ssub t ht).1, measure_empty]
    · refine measure_mono_null (fun t ht => ?_)
        (measure_union_null Snull (measure_singleton b))
      by_cases htb : t = b
      · exact Or.inr htb
      · exact Or.inl ⟨⟨ht.1.1, lt_of_le_of_ne ht.1.2 htb⟩, ht.2⟩
  have φinj : InjOn φ S := φmono.injective.injOn
  have φderiv : ∀ t ∈ S, HasDerivWithinAt φ (c * (l t + ε)) S t :=
    fun t ht => (Ssub t ht).2.1.hasDerivWithinAt
  have φSmeas : MeasurableSet (φ '' S) :=
    Smeas.image_of_continuousOn_injOn φcont.continuousOn φinj
  have φSsub : φ '' S ⊆ Ioo a b := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 := φmono (Ssub t ht).1.1
    have h2 := φmono (Ssub t ht).1.2
    rw [φa] at h1
    rw [φb] at h2
    exact ⟨h1, h2⟩
  -- The image has full measure in the slab.
  have intS : ∫ t in S, c * (l t + ε) = h := by
    rw [setIntegral_congr_set S_ae, integral_const_mul,
      integral_add ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 lint)
        (integrableOn_const (by simp [Real.volume_Ioc])),
      setIntegral_const, ← intervalIntegral.integral_of_le hab.le, measureReal_def,
      Real.volume_Ioc, ENNReal.toReal_ofReal hpos.le, smul_eq_mul, hcdef]
    field_simp
    rw [hL, length]
  have vol : volume (φ '' S) = ENNReal.ofReal h := by
    have := lintegral_image_eq_lintegral_abs_deriv_mul Smeas φderiv φinj (fun _ => 1)
    rw [setLIntegral_one] at this
    rw [this, ← intS, ofReal_integral_eq_lintegral_ofReal]
    · refine setLIntegral_congr_fun Smeas fun t _ => ?_
      rw [abs_of_pos (dpos t), mul_one]
    · refine Integrable.const_mul ?_ c
      exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 lint).mono_set
        fun t ht => Ioo_subset_Ioc_self (Ssub t ht).1).add (integrableOn_const
          ((measure_mono (fun t ht => Ioo_subset_Ioc_self (Ssub t ht).1)).trans_lt
            measure_Ioc_lt_top).ne)
    · exact ae_of_all _ fun t => (dpos t).le
  have rest : volume (Icc a b \ φ '' S) = 0 := by
    rw [measure_sdiff (φSsub.trans Ioo_subset_Icc_self) φSmeas.nullMeasurableSet
      (by rw [vol]; exact ENNReal.ofReal_ne_top), vol, Real.volume_Icc, tsub_self]
  have Ioc_ae : Ioc a b =ᵐ[volume] φ '' S := by
    refine ae_eq_set.2 ⟨measure_mono_null (sdiff_subset_sdiff_left Ioc_subset_Icc_self) rest, ?_⟩
    rw [sdiff_eq_empty.2 (φSsub.trans Ioo_subset_Ioc_self), measure_empty]
  -- The reparametrized path and its rate.
  set ρ : ℝ → Coord := fun s => r (ψ s) with hρ
  have ψderiv : ∀ t ∈ S, HasDerivAt ψ (c * (l t + ε))⁻¹ (φ t) := fun t ht =>
    HasDerivAt.of_local_left_inverse ψcont.continuousAt (by rw [ψφ]; exact (Ssub t ht).2.1)
      (dpos t).ne' (Eventually.of_forall φψ)
  have ρrate : ∀ t ∈ S, rate ρ (φ t) = (c * (l t + ε))⁻¹ • rate r t := by
    intro t ht
    obtain ⟨-, -, d₁, d₂, -, -⟩ := Ssub t ht
    have e₁ := HasDerivAt.comp_of_eq (φ t) d₁.hasDerivAt (ψderiv t ht) (ψφ t).symm
    have e₂ := HasDerivAt.comp_of_eq (φ t) d₂.hasDerivAt (ψderiv t ht) (ψφ t).symm
    simp only [rate]
    rw [show (fun s => (ρ s).1) = (fun u => (r u).1) ∘ ψ from rfl,
      show (fun s => (ρ s).2) = (fun u => (r u).2) ∘ ψ from rfl, e₁.deriv, e₂.deriv]
    ext <;> simp [mul_comm]
  have ρφ : ∀ t, ρ (φ t) = r t := fun t => by simp only [ρ, ψφ]
  have ρenergy : ∀ t ∈ S, G.energy (ρ (φ t)) (rate ρ (φ t)) =
      l t ^ 2 / (c * (l t + ε)) ^ 2 := by
    intro t ht
    rw [ρrate t ht, SlabMetric.energy_smul, ρφ,
      ← speed_sq hG hr (Ioo_subset_Icc_self (Ssub t ht).1), ← hl]
    field_simp
  -- Admissibility of the reparametrized path.
  have ρcont : ContinuousOn ρ (Icc a b) := by
    have rc := ac_continuousOn hr.ac
    rw [uIcc_of_le hab.le] at rc
    exact rc.comp ψcont.continuousOn ψmem
  have ρmem : ∀ s ∈ Icc a b, ρ s ∈ K := fun s hs => hr.mem _ (ψmem s hs)
  set Mlip := 1 / (c * Real.sqrt lam)
  have hMlip : 0 ≤ Mlip := by
    have := Real.sqrt_nonneg lam
    positivity
  have lip (s s' : ℝ) (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b) (hss : s ≤ s') :
      |(ρ s').1 - (ρ s).1| ≤ Mlip * (s' - s) ∧ |(ρ s').2 - (ρ s).2| ≤ Mlip * (s' - s) := by
    have ht := ψmem s hs
    have ht' := ψmem s' hs'
    have htt := ψmono hss
    obtain ⟨b₁, b₂⟩ := abs_sub_le_length hG hr ht.1 htt ht'.2
    have len : length G r (ψ s) (ψ s') ≤ (s' - s) / c := by
      have sub : uIcc (ψ s) (ψ s') ⊆ uIcc a b := by
        rw [uIcc_of_le htt, uIcc_of_le hab.le]
        exact Icc_subset_Icc ht.1 ht'.2
      have le : length G r (ψ s) (ψ s') ≤ ∫ u in ψ s..ψ s', ι u :=
        intervalIntegral.integral_mono_on_of_le_Ioo htt (lint.mono_set sub) (ιint _ _)
          fun u hu => by
            rw [ιslab u ⟨ht.1.trans_lt hu.1, hu.2.le.trans ht'.2⟩]
            linarith
      have eq : ∫ u in ψ s..ψ s', ι u = (s' - s) / c := by
        have := φsub (ψ s) (ψ s')
        rw [φψ, φψ] at this
        field_simp
        linarith
      linarith
    have sq : 0 < Real.sqrt lam := Real.sqrt_pos.2 hG.pos
    have key : length G r (ψ s) (ψ s') / Real.sqrt lam ≤ Mlip * (s' - s) := by
      rw [div_le_iff₀ sq]
      calc length G r (ψ s) (ψ s') ≤ (s' - s) / c := len
        _ = Mlip * (s' - s) * Real.sqrt lam := by
          simp only [Mlip]
          field_simp
    exact ⟨b₁.trans key, b₂.trans key⟩
  have ρlip : ActiveControls.Lipschitz ρ a b := by
    refine ⟨⟨Mlip, hMlip⟩, ?_, ?_⟩ <;>
    refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_ <;>
    rw [Real.dist_eq, Real.dist_eq] <;>
    show _ ≤ Mlip * _
    · rcases le_total s s' with hss | hss
      · rw [abs_sub_comm ((ρ s).1), abs_sub_comm s s', abs_of_nonneg (sub_nonneg.2 hss)]
        exact (lip s s' hs hs' hss).1
      · rw [abs_of_nonneg (sub_nonneg.2 hss)]
        exact (lip s' s hs' hs hss).1
    · rcases le_total s s' with hss | hss
      · rw [abs_sub_comm ((ρ s).2), abs_sub_comm s s', abs_of_nonneg (sub_nonneg.2 hss)]
        exact (lip s s' hs hs' hss).2
      · rw [abs_of_nonneg (sub_nonneg.2 hss)]
        exact (lip s' s hs' hs hss).2
  have onImage : ∀ᵐ s ∂volume.restrict (Ioc a b), s ∈ φ '' S := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have : volume (Ioc a b \ φ '' S) = 0 := (ae_eq_set.1 Ioc_ae).1
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with s hs hsI
    by_contra hn
    exact hs ⟨hsI, hn⟩
  have ρforward : ∀ᵐ s ∂volume.restrict (Ioc a b), 0 ≤ (rate ρ s).1 ∧ 0 ≤ (rate ρ s).2 := by
    filter_upwards [onImage] with s hs
    obtain ⟨t, ht, rfl⟩ := hs
    obtain ⟨-, -, -, -, f₁, f₂⟩ := Ssub t ht
    rw [ρrate t ht]
    have := (inv_pos.2 (dpos t)).le
    exact ⟨mul_nonneg this f₁, mul_nonneg this f₂⟩
  have ρbound : ∀ᵐ s ∂volume.restrict (Ioc a b), ‖G.energy (ρ s) (rate ρ s)‖ ≤ 1 / c ^ 2 := by
    filter_upwards [onImage] with s hs
    obtain ⟨t, ht, rfl⟩ := hs
    rw [ρenergy t ht, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [div_le_div_iff₀ (pow_pos (dpos t) 2) (pow_pos hc 2)]
    have := l0 t
    nlinarith [mul_pos hc hε, sq_nonneg (c * l t), mul_nonneg (mul_nonneg hc.le hc.le) this]
  have ρfinite : IntegrableOn (fun s => G.energy (ρ s) (rate ρ s)) (Ioc a b) :=
    Integrable.mono' (integrableOn_const (by simp [Real.volume_Ioc]))
      (energy_aestronglyMeasurable hG ρcont ρmem) ρbound
  have ρadm : Admissible G K a b ρ := ⟨ρlip.ac hab.le, ρmem, ρforward, ρfinite, hab.le⟩
  refine ⟨ρ, ρadm, by simp only [ρ, ψa], by simp only [ρ, ψb], ?_⟩
  -- The action estimate.
  have act : G.action ρ a b = ∫ t in S, l t ^ 2 / (c * (l t + ε)) := by
    rw [SlabMetric.action, intervalIntegral.integral_of_le hab.le, setIntegral_congr_set Ioc_ae,
      integral_image_eq_integral_abs_deriv_smul Smeas φderiv φinj]
    refine setIntegral_congr_fun Smeas fun t ht => ?_
    simp only [smul_eq_mul]
    rw [ρenergy t ht, abs_of_pos (dpos t)]
    have := (dpos t).ne'
    field_simp
  have lS : IntegrableOn l S :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 lint).mono_set
      fun t ht => Ioo_subset_Ioc_self (Ssub t ht).1
  have bound : ∫ t in S, l t ^ 2 / (c * (l t + ε)) ≤ ∫ t in S, l t / c := by
    refine integral_mono_of_nonneg (ae_of_all _ fun t => ?_) (lS.div_const c)
      (ae_of_all _ fun t => ?_)
    · have := dpos t
      positivity
    · show l t ^ 2 / (c * (l t + ε)) ≤ l t / c
      rw [div_le_div_iff₀ (dpos t) hc]
      have := l0 t
      nlinarith [mul_nonneg (mul_nonneg hc.le this) hε.le]
  have lSint : ∫ t in S, l t = L := by
    rw [setIntegral_congr_set S_ae, ← intervalIntegral.integral_of_le hab.le]
    rfl
  rw [act]
  refine bound.trans (le_of_eq ?_)
  rw [integral_div, lSint, hcdef]
  field_simp

/-- **R1, constant energy.** For a metric elliptic on `K` and `a < b`, on a slab minimizer on
`[a, b]` the action is `L² / h` and the energy density `f(r, r')` equals `L² / h²` almost
everywhere, `L` the metric length and `h = b - a`. -/
theorem Minimizer.constant_energy (hab : a < b) (hG : Elliptic G K lam Lam)
    (hr : Minimizer G K a b r) :
    G.action r a b = length G r a b ^ 2 / (b - a) ∧
      ∀ᵐ t ∂volume.restrict (Ioc a b),
        G.energy (r t) (rate r t) = length G r a b ^ 2 / (b - a) ^ 2 := by
  have adm := hr.admissible
  set h := b - a with hh
  have hpos : 0 < h := sub_pos.2 hab
  set L := length G r a b with hL
  have L0 : 0 ≤ L := intervalIntegral.integral_nonneg hab.le fun t _ => speed_nonneg t
  set E := G.action r a b with hE
  have upper : E ≤ L ^ 2 / h := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set ε := δ / (L + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨ρ, hρ, ha, hb, hact⟩ := exists_reparam hab hG adm hε
    have := hr.minimal ρ hρ ha hb
    have small : ε * L ≤ δ := by
      simp only [ε]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc E ≤ G.action ρ a b := this
      _ ≤ L * (L + ε * h) / h := hact
      _ = L ^ 2 / h + ε * L := by field_simp
      _ ≤ L ^ 2 / h + δ := by linarith
  have lower : L ^ 2 ≤ h * E := length_sq_le hG hab.le adm
  have eq : E = L ^ 2 / h := le_antisymm upper (by rw [div_le_iff₀ hpos]; linarith)
  refine ⟨eq, ?_⟩
  -- `∫ (l - L/h)² = E - L²/h = 0`.
  have lint := speed_intervalIntegrable hG hab.le adm
  have l2int := speed_sq_intervalIntegrable hG hab.le adm
  have dev : IntervalIntegrable (fun t => (speed G r t - L / h) ^ 2) volume a b := by
    have e : (fun t => (speed G r t - L / h) ^ 2) =
        fun t => speed G r t ^ 2 - 2 * (L / h) * speed G r t + (L / h) ^ 2 := by
      funext t
      ring
    rw [e]
    exact (l2int.sub (lint.const_mul _)).add intervalIntegrable_const
  have e2 : ∫ t in a..b, speed G r t ^ 2 = E := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hab.le]
    exact ae_of_all _ fun t ht => speed_sq hG adm (Ioc_subset_Icc_self ht)
  have zero : ∫ t in a..b, (speed G r t - L / h) ^ 2 = 0 := by
    have e : (fun t => (speed G r t - L / h) ^ 2) =
        fun t => speed G r t ^ 2 - 2 * (L / h) * speed G r t + (L / h) ^ 2 := by
      funext t
      ring
    rw [e, intervalIntegral.integral_add (l2int.sub (lint.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub l2int (lint.const_mul _), intervalIntegral.integral_const_mul,
      e2, intervalIntegral.integral_const, smul_eq_mul, eq]
    simp only [L, length]
    field_simp
    ring
  have ae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
    (ae_of_all _ fun t => sq_nonneg _) dev).1 zero
  have mem := (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all volume fun t (ht : t ∈ Ioc a b) =>
    speed_sq hG adm (Ioc_subset_Icc_self ht))
  filter_upwards [ae, mem] with t ht hs
  simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero, sub_eq_zero] at ht
  rw [← hs, ht]
  field_simp

/-- For `a < b` and a metric elliptic on a convex `K`, the energy density of a slab minimizer is at
most `Λ |r(b) - r(a)|² / h²` almost everywhere: compare with the endpoint chord, admissible because
`K` is convex and the increments of `r` are nonnegative, and use constant energy. -/
theorem Minimizer.energy_le (hab : a < b) (hG : Elliptic G K lam Lam) (hK : Convex ℝ K)
    (hr : Minimizer G K a b r) :
    ∀ᵐ t ∂volume.restrict (Ioc a b),
      G.energy (r t) (rate r t) ≤ Lam * sqNorm (r b - r a) / (b - a) ^ 2 := by
  have adm := hr.admissible
  obtain ⟨E, ae⟩ := hr.constant_energy hab hG
  have hpos : 0 < b - a := sub_pos.2 hab
  have inc := adm.increment_nonneg hab.le
  obtain ⟨hq, hact⟩ := chord_admissible hG hK (adm.mem a ⟨le_rfl, hab.le⟩)
    (adm.mem b ⟨hab.le, le_rfl⟩) ⟨by linarith [inc.1], by linarith [inc.2]⟩ hab
  have cmp := hr.minimal _ hq (chord_left _ _) (chord_right _ _ hab)
  rw [E] at cmp
  have key := cmp.trans hact
  filter_upwards [ae] with t ht
  rw [ht, pow_two (b - a), ← div_div, ← div_div]
  exact div_le_div_of_nonneg_right key hpos.le

/-- For `a < b` and a metric elliptic on a convex `K`, a slab minimizer has
`|r'|² ≤ (Λ / λ) |r(b) - r(a)|² / h²` almost everywhere. -/
theorem Minimizer.speed_le (hab : a < b) (hG : Elliptic G K lam Lam) (hK : Convex ℝ K)
    (hr : Minimizer G K a b r) :
    ∀ᵐ t ∂volume.restrict (Ioc a b),
      sqNorm (rate r t) ≤ Lam / lam * sqNorm (r b - r a) / (b - a) ^ 2 := by
  have mem := (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all volume fun t (ht : t ∈ Ioc a b) =>
    hr.admissible.mem t (Ioc_subset_Icc_self ht))
  filter_upwards [hr.energy_le hab hG hK, mem] with t ht hm
  have := (hG.lower _ hm (rate r t)).trans ht
  have key : sqNorm (rate r t) ≤ (Lam * sqNorm (r b - r a) / (b - a) ^ 2) / lam := by
    rw [le_div_iff₀ hG.pos]
    linarith
  exact key.trans (le_of_eq (by ring))

/-- **R1, speed bound.** If `a < b`, `K` is convex and lies in the unit square and the metric is
elliptic on `K`, a slab minimizer has `|r'| ≤ V = √(2Λ/λ) / h` almost everywhere. -/
theorem Minimizer.speed_le_unit (hab : a < b) (hG : Elliptic G K lam Lam) (hK : Convex ℝ K)
    (hunit : K ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (hr : Minimizer G K a b r) :
    ∀ᵐ t ∂volume.restrict (Ioc a b),
      sqNorm (rate r t) ≤ (Real.sqrt (2 * Lam / lam) / (b - a)) ^ 2 := by
  have pa := hunit (hr.admissible.mem a ⟨le_rfl, hab.le⟩)
  have pb := hunit (hr.admissible.mem b ⟨hab.le, le_rfl⟩)
  have Lam0 : 0 ≤ Lam := by
    have := (hG.lower _ (hr.admissible.mem a ⟨le_rfl, hab.le⟩) (1, 0)).trans
      (hG.upper _ (hr.admissible.mem a ⟨le_rfl, hab.le⟩) (1, 0))
    simp only [sqNorm] at this
    nlinarith [hG.pos]
  have two : sqNorm (r b - r a) ≤ 2 := by
    simp only [sqNorm, Prod.fst_sub, Prod.snd_sub]
    obtain ⟨⟨a1, a1'⟩, ⟨a2, a2'⟩⟩ := pa
    obtain ⟨⟨b1, b1'⟩, ⟨b2, b2'⟩⟩ := pb
    nlinarith
  filter_upwards [hr.speed_le hab hG hK] with t ht
  rw [div_pow, Real.sq_sqrt (by have := hG.pos; positivity)]
  refine ht.trans ?_
  have hpos : 0 < (b - a) ^ 2 := by have := sub_pos.2 hab; positivity
  rw [show 2 * Lam / lam / (b - a) ^ 2 = Lam / lam * 2 / (b - a) ^ 2 by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left two
    (div_nonneg Lam0 hG.pos.le)) hpos.le

end Energy

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.SlabRegularity
