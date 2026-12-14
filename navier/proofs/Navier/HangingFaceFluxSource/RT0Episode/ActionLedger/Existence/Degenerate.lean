import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence.Slab

/-! # Existence fails without ellipticity from below

`G(x) = diag((x₂ - 1/2)², 1)` has continuous coefficients and `vᵀGv ≤ |v|²` on the unit square,
and is degenerate on the line `x₂ = 1/2`, where motion in `x₁` is free. From `(0, 0)` to `(1, 1)`
on `[0, 1]` every admissible path in the unit square costs more than `1`: Cauchy and Schwarz
give `∫ x₂'² ≥ 1`, with equality only for `x₂ = t`, and then `∫ (t - 1/2)² x₁'² = 0` forces
`x₁' = 0` almost everywhere. In the proof, moving `x₁` across `[0, 1]` in a window of length
`δ ≤ 1` around `t = 1/2` costs at most `1 + δ/4`. So the infimum `1` is not attained: all motion
in `x₁` wants to concentrate at the instant where it is free, which no absolutely continuous path
does.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence

open PotentialLower (Coord rate AC)
open SlabRegularity
open Navier.Semantics.MeanOscillation (sqNorm)

noncomputable section

/-- `G(x) = diag((x₂ - 1/2)², 1)`. -/
def degenerateMetric : SlabMetric := ⟨fun x => (x.2 - 1 / 2) ^ 2, fun _ => 0, fun _ => 1⟩

theorem degenerate_energy (x v : Coord) :
    degenerateMetric.energy x v = (x.2 - 1 / 2) ^ 2 * v.1 ^ 2 + v.2 ^ 2 := by
  simp only [degenerateMetric, SlabMetric.energy, SlabMetric.form]
  ring

/-- Every admissible path on `[0, 1]` in the unit square from `(0, 0)` to `(1, 1)` costs more
than `1`. -/
theorem degenerate_lower {ρ : ℝ → Coord} (hρ : Admissible degenerateMetric unitSquare 0 1 ρ)
    (h₀ : ρ 0 = (0, 0)) (h₁ : ρ 1 = (1, 1)) : 1 < degenerateMetric.action ρ 0 1 := by
  set A : ℝ → ℝ := fun t => ((ρ t).2 - 1 / 2) ^ 2 * (rate ρ t).1 ^ 2
  set B : ℝ → ℝ := fun t => (rate ρ t).2 ^ 2
  have eE : (fun t => degenerateMetric.energy (ρ t) (rate ρ t)) = fun t => A t + B t :=
    funext fun t => degenerate_energy _ _
  have fin : IntegrableOn (fun t => A t + B t) (Ioc 0 1) := by
    rw [← eE]
    exact hρ.finite
  have A0 : ∀ t, 0 ≤ A t := fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have B0 : ∀ t, 0 ≤ B t := fun t => sq_nonneg _
  have Bi : IntegrableOn B (Ioc 0 1) :=
    fin.mono' ((measurable_deriv _).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (B0 t)]
      linarith [A0 t])
  have Ai : IntegrableOn A (Ioc 0 1) := by
    refine (fin.sub Bi).congr_fun (fun t _ => ?_) measurableSet_Ioc
    simp only [Pi.sub_apply, add_sub_cancel_right]
  have Bii : IntervalIntegrable B volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 Bi
  have Aii : IntervalIntegrable A volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 Ai
  have split : degenerateMetric.action ρ 0 1 =
      (∫ t in (0 : ℝ)..1, A t) + ∫ t in (0 : ℝ)..1, B t := by
    rw [SlabMetric.action, eE, intervalIntegral.integral_add Aii Bii]
  have defect := StopCalibration.integral_defect 1 hρ.ac.second Bii
  rw [h₀, h₁] at defect
  have dI : IntervalIntegrable (fun t => (deriv (fun u => (ρ u).2) t - 1) ^ 2) volume 0 1 :=
    StopCalibration.defect_integrable 1 hρ.ac.second Bii
  have d0 : 0 ≤ ∫ t in (0 : ℝ)..1, (deriv (fun u => (ρ u).2) t - 1) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have a0 : 0 ≤ ∫ t in (0 : ℝ)..1, A t :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => A0 t
  by_contra hle
  replace hle := not_lt.1 hle
  -- Both defects vanish.
  have dz : ∫ t in (0 : ℝ)..1, (deriv (fun u => (ρ u).2) t - 1) ^ 2 = 0 := by
    have : ∫ t in (0 : ℝ)..1, B t = ∫ t in (0 : ℝ)..1, deriv (fun u => (ρ u).2) t ^ 2 := rfl
    simp only at defect
    linarith
  have az : ∫ t in (0 : ℝ)..1, A t = 0 := by
    have : ∫ t in (0 : ℝ)..1, B t = ∫ t in (0 : ℝ)..1, deriv (fun u => (ρ u).2) t ^ 2 := rfl
    simp only at defect
    linarith
  -- `x₂ = t`.
  have rate₂ : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), deriv (fun u => (ρ u).2) t = 1 := by
    have := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
      (ae_of_all _ fun t => sq_nonneg _) dI).1 dz
    filter_upwards [this] with t ht
    simpa [sub_eq_zero] using ht
  have y : ∀ t ∈ Icc (0 : ℝ) 1, (ρ t).2 = t := by
    intro t ht
    have := StopCalibration.affine_of_ae_deriv zero_le_one hρ.ac.second rate₂ t ht
    rw [h₀] at this
    simpa using this
  -- `x₁' = 0` almost everywhere.
  have Az := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
    (ae_of_all _ A0) Aii).1 az
  have rate₁ : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → deriv (fun u => (ρ u).1) t = 0 := by
    rw [uIoc_of_le zero_le_one]
    have h' := (ae_restrict_iff' measurableSet_Ioc).1 Az
    filter_upwards [h', (volume : Measure ℝ).ae_ne (1 / 2)] with t ht hne hI
    have e := ht hI
    simp only [A, Pi.zero_apply, y t (Ioc_subset_Icc_self hI)] at e
    have : (t - 1 / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 hne)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 e).resolve_left this)
  have zero : ∫ t in (0 : ℝ)..1, deriv (fun u => (ρ u).1) t = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) rate₁]
    simp
  rw [hρ.ac.first.integral_deriv_eq_sub, h₀, h₁] at zero
  norm_num at zero

/-- The ramp `max 0 (min 1 ((t - w)/δ))`. -/
def ramp (w δ t : ℝ) : ℝ := max 0 (min 1 ((t - w) / δ))

theorem ramp_monotone {w δ : ℝ} (hδ : 0 < δ) : Monotone (ramp w δ) := fun s t hst => by
  simp only [ramp]
  gcongr

theorem ramp_lipschitz {w δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal (1 / δ)) (ramp w δ) := by
  have aff : LipschitzWith (Real.toNNReal (1 / δ)) fun t : ℝ => (t - w) / δ := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq,
      show (s - w) / δ - (t - w) / δ = (s - t) * (1 / δ) by ring, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / δ)]
    ring_nf
    rfl
  exact (aff.const_min 1).const_max 0

theorem ramp_mem (w δ t : ℝ) : ramp w δ t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- **X7, ellipticity from below is needed.** For `G = diag((x₂ - 1/2)², 1)`, which has
polynomial coefficients, satisfies `vᵀGv ≤ |v|²` on the unit square and vanishes at
`((0, 1/2), (1, 0))`, no `λ > 0` bounds it below on the unit square; every admissible path on
`[0, 1]` in the unit square from `(0, 0)` to `(1, 1)` costs more than `1`; and for every `ε > 0`
one costs less than `1 + ε`. So the infimum `1` is not attained. -/
theorem degenerate_not_attained :
    (∀ x ∈ unitSquare, ∀ v, degenerateMetric.energy x v ≤ 1 * sqNorm v) ∧
      degenerateMetric.energy (0, 1 / 2) (1, 0) = 0 ∧
      (¬ ∃ lam > 0, ∀ x ∈ unitSquare, ∀ v, lam * sqNorm v ≤ degenerateMetric.energy x v) ∧
      (∀ ρ, Admissible degenerateMetric unitSquare 0 1 ρ → ρ 0 = (0, 0) → ρ 1 = (1, 1) →
        1 < degenerateMetric.action ρ 0 1) ∧
      ∀ ε > 0, ∃ ρ, Admissible degenerateMetric unitSquare 0 1 ρ ∧ ρ 0 = (0, 0) ∧
        ρ 1 = (1, 1) ∧ degenerateMetric.action ρ 0 1 < 1 + ε := by
  refine ⟨fun x hx v => ?_, by rw [degenerate_energy]; norm_num, ?_,
    fun ρ hρ h₀ h₁ => degenerate_lower hρ h₀ h₁, fun ε hε => ?_⟩
  · rw [degenerate_energy, sqNorm]
    have : (x.2 - 1 / 2) ^ 2 ≤ 1 := by nlinarith [hx.2.1, hx.2.2]
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg v.1), sq_nonneg v.2]
  · rintro ⟨lam, hlam, h⟩
    have := h (0, 1 / 2) ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩⟩ (1, 0)
    rw [degenerate_energy, sqNorm] at this
    norm_num at this
    linarith
  -- The ramp path.
  set δ := min 1 ε
  have hδ : 0 < δ := lt_min one_pos hε
  have hδ1 : δ ≤ 1 := min_le_left _ _
  set w := 1 / 2 - δ / 2
  set ρ : ℝ → Coord := fun t => (ramp w δ t, t)
  have lip := ramp_lipschitz (w := w) hδ
  have r0 : ramp w δ 0 = 0 := by
    simp only [ramp]
    have : (0 - w) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simp only [w]; linarith) hδ.le
    rw [min_eq_right (this.trans zero_le_one), max_eq_left this]
  have r1 : ramp w δ 1 = 1 := by
    simp only [ramp]
    have : 1 ≤ (1 - w) / δ := by
      rw [le_div_iff₀ hδ]
      simp only [w]
      linarith
    rw [min_eq_left this, max_eq_right zero_le_one]
  have rate₂ : ∀ t, (rate ρ t).2 = 1 := fun t => congrFun deriv_id'' t
  have rateBound : ∀ t, |(rate ρ t).1| ≤ 1 / δ := by
    intro t
    have := norm_deriv_le_of_lipschitz (x₀ := t) lip
    rwa [Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)] at this
  have flatLeft : ∀ t < w, (rate ρ t).1 = 0 := by
    intro t ht
    have ev : ramp w δ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      simp only [ramp]
      have : (u - w) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [mem_Iio.1 hu]) hδ.le
      rw [min_eq_right (this.trans zero_le_one), max_eq_left this]
    show deriv (ramp w δ) t = 0
    rw [ev.deriv_eq, deriv_const]
  have flatRight : ∀ t, w + δ < t → (rate ρ t).1 = 0 := by
    intro t ht
    have ev : ramp w δ =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      simp only [ramp]
      have : 1 ≤ (u - w) / δ := by
        rw [le_div_iff₀ hδ]
        linarith [mem_Ioi.1 hu]
      rw [min_eq_left this, max_eq_right zero_le_one]
    show deriv (ramp w δ) t = 0
    rw [ev.deriv_eq, deriv_const]
  have energyEq : ∀ t, degenerateMetric.energy (ρ t) (rate ρ t) =
      (t - 1 / 2) ^ 2 * (rate ρ t).1 ^ 2 + 1 := fun t => by
    rw [degenerate_energy, rate₂]
    simp [ρ]
  have bound : ∀ t, degenerateMetric.energy (ρ t) (rate ρ t) ≤ 1 / 4 + 1 := by
    intro t
    rw [energyEq]
    rcases lt_or_ge t w with h | h
    · rw [flatLeft t h]
      norm_num
    rcases lt_or_ge (w + δ) t with h' | h'
    · rw [flatRight t h']
      norm_num
    have c : (t - 1 / 2) ^ 2 ≤ (δ / 2) ^ 2 := by
      simp only [w] at h h'
      exact sq_le_sq' (by linarith) (by linarith)
    have d : (rate ρ t).1 ^ 2 ≤ (1 / δ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (rateBound t) 2
    have : (t - 1 / 2) ^ 2 * (rate ρ t).1 ^ 2 ≤ (δ / 2) ^ 2 * (1 / δ) ^ 2 :=
      mul_le_mul c d (sq_nonneg _) (sq_nonneg _)
    have e : (δ / 2) ^ 2 * (1 / δ) ^ 2 = 1 / 4 := by field_simp; ring
    linarith
  have meas : AEStronglyMeasurable (fun t => degenerateMetric.energy (ρ t) (rate ρ t))
      (volume.restrict (Ioc 0 1)) := by
    have e : (fun t => degenerateMetric.energy (ρ t) (rate ρ t)) =
        fun t => (t - 1 / 2) ^ 2 * deriv (ramp w δ) t ^ 2 + 1 := funext energyEq
    rw [e]
    exact ((((measurable_id.sub_const _).pow_const 2).mul
      ((measurable_deriv _).pow_const 2)).add_const _).aestronglyMeasurable
  have nonneg : ∀ t, 0 ≤ degenerateMetric.energy (ρ t) (rate ρ t) := fun t => by
    rw [energyEq]
    positivity
  have finite : IntegrableOn (fun t => degenerateMetric.energy (ρ t) (rate ρ t)) (Ioc 0 1) :=
    Integrable.mono' (integrableOn_const (C := 1 / 4 + 1) (by simp [Real.volume_Ioc])) meas
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (nonneg t)]; exact bound t)
  have adm : Admissible degenerateMetric unitSquare 0 1 ρ :=
    ⟨⟨lip.lipschitzOnWith.absolutelyContinuousOnInterval,
      (LipschitzWith.id.lipschitzOnWith (s := uIcc 0 1)).absolutelyContinuousOnInterval⟩,
      fun t ht => ⟨ramp_mem w δ t, ht⟩,
      ae_of_all _ fun t => ⟨(ramp_monotone hδ).deriv_nonneg, by rw [rate₂]; exact zero_le_one⟩,
      finite, zero_le_one⟩
  refine ⟨ρ, adm, by simp [ρ, r0], by simp [ρ, r1], ?_⟩
  -- Split `[0, 1]` at `w` and `w + δ`.
  have hw0 : 0 ≤ w := by simp only [w]; linarith
  have hw1 : w + δ ≤ 1 := by simp only [w]; linarith
  have ii : ∀ c d, 0 ≤ c → c ≤ d → d ≤ 1 →
      IntervalIntegrable (fun t => degenerateMetric.energy (ρ t) (rate ρ t)) volume c d :=
    fun c d hc hcd hd => (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).2
      (finite.mono_set (Ioc_subset_Ioc hc hd))
  have left : ∫ t in (0 : ℝ)..w, degenerateMetric.energy (ρ t) (rate ρ t) ≤ w := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo hw0 (ii 0 w le_rfl hw0
      (by linarith)) (intervalIntegrable_const (c := (1 : ℝ))) fun t ht => by
        rw [energyEq, flatLeft t ht.2]
        norm_num
    simpa using this
  have mid : ∫ t in w..w + δ, degenerateMetric.energy (ρ t) (rate ρ t) ≤ (1 / 4 + 1) * δ := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (ii w (w + δ) hw0
      (by linarith) hw1) (intervalIntegrable_const (c := (1 / 4 + 1 : ℝ))) fun t _ => bound t
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at this
    linarith
  have right : ∫ t in w + δ..1, degenerateMetric.energy (ρ t) (rate ρ t) ≤ 1 - (w + δ) := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo hw1 (ii (w + δ) 1 (by linarith) hw1
      le_rfl) (intervalIntegrable_const (c := (1 : ℝ))) fun t ht => by
        rw [energyEq, flatRight t ht.1]
        norm_num
    simpa using this
  have total : degenerateMetric.action ρ 0 1 =
      (∫ t in (0 : ℝ)..w, degenerateMetric.energy (ρ t) (rate ρ t)) +
        (∫ t in w..w + δ, degenerateMetric.energy (ρ t) (rate ρ t)) +
        ∫ t in w + δ..1, degenerateMetric.energy (ρ t) (rate ρ t) := by
    rw [SlabMetric.action, intervalIntegral.integral_add_adjacent_intervals
      (ii 0 w le_rfl hw0 (by linarith)) (ii w (w + δ) hw0 (by linarith) hw1),
      intervalIntegral.integral_add_adjacent_intervals (ii 0 (w + δ) le_rfl (by linarith) hw1)
      (ii (w + δ) 1 (by linarith) hw1 le_rfl)]
  have hδε : δ ≤ ε := min_le_right _ _
  rw [total]
  linarith

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Existence
