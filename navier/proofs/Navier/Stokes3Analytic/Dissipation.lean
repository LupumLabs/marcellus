import Navier.Stokes3Analytic.Regularity
import Navier.Stokes3Analytic.Majorant
import Navier.Stokes3Analytic.Gluing

/-! Per-mode Duhamel inequality and integrated dissipation.

Each coefficient of a mild solution satisfies the Duhamel identity from any base time, hence
the scalar inequality `‖u t l‖ ≤ e^(-ν |κ l|² (t - s)) ‖u s l‖ + ∫_s^t e^(-ν |κ l|² (t - τ))
‖(g - B(u, u)) τ l‖`. The weighted heat-mass sum over modes gives, in `ℝ≥0∞`,
`‖u t‖_ρ + ν ∫_s^t Q(u) ≤ ‖u s‖_ρ + ∫_s^t ‖g - B(u, u)‖_ρ`, and with Lemma M2's bound on
`∫ ‖B(u, u)‖_ρ` the integrated second moment is at most `2 (K0 + δ G) / ν`. -/

namespace Navier.Stokes3Analytic.Dissipation

open Set MeasureTheory Filter Topology Bilinear Mild Local Regularity
open scoped ENNReal

/-- Second weighted moment `Q` in `ℝ≥0∞`. -/
noncomputable def dissipation (ρ : ℝ) (L : Lengths) (z : Coeff) : ℝ≥0∞ :=
  ∑' l, ENNReal.ofReal (weight ρ L l * ‖kappa L l‖ ^ 2 * ‖z l‖)

theorem dissipation_term_nonneg (ρ : ℝ) (L : Lengths) (z : Coeff) (l : Mode) :
    0 ≤ weight ρ L l * ‖kappa L l‖ ^ 2 * ‖z l‖ :=
  mul_nonneg (mul_nonneg (weight_pos ρ L l).le (sq_nonneg _)) (norm_nonneg _)

theorem dissipation_eq {ρ : ℝ} {L : Lengths} {z : Coeff} (finite : InQ ρ L z) :
    dissipation ρ L z = ENNReal.ofReal (Q ρ L z) :=
  (ENNReal.ofReal_tsum_of_nonneg (dissipation_term_nonneg ρ L z) finite).symm

/-- Triangle inequality for `mass`. -/
theorem mass_sub_le (ρ : ℝ) (L : Lengths) (a b : Coeff) :
    mass ρ L (a - b) ≤ mass ρ L a + mass ρ L b := by
  unfold mass
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun l => ?_
  rw [← ENNReal.ofReal_add (term_nonneg ρ L a l) (term_nonneg ρ L b l)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (weight_pos ρ L l).le

/-! ### The per-mode Duhamel identity and inequality -/

/-- Coefficient identity of a mild solution:
`u t l = e^(-ν |κ l|² t) u0 l + ∫_0^t e^(-ν |κ l|² (t - τ)) (g τ l - B(u τ, u τ) l)`. -/
theorem coeff_mild {nu δ : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 δ))
    (cB : ∀ l, ContinuousOn (fun s => B L (u s) (u s) l) (Icc 0 δ))
    (eu : ∀ t ∈ Icc 0 δ, u t = mild nu L u0 g u t) {t : ℝ} (ht : t ∈ Icc 0 δ) (l : Mode) :
    u t l = (heat nu t L l : ℂ) • u0 l +
      ∫ τ in (0 : ℝ)..t, (heat nu (t - τ) L l : ℂ) • (g τ l - B L (u τ) (u τ) l) := by
  have integrable : ∀ f : ℝ → EuclideanSpace ℂ (Fin 3), ContinuousOn f (Icc 0 δ) →
      IntervalIntegrable (fun τ => (heat nu (t - τ) L l : ℂ) • f τ) volume 0 t := fun f cf => by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact (Complex.continuous_ofReal.comp (continuous_heat nu L l t)).continuousOn.smul
      (cf.mono (Icc_subset_Icc le_rfl ht.2))
  rw [eu t ht]
  simp only [mild, free, S, forcing, duhamel, Pi.add_apply, Pi.sub_apply, smul_sub]
  rw [intervalIntegral.integral_sub (integrable _ (cg l)) (integrable _ (cB l)), add_sub_assoc]

/-- The coefficient identity restarted at `s ∈ [0, t]`. -/
theorem coeff_restart {nu δ : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 δ))
    (cB : ∀ l, ContinuousOn (fun s => B L (u s) (u s) l) (Icc 0 δ))
    (eu : ∀ t ∈ Icc 0 δ, u t = mild nu L u0 g u t) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ δ) (l : Mode) :
    u t l = (heat nu (t - s) L l : ℂ) • u s l +
      ∫ τ in s..t, (heat nu (t - τ) L l : ℂ) • (g τ l - B L (u τ) (u τ) l) := by
  have cn : ContinuousOn (fun τ => g τ l - B L (u τ) (u τ) l) (Icc 0 t) :=
    ((cg l).sub (cB l)).mono (Icc_subset_Icc le_rfl ht)
  have split := Gluing.integral_split (nu := nu) (L := L) (l := l) hs hst cn
  have free_split := Gluing.heat_split nu L l s 0 t (u0 l)
  rw [sub_zero, sub_zero] at free_split
  rw [coeff_mild cg cB eu ⟨hs.trans hst, ht⟩ l, coeff_mild cg cB eu ⟨hs, hst.trans ht⟩ l, split,
    free_split, smul_add, ← add_assoc]

/-- The scalar source `τ ↦ ‖g τ l - B(u τ, u τ) l‖` is continuous on `[0, δ]`. -/
theorem continuousOn_source {δ : ℝ} {L : Lengths} {g u : ℝ → Coeff}
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 δ))
    (cB : ∀ l, ContinuousOn (fun s => B L (u s) (u s) l) (Icc 0 δ)) (l : Mode) :
    ContinuousOn (fun τ => ‖g τ l - B L (u τ) (u τ) l‖) (Icc 0 δ) :=
  ((cg l).sub (cB l)).norm

/-- The per-mode Duhamel inequality on `0 ≤ s ≤ t ≤ δ`, with interval integrable source. -/
theorem coeff_duhamel_inequality {nu δ : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 δ))
    (cB : ∀ l, ContinuousOn (fun s => B L (u s) (u s) l) (Icc 0 δ))
    (eu : ∀ t ∈ Icc 0 δ, u t = mild nu L u0 g u t) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ δ) (l : Mode) :
    IntervalIntegrable (fun τ => heat nu (t - τ) L l * ‖g τ l - B L (u τ) (u τ) l‖) volume s t ∧
      ‖u t l‖ ≤ heat nu (t - s) L l * ‖u s l‖ +
        ∫ τ in s..t, heat nu (t - τ) L l * ‖g τ l - B L (u τ) (u τ) l‖ := by
  have norm_heat : ∀ τ (v : EuclideanSpace ℂ (Fin 3)),
      ‖(heat nu (t - τ) L l : ℂ) • v‖ = heat nu (t - τ) L l * ‖v‖ := fun τ v => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (heat_pos nu _ L l).le]
  refine ⟨?_, ?_⟩
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact (continuous_heat nu L l t).continuousOn.mul
      ((continuousOn_source cg cB l).mono (Icc_subset_Icc hs ht))
  rw [coeff_restart cg cB eu hs hst ht l]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (heat_pos nu _ L l).le]
  refine (intervalIntegral.norm_integral_le_integral_norm hst).trans (le_of_eq ?_)
  exact intervalIntegral.integral_congr fun τ _ => norm_heat τ _

/-! ### Heat mass over modes -/

/-- Weighted heat-mass inequality for a mild solution on `0 ≤ s ≤ t ≤ δ`:
`‖u t‖_ρ + ν ∫_s^t Q(u) ≤ ‖u s‖_ρ + ∫_s^t ‖g - B(u, u)‖_ρ` in `ℝ≥0∞`. -/
theorem dissipation_bound {nu ρ δ : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (viscous : 0 ≤ nu) (pu : PathIn ρ L δ u)
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 δ))
    (cB : ∀ l, ContinuousOn (fun s => B L (u s) (u s) l) (Icc 0 δ))
    (eu : ∀ t ∈ Icc 0 δ, u t = mild nu L u0 g u t) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ δ) :
    mass ρ L (u t) + ∫⁻ r in Ioc s t, ENNReal.ofReal nu * dissipation ρ L (u r) ≤
      mass ρ L (u s) + ∫⁻ r in Ioc s t, mass ρ L (g r - B L (u r) (u r)) := by
  have sub : Icc s t ⊆ Icc 0 δ := Icc_subset_Icc hs ht
  have cn := continuousOn_source cg cB
  have main := Majorant.heat_mass_sum (ι := Mode) (s := s) (t := t)
    (w := weight ρ L) (a := fun l => nu * ‖kappa L l‖ ^ 2)
    (x := fun l r => ‖u r l‖) (n := fun l r => ‖g r l - B L (u r) (u r) l‖) (S := fun _ => ∅)
    (fun l => (weight_pos ρ L l).le) (fun l => mul_nonneg viscous (sq_nonneg _)) hst
    (fun l => ((PathIn.continuousOn_coeff pu l).norm).mono sub)
    (fun l => ((cn l).mono (by rw [uIcc_of_le hst]; exact sub)).intervalIntegrable)
    (fun _ => countable_empty)
    (fun l r hr => (cn l).continuousAt
      (Icc_mem_nhds (by linarith [hr.1.1]) (by linarith [hr.1.2])))
    (fun l r _ => norm_nonneg _)
    (fun l r hr => (coeff_duhamel_inequality cg cB eu hs hr.1 (hr.2.trans ht) l).2)
  have rate : ∀ r, ENNReal.ofReal nu * dissipation ρ L (u r) =
      ∑' l, ENNReal.ofReal (weight ρ L l * (nu * ‖kappa L l‖ ^ 2) * ‖u r l‖) := fun r => by
    rw [dissipation, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [← ENNReal.ofReal_mul viscous]
    congr 1
    ring
  simp only [rate]
  exact main

/-! ### Integrated dissipation for the local solution -/

/-- `∫_0^δ ‖g - B(u, u)‖_ρ ≤ δ G + M · 2 J_δ (K0 + δ G)` for the local solution. -/
theorem source_mass_le (p : Problem) {K0 : ℝ} (initial : normRho p.ρ p.L p.u0 ≤ K0) :
    ∫⁻ r in Ioc 0 p.δ, mass p.ρ p.L (p.g r - B p.L (p.solution r) (p.solution r)) ≤
      ENNReal.ofReal (p.δ * p.G) +
        ENNReal.ofReal p.M * ENNReal.ofReal (2 * J p.nu p.δ * (K0 + p.δ * p.G)) := by
  calc ∫⁻ r in Ioc 0 p.δ, mass p.ρ p.L (p.g r - B p.L (p.solution r) (p.solution r))
      ≤ ∫⁻ r in Ioc 0 p.δ,
          (ENNReal.ofReal p.G + mass p.ρ p.L (B p.L (p.solution r) (p.solution r))) :=
        setLIntegral_mono' measurableSet_Ioc fun r hr => by
          refine (mass_sub_le _ _ _ _).trans (add_le_add ?_ le_rfl)
          rw [mass_eq (p.source.path.inX (Ioc_subset_Icc_self hr))]
          exact ENNReal.ofReal_le_ofReal (p.source.bound r (Ioc_subset_Icc_self hr))
    _ = ENNReal.ofReal (p.δ * p.G) +
          ∫⁻ r in Ioc 0 p.δ, mass p.ρ p.L (B p.L (p.solution r) (p.solution r)) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
          ← ENNReal.ofReal_mul p.G_nonneg, mul_comm p.G]
    _ ≤ _ := add_le_add le_rfl (picard_integrated_H p initial).2.2

/-- The integrated dissipation bound is
`∫_0^δ Q(u) ≤ (K0 + δ G + M · 2 J_δ (K0 + δ G)) / ν`. -/
theorem dissipation_integrated (p : Problem) {K0 : ℝ} (initial : normRho p.ρ p.L p.u0 ≤ K0) :
    ∫⁻ r in Ioc 0 p.δ, dissipation p.ρ p.L (p.solution r) ≤
      ENNReal.ofReal ((K0 + p.δ * p.G + p.M * 2 * J p.nu p.δ * (K0 + p.δ * p.G)) / p.nu) := by
  have hδ := p.length.le
  have K0_nonneg : 0 ≤ K0 := (normRho_nonneg _ _ _).trans initial
  have A0 : 0 ≤ K0 + p.δ * p.G := add_nonneg K0_nonneg (mul_nonneg hδ p.G_nonneg)
  have eu : ∀ t ∈ Icc 0 p.δ, p.solution t = mild p.nu p.L p.u0 p.g p.solution t :=
    fun t ht => (p.solution_spec.2 t ht).2.2.2.2
  have cB : ∀ l, ContinuousOn (fun s => B p.L (p.solution s) (p.solution s) l) (Icc 0 p.δ) :=
    (p.coeffs_admissible (p.contracting.fixedPoint p.next)).continuousOn_B
  have main := dissipation_bound p.viscous.le p.solution_spec.1
    (fun l => PathIn.continuousOn_coeff p.source.path l) cB eu le_rfl hδ le_rfl
  have start : mass p.ρ p.L (p.solution 0) ≤ ENNReal.ofReal K0 := by
    rw [eu 0 ⟨le_rfl, hδ⟩, Gluing.mild_zero, mass_eq p.finite]
    exact ENNReal.ofReal_le_ofReal initial
  have total : ENNReal.ofReal p.nu * ∫⁻ r in Ioc 0 p.δ, dissipation p.ρ p.L (p.solution r) ≤
      ENNReal.ofReal (K0 + p.δ * p.G + p.M * 2 * J p.nu p.δ * (K0 + p.δ * p.G)) :=
    calc ENNReal.ofReal p.nu * ∫⁻ r in Ioc 0 p.δ, dissipation p.ρ p.L (p.solution r)
        = ∫⁻ r in Ioc 0 p.δ, ENNReal.ofReal p.nu * dissipation p.ρ p.L (p.solution r) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ mass p.ρ p.L (p.solution p.δ) +
            ∫⁻ r in Ioc 0 p.δ, ENNReal.ofReal p.nu * dissipation p.ρ p.L (p.solution r) :=
          le_add_self
      _ ≤ _ := main
      _ ≤ ENNReal.ofReal K0 + (ENNReal.ofReal (p.δ * p.G) +
            ENNReal.ofReal p.M * ENNReal.ofReal (2 * J p.nu p.δ * (K0 + p.δ * p.G))) :=
          add_le_add start (source_mass_le p initial)
      _ = _ := by
          have pM := mul_nonneg p.M_nonneg
            (mul_nonneg (mul_nonneg zero_le_two p.J_nonneg) A0)
          rw [← ENNReal.ofReal_mul p.M_nonneg,
            ← ENNReal.ofReal_add (mul_nonneg hδ p.G_nonneg) pM,
            ← ENNReal.ofReal_add K0_nonneg (add_nonneg (mul_nonneg hδ p.G_nonneg) pM)]
          congr 1
          ring
  rw [ENNReal.ofReal_div_of_pos p.viscous,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr p.viscous).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact total

/-- The simplified bound `∫_0^δ Q(u) ≤ 2 (K0 + δ G) / ν`, from `2 M J_δ < 1`. -/
theorem dissipation_integrated_two (p : Problem) {K0 : ℝ}
    (initial : normRho p.ρ p.L p.u0 ≤ K0) :
    ∫⁻ r in Ioc 0 p.δ, dissipation p.ρ p.L (p.solution r) ≤
      ENNReal.ofReal (2 * (K0 + p.δ * p.G) / p.nu) := by
  have A0 : 0 ≤ K0 + p.δ * p.G :=
    add_nonneg ((normRho_nonneg _ _ _).trans initial) (mul_nonneg p.length.le p.G_nonneg)
  refine (dissipation_integrated p initial).trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right ?_ p.viscous.le))
  nlinarith [mul_le_mul_of_nonneg_right p.contraction.le A0]

/-- Transfer to any continuous solenoidal mild solution on `[0, δ]` by `unique_ambient`. -/
theorem dissipation_integrated_of_solves (p : Problem) {K0 : ℝ}
    (initial : normRho p.ρ p.L p.u0 ≤ K0) {u : ℝ → Coeff} (pu : PathIn p.ρ p.L p.δ u)
    (su : ∀ s ∈ Icc 0 p.δ, Solenoidal p.L (u s))
    (eu : ∀ t ∈ Icc 0 p.δ, u t = mild p.nu p.L p.u0 p.g u t) :
    ∫⁻ r in Ioc 0 p.δ, dissipation p.ρ p.L (u r) ≤
        ENNReal.ofReal ((K0 + p.δ * p.G + p.M * 2 * J p.nu p.δ * (K0 + p.δ * p.G)) / p.nu) ∧
      ∫⁻ r in Ioc 0 p.δ, dissipation p.ρ p.L (u r) ≤
        ENNReal.ofReal (2 * (K0 + p.δ * p.G) / p.nu) := by
  have same := unique_ambient p.viscous p.radius pu p.solution_spec.1 su
    (fun s hs => (p.solution_spec.2 s hs).2.2.1) eu fun t ht => (p.solution_spec.2 t ht).2.2.2.2
  have equal : ∫⁻ r in Ioc 0 p.δ, dissipation p.ρ p.L (u r) =
      ∫⁻ r in Ioc 0 p.δ, dissipation p.ρ p.L (p.solution r) :=
    setLIntegral_congr_fun measurableSet_Ioc fun r hr => by
      simp only [same r (Ioc_subset_Icc_self hr)]
  rw [equal]
  exact ⟨dissipation_integrated p initial, dissipation_integrated_two p initial⟩

/-! ### The fixture -/

/-- The fixture (`ν = 1/20`, `δ = 1/500`, `M = 2`, `K0 = 1`, `G = 453/250`): the mild solution
has `∫_0^δ Q(u) ≤ 2 (1 + δ G) / ν = 40 · 125453/125000 = 40.14496`. -/
theorem dissipation_integrated_fixture {ρ : ℝ} {L : Lengths} {u0 : Coeff} {g : ℝ → Coeff}
    (radius : 0 ≤ ρ) (finite : InX ρ L u0) (real : IsReal u0) (mean : MeanZero u0)
    (solenoidal : Solenoidal L u0) (initial : normRho ρ L u0 ≤ 1)
    (source : ForcingPath ρ L (1/500) (453/250) g) :
    ∃ u : ℝ → Coeff, PathIn ρ L (1/500) u ∧ (∀ t ∈ Icc 0 (1/500 : ℝ),
      IsReal (u t) ∧ MeanZero (u t) ∧ Solenoidal L (u t) ∧ normRho ρ L (u t) ≤ 2 ∧
        u t = mild (1/20) L u0 g u t) ∧
      ∫⁻ r in Ioc 0 (1/500), dissipation ρ L (u r) ≤ ENNReal.ofReal (40 * (125453/125000)) := by
  obtain ⟨small, -, -, -, -, -⟩ := fixture_constants
  have selfMap : normRho ρ L u0 + 1/500 * (453/250) + J (1/20) (1/500) * 2 ^ 2 ≤ 2 := by
    norm_num
    linarith
  let p : Problem := ⟨1/20, ρ, 1/500, 2, 453/250, L, u0, g, by norm_num, radius, by norm_num,
    finite, real, mean, solenoidal, source, selfMap, by linarith⟩
  refine ⟨p.solution, p.solution_spec.1, p.solution_spec.2,
    (dissipation_integrated_two p initial).trans (le_of_eq ?_)⟩
  change ENNReal.ofReal (2 * (1 + 1/500 * (453/250)) / (1/20)) = _
  norm_num

/-- The fixture bound for any continuous solenoidal mild solution on `[0, 1/500]`. -/
theorem dissipation_integrated_fixture_of_solves {ρ : ℝ} {L : Lengths} {u0 : Coeff}
    {g u : ℝ → Coeff} (radius : 0 ≤ ρ) (finite : InX ρ L u0) (real : IsReal u0)
    (mean : MeanZero u0) (solenoidal : Solenoidal L u0) (initial : normRho ρ L u0 ≤ 1)
    (source : ForcingPath ρ L (1/500) (453/250) g) (pu : PathIn ρ L (1/500) u)
    (su : ∀ s ∈ Icc 0 (1/500 : ℝ), Solenoidal L (u s))
    (eu : ∀ t ∈ Icc 0 (1/500 : ℝ), u t = mild (1/20) L u0 g u t) :
    ∫⁻ r in Ioc 0 (1/500), dissipation ρ L (u r) ≤ ENNReal.ofReal (40 * (125453/125000)) := by
  obtain ⟨small, -, -, -, -, -⟩ := fixture_constants
  have selfMap : normRho ρ L u0 + 1/500 * (453/250) + J (1/20) (1/500) * 2 ^ 2 ≤ 2 := by
    norm_num
    linarith
  let p : Problem := ⟨1/20, ρ, 1/500, 2, 453/250, L, u0, g, by norm_num, radius, by norm_num,
    finite, real, mean, solenoidal, source, selfMap, by linarith⟩
  refine (dissipation_integrated_of_solves p initial pu su eu).2.trans (le_of_eq ?_)
  change ENNReal.ofReal (2 * (1 + 1/500 * (453/250)) / (1/20)) = _
  norm_num

/-- info: 'Navier.Stokes3Analytic.Dissipation.dissipation_term_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Dissipation.dissipation_term_nonneg

/-- info: 'Navier.Stokes3Analytic.Dissipation.dissipation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Dissipation.dissipation_eq

/-- info: 'Navier.Stokes3Analytic.Dissipation.mass_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Dissipation.mass_sub_le

/-- info: 'Navier.Stokes3Analytic.Dissipation.coeff_mild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Dissipation.coeff_mild

/-- info: 'Navier.Stokes3Analytic.Dissipation.coeff_restart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Dissipation.coeff_restart

/-- info: 'Navier.Stokes3Analytic.Dissipation.continuousOn_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Dissipation.continuousOn_source

/-- info: 'Navier.Stokes3Analytic.Dissipation.coeff_duhamel_inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Dissipation.coeff_duhamel_inequality

/-- info: 'Navier.Stokes3Analytic.Dissipation.dissipation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Dissipation.dissipation_bound

/-- info: 'Navier.Stokes3Analytic.Dissipation.source_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Dissipation.source_mass_le

/-- info: 'Navier.Stokes3Analytic.Dissipation.dissipation_integrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Dissipation.dissipation_integrated

/-- info: 'Navier.Stokes3Analytic.Dissipation.dissipation_integrated_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Dissipation.dissipation_integrated_two

/-- info: 'Navier.Stokes3Analytic.Dissipation.dissipation_integrated_of_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Dissipation.dissipation_integrated_of_solves

/-- info: 'Navier.Stokes3Analytic.Dissipation.dissipation_integrated_fixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Dissipation.dissipation_integrated_fixture

/-- info: 'Navier.Stokes3Analytic.Dissipation.dissipation_integrated_fixture_of_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Dissipation.dissipation_integrated_fixture_of_solves

end Navier.Stokes3Analytic.Dissipation
