import Mhd.Hall.HallTerminalFixedGrid
import Mhd.Hall.HallTerminalObservation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exact controls for the Hall streaming producer

The two signed fine paths share a stationary coarse trajectory. The producer
uses the full native band, two fine slabs and one coarse slab. The words below
are in eighths of a physical exchange unit per physical time unit.
-/

namespace Mhd.HallStreamingProducerControl

noncomputable section

open MeasureTheory Set
open HallAdjoint (dot hallCross)
open HallAdjoint.Periodic (Field)
open HallTerminalFixedGrid
open HallTerminalObservation
open NativeHallGuide
open scoped BigOperators

private theorem fine_rate_bounds {t T : ℝ} (ht : t ∈ Icc 0 T) :
    exchangeRate 1 t ∈ Icc (16 - 40 * T ^ 2) 16 := by
  rw [exchange_rate_eq]
  change 16 * (1 : ℝ) * Real.cos (Real.sqrt 5 * t) ∈ _
  have hcos := Real.one_sub_sq_div_two_le_cos (x := Real.sqrt 5 * t)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hcos
  have ht₂ := pow_le_pow_left₀ ht.1 ht.2 2
  exact ⟨by linarith, by linarith [Real.cos_le_one (Real.sqrt 5 * t)]⟩

private theorem neg_fine_rate (t : ℝ) : exchangeRate (-1) t = -exchangeRate 1 t := by
  rw [exchange_rate_eq, exchange_rate_eq]
  ring

/-- The fine envelopes supplied to the Rust producer, in its rate-word units. -/
theorem fine_slab_rate_envelopes (t : ℝ) :
    (t ∈ Icc 0 (1 / 8) →
      8 * exchangeRate 1 t ∈ Icc 123 128 ∧ 8 * exchangeRate (-1) t ∈ Icc (-128) (-123)) ∧
    (t ∈ Icc (1 / 8) (1 / 4) →
      8 * exchangeRate 1 t ∈ Icc 108 128 ∧ 8 * exchangeRate (-1) t ∈ Icc (-128) (-108)) := by
  constructor <;> intro ht
  · have h := fine_rate_bounds ht
    rw [neg_fine_rate]
    exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  · have h := fine_rate_bounds ⟨(by norm_num : (0 : ℝ) ≤ 1 / 8).trans ht.1, ht.2⟩
    rw [neg_fine_rate]
    exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, ⟨by linarith [h.2], by linarith [h.1]⟩⟩

/-- For full retention the envelope bounds the native guide rate itself. -/
theorem fine_native_rate (σ t : ℝ) :
    nativeGuideRate fine fineCoefficient guide (finePath σ t - constant guide) =
      exchangeRate σ t := by
  simp [nativeGuideRate, exchangeRate]

/-- The one coarse slab uses the constant rate word zero. -/
theorem coarse_slab_rate :
    nativeGuideRate coarse coarseCoefficient guide (coarseField - constant guide) = 0 := by
  rw [nativeGuideRate, sub_add_cancel, coarse_electric, wedge_guide]
  simp [componentSums, Field.x, Field.y, Field.z, guide, dot]

private theorem fine_rate_continuous (σ : ℝ) : Continuous (exchangeRate σ) := by
  rw [show exchangeRate σ = (fun t ↦ 16 * σ * Real.cos (Real.sqrt 5 * t)) from
    funext (exchange_rate_eq σ)]
  fun_prop

/-- The signed physical exchanges lie in the Rust ledger's intervals in eighths. -/
theorem signed_controls :
    8 * exchange 1 (1 / 4) ∈ Icc 14 44 ∧ 8 * exchange (-1) (1 / 4) ∈ Icc (-46) (-16) := by
  have h := integral_mem_enclosure (a := 0) (b := 1 / 4)
    (lo := fun _ ↦ (108 : ℝ) / 8) (rate := exchangeRate 1) (hi := fun _ ↦ 16) (by norm_num)
    intervalIntegrable_const ((fine_rate_continuous 1).intervalIntegrable _ _) intervalIntegrable_const
    (fun _ ht ↦ by
      have h := fine_rate_bounds ht
      exact ⟨by linarith [h.1], h.2⟩)
  simp [intervalIntegral.integral_const] at h
  rw [opposite_exchanges]
  change 8 * (∫ t in (0 : ℝ)..(1 / 4), exchangeRate 1 t) ∈ Icc 14 44 ∧
    8 * -(∫ t in (0 : ℝ)..(1 / 4), exchangeRate 1 t) ∈ Icc (-46) (-16)
  exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, ⟨by linarith [h.2], by linarith [h.1]⟩⟩

private theorem subtract_guide_metric_le {Site : Type*} [Fintype Site] (grid : Grid Site)
    (b : Density Site) (hz : ∀ q, (b q).2.2 = 1) :
    metricPair grid (b - constant guide) (b - constant guide) ≤ metricPair grid b b := by
  unfold metricPair HallAdjoint.Periodic.pair
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ ?_) grid.volume_pos.le
  simp [dot, Pi.sub_apply, constant, guide, hz q]

private theorem size_le_sixteen {Site : Type*} [Fintype Site] (grid : Grid Site)
    (b : Density Site) (hz : ∀ q, (b q).2.2 = 1)
    (he : energy grid b ≤ 128) : nativeSize grid (b - constant guide) ≤ 16 := by
  have hmetric := (subtract_guide_metric_le grid b hz).trans
    (show metricPair grid b b ≤ (16 : ℝ) ^ 2 by unfold energy at he; linarith)
  exact (Real.sqrt_le_sqrt hmetric).trans_eq (Real.sqrt_sq (by norm_num))

/-- The time-uniform physical fluctuation cap on the fine signed paths. -/
theorem fine_fluctuation_cap (σ t : ℝ) (hσ : σ ^ 2 = 1) :
    nativeSize fine (finePath σ t - constant guide) ≤ 16 :=
  size_le_sixteen fine _ (fun _ ↦ rfl) <| (fine_path_caps σ t hσ).1.le.trans (by norm_num)

/-- The corresponding fluctuation cap on the stationary coarse path. -/
theorem coarse_fluctuation_cap :
    nativeSize coarse (coarseField - constant guide) ≤ 16 := by
  refine size_le_sixteen coarse _ (fun _ ↦ rfl) ?_
  norm_num [energy, metricPair, Grid.volume, coarse, HallAdjoint.Periodic.pair, dot,
    coarseField, Fintype.sum_prod_type, Fin.sum_univ_succ]
  change 8 * ((1 : ℝ) * 1 + 1 + ((-1) * (-1) + 1)) / 2 ≤ 128
  norm_num

private theorem fine_current_sq_continuous (σ : ℝ) :
    Continuous (fun t ↦ trueCurrentSq fine (finePath σ t)) := by
  have hf : Continuous (finePath σ) :=
    continuous_iff_continuousAt.mpr (fun t ↦ (fine_solves σ t).continuousAt)
  have hj : Continuous (fun t ↦ current fine (finePath σ t)) :=
    (LinearMap.continuous_of_finiteDimensional (current fine)).comp hf
  unfold trueCurrentSq metricPair HallAdjoint.Periodic.pair dot
  fun_prop

/-- The fine whole-window time-square cap for the true ungathered edge current. -/
theorem fine_current_budget (σ : ℝ) (hσ : σ ^ 2 = 1) :
    (∫ t in (0 : ℝ)..(1 / 4), trueCurrentSq fine (finePath σ t)) ≤ 128 := by
  calc
    _ ≤ ∫ _ : ℝ in (0 : ℝ)..(1 / 4), (512 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num)
        ((fine_current_sq_continuous σ).intervalIntegrable _ _) intervalIntegrable_const
        (fun t _ ↦ (fine_path_caps σ t hσ).2)
    _ = _ := by norm_num [intervalIntegral.integral_const]

/-- The same current-square budget is valid for the stationary coarse path. -/
theorem coarse_current_budget :
    (∫ _ : ℝ in (0 : ℝ)..(1 / 4), trueCurrentSq coarse coarseField) ≤ 128 := by
  norm_num [coarse_current_sq, intervalIntegral.integral_const]

section Stencils

variable {Site : Type*} [Fintype Site]

private def scalarSq (f : Site → ℝ) : ℝ := ∑ q, f q ^ 2

private theorem scalarSq_nonneg (f : Site → ℝ) : 0 ≤ scalarSq f :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem average_sq_le (s : Equiv.Perm Site) (f : Site → ℝ) :
    scalarSq (forwardAverage s f) ≤ scalarSq f := by
  have hshift : (∑ q, f (s q) ^ 2) = scalarSq f :=
    Equiv.sum_comp s (fun q ↦ f q ^ 2)
  calc
    _ ≤ ∑ q, (f q ^ 2 + f (s q) ^ 2) / 2 :=
      Finset.sum_le_sum fun q _ ↦ by
        rw [forwardAverage_apply]
        nlinarith [sq_nonneg (f q - f (s q))]
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, hshift]; unfold scalarSq; ring

private theorem difference_sq_le (s : Equiv.Perm Site) {h : ℝ} (hh : 1 ≤ h) (f : Site → ℝ) :
    scalarSq (backwardDifference s h f) ≤ 4 * scalarSq f := by
  have hhpos := zero_lt_one.trans_le hh
  have hInv := pow_le_pow_left₀ (inv_nonneg.mpr hhpos.le) ((inv_le_one₀ hhpos).mpr hh) 2
  have hshift : (∑ q, f (s.symm q) ^ 2) = scalarSq f :=
    Equiv.sum_comp s.symm (fun q ↦ f q ^ 2)
  calc
    _ ≤ ∑ q, 2 * (f q ^ 2 + f (s.symm q) ^ 2) :=
      Finset.sum_le_sum fun q _ ↦ by
        rw [backwardDifference_apply, mul_pow]
        calc
          _ ≤ 1 ^ 2 * (f q - f (s.symm q)) ^ 2 :=
            mul_le_mul_of_nonneg_right hInv (sq_nonneg _)
          _ ≤ _ := by nlinarith [sq_nonneg (f q + f (s.symm q))]
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, hshift]; unfold scalarSq; ring

private theorem difference_of_derivatives_le (s t : Equiv.Perm Site) {h k : ℝ}
    (hh : 1 ≤ h) (hk : 1 ≤ k) (f g : Site → ℝ) :
    scalarSq (backwardDifference s h f - backwardDifference t k g) ≤
      8 * (scalarSq f + scalarSq g) := by
  let a := backwardDifference s h f
  let b := backwardDifference t k g
  calc
    _ ≤ ∑ q, 2 * (a q ^ 2 + b q ^ 2) :=
      Finset.sum_le_sum fun q _ ↦ by
        change (a q - b q) ^ 2 ≤ _
        nlinarith [sq_nonneg (a q + b q)]
    _ = 2 * (scalarSq a + scalarSq b) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]; rfl
    _ ≤ _ := by linarith [difference_sq_le s hh f, difference_sq_le t hk g]

private def densitySq (z : Density Site) : ℝ := scalarSq z.x + scalarSq z.y + scalarSq z.z

private theorem size_eq (grid : Grid Site) (z : Density Site) :
    nativeSize grid z = Real.sqrt grid.volume * Real.sqrt (densitySq z) := by
  rw [nativeSize, metricPair, Real.sqrt_mul grid.volume_pos.le]
  simp only [HallAdjoint.Periodic.pair, dot, densitySq, scalarSq, Field.x, Field.y, Field.z,
    Finset.sum_add_distrib, pow_two]

private theorem sqrt_le_four {a b : ℝ} (h : a ≤ 16 * b) :
    Real.sqrt a ≤ 4 * Real.sqrt b := by
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show (16 : ℝ) = 4 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]

private theorem current_sq_le (grid : Grid Site) (z : Density Site)
    (hx : 1 ≤ grid.spacing.1) (hy : 1 ≤ grid.spacing.2.1) (hz : 1 ≤ grid.spacing.2.2) :
    densitySq (current grid z) ≤ 16 * densitySq z := by
  have h1 : scalarSq (current grid z).x ≤ 8 * (scalarSq z.z + scalarSq z.y) :=
    difference_of_derivatives_le grid.wraps.y grid.wraps.z hy hz z.z z.y
  have h2 : scalarSq (current grid z).y ≤ 8 * (scalarSq z.x + scalarSq z.z) :=
    difference_of_derivatives_le grid.wraps.z grid.wraps.x hz hx z.x z.z
  have h3 : scalarSq (current grid z).z ≤ 8 * (scalarSq z.y + scalarSq z.x) :=
    difference_of_derivatives_le grid.wraps.x grid.wraps.y hx hy z.y z.x
  unfold densitySq
  linarith

private theorem current_size_le (grid : Grid Site) (z : Density Site)
    (hx : 1 ≤ grid.spacing.1) (hy : 1 ≤ grid.spacing.2.1) (hz : 1 ≤ grid.spacing.2.2) :
    nativeSize grid (current grid z) ≤ 4 * nativeSize grid z := by
  rw [size_eq, size_eq, mul_left_comm 4]
  exact mul_le_mul_of_nonneg_left (sqrt_le_four (current_sq_le grid z hx hy hz))
    (Real.sqrt_nonneg _)

private theorem gather_edges_sq_le (grid : Grid Site) (z : Density Site) :
    densitySq (gatherEdges grid z) ≤ densitySq z := by
  unfold densitySq
  exact add_le_add (add_le_add
    ((average_sq_le _ _).trans (average_sq_le _ z.x))
    ((average_sq_le _ _).trans (average_sq_le _ z.y)))
    ((average_sq_le _ _).trans (average_sq_le _ z.z))

private theorem pairing_sq_le (grid : Grid Site) (z : Density Site) :
    densitySq (pairing grid z) ≤ densitySq z := by
  unfold densitySq
  exact add_le_add (add_le_add
    ((average_sq_le _ _).trans ((average_sq_le _ _).trans (average_sq_le _ z.x)))
    ((average_sq_le _ _).trans ((average_sq_le _ _).trans (average_sq_le _ z.y))))
    ((average_sq_le _ _).trans ((average_sq_le _ _).trans (average_sq_le _ z.z)))

private theorem guide_contraction_abs_le (k : Site → ℝ) (hk : ∀ q, |k q| ≤ 3)
    (u v : Density Site) :
    |∑ q, dot (hallCross (k q) (u q) (v q)) guide| ≤
      6 * Real.sqrt (densitySq u) * Real.sqrt (densitySq v) := by
  have hpair (f g : Site → ℝ) :
      |∑ q, k q * (f q * g q)| ≤ 3 * Real.sqrt (scalarSq f) * Real.sqrt (scalarSq g) := by
    calc
      _ ≤ ∑ q, |k q * (f q * g q)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q, 3 * (|f q| * |g q|) := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (hk q) (by positivity)
      _ = 3 * ∑ q, |f q| * |g q| := by rw [Finset.mul_sum]
      _ ≤ _ := by
        have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun q ↦ |f q|) (fun q ↦ |g q|)
        simp only [sq_abs] at h
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hsum :
      (∑ q, dot (hallCross (k q) (u q) (v q)) guide) =
        (∑ q, k q * (u.x q * v.y q)) - (∑ q, k q * (u.y q * v.x q)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [dot, hallCross, guide, Field.x, Field.y]
    ring
  have hxy (a b : Density Site) :
      Real.sqrt (scalarSq a.x) * Real.sqrt (scalarSq b.y) ≤
        Real.sqrt (densitySq a) * Real.sqrt (densitySq b) := by
    gcongr <;> unfold densitySq <;> linarith [scalarSq_nonneg a.x, scalarSq_nonneg a.y,
      scalarSq_nonneg a.z, scalarSq_nonneg b.x, scalarSq_nonneg b.y, scalarSq_nonneg b.z]
  have hyx := hxy v u
  rw [mul_comm (Real.sqrt (scalarSq v.x)), mul_comm (Real.sqrt (densitySq v))] at hyx
  rw [hsum]
  calc
    _ ≤ |∑ q, k q * (u.x q * v.y q)| + |∑ q, k q * (u.y q * v.x q)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (∑ q, k q * (u.x q * v.y q)) (-∑ q, k q * (u.y q * v.x q))
    _ ≤ _ := by
      have h1 := hpair u.x v.y
      have h2 := hpair u.y v.x
      nlinarith only [h1, h2, hxy u v, hyx]

private theorem native_bilinear_cap (grid : Grid Site) (k : Site → ℝ)
    (hx : 1 ≤ grid.spacing.1) (hy : 1 ≤ grid.spacing.2.1) (hz : 1 ≤ grid.spacing.2.2)
    (hk : ∀ q, |k q| ≤ 3) (u v : Density Site) :
    |nativeGuideForm grid k guide u v| ≤ 128 * nativeSize grid u * nativeSize grid v := by
  have hcurrent (z : Density Site) :
      Real.sqrt (densitySq (gatherEdges grid (current grid z))) ≤ 4 * Real.sqrt (densitySq z) := by
    exact sqrt_le_four ((gather_edges_sq_le grid _).trans (current_sq_le grid z hx hy hz))
  have hpaired (z : Density Site) :
      Real.sqrt (densitySq (gatherEdges grid (pairing grid z))) ≤ Real.sqrt (densitySq z) :=
    Real.sqrt_le_sqrt ((gather_edges_sq_le grid _).trans (pairing_sq_le grid z))
  have hcontraction (a b : Density Site) :
      |∑ q, dot (hallCross (k q) (gatherEdges grid (current grid a) q)
        (gatherEdges grid (pairing grid b) q)) guide| ≤
        24 * Real.sqrt (densitySq a) * Real.sqrt (densitySq b) := by
    refine (guide_contraction_abs_le k hk _ _).trans ?_
    calc
      _ ≤ 6 * (4 * Real.sqrt (densitySq a)) * Real.sqrt (densitySq b) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hcurrent a) (by norm_num))
          (hpaired b) (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  rw [nativeGuideForm_apply, abs_mul, abs_of_pos grid.volume_pos, size_eq, size_eq]
  have hsz := Real.sq_sqrt grid.volume_pos.le
  calc
    _ ≤ grid.volume * (24 * Real.sqrt (densitySq u) * Real.sqrt (densitySq v) +
        24 * Real.sqrt (densitySq v) * Real.sqrt (densitySq u)) :=
      mul_le_mul_of_nonneg_left ((abs_add_le ..).trans
        (add_le_add (hcontraction u v) (hcontraction v u))) grid.volume_pos.le
    _ = 48 * grid.volume * (Real.sqrt (densitySq u) * Real.sqrt (densitySq v)) := by ring
    _ ≤ 128 * grid.volume * (Real.sqrt (densitySq u) * Real.sqrt (densitySq v)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) grid.volume_pos.le)
        (by positivity)
    _ = _ := by
      conv_lhs => rw [← hsz]
      ring

private theorem mode_below_cutoff (grid : Grid Site) (z : Density Site)
    (hx : 1 ≤ grid.spacing.1) (hy : 1 ≤ grid.spacing.2.1) (hz : 1 ≤ grid.spacing.2.2)
    {waveNumber : ℝ} (hSize : 0 < nativeSize grid z)
    (hMode : nativeSize grid (current grid z) = waveNumber * nativeSize grid z) :
    waveNumber ≤ 32768 := by
  have h := current_size_le grid z hx hy hz
  rw [hMode] at h
  exact ((mul_le_mul_iff_of_pos_right hSize).mp h).trans (by norm_num)

/-- The full-retention projector on both grids is the identity, which
contracts the native norm and has zero omitted-mode norm at the given cutoff. -/
theorem identity_projection_tail (grid : Grid Site) (z : Density Site) :
    nativeSize grid ((LinearMap.id : Density Site →ₗ[ℝ] Density Site) z) ≤ nativeSize grid z ∧
    nativeSize grid (z - (LinearMap.id : Density Site →ₗ[ℝ] Density Site) z) ≤
      nativeSize grid (current grid z) / 32768 := by
  constructor
  · rfl
  · simp [nativeSize, metricPair, HallAdjoint.Periodic.pair, dot]
    positivity

end Stencils

/-- The supplied cutoff retains every nonzero true-curl mode on the fine grid.
A mode's wavenumber scales its physical face norm into its current norm. -/
theorem fine_mode_below_cutoff (z : Density FineSite) {waveNumber : ℝ}
    (hSize : 0 < nativeSize fine z)
    (hMode : nativeSize fine (current fine z) = waveNumber * nativeSize fine z) :
    waveNumber ≤ 32768 :=
  mode_below_cutoff fine z (by norm_num [fine]) (by norm_num [fine]) (by norm_num [fine]) hSize hMode

/-- The same cutoff retains every nonzero true-curl mode on the coarse grid. -/
theorem coarse_mode_below_cutoff (z : Density CoarseSite) {waveNumber : ℝ}
    (hSize : 0 < nativeSize coarse z)
    (hMode : nativeSize coarse (current coarse z) = waveNumber * nativeSize coarse z) :
    waveNumber ≤ 32768 :=
  mode_below_cutoff coarse z (by norm_num [coarse]) (by norm_num [coarse]) (by norm_num [coarse])
    hSize hMode

/-- The input cap covers the symmetric native guide form on the fine grid. -/
theorem fine_bilinear_cap (u v : Density FineSite) :
    |nativeGuideForm fine fineCoefficient guide u v| ≤ 128 * nativeSize fine u * nativeSize fine v := by
  refine native_bilinear_cap _ _ (by norm_num [fine]) (by norm_num [fine]) (by norm_num [fine]) ?_ u v
  intro q
  obtain ⟨i, j, k⟩ := q
  fin_cases i
  · change |(2 : ℝ) + 1| ≤ 3
    norm_num
  · change |(2 : ℝ) + (-1)| ≤ 3
    norm_num

/-- The same cap covers the symmetric native guide form on the coarse grid. -/
theorem coarse_bilinear_cap (u v : Density CoarseSite) :
    |nativeGuideForm coarse coarseCoefficient guide u v| ≤
      128 * nativeSize coarse u * nativeSize coarse v := by
  exact native_bilinear_cap _ _ (by norm_num [coarse]) (by norm_num [coarse]) (by norm_num [coarse])
    (fun _ ↦ by norm_num [coarseCoefficient]) u v

end

end Mhd.HallStreamingProducerControl
