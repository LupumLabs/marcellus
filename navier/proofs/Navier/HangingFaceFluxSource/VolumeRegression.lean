import Navier.HangingFaceFluxSource.CubicReconstruction
import Navier.HangingFaceFluxSource.MeshMidpoint

/-! The cubic pressure and non-singleton word box in the volume identity. -/

open Aeneas Aeneas.Std Result InnerProductSpace MeasureTheory

namespace Navier.HangingFaceFluxSource.VolumeRegression

open Navier.HangingFaceFlux NavierHangingFaceFluxSource

noncomputable section

private def cubic : Pressure where
  xxx := 1
  xyy := -3

/-- Cubic pressure `x³ - 3xy²`. -/
def cubicPressure (z : ℂ) : ℝ := cubic.value z.re z.im

private theorem cubicPressure_eq_realPart : cubicPressure = fun z : ℂ => (z ^ 3).re := by
  funext z
  norm_num [cubicPressure, Pressure.value, cubic, pow_succ, Complex.mul_re, Complex.mul_im]
  ring

private theorem cubicPressure_harmonic {s : Set ℂ} : HarmonicOnNhd cubicPressure s := by
  rw [cubicPressure_eq_realPart]
  intro z _
  have ident : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
  exact (ident.pow 3).harmonicAt_re

private theorem cubicPressure_smooth : ContDiff ℝ 1 cubicPressure := by
  rw [cubicPressure_eq_realPart]
  have ident : ContDiff ℝ 1 (fun z : ℂ => z) := contDiff_id
  exact Complex.reCLM.contDiff.comp (ident.pow 3)

theorem cubic_means :
    pressureMeans cubicPressure 1 = ⟨-1, -1/4, -1/4, 9/4, 9/4⟩ := by
  change pressureMeans (fun z => cubic.value z.re z.im) 1 = _
  rw [pressureMeans_polynomial, trueSquareMeans_eq _ one_pos]
  unfold squareMeansAt onFiveSquares
  congr 1 <;> norm_num [Pressure.boxMoment, cubic, momentOne, momentTwo, momentThree]

theorem cubic_numerator : upperNumerator (pressureMeans cubicPressure 1) = -8 := by
  norm_num [cubic_means, upperNumerator]

theorem cubic_sharp : upperSharpMean 1 (horizontalFlux 1 cubicPressure) = 1 := by
  have derivative (y : ℝ) :
      fderiv ℝ cubicPressure ⟨0, y⟩ 1 = deriv (fun x => cubic.value x y) 0 :=
    (hasDerivAt_horizontal (cubicPressure_smooth.differentiable (by norm_num) ⟨0, y⟩)).deriv.symm
  have face : upperSharpMean 1 (horizontalFlux 1 cubicPressure) = cubic.faceMean 1 0 1 := by
    simp only [upperSharpMean, horizontalFlux, derivative, Pressure.faceMean, sub_zero]
  rw [face, Pressure.faceMean_eq_normalMoment _ _ zero_lt_one]
  norm_num [Pressure.normalMoment, cubic, momentOne, momentTwo]

private def words : FiveMeans (I64 × I64) :=
  ⟨((-101)#i64, (-99)#i64), ((-26)#i64, (-24)#i64), ((-26)#i64, (-24)#i64),
    (224#i64, 226#i64), (224#i64, 226#i64)⟩

private theorem enclosed : PressureBox 100 words (pressureMeans cubicPressure 1) := by
  rw [cubic_means]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals norm_num [words]

private theorem native_endpoints :
    leaf.upper_numerator_range words.coarse words.lower words.upper words.nextLower words.nextUpper
      ⦃ q => q.1.val = -820 ∧ q.2.val = -780 ⦄ :=
  WP.spec_mono (upper_range_spec _ _ _ _ _) fun _ bounds =>
    ⟨bounds.1.trans (by decide), bounds.2.trans (by decide)⟩

private def cubicDomain : Set ℂ := Set.Ioo (-3) 3 ×ℂ Set.Ioo (-2) 2

private theorem cubic_contains_support : upperDiskCollar 1 (1 / 2) ∪ upperRowBox 1 ⊆ cubicDomain := by
  intro z hz
  change (-3 < z.re ∧ z.re < 3) ∧ (-2 < z.im ∧ z.im < 2)
  rcases hz with ⟨y, hy, hz⟩ | hz
  · have distBound : ‖z - (⟨0, y⟩ : ℂ)‖ ≤ 1 / 2 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    have xBound : |z.re| ≤ 1 / 2 := by
      have realBound := (Complex.abs_re_le_norm _).trans distBound
      change |z.re - 0| ≤ 1 / 2 at realBound
      simpa only [sub_zero] using realBound
    have yBound : |z.im - y| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans distBound
    obtain ⟨left, right⟩ := abs_le.mp xBound
    obtain ⟨below, above⟩ := abs_le.mp yBound
    exact ⟨⟨by linarith only [left], by linarith only [right]⟩,
      ⟨by linarith only [below, hy.1], by linarith only [above, hy.2]⟩⟩
  · have hx : z.re ∈ Set.Icc (-2 : ℝ) 2 := by
      have inside : z.re ∈ Set.Icc (-2 * (1 : ℝ)) (2 * 1) := hz.1
      simpa only [mul_one] using inside
    have hy : z.im ∈ Set.Icc (-1 : ℝ) 1 := hz.2
    exact ⟨⟨by linarith only [hx.1], by linarith only [hx.2]⟩,
      ⟨by linarith only [hy.1], by linarith only [hy.2]⟩⟩

private theorem cubic_flux_memLp : MemLp (physicalFlux 1 cubicPressure) 2 (volume.restrict cubicDomain) := by
  let closedBox : Set ℂ := Set.Icc (-3) 3 ×ℂ Set.Icc (-2) 2
  have contained : cubicDomain ⊆ closedBox :=
    fun _ hz => ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩
  have hcompact : IsCompact closedBox := isCompact_Icc.reProdIm isCompact_Icc
  have hflux : ContinuousOn (physicalFlux 1 cubicPressure) closedBox :=
    (continuousOn_physicalFlux isOpen_univ cubicPressure_smooth.contDiffOn).mono (Set.subset_univ _)
  have hsq : ContinuousOn (fun z => ‖physicalFlux 1 cubicPressure z‖ ^ 2) closedBox := by fun_prop
  have hmem : MemLp (physicalFlux 1 cubicPressure) 2 (volume.restrict closedBox) :=
    (memLp_two_iff_integrable_sq_norm (hflux.aestronglyMeasurable hcompact.measurableSet)).2
      (hsq.integrableOn_compact hcompact)
  exact hmem.mono_measure (Measure.restrict_mono_set _ contained)

private theorem radius_positive : (0 : ℝ) < 1 / 2 := by norm_num

/-- The native pressure box gives a negative raw upper row. Its volume midpoint
enclosure is positive along the positive horizontal normal. Reversing the
normal negates and exchanges the endpoints, certifying a negative flux. -/
theorem cubic_volume_signs :
    leaf.upper_numerator_range words.coarse words.lower words.upper words.nextLower words.nextUpper
      ⦃ q =>
        let sharp := upperSharpMean 1 (horizontalFlux 1 cubicPressure)
        let reversed := upperSharpMean 1 (fun z => -horizontalFlux 1 cubicPressure z)
        let L := (q.1.val : ℝ) / (8 * 100) + 2
        let U := (q.2.val : ℝ) / (8 * 100) + 2
        q.1.val = -820 ∧ q.2.val = -780 ∧
        L = 39 / 40 ∧ U = 41 / 40 ∧ L ≤ sharp ∧ sharp ≤ U ∧ SignSound sharp .Positive ∧
        -U = -41 / 40 ∧ -L = -39 / 40 ∧ -U ≤ reversed ∧ reversed ≤ -L ∧
        SignSound reversed .Negative ⦄ := by
  let exactFlux := cubic_flux_memLp.toLp _
  let weight := upperDefectWeightLp cubicDomain zero_lt_one radius_positive
  have defect := upperSharpMean_sub_upperRow_eq_inner zero_lt_one radius_positive isOpen_univ
    (Set.subset_univ _) cubicPressure_smooth.contDiffOn cubic_contains_support cubicPressure_harmonic
    cubic_flux_memLp
  have center : ⟪upperDefectWeightLp cubicDomain zero_lt_one radius_positive,
      fluxMidpoint exactFlux exactFlux⟫_ℝ = 2 := by
    have midpoint : fluxMidpoint exactFlux exactFlux = exactFlux := by
      rw [fluxMidpoint, ← two_smul ℝ exactFlux, smul_smul]
      norm_num
    rw [midpoint]
    change ⟪upperDefectWeightLp cubicDomain zero_lt_one radius_positive, cubic_flux_memLp.toLp _⟫_ℝ = 2
    rw [← defect, cubic_sharp, cubic_numerator]
    norm_num
  have estimate := upper_sharp_range_of_volume_midpoint words (residualBound := 0)
    (weightBound := ‖weight‖) (by norm_num) zero_lt_one zero_lt_one radius_positive enclosed
    isOpen_univ (Set.subset_univ _) cubicPressure_smooth.contDiffOn cubic_contains_support
    cubicPressure_harmonic cubic_flux_memLp exactFlux exactFlux (by simp [exactFlux])
    (by simp) le_rfl
  obtain ⟨q, returned, bounds⟩ := WP.spec_imp_exists estimate
  have endpoints := native_endpoints
  rw [returned, WP.spec_ok] at endpoints ⊢
  have hL : (q.1.val : ℝ) / (8 * 100) + 2 = 39 / 40 := by norm_num [endpoints.1]
  have hU : (q.2.val : ℝ) / (8 * 100) + 2 = 41 / 40 := by norm_num [endpoints.2]
  simp only [mul_zero, zero_div, zero_mul, sub_zero, add_zero, div_one, one_mul] at bounds
  rw [center] at bounds
  have positive : 0 < upperSharpMean 1 (horizontalFlux 1 cubicPressure) :=
    lt_of_lt_of_le (by rw [hL]; norm_num) bounds.1
  have reverseMean : upperSharpMean 1 (fun z => -horizontalFlux 1 cubicPressure z) =
      -upperSharpMean 1 (horizontalFlux 1 cubicPressure) := by
    simp only [upperSharpMean, intervalIntegral.integral_neg, neg_div]
  dsimp only
  rw [reverseMean]
  refine ⟨endpoints.1, endpoints.2, hL, hU, bounds.1, bounds.2, positive, ?_, ?_,
    neg_le_neg bounds.2, neg_le_neg bounds.1, neg_neg_of_pos positive⟩
  · rw [hU]
    ring
  · rw [hL]
    ring


section SolverWitness

open CubicReconstruction Set

private def cubicGrid : RectGrid 1 1 where
  x := ![-3, 0, 3]
  y := ![-2, 0, 2]
  x_strict := Fin.strictMono_iff_lt_succ.mpr (by
    intro i
    fin_cases i
    · change (-3 : ℝ) < 0
      norm_num
    · change (0 : ℝ) < 3
      norm_num)
  y_strict := Fin.strictMono_iff_lt_succ.mpr (by
    intro i
    fin_cases i
    · change (-2 : ℝ) < 0
      norm_num
    · change (0 : ℝ) < 2
      norm_num)

private theorem cubicGrid_domain : cubicGrid.domain = cubicDomain := rfl

private theorem cubicGrid_closedDomain :
    cubicGrid.closedDomain = Icc (-3) 3 ×ℂ Icc (-2) 2 := rfl

private theorem on_cubic_boundary {z : ℂ} (hz : z ∈ cubicGrid.closedDomain \ cubicGrid.domain) :
    z.re = -3 ∨ z.re = 3 ∨ z.im = -2 ∨ z.im = 2 := by
  have closed := hz.1
  rw [cubicGrid_closedDomain] at closed
  by_contra outside
  push Not at outside
  apply hz.2
  rw [cubicGrid_domain]
  exact ⟨⟨lt_of_le_of_ne closed.1.1 outside.1.symm, lt_of_le_of_ne closed.1.2 outside.2.1⟩,
    ⟨lt_of_le_of_ne closed.2.1 outside.2.2.1.symm, lt_of_le_of_ne closed.2.2 outside.2.2.2⟩⟩

private def reconstruction : RectReconstruction cubicGrid (fun _ => 0) boundary where
  potential := fun _ => CubicReconstruction.potential
  flux := fun _ => equilibrated
  cell_smooth _ := ⟨univ, isOpen_univ, subset_univ _, potential_contDiff.contDiffOn,
    (trialFlux_contDiff _ _).contDiffOn⟩
  outer_trace c _ hz outside := potential_boundary
    (on_cubic_boundary ⟨cubicGrid.closedCell_subset_closedDomain c hz, outside⟩)
  vertical_trace _ _ _ _ := ⟨rfl, rfl⟩
  horizontal_trace _ _ _ _ := ⟨rfl, rfl⟩
  cell_divergence _ _ _ := trialFlux_divergence _ _ _

private theorem cubicPressure_eq_potential : cubicPressure = CubicReconstruction.potential := by
  funext z
  rw [potential_eq]
  norm_num [cubicPressure, Pressure.value, cubic]
  ring

private theorem exactPressure :
    RectExactPressure cubicGrid 1 (fun _ => 0) boundary cubicPressure where
  smooth := by
    rw [cubicPressure_eq_realPart]
    have identity : ContDiff ℝ 2 (fun z : ℂ => z) := contDiff_id
    exact ⟨univ, isOpen_univ, subset_univ _, (Complex.reCLM.contDiff.comp
      (identity.pow 3)).contDiffOn⟩
  outer_trace z hz := by
    rw [cubicPressure_eq_potential]
    exact potential_boundary (on_cubic_boundary hz)
  divergence z _ := by
    rw [cubicPressure_eq_potential, planarDivergence, potential_flux]
    exact trialFlux_divergence _ _ z

private theorem conforming_ae :
    ⇑(reconstruction.conformingLp 1) =ᵐ[volume.restrict cubicGrid.domain]
      physicalFlux 1 CubicReconstruction.potential :=
  (reconstruction.conformingLp_ae 1).trans (cubicGrid.assemble_const_ae _)

private theorem equilibrated_ae :
    ⇑reconstruction.equilibratedLp =ᵐ[volume.restrict cubicGrid.domain] equilibrated :=
  reconstruction.equilibratedLp_ae.trans (cubicGrid.assemble_const_ae _)

/-- The squared constitutive mismatch of the actual eight-step iterate,
computed with the assembled Gram matrix. -/
theorem cubic_solver_mismatch_sq :
    ‖reconstruction.equilibratedLp - reconstruction.conformingLp 1‖ ^ 2 =
      (29592 / 5) * epsilon ^ 2 := by
  rw [reconstruction.mismatch_norm_sq_eq_integral 1]
  have integrand : (fun z => ‖cubicGrid.assemble reconstruction.flux z -
      cubicGrid.assemble (fun c => physicalFlux 1 (reconstruction.potential c)) z‖ ^ 2) =ᵐ[
        volume.restrict cubicGrid.domain] (fun z => ‖trialFlux (3 * epsilon) (-3 * epsilon) z‖ ^ 2) := by
    filter_upwards [cubicGrid.assemble_const_ae equilibrated,
      cubicGrid.assemble_const_ae (physicalFlux 1 CubicReconstruction.potential)] with z hq hc
    change ‖cubicGrid.assemble (fun _ => equilibrated) z -
      cubicGrid.assemble (fun _ => physicalFlux 1 CubicReconstruction.potential) z‖ ^ 2 = _
    rw [hq, hc, mismatch_eq]
  rw [integral_congr_ae integrand, cubicGrid.integral_domain_eq_iterated
    (((trialFlux_contDiff _ _ (n := 1)).continuous.norm.pow 2).continuousOn)]
  change (∫ y in (-2 : ℝ)..2, ∫ x in (-3 : ℝ)..3,
    ‖trialFlux (3 * epsilon) (-3 * epsilon) ⟨x, y⟩‖ ^ 2) = _
  obtain ⟨h₁, h₂, h₃⟩ := gram_values
  rw [gram_quadratic, h₁, h₂, h₃]
  norm_num
  ring

theorem cubic_solver_mismatch :
    0 < ‖reconstruction.equilibratedLp - reconstruction.conformingLp 1‖ ∧
      ‖reconstruction.equilibratedLp - reconstruction.conformingLp 1‖ ≤ 1 / 20 := by
  have nonneg := norm_nonneg (reconstruction.equilibratedLp - reconstruction.conformingLp 1)
  have cap : (29592 / 5 : ℝ) * epsilon ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by norm_num [epsilon]
  constructor
  · apply lt_of_le_of_ne nonneg
    intro zero
    have square := cubic_solver_mismatch_sq
    rw [← zero] at square
    norm_num at square
    exact epsilon_pos.ne' square
  · apply (sq_le_sq₀ nonneg (by norm_num)).mp
    rw [cubic_solver_mismatch_sq]
    exact cap

private theorem midpoint_re_ae :
    (fun z => (fluxMidpoint (reconstruction.conformingLp 1)
        reconstruction.equilibratedLp z).re) =ᵐ[volume.restrict cubicGrid.domain]
      (fun z => (3 - 3 * epsilon / 2) * quadratic z) := by
  unfold fluxMidpoint
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ)
      (reconstruction.conformingLp 1 + reconstruction.equilibratedLp),
    Lp.coeFn_add (reconstruction.conformingLp 1) reconstruction.equilibratedLp,
    conforming_ae, equilibrated_ae] with z hsmul hadd hc hq
  simp only [Pi.smul_apply, Pi.add_apply] at hsmul hadd
  rw [hsmul, hadd, hc, hq, midpoint_horizontal]

private theorem grid_contains_support :
    upperDiskCollar 1 (1 / 2) ∪ upperRowBox 1 ⊆ cubicGrid.domain := by
  rw [cubicGrid_domain]
  exact cubic_contains_support

private theorem reconstructed_center :
    ⟪upperDefectWeightLp cubicGrid.domain one_pos radius_positive,
      fluxMidpoint (reconstruction.conformingLp 1) reconstruction.equilibratedLp⟫_ℝ =
        2 - epsilon := by
  rw [L2.inner_def]
  have pairing : (fun z => ⟪upperDefectWeightLp cubicGrid.domain one_pos radius_positive z,
        fluxMidpoint (reconstruction.conformingLp 1) reconstruction.equilibratedLp z⟫_ℝ) =ᵐ[
      volume.restrict cubicGrid.domain]
      (fun z => (3 - 3 * epsilon / 2) * (upperDefectWeight 1 (1 / 2) z * quadratic z)) := by
    filter_upwards [(memLp_upperDefectWeight cubicGrid.domain one_pos radius_positive).coeFn_toLp,
      midpoint_re_ae] with z hw hm
    change upperDefectWeightLp cubicGrid.domain one_pos radius_positive z =
      (upperDefectWeight 1 (1 / 2) z : ℂ) at hw
    rw [hw]
    simp [Complex.inner, Complex.mul_re, hm]
    ring
  rw [integral_congr_ae pairing, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by
      rw [upperDefectWeight_eq_zero_of_notMem one_pos radius_positive
        (fun h => hz (grid_contains_support h)), zero_mul, mul_zero]),
    integral_const_mul, defectWeight_quadratic_integral]
  ring

/-- At unit width and conductivity the checked eight-step flux has a nonzero
mismatch. Its signed correction accepts the unchanged five-mean word box with
a strictly positive lower endpoint and width one fifth. -/
theorem cubic_solver_volume_signs :
    leaf.upper_numerator_range words.coarse words.lower words.upper words.nextLower words.nextUpper
      ⦃ q =>
        let sharp := upperSharpMean 1 (horizontalFlux 1 cubicPressure)
        let L := (q.1.val : ℝ) / (8 * 100) + ((2 - epsilon) - 3 / 40)
        let U := (q.2.val : ℝ) / (8 * 100) + ((2 - epsilon) + 3 / 40)
        q.1.val = -820 ∧ q.2.val = -780 ∧
        L = 9 / 10 - epsilon ∧ U = 11 / 10 - epsilon ∧
        0 < L ∧ U - L = 1 / 5 ∧ U - L ≤ 1 / 2 ∧
        L ≤ sharp ∧ sharp ≤ U ∧ SignSound sharp .Positive ⦄ := by
  have residual : ‖reconstruction.equilibratedLp - reconstruction.conformingLp 1‖ / Real.sqrt 1
      ≤ (1 / 20 : ℝ) := by
    simpa using cubic_solver_mismatch.2
  have estimate := upper_sharp_range_of_mesh_midpoint words (by norm_num) one_pos one_pos enclosed
    reconstruction exactPressure grid_contains_support cubicPressure_harmonic residual
  obtain ⟨q, returned, bounds⟩ := WP.spec_imp_exists estimate
  have endpoints := native_endpoints
  rw [returned, WP.spec_ok] at endpoints ⊢
  dsimp only at bounds ⊢
  rw [reconstructed_center] at bounds
  have lower : (q.1.val : ℝ) / (8 * 100) + ((2 - epsilon) - 3 / 40) = 9 / 10 - epsilon := by
    norm_num [endpoints.1]
    ring
  have upper : (q.2.val : ℝ) / (8 * 100) + ((2 - epsilon) + 3 / 40) = 11 / 10 - epsilon := by
    norm_num [endpoints.2]
    ring
  have margin : (0 : ℝ) < (q.1.val : ℝ) / (8 * 100) + ((2 - epsilon) - 3 / 40) := by
    rw [lower]
    norm_num [epsilon]
  have width : (11 / 10 : ℝ) - epsilon - (9 / 10 - epsilon) = 1 / 5 := by ring
  have hl : (q.1.val : ℝ) / (8 * 100) + ((2 - epsilon) - 3 / 40) ≤
      upperSharpMean 1 (horizontalFlux 1 cubicPressure) := by
    norm_num at bounds
    linarith only [bounds.1]
  have hu : upperSharpMean 1 (horizontalFlux 1 cubicPressure) ≤
      (q.2.val : ℝ) / (8 * 100) + ((2 - epsilon) + 3 / 40) := by
    norm_num at bounds
    linarith only [bounds.2]
  exact ⟨endpoints.1, endpoints.2, lower, upper, margin,
    by rw [lower, upper, width], by rw [lower, upper, width]; norm_num,
    hl, hu, lt_of_lt_of_le margin hl⟩

section PiecewiseWitness

private def perturbationScale : ℝ := 1 / 2000

private def chartSign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

private theorem chartSign_sq (i : Fin 2) : chartSign i ^ 2 = 1 := by
  unfold chartSign
  split <;> norm_num

/-- Use the four polynomial extensions of the rectangular hat. -/
private def perturbation (c : RectGrid.Cell 1 1) (z : ℂ) : ℝ :=
  perturbationScale * (3 + chartSign c.1 * z.re) * (2 + chartSign c.2 * z.im)

private def piecewisePotential (c : RectGrid.Cell 1 1) (z : ℂ) : ℝ :=
  CubicReconstruction.potential z + perturbation c z

private theorem x_chart {c : RectGrid.Cell 1 1} {z : ℂ} (hz : z ∈ cubicGrid.closedCell c) :
    3 + chartSign c.1 * z.re = 3 - |z.re| := by
  rcases c with ⟨i, j⟩
  fin_cases i
  · have hx : z.re ≤ 0 := hz.1.2
    change 3 + (1 : ℝ) * z.re = 3 - |z.re|
    rw [abs_of_nonpos hx]
    ring
  · have hx : 0 ≤ z.re := hz.1.1
    change 3 + (-1 : ℝ) * z.re = 3 - |z.re|
    rw [abs_of_nonneg hx]
    ring

private theorem y_chart {c : RectGrid.Cell 1 1} {z : ℂ} (hz : z ∈ cubicGrid.closedCell c) :
    2 + chartSign c.2 * z.im = 2 - |z.im| := by
  rcases c with ⟨i, j⟩
  fin_cases j
  · have hy : z.im ≤ 0 := hz.2.2
    change 2 + (1 : ℝ) * z.im = 2 - |z.im|
    rw [abs_of_nonpos hy]
    ring
  · have hy : 0 ≤ z.im := hz.2.1
    change 2 + (-1 : ℝ) * z.im = 2 - |z.im|
    rw [abs_of_nonneg hy]
    ring

private theorem perturbation_contDiff (c : RectGrid.Cell 1 1) :
    ContDiff ℝ 1 (perturbation c) := by
  have hre : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
  exact (contDiff_const.mul (contDiff_const.add (contDiff_const.mul hre))).mul
    (contDiff_const.add (contDiff_const.mul him))

private def piecewiseReconstruction : RectReconstruction cubicGrid (fun _ => 0) boundary where
  potential := piecewisePotential
  flux := reconstruction.flux
  cell_smooth c := ⟨univ, isOpen_univ, subset_univ _,
    (potential_contDiff.add (perturbation_contDiff c)).contDiffOn,
    (trialFlux_contDiff _ _).contDiffOn⟩
  outer_trace c z hz outside := by
    have outer := on_cubic_boundary ⟨cubicGrid.closedCell_subset_closedDomain c hz, outside⟩
    simp only [piecewisePotential, perturbation, x_chart hz, y_chart hz,
      potential_boundary outer, add_eq_left]
    rcases outer with h | h | h | h <;> norm_num [h]
  vertical_trace i j y _ := by
    fin_cases i
    change piecewisePotential (0, j) ⟨0, y⟩ = piecewisePotential (1, j) ⟨0, y⟩ ∧ _
    exact ⟨by simp [piecewisePotential, perturbation], rfl⟩
  horizontal_trace i j x _ := by
    fin_cases j
    change piecewisePotential (i, 0) ⟨x, 0⟩ = piecewisePotential (i, 1) ⟨x, 0⟩ ∧ _
    exact ⟨by simp [piecewisePotential, perturbation], rfl⟩
  cell_divergence := reconstruction.cell_divergence

private def perturbationFlux (c : RectGrid.Cell 1 1) (z : ℂ) : ℂ :=
  ⟨-perturbationScale * chartSign c.1 * (2 + chartSign c.2 * z.im),
    -perturbationScale * chartSign c.2 * (3 + chartSign c.1 * z.re)⟩

private theorem piecewise_flux_difference (c : RectGrid.Cell 1 1) (z : ℂ) :
    physicalFlux 1 (piecewisePotential c) z - physicalFlux 1 CubicReconstruction.potential z =
      perturbationFlux c z := by
  let a := chartSign c.1
  let b := chartSign c.2
  have hx : HasFDerivAt (fun z : ℂ => 3 + a * z.re) (a • Complex.reCLM) z :=
    (Complex.reCLM.hasFDerivAt.const_mul a).const_add 3
  have hy : HasFDerivAt (fun z : ℂ => 2 + b * z.im) (b • Complex.imCLM) z :=
    (Complex.imCLM.hasFDerivAt.const_mul b).const_add 2
  have deriv := ((hasFDerivAt_const perturbationScale z).mul hx).mul hy
  have hd : fderiv ℝ (piecewisePotential c) z =
      fderiv ℝ CubicReconstruction.potential z + fderiv ℝ (perturbation c) z :=
    fderiv_add ((potential_contDiff (n := 1)).differentiable one_ne_zero z)
      ((perturbation_contDiff c).differentiable one_ne_zero z)
  change HasFDerivAt (perturbation c) _ z at deriv
  rw [deriv.fderiv] at hd
  apply Complex.ext <;>
    simp only [physicalFlux, horizontalFlux, Complex.sub_re, Complex.sub_im, hd,
      add_apply, smul_apply, zero_apply, Pi.mul_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re,
      Complex.I_im, smul_eq_mul, perturbationFlux, a, b] <;> ring

/-- The horizontal constitutive flux jumps across the upper interior edge. -/
theorem piecewise_cubic_flux_jump :
    (physicalFlux 1 (piecewisePotential (1, 1)) ⟨0, 1⟩).re -
      (physicalFlux 1 (piecewisePotential (0, 1)) ⟨0, 1⟩).re = 2 * perturbationScale := by
  have left := congrArg Complex.re (piecewise_flux_difference (0, 1) ⟨0, 1⟩)
  have right := congrArg Complex.re (piecewise_flux_difference (1, 1) ⟨0, 1⟩)
  norm_num [Complex.sub_re, perturbationFlux, chartSign] at left right
  linarith only [left, right]

private theorem perturbation_flux_norm_sq {c : RectGrid.Cell 1 1} {z : ℂ}
    (hz : z ∈ cubicGrid.closedCell c) :
    ‖perturbationFlux c z‖ ^ 2 =
      perturbationScale ^ 2 * ((2 - |z.im|) ^ 2 + (3 - |z.re|) ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, perturbationFlux, x_chart hz, y_chart hz]
  calc
    _ = perturbationScale ^ 2 *
        (chartSign c.1 ^ 2 * (2 - |z.im|) ^ 2 + chartSign c.2 ^ 2 * (3 - |z.re|) ^ 2) := by ring
    _ = _ := by rw [chartSign_sq, chartSign_sq, one_mul, one_mul]

private theorem integral_folded_sq {a : ℝ} (ha : 0 ≤ a) :
    (∫ x in -a..a, (a - |x|) ^ 2) = 2 * a ^ 3 / 3 := by
  have l : (∫ x in -a..0, (a - |x|) ^ 2) = ∫ x in -a..0, (x + a) ^ 2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (neg_nonpos.mpr ha)]
    intro x hx
    change (a - |x|) ^ 2 = (x + a) ^ 2
    rw [abs_of_nonpos hx.2, sub_neg_eq_add, add_comm]
  have r : (∫ x in 0..a, (a - |x|) ^ 2) = ∫ x in 0..a, (a - x) ^ 2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha]
    intro x hx
    change (a - |x|) ^ 2 = (a - x) ^ 2
    rw [abs_of_nonneg hx.1]
  have continuous : Continuous (fun x : ℝ => (a - |x|) ^ 2) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous.intervalIntegrable (-a) 0) (continuous.intervalIntegrable 0 a), l, r,
    intervalIntegral.integral_comp_add_right (f := fun x : ℝ => x ^ 2) a,
    intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ 2) a]
  norm_num [integral_pow]
  ring

private theorem piecewise_equilibrated_eq :
    piecewiseReconstruction.equilibratedLp = reconstruction.equilibratedLp := rfl

/-- The squared error of the piecewise constitutive flux against the uniform
constitutive flux. The latter equals the exact flux of this benchmark. -/
theorem piecewise_cubic_conforming_error_sq :
    ‖piecewiseReconstruction.conformingLp 1 - reconstruction.conformingLp 1‖ ^ 2 =
      104 * perturbationScale ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  let diff := piecewiseReconstruction.conformingLp 1 - reconstruction.conformingLp 1
  let profile := fun z : ℂ => perturbationScale ^ 2 * ((2 - |z.im|) ^ 2 + (3 - |z.re|) ^ 2)
  have integrand : (fun z => ⟪diff z, diff z⟫_ℝ) =ᵐ[volume.restrict cubicGrid.domain] profile := by
    filter_upwards [ae_restrict_mem (μ := volume) cubicGrid.measurableSet_domain,
      Lp.coeFn_sub (piecewiseReconstruction.conformingLp 1) (reconstruction.conformingLp 1),
      piecewiseReconstruction.conformingLp_ae 1, conforming_ae] with z hz hsub hw hc
    obtain ⟨c, hcell⟩ := cubicGrid.exists_mem_cell hz
    have hclosed : z ∈ cubicGrid.closedCell c :=
      ⟨⟨hcell.1.1.le, hcell.1.2⟩, ⟨hcell.2.1.le, hcell.2.2⟩⟩
    change ⟪diff z, diff z⟫_ℝ = profile z
    rw [real_inner_self_eq_norm_sq, show diff z = _ from hsub, Pi.sub_apply, hw, hc,
      cubicGrid.assemble_apply_of_mem _ hcell]
    change ‖physicalFlux 1 (piecewisePotential c) z - physicalFlux 1 CubicReconstruction.potential z‖ ^ 2 = _
    rw [piecewise_flux_difference, perturbation_flux_norm_sq hclosed]
  have continuous : Continuous profile := by
    dsimp only [profile]
    fun_prop
  rw [integral_congr_ae integrand, cubicGrid.integral_domain_eq_iterated continuous.continuousOn]
  change (∫ y in (-2 : ℝ)..2, ∫ x in (-3 : ℝ)..3,
    perturbationScale ^ 2 * ((2 - |y|) ^ 2 + (3 - |x|) ^ 2)) = _
  have inner (y : ℝ) :
      (∫ x in (-3 : ℝ)..3, perturbationScale ^ 2 * ((2 - |y|) ^ 2 + (3 - |x|) ^ 2)) =
        perturbationScale ^ 2 * (6 * (2 - |y|) ^ 2 + 18) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
      intervalIntegral.integral_const, integral_folded_sq (by norm_num)]
    · norm_num [smul_eq_mul]
    · exact intervalIntegrable_const
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  simp_rw [inner]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, integral_folded_sq (by norm_num),
    intervalIntegral.integral_const]
  · norm_num [smul_eq_mul]
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact intervalIntegrable_const

private theorem exact_flux_eq_uniform :
    exactPressure.exactFluxMem.toLp _ = reconstruction.conformingLp 1 := by
  apply Lp.ext
  filter_upwards [exactPressure.exactFluxMem.coeFn_toLp, conforming_ae] with z he hc
  rw [he, cubicPressure_eq_potential, hc]

/-- Both constitutive and equilibrated fluxes have nonzero error in the real volume space. -/
theorem piecewise_cubic_nonzero_errors :
    0 < ‖exactPressure.exactFluxMem.toLp _ - piecewiseReconstruction.conformingLp 1‖ ∧
    0 < ‖exactPressure.exactFluxMem.toLp _ - piecewiseReconstruction.equilibratedLp‖ := by
  rw [exact_flux_eq_uniform, piecewise_equilibrated_eq,
    norm_sub_rev (reconstruction.conformingLp 1) (piecewiseReconstruction.conformingLp 1),
    norm_sub_rev (reconstruction.conformingLp 1) reconstruction.equilibratedLp]
  refine ⟨?_, cubic_solver_mismatch.1⟩
  by_contra! zero
  have hzero := le_antisymm zero (norm_nonneg _)
  have square := piecewise_cubic_conforming_error_sq
  rw [hzero] at square
  norm_num [perturbationScale] at square

private theorem piecewise_verticalEdge (i : Fin 2) :
    piecewiseReconstruction.verticalEdge 1 cubicPressure (i, 1) 0 =
      12 * perturbationScale * epsilon := by
  rw [RectReconstruction.verticalEdge_eq_integral]
  change (∫ y in (0 : ℝ)..2, (-1 * (cubicPressure ⟨0, y⟩ - piecewisePotential (i, 1) ⟨0, y⟩)) *
    ((physicalFlux 1 cubicPressure ⟨0, y⟩).re - (equilibrated ⟨0, y⟩).re)) = _
  have integrand (y : ℝ) :
      (-1 * (cubicPressure ⟨0, y⟩ - piecewisePotential (i, 1) ⟨0, y⟩)) *
          ((physicalFlux 1 cubicPressure ⟨0, y⟩).re - (equilibrated ⟨0, y⟩).re) =
        (18 * perturbationScale * epsilon) * y ^ 2 +
          (-9 * perturbationScale * epsilon) * y ^ 3 := by
    rw [cubicPressure_eq_potential, potential_flux, equilibrated_eq]
    norm_num [piecewisePotential, perturbation, chartSign, trialFlux]
    ring
  simp_rw [integrand]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · norm_num
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The upper interior edge contributes opposite, strictly nonzero outward
pairings in its two incident cells. -/
theorem piecewise_cubic_edge_cancellation :
    let left := piecewiseReconstruction.verticalEdge 1 cubicPressure (0, 1) (cubicGrid.xUpper 0)
    let right := -piecewiseReconstruction.verticalEdge 1 cubicPressure (1, 1) (cubicGrid.xLower 1)
    left = 12 * perturbationScale * epsilon ∧ right = -(12 * perturbationScale * epsilon) ∧
      0 < left ∧ right < 0 ∧ left + right = 0 := by
  change
    piecewiseReconstruction.verticalEdge 1 cubicPressure (0, 1) 0 = 12 * perturbationScale * epsilon ∧
    -piecewiseReconstruction.verticalEdge 1 cubicPressure (1, 1) 0 = -(12 * perturbationScale * epsilon) ∧
    0 < piecewiseReconstruction.verticalEdge 1 cubicPressure (0, 1) 0 ∧
    -piecewiseReconstruction.verticalEdge 1 cubicPressure (1, 1) 0 < 0 ∧
    piecewiseReconstruction.verticalEdge 1 cubicPressure (0, 1) 0 -
      piecewiseReconstruction.verticalEdge 1 cubicPressure (1, 1) 0 = 0
  have positive : 0 < 12 * perturbationScale * epsilon :=
    mul_pos (by norm_num [perturbationScale]) epsilon_pos
  rw [piecewise_verticalEdge, piecewise_verticalEdge]
  exact ⟨rfl, rfl, positive, neg_neg_of_pos positive, sub_self _⟩

private theorem perturbation_norm_le :
    ‖piecewiseReconstruction.conformingLp 1 - reconstruction.conformingLp 1‖ ≤ 1 / 100 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [piecewise_cubic_conforming_error_sq]
  norm_num [perturbationScale]

private theorem piecewise_mismatch :
    ‖piecewiseReconstruction.equilibratedLp - piecewiseReconstruction.conformingLp 1‖ /
      Real.sqrt 1 ≤ 1 / 16 := by
  rw [Real.sqrt_one, div_one, piecewise_equilibrated_eq]
  rw [show reconstruction.equilibratedLp - piecewiseReconstruction.conformingLp 1 =
    (reconstruction.equilibratedLp - reconstruction.conformingLp 1) -
      (piecewiseReconstruction.conformingLp 1 - reconstruction.conformingLp 1) by abel]
  exact (norm_sub_le _ _).trans (by
    linarith only [cubic_solver_mismatch.2, perturbation_norm_le])

private def piecewiseCenter : ℝ :=
  ⟪upperDefectWeightLp cubicGrid.domain one_pos radius_positive,
    fluxMidpoint (piecewiseReconstruction.conformingLp 1) piecewiseReconstruction.equilibratedLp⟫_ℝ

private theorem piecewise_center_delta : |piecewiseCenter - (2 - epsilon)| ≤ 3 / 200 := by
  let weight := upperDefectWeightLp cubicGrid.domain one_pos radius_positive
  have weight_bound : ‖weight‖ ≤ 3 := by
    simpa only [div_one] using norm_upperDefectWeightLp_half_le cubicGrid.domain one_pos
  have delta :
      fluxMidpoint (piecewiseReconstruction.conformingLp 1) piecewiseReconstruction.equilibratedLp -
        fluxMidpoint (reconstruction.conformingLp 1) reconstruction.equilibratedLp =
      (1 / 2 : ℝ) • (piecewiseReconstruction.conformingLp 1 - reconstruction.conformingLp 1) := by
    rw [piecewise_equilibrated_eq]
    unfold fluxMidpoint
    module
  unfold piecewiseCenter
  rw [← reconstructed_center, ← inner_sub_right, delta, real_inner_smul_right,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖weight‖ * ‖piecewiseReconstruction.conformingLp 1 -
        reconstruction.conformingLp 1‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (3 * (1 / 100)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul weight_bound perturbation_norm_le (norm_nonneg _) (by norm_num)) (by norm_num)
    _ = 3 / 200 := by norm_num

/-- A genuinely piecewise reconstruction certifies the sharp sign using the
same native pressure words. -/
theorem piecewise_cubic_volume_sign :
    leaf.upper_numerator_range words.coarse words.lower words.upper words.nextLower words.nextUpper
      ⦃ q =>
        let sharp := upperSharpMean 1 (horizontalFlux 1 cubicPressure)
        let L := 693 / 800 - epsilon
        let U := 907 / 800 - epsilon
        q.1.val = -820 ∧ q.2.val = -780 ∧
        0 < L ∧ U - L = 107 / 400 ∧ U - L ≤ 1 / 2 ∧
        L ≤ sharp ∧ sharp ≤ U ∧ SignSound sharp .Positive ⦄ := by
  have estimate := upper_sharp_range_of_mesh_midpoint words (by norm_num) one_pos one_pos enclosed
    piecewiseReconstruction exactPressure grid_contains_support cubicPressure_harmonic piecewise_mismatch
  obtain ⟨q, returned, bounds⟩ := WP.spec_imp_exists estimate
  have endpoints := native_endpoints
  rw [returned, WP.spec_ok] at endpoints ⊢
  change (1 : ℝ) / 1 * ((q.1.val : ℝ) / (8 * 100)) +
      (piecewiseCenter - Real.sqrt 1 * (1 / 16) / 2 * (3 / 1)) ≤
        upperSharpMean 1 (horizontalFlux 1 cubicPressure) ∧
      upperSharpMean 1 (horizontalFlux 1 cubicPressure) ≤
        (1 : ℝ) / 1 * ((q.2.val : ℝ) / (8 * 100)) +
        (piecewiseCenter + Real.sqrt 1 * (1 / 16) / 2 * (3 / 1)) at bounds
  norm_num [endpoints.1, endpoints.2] at bounds
  have center := abs_le.mp piecewise_center_delta
  have lower : 693 / 800 - epsilon ≤ upperSharpMean 1 (horizontalFlux 1 cubicPressure) := by
    linarith only [bounds.1, center.1]
  have upper : upperSharpMean 1 (horizontalFlux 1 cubicPressure) ≤ 907 / 800 - epsilon := by
    linarith only [bounds.2, center.2]
  have positive : (0 : ℝ) < 693 / 800 - epsilon := by norm_num [epsilon]
  have width : (907 / 800 : ℝ) - epsilon - (693 / 800 - epsilon) = 107 / 400 := by ring
  exact ⟨endpoints.1, endpoints.2, positive, width, by rw [width]; norm_num,
    lower, upper, lt_of_lt_of_le positive lower⟩

end PiecewiseWitness

end SolverWitness


end

end Navier.HangingFaceFluxSource.VolumeRegression
