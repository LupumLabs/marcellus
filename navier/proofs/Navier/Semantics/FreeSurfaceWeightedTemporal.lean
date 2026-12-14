import Navier.Semantics.FreeSurfaceModeTemporalBounds
import Navier.Semantics.FreeSurfaceModeContinuousKinematics
import Navier.Semantics.FreeSurfaceWeightedTemporalLattice
import Navier.Semantics.FreeSurfaceWeightedPointSlopeEvolution

/-! Temporal slope increments of the actual physical s=2 weak solution.
The viscous tail is charged to its actual interval dissipation, with no rate oracle. -/

namespace Navier.Semantics.FreeSurfaceWeightedTemporal

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeIndex FreeSurfaceWeightedStateSpace FreeSurfaceWeightedEvolution FreeSurfaceWeightedEnergy
open FreeSurfaceWeightedSquareBand FreeSurfaceWeightedPointSlope FreeSurfaceWeightedPointSlopeEvolution
open FreeSurfaceWeightedTemporalLattice FreeSurfaceModeTemporalBounds FreeSurfaceModeTraction
open FreeSurfaceCountableEnergy FreeSurfaceModeContinuousKinematics
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open scoped Topology ENNReal BigOperators RealInnerProductSpace BoundedContinuousFunction

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

noncomputable section

def normalMode (p : Point) (z : State p) (i : Index) : SlopeField :=
  modeField i (normalTrace p (frequency i) (velocity p (frequency i) (physicalCoordinate p z i)))

def headFactor (p : Point) (i : Index) : ℝ :=
  2 * waveNumber (frequency i) ^ 3 / (p.1.density * weight i ^ 2)

theorem headFactor_nonnegative (p : Point) (i : Index) : 0 ≤ headFactor p i := by
  have := p.2.density
  have := waveNumber_pos (frequency i)
  unfold headFactor
  positivity

theorem normalMode_sq_le (p : Point) (z : State p) (i : Index) :
    ‖normalMode p z i‖ ^ 2 ≤ headFactor p i * ‖z.scaled i‖ ^ 2 := by
  have q := waveNumber_pos (frequency i)
  have rho := p.2.density
  have w := weight_pos i
  have traceBound := normalTrace_sq_le_kinetic p (frequency i)
    (velocity p (frequency i) (physicalCoordinate p z i))
  have velocityBound : ‖velocity p (frequency i) (physicalCoordinate p z i)‖ ^ 2 ≤
      ‖physicalCoordinate p z i‖ ^ 2 := by
    have energy := physical_state_norm_sq p (frequency i) (physicalCoordinate p z i)
    have restoring := restoringWeight_pos p (frequency i)
    nlinarith [mul_nonneg restoring.le (sq_nonneg ‖physicalHeight p (frequency i) (physicalCoordinate p z i)‖)]
  have modeBound := modeField_norm_sq_le i
    (normalTrace p (frequency i) (velocity p (frequency i) (physicalCoordinate p z i)))
  calc
    _ ≤ 2 * waveNumber (frequency i) ^ 2 *
        ((waveNumber (frequency i) / p.1.density) * ‖physicalCoordinate p z i‖ ^ 2) :=
      modeBound.trans (mul_le_mul_of_nonneg_left
        (traceBound.trans (mul_le_mul_of_nonneg_left velocityBound (by positivity))) (by positivity))
    _ = headFactor p i * (weight i ^ 2 * ‖physicalCoordinate p z i‖ ^ 2) := by
      unfold headFactor
      field_simp
    _ = _ := by rw [weighted_coordinate_norm_sq]

theorem finite_normalMode_sq_le (p : Point) (z : State p) (s : Finset Index) :
    ‖∑ i ∈ s, normalMode p z i‖ ^ 2 ≤ (∑ i ∈ s, headFactor p i) * ‖z‖ ^ 2 := by
  have triangle := norm_sum_le s (fun i => normalMode p z i)
  have cauchy := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => ‖normalMode p z i‖) (f := headFactor p) (g := fun i => ‖z.scaled i‖ ^ 2)
    (fun i _ => headFactor_nonnegative p i) (fun _ _ => sq_nonneg _) (fun i _ => normalMode_sq_le p z i)
  have energy : ∑ i ∈ s, ‖z.scaled i‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← scaled_norm z, FreeSurfaceGlobalStateSpace.lp2_norm_sq]
    exact Summable.sum_le_tsum s (fun i _ => sq_nonneg _) (FreeSurfaceGlobalStateSpace.lp2_summable z.scaled)
  exact (pow_le_pow_left₀ (norm_nonneg _) triangle 2).trans
    (cauchy.trans (mul_le_mul_of_nonneg_left energy (Finset.sum_nonneg (fun i _ => headFactor_nonnegative p i))))

def formNormalMode (p : Point) (i : Index) (v : V p (frequency i)) : SlopeField :=
  modeField i (normalVelocityTrace p (frequency i) v)

theorem formNormalMode_sq_le (p : Point) (i : Index) (v : V p (frequency i)) :
    ‖formNormalMode p i v‖ ^ 2 ≤
      (kineticWeight i / p.1.viscosity) * (weight i ^ 2 * ‖v‖ ^ 2) := by
  have q := waveNumber_pos (frequency i)
  have mu := p.2.viscosity
  have w := weight_pos i
  have modeBound := modeField_norm_sq_le i (normalVelocityTrace p (frequency i) v)
  calc
    _ ≤ 2 * waveNumber (frequency i) ^ 2 * (‖v‖ ^ 2 / (2 * p.1.viscosity * waveNumber (frequency i))) :=
      modeBound.trans (mul_le_mul_of_nonneg_left (normalVelocityTrace_sq_le_form p (frequency i) v) (by positivity))
    _ = _ := by unfold kineticWeight; field_simp

theorem finite_formNormalMode_sq_le (p : Point) (s : Finset Index)
    (v : ∀ i : Index, V p (frequency i)) :
    ‖∑ i ∈ s, formNormalMode p i (v i)‖ ^ 2 ≤
      ((∑ i ∈ s, kineticWeight i) / p.1.viscosity) *
        ∑ i ∈ s, weight i ^ 2 * ‖v i‖ ^ 2 := by
  have triangle := norm_sum_le s (fun i => formNormalMode p i (v i))
  have cauchy := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => ‖formNormalMode p i (v i)‖)
    (f := fun i => kineticWeight i / p.1.viscosity) (g := fun i => weight i ^ 2 * ‖v i‖ ^ 2)
    (fun i _ => div_nonneg (kineticWeight_nonnegative i) p.2.viscosity.le)
    (fun _ _ => by positivity) (fun i _ => formNormalMode_sq_le p i (v i))
  simpa only [← Finset.sum_div] using (pow_le_pow_left₀ (norm_nonneg _) triangle 2).trans cauchy

theorem norm_time_integral_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : ℝ} (order : s ≤ t) {F : ℝ → E} (hF : MemLp F 2 (timeMeasure s t)) :
    ‖∫ r, F r ∂timeMeasure s t‖ ^ 2 ≤
      (t - s) * ∫ r, ‖F r‖ ^ 2 ∂timeMeasure s t := by
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (fun _ : ℝ => zero_le_one))
    (Eventually.of_forall (fun r => norm_nonneg (F r)))
    (by simpa only [ENNReal.ofReal_ofNat] using (memLp_const (1 : ℝ) : MemLp _ 2 (timeMeasure s t)))
    (by simpa only [ENNReal.ofReal_ofNat] using hF.norm)
  simp only [one_mul, Real.rpow_two, one_pow, integral_const, smul_eq_mul, mul_one,
    ← Real.sqrt_eq_rpow] at holder
  have normBound := (norm_integral_le_integral_norm F).trans holder
  have square := pow_le_pow_left₀ (norm_nonneg _) normBound 2
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at square
  have mass : (timeMeasure s t).real univ = t - s := by
    simp [timeMeasure, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr order)]
  simpa only [mass] using square

section Solution
variable {p : Point} {a b : ℝ} {f : Input p a b} {initial : State p}
variable (solution : Solution f initial)

theorem continuous_normalMode (i : Index) :
    ContinuousOn (fun r => normalMode p (trace solution r) i) (Icc a b) := by
  exact (modeField i).continuous.comp_continuousOn
    ((normalTrace p (frequency i)).continuous.comp_continuousOn
      ((velocity p (frequency i)).continuous.comp_continuousOn
        ((coordinate p i).continuous.comp_continuousOn
          ((scaling p).symm.continuous.comp_continuousOn solution.scaled.continuous))))

theorem normalMode_ae (i : Index) :
    (fun r => normalMode p (trace solution r) i) =ᵐ[timeMeasure a b]
      fun r => formNormalMode p i (formVelocity p (frequency i) (raw solution i r)) := by
  filter_upwards [physical_trace_ae solution i] with r hr
  unfold normalMode formNormalMode
  rw [hr, stateInclusion_velocity]
  rfl

theorem integrated_term (i : Index) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    term p (trace solution t) i - term p (trace solution s) i =
      ∫ r in s..t, normalMode p (trace solution r) i := by
  have law := integrated_physicalHeight p (frequency i)
    (fun r => physicalCoordinate p (trace solution r) i)
    (FreeSurfaceModeTractionContinuous.physicalLoad_memL2 p (frequency i)
      (f.normal_memL2 i) (f.longitudinal_memL2 i) (f.transverse_memL2 i))
    ((erasedSolution solution).raw_memL2 i) (physical_equation solution i)
    ((coordinate p i).continuous.comp_continuousOn
      ((scaling p).symm.continuous.comp_continuousOn solution.scaled.continuous))
    (physical_trace_ae solution i) s hs t ht
  have integrable : IntervalIntegrable
      (fun r => normalTrace p (frequency i) (velocity p (frequency i) (physicalCoordinate p (trace solution r) i))) volume s t := by
    apply ContinuousOn.intervalIntegrable
    exact ((normalTrace p (frequency i)).continuous.comp_continuousOn
      ((velocity p (frequency i)).continuous.comp_continuousOn
        ((coordinate p i).continuous.comp_continuousOn
          ((scaling p).symm.continuous.comp_continuousOn solution.scaled.continuous)))).mono (uIcc_subset_Icc hs ht)
  change modeField i (heightCoefficient p i (trace solution t)) - modeField i (heightCoefficient p i (trace solution s)) = _
  rw [← map_sub, heightCoefficient_apply, heightCoefficient_apply, law]
  exact ((modeField i).intervalIntegral_comp_comm integrable).symm

theorem heightCoefficient_hasDerivWithinAt (ordered : a < b) (i : Index) (r : ℝ)
    (inside : r ∈ Icc a b) :
    HasDerivWithinAt (fun t => heightCoefficient p i (trace solution t))
      (normalTrace p (frequency i) (velocity p (frequency i) (physicalCoordinate p (trace solution r) i)))
      (Icc a b) r :=
  physicalHeight_hasDerivWithinAt p (frequency i) ordered
    (fun t => physicalCoordinate p (trace solution t) i)
    (FreeSurfaceModeTractionContinuous.physicalLoad_memL2 p (frequency i)
      (f.normal_memL2 i) (f.longitudinal_memL2 i) (f.transverse_memL2 i))
    ((erasedSolution solution).raw_memL2 i) (physical_equation solution i)
    ((coordinate p i).continuous.comp_continuousOn
      ((scaling p).symm.continuous.comp_continuousOn solution.scaled.continuous))
    (physical_trace_ae solution i) r inside

theorem finite_integrated_term (S : Finset Index) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (order : s ≤ t) :
    (∑ i ∈ S, (term p (trace solution t) i - term p (trace solution s) i)) =
      ∫ r, (∑ i ∈ S, normalMode p (trace solution r) i) ∂timeMeasure s t := by
  have integrable (i : Index) : Integrable (fun r => normalMode p (trace solution r) i) (timeMeasure s t) :=
    ((continuous_normalMode solution i).mono (Icc_subset_Icc hs.1 ht.2)).integrableOn_Icc
  rw [integral_finsetSum S (fun i _ => integrable i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [time_integral_eq_interval order]
  exact integrated_term solution i hs ht

theorem finite_head_increment_le (ordered : a < b) (R : ℕ) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖∑ i ∈ squareBand R, (term p (trace solution t) i - term p (trace solution s) i)‖ ≤
      Real.sqrt (headSquare p R * energyBudget f initial) * |t - s| := by
  have bound (r : ℝ) (hr : r ∈ Icc a b) :
      ‖∑ i ∈ squareBand R, normalMode p (trace solution r) i‖ ≤
        Real.sqrt (headSquare p R * energyBudget f initial) := by
    have finite := finite_normalMode_sq_le p (trace solution r) (squareBand R)
    have sumIdentity : (∑ i ∈ squareBand R, headFactor p i) = headSquare p R := by
      unfold headFactor headSquare
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [sumIdentity] at finite
    have square := finite.trans (mul_le_mul_of_nonneg_left
      (uniform_state_bound ordered solution r hr) (headSquare_nonnegative p R))
    exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans square)).mpr square
  have law : (∑ i ∈ squareBand R, (term p (trace solution t) i - term p (trace solution s) i)) =
      ∫ r in s..t, (∑ i ∈ squareBand R, normalMode p (trace solution r) i) := by
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl (fun i _ => integrated_term solution i hs ht)
    · intro i _
      exact ((continuous_normalMode solution i).mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  rw [law]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun r hr =>
    bound r ((uIcc_subset_Icc hs ht) (uIoc_subset_uIcc hr)))

def intervalDissipation (s t : ℝ) : ℝ :=
  ∫ r in min s t..max s t, ∑' i, dissipation solution i r

theorem intervalDissipation_nonnegative (s t : ℝ) : 0 ≤ intervalDissipation solution s t :=
  interval_integral_nonnegative min_le_max
    (fun r => tsum_nonneg (fun i => by unfold dissipation; positivity))

theorem finite_tail_increment_sq_le (ordered : a < b) (R : ℕ) (positive : 1 ≤ R)
    (S : Finset Index) (outside : ∀ i ∈ S, i ∉ squareBand R) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (order : s ≤ t) :
    ‖∑ i ∈ S, (term p (trace solution t) i - term p (trace solution s) i)‖ ^ 2 ≤
      tailSquare p R * (t - s) * intervalDissipation solution s t := by
  let F := fun r => ∑ i ∈ S, normalMode p (trace solution r) i
  have continuousF : ContinuousOn F (Icc s t) := by
    apply continuousOn_finsetSum
    intro i _
    exact (continuous_normalMode solution i).mono (Icc_subset_Icc hs.1 ht.2)
  have memF : MemLp F 2 (timeMeasure s t) := by
    obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn continuousF
    refine (memLp_const C).mono' (continuousF.aestronglyMeasurable measurableSet_Icc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact bound r hr
  have series := (dissipation_series ordered solution).1
  have aeNormal : ∀ᵐ r ∂timeMeasure a b, ∀ i ∈ S,
      normalMode p (trace solution r) i = formNormalMode p i (formVelocity p (frequency i) (raw solution i r)) := by
    rw [ae_all_iff]
    intro i
    exact (normalMode_ae solution i).mono (fun _ h _ => h)
  have estimate : ∀ᵐ r ∂timeMeasure s t, ‖F r‖ ^ 2 ≤
      tailSquare p R * ∑' i, dissipation solution i r := by
    filter_upwards [(ae_mono (timeMeasure_mono hs.1 ht.2)) aeNormal,
      (ae_mono (timeMeasure_mono hs.1 ht.2)) series] with r hn hd
    have same : F r = ∑ i ∈ S, formNormalMode p i (formVelocity p (frequency i) (raw solution i r)) :=
      Finset.sum_congr rfl (fun i hi => hn i hi)
    rw [same]
    have finite := finite_formNormalMode_sq_le p S (fun i => formVelocity p (frequency i) (raw solution i r))
    have tail : (∑ i ∈ S, kineticWeight i) / p.1.viscosity ≤ tailSquare p R := by
      apply (div_le_div_of_nonneg_right (finite_tail_le R positive S outside) p.2.viscosity.le).trans_eq
      unfold tailSquare
      ring
    have energy : (∑ i ∈ S, weight i ^ 2 * ‖formVelocity p (frequency i) (raw solution i r)‖ ^ 2) ≤
        ∑' i, dissipation solution i r :=
      Summable.sum_le_tsum S (fun _ _ => by positivity) hd
    exact finite.trans (mul_le_mul tail energy (Finset.sum_nonneg (fun _ _ => by positivity))
      (tailSquare_nonnegative p R))
  have integrableD := (dissipation_series ordered solution).2.1.mono_measure (timeMeasure_mono hs.1 ht.2)
  have integralBound := integral_mono_ae (memF.integrable_norm_pow (by norm_num))
    (integrableD.const_mul (tailSquare p R)) estimate
  rw [integral_const_mul] at integralBound
  have cauchy := norm_time_integral_sq_le order memF
  rw [← finite_integrated_term solution S hs ht order] at cauchy
  have identity : intervalDissipation solution s t = ∫ r, ∑' i, dissipation solution i r ∂timeMeasure s t := by
    rw [time_integral_eq_interval order]
    simp only [intervalDissipation, min_eq_left order, max_eq_right order]
  rw [← identity] at integralBound
  exact (cauchy.trans (mul_le_mul_of_nonneg_left integralBound (sub_nonneg.mpr order))).trans_eq (by ring)

def radius (R : ℕ) (s t : ℝ) : ℝ :=
  Real.sqrt (headSquare p R * energyBudget f initial) * |t - s| +
    Real.sqrt (tailSquare p R * |t - s| * intervalDissipation solution s t)

theorem radius_nonnegative (R : ℕ) (s t : ℝ) : 0 ≤ radius solution R s t := by
  unfold radius
  positivity

theorem radius_self (R : ℕ) (s : ℝ) : radius solution R s s = 0 := by
  simp [radius]

theorem radius_symm (R : ℕ) (s t : ℝ) : radius solution R s t = radius solution R t s := by
  simp only [radius, intervalDissipation, min_comm s t, max_comm s t, abs_sub_comm t s]

theorem tail_increment_le (ordered : a < b) (R : ℕ) (positive : 1 ≤ R) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (order : s ≤ t) :
    ‖pointSlope p ((trace solution t - trace solution s) -
        truncate (squareBand R) (trace solution t - trace solution s))‖ ≤
      Real.sqrt (tailSquare p R * (t - s) * intervalDissipation solution s t) := by
  classical
  let z := trace solution t - trace solution s
  let tailZ := z - truncate (squareBand R) z
  have convergence : Tendsto (fun S : Finset Index => ∑ i ∈ S, term p tailZ i) atTop
      (𝓝 (pointSlope p tailZ)) := pointSlope_hasSum p tailZ
  apply le_of_tendsto' convergence.norm
  intro S
  have identity : (∑ i ∈ S, term p tailZ i) =
      ∑ i ∈ S \ squareBand R, (term p (trace solution t) i - term p (trace solution s) i) := by
    calc
      _ = ∑ i ∈ S \ squareBand R, term p tailZ i := by
        symm
        apply Finset.sum_subset Finset.sdiff_subset
        intro i hi notOutside
        have inside : i ∈ squareBand R := by simpa only [Finset.mem_sdiff, hi, true_and, not_not] using notOutside
        simp only [tailZ, term_sub, term_truncate, if_pos inside, sub_self]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [tailZ, term_sub, term_truncate, if_neg (Finset.mem_sdiff.mp hi).2, sub_zero, z]
  rw [identity]
  have square := finite_tail_increment_sq_le solution ordered R positive (S \ squareBand R)
    (fun i hi => (Finset.mem_sdiff.mp hi).2) hs ht order
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans square)).mpr square

/-- The cutoff is explicit; this theorem makes no optimized 3/4-rate claim. -/
theorem slope_increment_le (ordered : a < b) (R : ℕ) (positive : 1 ≤ R) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖slopeTrace solution t - slopeTrace solution s‖ ≤ radius solution R s t := by
  have orderedBound {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (order : s ≤ t) :
      ‖slopeTrace solution t - slopeTrace solution s‖ ≤ radius solution R s t := by
    let z := trace solution t - trace solution s
    have identity : slopeTrace solution t - slopeTrace solution s =
        pointSlope p (truncate (squareBand R) z) + pointSlope p (z - truncate (squareBand R) z) := by
      rw [← map_add, add_sub_cancel]
      exact (map_sub (pointSlope p) (trace solution t) (trace solution s)).symm
    have head := finite_head_increment_le solution ordered R hs ht
    have tail := tail_increment_le solution ordered R positive hs ht order
    rw [identity]
    apply (norm_add_le _ _).trans
    unfold radius
    rw [abs_of_nonneg (sub_nonneg.mpr order)]
    apply add_le_add _ tail
    simpa only [pointSlope_truncate, z, term_sub, abs_of_nonneg (sub_nonneg.mpr order)] using head
  rcases le_total s t with order | order
  · exact orderedBound hs ht order
  · have bound := orderedBound ht hs order
    rw [norm_sub_rev, ← radius_symm solution R s t] at bound
    exact bound

theorem intervalDissipation_le_energyBudget (ordered : a < b) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    intervalDissipation solution s t ≤ energyBudget f initial := by
  have nonnegative (r : ℝ) : 0 ≤ ∑' i, dissipation solution i r :=
    tsum_nonneg (fun i => by unfold dissipation; positivity)
  have full := weighted_initial_energy_bound ordered solution b ⟨ordered.le, le_rfl⟩
  have budgetIdentity := (budget_series f).2.2
  rw [time_integral_eq_interval ordered.le] at budgetIdentity
  rw [budgetIdentity] at full
  have total : (∫ r, ∑' i, dissipation solution i r ∂timeMeasure a b) ≤ energyBudget f initial := by
    rw [time_integral_eq_interval ordered.le]
    unfold energyBudget
    linarith [sq_nonneg ‖trace solution b‖]
  exact (nonnegative_interval_le (dissipation_series ordered solution).2.1 nonnegative
    (uIcc_subset_Icc hs ht (show min s t ∈ uIcc s t from ⟨le_rfl, min_le_max⟩))
    (uIcc_subset_Icc hs ht (show max s t ∈ uIcc s t from ⟨min_le_max, le_rfl⟩)) min_le_max).trans total

/-- A finite numeric wrapper: actual source energy and actual local dissipation must be enclosed. -/
theorem slope_increment_le_enclosure (ordered : a < b) (R : ℕ) (positive : 1 ≤ R)
    {s t B2 D : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (energy : energyBudget f initial ≤ B2) (localD : intervalDissipation solution s t ≤ D) :
    ‖slopeTrace solution t - slopeTrace solution s‖ ≤
      Real.sqrt ((8 * (R : ℝ) / p.1.density) * B2) * |t - s| +
        Real.sqrt (tailSquare p R * |t - s| * D) := by
  have nonnegativeEnergy : 0 ≤ energyBudget f initial :=
    (sq_nonneg ‖trace solution s‖).trans (uniform_state_bound ordered solution s hs)
  have nonnegativeB : 0 ≤ B2 := nonnegativeEnergy.trans energy
  have bound := slope_increment_le solution ordered R positive hs ht
  apply bound.trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply Real.sqrt_le_sqrt
    exact mul_le_mul (headSquare_le p R) energy nonnegativeEnergy (by have := p.2.density; positivity)
  · apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left localD (mul_nonneg (tailSquare_nonnegative p R) (abs_nonneg _))

end Solution
end
end Navier.Semantics.FreeSurfaceWeightedTemporal
