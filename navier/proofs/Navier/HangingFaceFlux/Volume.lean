import Mathlib.MeasureTheory.Function.L2Space
import Navier.HangingFaceFlux.RadialVolume
import Navier.HangingFaceFlux.RowVolume

/-! The defect weight and its pairing with the two-dimensional physical flux. -/

namespace Navier.HangingFaceFlux

open InnerProductSpace MeasureTheory

noncomputable section

/-- The plane flux `-κ ∇pressure`, with its horizontal and vertical components
in the real and imaginary parts. -/
def physicalFlux (κ : ℝ) (pressure : ℂ → ℝ) (z : ℂ) : ℂ :=
  ⟨horizontalFlux κ pressure z, -κ * fderiv ℝ pressure z Complex.I⟩

theorem continuousOn_physicalFlux {κ : ℝ} {pressure : ℂ → ℝ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (smooth : ContDiffOn ℝ 1 pressure Ω) :
    ContinuousOn (physicalFlux κ pressure) Ω := by
  have hderiv := smooth.continuousOn_fderiv_of_isOpen hΩ le_rfl
  change ContinuousOn (Complex.equivRealProdCLM.symm ∘
    fun z => (horizontalFlux κ pressure z, -κ * fderiv ℝ pressure z Complex.I)) Ω
  unfold horizontalFlux
  fun_prop

/-- The disk weight minus the horizontal primitive of the row density divided by
the width of the fine cell. -/
def upperDefectWeight (h r : ℝ) (z : ℂ) : ℝ :=
  upperDiskWeight h r z - upperRowPrimitive h z / h

theorem upperDefectWeight_eq_zero_of_notMem {h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    {z : ℂ} (hz : z ∉ upperDiskCollar h r ∪ upperRowBox h) :
    upperDefectWeight h r z = 0 := by
  have outsideRow : z ∉ tsupport (upperRowPrimitive h) :=
    fun hzRow => hz (Or.inr (tsupport_upperRowPrimitive_subset h hzRow))
  rw [upperDefectWeight, upperDiskWeight_eq_zero_of_notMem_upperDiskCollar hh.le hr
    (fun hzDisk => hz (Or.inl hzDisk)), image_eq_zero_of_notMem_tsupport outsideRow,
    zero_div, sub_zero]

theorem memLp_upperDefectWeight (Ω : Set ℂ) {h r : ℝ} (hh : 0 < h) (hr : 0 < r) :
    MemLp (fun z => (upperDefectWeight h r z : ℂ)) 2 (volume.restrict Ω) :=
  Complex.ofRealCLM.comp_memLp'
    (((memLp_upperDiskWeight hh.le hr 2).sub (memLp_upperRowPrimitive_div h)).restrict Ω)

/-- The defect weight in the real Hilbert space of plane fluxes, pointing in
the positive horizontal direction. -/
def upperDefectWeightLp (Ω : Set ℂ) {h r : ℝ} (hh : 0 < h) (hr : 0 < r) :
    Lp ℂ 2 (volume.restrict Ω) :=
  (memLp_upperDefectWeight Ω hh hr).toLp _

/-- The whole-plane pairing is the signed difference between the radial lift and
the physical row computed from the five true pressure means. -/
theorem integral_upperDefectWeight_mul_horizontalFlux {h r κ : ℝ} {pressure : ℂ → ℝ}
    {U : Set ℂ} (hh : 0 < h) (hr : 0 < r) (hU : IsOpen U)
    (rowNeighborhood : upperRowBox h ⊆ U) (smooth : ContDiffOn ℝ 1 pressure U)
    (fluxContinuous : ContinuousOn (horizontalFlux κ pressure) (upperDiskCollar h r)) :
    (∫ z, upperDefectWeight h r z * horizontalFlux κ pressure z) =
      upperRadialMean h r (collarRadialDensity r) (horizontalFlux κ pressure) -
        κ / h * (upperNumerator (pressureMeans pressure h) / 8) := by
  simp only [upperDefectWeight, sub_mul]
  rw [integral_sub (integrable_upperDiskWeight_mul hh.le hr fluxContinuous)
      (integrable_upperRowPrimitive_div_mul_horizontalFlux hh hU rowNeighborhood smooth),
    integral_upperDiskWeight_mul_eq_upperRadialMean hh hr fluxContinuous,
    integral_upperRowPrimitive_div_mul_horizontalFlux hh hU rowNeighborhood smooth]

/-- Support in `Ω` and the real `L²` inner product realize the radial defect
with the full two-dimensional flux. -/
theorem upperRadialMean_sub_upperRow_eq_inner {h r κ : ℝ} {pressure : ℂ → ℝ}
    {U Ω : Set ℂ} (hh : 0 < h) (hr : 0 < r) (hU : IsOpen U)
    (rowNeighborhood : upperRowBox h ⊆ U) (smooth : ContDiffOn ℝ 1 pressure U)
    (containsSupport : upperDiskCollar h r ∪ upperRowBox h ⊆ Ω)
    (fluxContinuous : ContinuousOn (horizontalFlux κ pressure) (upperDiskCollar h r))
    (fluxMem : MemLp (physicalFlux κ pressure) 2 (volume.restrict Ω)) :
    upperRadialMean h r (collarRadialDensity r) (horizontalFlux κ pressure) -
      κ / h * (upperNumerator (pressureMeans pressure h) / 8) =
      ⟪upperDefectWeightLp Ω hh hr, fluxMem.toLp _⟫_ℝ := by
  rw [← integral_upperDefectWeight_mul_horizontalFlux hh hr hU rowNeighborhood smooth fluxContinuous]
  have restrict : (∫ z in Ω, upperDefectWeight h r z * horizontalFlux κ pressure z) =
      ∫ z, upperDefectWeight h r z * horizontalFlux κ pressure z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [upperDefectWeight_eq_zero_of_notMem hh hr (fun hzSupport => hz (containsSupport hzSupport)),
        zero_mul]
  rw [← restrict, upperDefectWeightLp, MeasureTheory.L2.inner_def]
  symm
  refine integral_congr_ae (((memLp_upperDefectWeight Ω hh hr).coeFn_toLp.and
    fluxMem.coeFn_toLp).mono ?_)
  intro z hz
  dsimp only
  rw [hz.1, hz.2]
  simp [Complex.inner, Complex.mul_re, physicalFlux, mul_comm]

theorem horizontalFlux_harmonic_on_upperDisks {h r κ : ℝ} {pressure : ℂ → ℝ}
    (harmonic : HarmonicOnNhd pressure (upperDiskCollar h r)) :
    ∀ y ∈ Set.Icc 0 h, HarmonicOnNhd (horizontalFlux κ pressure) (Metric.closedBall ⟨0, y⟩ r) :=
  fun y hy => (horizontalFlux_harmonic κ harmonic).mono fun _ hz => ⟨y, hy, hz⟩

/-- With a harmonic pressure on the disk collar, the same volume pairing
represents the defect of the original sharp subface. -/
theorem upperSharpMean_sub_upperRow_eq_inner {h r κ : ℝ} {pressure : ℂ → ℝ}
    {U Ω : Set ℂ} (hh : 0 < h) (hr : 0 < r) (hU : IsOpen U)
    (rowNeighborhood : upperRowBox h ⊆ U) (smooth : ContDiffOn ℝ 1 pressure U)
    (containsSupport : upperDiskCollar h r ∪ upperRowBox h ⊆ Ω)
    (harmonic : HarmonicOnNhd pressure (upperDiskCollar h r))
    (fluxMem : MemLp (physicalFlux κ pressure) 2 (volume.restrict Ω)) :
    upperSharpMean h (horizontalFlux κ pressure) -
      κ / h * (upperNumerator (pressureMeans pressure h) / 8) =
      ⟪upperDefectWeightLp Ω hh hr, fluxMem.toLp _⟫_ℝ := by
  have harmonicFlux := horizontalFlux_harmonic_on_upperDisks (κ := κ) harmonic
  rw [← upperRadialMean_eq_upperSharpMean hh hr (collarRadialDensity_normalized hr) harmonicFlux]
  exact upperRadialMean_sub_upperRow_eq_inner hh hr hU rowNeighborhood smooth containsSupport
    (continuousOn_upperDiskCollar_of_harmonic harmonicFlux) fluxMem

end

end Navier.HangingFaceFlux
