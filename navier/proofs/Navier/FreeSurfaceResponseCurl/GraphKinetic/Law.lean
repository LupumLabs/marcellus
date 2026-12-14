import Navier.FreeSurfaceResponseCurl.GraphKinetic.LawRate

/-! Instantaneous kinetic-energy accounting on the actual moving graph. -/

namespace Navier.FreeSurfaceResponseCurl.GraphKinetic

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization Stretching Transport
open scoped BigOperators ContDiff

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def dissipation (p : Parameters) (v : SlabVelocity) (eta : Horizontal → ℝ) : ℝ :=
  columnMean p eta (dissipationDensity p v)

def pressureWork (p : Parameters) (v : SlabVelocity) (pressure : SlabScalar) (eta : Horizontal → ℝ) : ℝ :=
  normalizedMean p (fun x => -pressure (eta x) x * GraphFlux.graphFlux v eta x)

def viscousWork (p : Parameters) (v : SlabVelocity) (eta : Horizontal → ℝ) : ℝ :=
  normalizedMean p (viscousPowerAtTop p v eta)

def linearBulk (p : Parameters) (v vdot : SlabVelocity) (pressure : SlabScalar)
    (eta : Horizontal → ℝ) : ℝ :=
  columnMean p eta (linearBulkDensity p v vdot pressure)

def advectiveBulk (p : Parameters) (v : SlabVelocity) (eta : Horizontal → ℝ) : ℝ :=
  columnMean p eta (advectiveBulkDensity p v)

def surfaceSlip (p : Parameters) (v : SlabVelocity) (eta e : Horizontal → ℝ) : ℝ :=
  normalizedMean p (fun x => kineticDensity p.physical.1.density v (eta x) x * (e x - GraphFlux.graphFlux v eta x))

theorem kineticEnergy_nonneg (p : Parameters) (v : SlabVelocity) {eta : Horizontal → ℝ}
    (wet : ∀ x, -p.physical.1.depth ≤ eta x) : 0 ≤ kineticEnergy p v eta := by
  apply columnMean_nonneg p wet
  intro z x
  exact mul_nonneg (div_nonneg p.physical.2.density.le (by norm_num)) (Finset.sum_nonneg fun i _ => sq_nonneg _)

theorem dissipation_nonneg (p : Parameters) (v : SlabVelocity) {eta : Horizontal → ℝ}
    (wet : ∀ x, -p.physical.1.depth ≤ eta x) : 0 ≤ dissipation p v eta := by
  apply columnMean_nonneg p wet
  intro z x
  exact mul_nonneg (div_nonneg p.physical.2.viscosity.le (by norm_num))
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

/-- Integration by parts pairs the Eulerian gradient with the same oriented
normal flux used by the graph pressure work. -/
theorem columnMean_velocity_dot_gradient_eq_top (p : Parameters) {v : SlabVelocity} {f : SlabScalar}
    {eta : Horizontal → ℝ} (hv : SmoothVelocity v) (hf : ContDiff ℝ ∞ (packed f))
    (heta : ContDiff ℝ ∞ eta) (pv : PeriodicVelocity p v) (pf : PeriodicSlab p f)
    (pe : ∀ x j, eta (x + p.period • Pi.single j 1) = eta x)
    (divergence : ∀ z x, ∑ j, cartesianGradient v z x j j = 0)
    (bed : ∀ x, v (-p.physical.1.depth) x 2 = 0) :
    columnMean p eta (fun z x => ∑ j, v z x j * derivative f j z x) =
      normalizedMean p (fun x => f (eta x) x * GraphFlux.graphFlux v eta x) := by
  have h := columnMean_divergence p (f := weightedFlux f v) heta (fun i => hf.mul (hv i)) pe
    (fun z x i j => congrArg₂ (· * ·) (pf z x j) (pv z x i j))
  simp_rw [weightedFlux_divergence hv hf divergence] at h
  rw [show GraphFlux.graphFlux (weightedFlux f v) eta = _ from funext (weightedFlux_top f v eta)] at h
  have b : (fun x => weightedFlux f v (-p.physical.1.depth) x 2) = fun _ => 0 := by
    funext x
    simp only [weightedFlux, bed x, mul_zero]
  rw [b] at h
  simpa only [normalizedMean, patchMean_const, sub_zero] using h

/-- Incompressibility and bed impermeability give zero period mean volume
flux through the actual moving graph. -/
theorem volumeFlux_mean_zero (p : Parameters) {v : SlabVelocity} {eta : Horizontal → ℝ}
    (hv : SmoothVelocity v) (heta : ContDiff ℝ ∞ eta) (pv : PeriodicVelocity p v)
    (pe : ∀ x j, eta (x + p.period • Pi.single j 1) = eta x)
    (divergence : ∀ z x, ∑ j, cartesianGradient v z x j j = 0)
    (bed : ∀ x, v (-p.physical.1.depth) x 2 = 0) :
    normalizedMean p (GraphFlux.graphFlux v eta) = 0 := by
  have h := columnMean_velocity_dot_gradient_eq_top p (f := fun _ _ => 1) hv contDiff_const heta pv
    (fun _ _ _ => rfl) pe divergence bed
  simpa only [derivative_const, mul_zero, Finset.sum_const_zero, columnMean, columnIntegral,
    intervalIntegral.integral_zero, normalizedMean, patchMean_const, one_mul] using h.symm

/-- Constant shifts of the dynamic pressure leave its period-averaged work
invariant when the volume flux has zero mean. -/
theorem pressureWork_gauge (p : Parameters) {v : SlabVelocity} {pressure : SlabScalar}
    {eta : Horizontal → ℝ} (c : ℝ) (hv : SmoothVelocity v) (hp : Continuous (packed pressure))
    (heta : ContDiff ℝ ∞ eta) (fluxZero : normalizedMean p (GraphFlux.graphFlux v eta) = 0) :
    pressureWork p v (fun z x => pressure z x + c) eta = pressureWork p v pressure eta := by
  have cf := graphFlux_continuous heta (fun i => (hv i).continuous)
  have cp : Continuous (fun x => -pressure (eta x) x * GraphFlux.graphFlux v eta x) :=
    (value_continuous hp heta.continuous).neg.mul cf
  have split (x : Horizontal) : -(pressure (eta x) x + c) * GraphFlux.graphFlux v eta x =
      -pressure (eta x) x * GraphFlux.graphFlux v eta x + (-c) * GraphFlux.graphFlux v eta x := by ring
  simp only [pressureWork, split]
  rw [normalizedMean_add p cp (cf.const_mul (-c)), normalizedMean_const_mul,
    fluxZero, mul_zero, add_zero]

theorem linearBulk_gauge (p : Parameters) (v vdot : SlabVelocity) (pressure : SlabScalar)
    (eta : Horizontal → ℝ) (c : ℝ) :
    linearBulk p v vdot (fun z x => pressure z x + c) eta = linearBulk p v vdot pressure eta := by
  have eq (i : Fin 3) (z : ℝ) (x : Horizontal) : derivative (fun d y => pressure d y + c) i z x =
      derivative pressure i z x := by
    unfold derivative coordinateDerivative
    change fderiv ℝ (fun q => packed pressure q + c) _ _ = _
    rw [fderiv_add_const]
  unfold linearBulk
  congr 1
  funext z x
  simp only [linearBulkDensity, eq]

/-- The unprojected advective work is precisely the outward kinetic-energy
flux through the graph. -/
theorem advectiveBulk_eq_top_flux (p : Parameters) {v : SlabVelocity} {eta : Horizontal → ℝ}
    (hv : SmoothVelocity v) (heta : ContDiff ℝ ∞ eta) (pv : PeriodicVelocity p v)
    (pe : ∀ x j, eta (x + p.period • Pi.single j 1) = eta x)
    (divergence : ∀ z x, ∑ j, cartesianGradient v z x j j = 0)
    (bed : ∀ x, v (-p.physical.1.depth) x 2 = 0) :
    advectiveBulk p v eta = normalizedMean p (fun x => kineticDensity p.physical.1.density v (eta x) x *
      GraphFlux.graphFlux v eta x) := by
  have eq (z : ℝ) (x : Horizontal) : advectiveBulkDensity p v z x =
      ∑ j, v z x j * derivative (kineticDensity p.physical.1.density v) j z x := by
    simp only [advectiveBulkDensity, kineticDensity_derivative hv, Fin.sum_univ_three]
    ring
  rw [advectiveBulk, show advectiveBulkDensity p v = _ from funext fun z => funext (eq z)]
  apply columnMean_velocity_dot_gradient_eq_top p hv (kineticDensity_smooth hv _) heta pv _ pe divergence bed
  intro z x j
  simp only [kineticDensity, pv]

private theorem linearBulk_balance (p : Parameters) {v vdot : SlabVelocity} {pressure : SlabScalar}
    {eta : Horizontal → ℝ} (hv : SmoothVelocity v)
    (hdot : ∀ i, Continuous (packed fun z x => vdot z x i))
    (hp : ContDiff ℝ ∞ (packed pressure)) (heta : ContDiff ℝ ∞ eta)
    (pv : PeriodicVelocity p v) (pp : PeriodicSlab p pressure)
    (pe : ∀ x j, eta (x + p.period • Pi.single j 1) = eta x)
    (divergence : ∀ z x, ∑ j, cartesianGradient v z x j j = 0)
    (bed : ∀ x i, v (-p.physical.1.depth) x i = 0) :
    linearBulk p v vdot pressure eta + (pressureWork p v pressure eta + viscousWork p v eta) =
      columnMean p eta (kineticPowerDensity p.physical.1.density v vdot) + dissipation p v eta := by
  let stressDiv (z : ℝ) (x : Horizontal) :=
    ∑ j, derivative (fun d y => stressPowerFlux p v pressure d y j) j z x
  have smooth := stressPowerFlux_smooth p hv hp
  have ibp := columnMean_divergence p heta smooth pe (stressPowerFlux_periodic p hv pv pp)
  have bedZero : (fun x => stressPowerFlux p v pressure (-p.physical.1.depth) x 2) = fun _ => 0 := by
    funext x
    simp only [stressPowerFlux, bed, zero_mul, Finset.sum_const_zero]
  rw [bedZero] at ibp
  simp only [normalizedMean, patchMean_const, sub_zero] at ibp
  change columnMean p eta stressDiv = normalizedMean p (GraphFlux.graphFlux (stressPowerFlux p v pressure) eta)
    at ibp
  have cP : Continuous (fun x => -pressure (eta x) x * GraphFlux.graphFlux v eta x) :=
    (value_continuous hp.continuous heta.continuous).neg.mul
      (graphFlux_continuous heta fun i => (hv i).continuous)
  rw [show GraphFlux.graphFlux (stressPowerFlux p v pressure) eta =
    fun x => -pressure (eta x) x * GraphFlux.graphFlux v eta x + viscousPowerAtTop p v eta x from
    funext (stressPowerFlux_top p v pressure eta), normalizedMean_add p cP
      (viscousPowerAtTop_continuous p hv heta)] at ibp
  change columnMean p eta stressDiv = pressureWork p v pressure eta + viscousWork p v eta at ibp
  have cDiv : Continuous (packed stressDiv) :=
    continuous_finsetSum _ fun j _ => (derivative_smooth (smooth j) j).continuous
  have eq (z : ℝ) (x : Horizontal) : linearBulkDensity p v vdot pressure z x + stressDiv z x =
      kineticPowerDensity p.physical.1.density v vdot z x + dissipationDensity p v z x := by
    dsimp only [stressDiv]
    rw [stressPowerFlux_divergence p hv hp divergence]
    simp only [linearBulkDensity, kineticPowerDensity, Fin.sum_univ_three]
    ring
  rw [← ibp, linearBulk, dissipation,
    ← columnMean_add p heta.continuous (linearBulkDensity_continuous p hv hdot hp) cDiv,
    ← columnMean_add p heta.continuous (kineticPowerDensity_continuous hv hdot _)
      (dissipationDensity_smooth p hv).continuous]
  apply congrArg (columnMean p eta)
  funext z x
  exact eq z x

/-- Actual moving-column kinetic-energy ledger. The two bulk terms are
contractions with the Eulerian momentum defects and may be nonzero. -/
theorem ledger_balance (p : Parameters) {v vdot : SlabVelocity} {pressure : SlabScalar}
    {eta e : Horizontal → ℝ} (hv : SmoothVelocity v)
    (hdot : ∀ i, Continuous (packed fun z x => vdot z x i))
    (hp : ContDiff ℝ ∞ (packed pressure)) (heta : ContDiff ℝ ∞ eta) (he : Continuous e)
    (pv : PeriodicVelocity p v) (pp : PeriodicSlab p pressure)
    (pe : ∀ x j, eta (x + p.period • Pi.single j 1) = eta x)
    (divergence : ∀ z x, ∑ j, cartesianGradient v z x j j = 0)
    (bed : ∀ x i, v (-p.physical.1.depth) x i = 0) :
    kineticRate p v vdot eta e + dissipation p v eta =
      pressureWork p v pressure eta + viscousWork p v eta + linearBulk p v vdot pressure eta +
        advectiveBulk p v eta + surfaceSlip p v eta e := by
  have cK := value_continuous (kineticDensity_smooth hv p.physical.1.density).continuous heta.continuous
  have cF := graphFlux_continuous heta (fun i => (hv i).continuous)
  have relation : surfaceSlip p v eta e = movingBoundaryPower p v eta e - advectiveBulk p v eta := by
    rw [advectiveBulk_eq_top_flux p hv heta pv pe divergence (fun x => bed x 2)]
    simp only [surfaceSlip, mul_sub, movingBoundaryPower]
    exact normalizedMean_sub p (cK.mul he) (cK.mul cF)
  rw [relation, kineticRate]
  linarith only [linearBulk_balance p hv hdot hp heta pv pp pe divergence bed]

/-- The reconstruction supplies solenoidality and periodicity to the actual
column ledger for every finite coefficient state. -/
theorem physical_ledger_balance (p : Parameters) (w b : DepthPolynomials) (vdot : SlabVelocity)
    (pressure : SlabScalar) (a : Fin 3 → PhaseVector) (e : Horizontal → ℝ)
    (hdot : ∀ i, Continuous (packed fun z x => vdot z x i))
    (hp : ContDiff ℝ ∞ (packed pressure)) (he : Continuous e)
    (pp : PeriodicSlab p pressure) (bed : ∀ x i, physicalVelocity p w b (-p.physical.1.depth) x i = 0) :
    let v := physicalVelocity p w b
    let eta := physicalHeight p a
    kineticRate p v vdot eta e + dissipation p v eta =
      pressureWork p v pressure eta + viscousWork p v eta + linearBulk p v vdot pressure eta +
        advectiveBulk p v eta + surfaceSlip p v eta e :=
  ledger_balance p (physicalVelocity_smooth p w b) hdot hp (GraphFlux.physicalHeight_smooth p a) he
    (physicalVelocity_periodic p w b) pp (physicalHeight_periodic p a)
    (physicalVelocity_divergence_zero p w b) bed

end
end Navier.FreeSurfaceResponseCurl.GraphKinetic
