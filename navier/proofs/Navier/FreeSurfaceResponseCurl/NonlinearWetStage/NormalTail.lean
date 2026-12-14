import Navier.FreeSurfaceResponseCurl.NonlinearWetStage.Power

/-! The omitted normal rate is a row readout of the frozen graph. A
positive wet-minus-scaled-flat matrix transfers the flat dual audit. -/

namespace Navier.FreeSurfaceResponseCurl.NonlinearWetStage

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open ReciprocalGraph WetVolume ProjectedKineticPower
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A native mask retains the chosen complete-band representatives. -/
def subBand (band : Band ι) (retained : Finset ι) : Band retained where
  frequency i := band.frequency i.val
  distinct := fun _ _ same => Subtype.ext (band.distinct same)
  noOpposite := fun i j => band.noOpposite i.val j.val

private theorem surface_subBand (p : Parameters) (band : Band ι) (retained : Finset ι) (a : Heights ι) :
    surface p (subBand band retained) (fun m => a m.val) =
      surface p band (fun m ph => if m ∈ retained then a m ph else 0) := by
  funext x
  simp only [surface_eq_sum]
  have phase (m : retained) (ph : Fin 2) :
      phaseField p (subBand band retained) m ph x = phaseField p band m.val ph x := rfl
  simp_rw [phase]
  change ∑ m ∈ retained.attach, ∑ ph, a m.val ph * phaseField p band m.val ph x = _
  rw [Finset.sum_attach retained (fun m : ι => ∑ ph, a m ph * phaseField p band m ph x)]
  have selected : Finset.univ.filter (fun m => m ∈ retained) = retained := by
    ext m
    simp
  calc
    _ = ∑ m ∈ Finset.univ.filter (fun m => m ∈ retained), ∑ ph, a m ph * phaseField p band m ph x := by
      rw [selected]
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      by_cases keep : m ∈ retained <;> simp [keep]

private theorem subBand_omitted (p : Parameters) (band : Band ι) (retained : Finset ι) (a : Heights ι) :
    omitted p (subBand band retained) (surface p band a) =
      surface p band (fun m ph => if m ∉ retained then a m ph else 0) := by
  have projected : project p (subBand band retained) (surface p band a) = fun m ph => a m.val ph := by
    funext m ph
    change project p band (surface p band a) m.val ph = a m.val ph
    rw [project_surface]
  rw [omitted, projectField, projected, surface_subBand p band retained a]
  funext x
  simp only [Pi.sub_apply, surface_eq_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro ph _
  by_cases keep : m ∈ retained <;> simp [keep]

/-- Parseval on the omitted rows of a complete real-phase normal trace. -/
theorem normal_tail_parseval (p : Parameters) (band : Band ι) (retained : Finset ι) (a : Heights ι) :
    rms p (omitted p (subBand band retained) (surface p band a)) ^ 2 =
      ∑ h ∈ Finset.univ.filter (fun h : PhaseIndex ι => h.1 ∉ retained), a h.1 h.2 ^ 2 := by
  let tail : Heights ι := fun m ph => if m ∉ retained then a m ph else 0
  rw [subBand_omitted, rms_sq]
  change meanProduct p (surface p band tail) (surface p band tail) = _
  have projection : projectField p band (surface p band tail) = surface p band tail := by
    rw [projectField, project_surface]
  nth_rw 2 [← projection]
  rw [projected_pair_eq_phases p band (surface_continuous p band tail)]
  simp only [project_surface, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro ph _
  by_cases keep : m ∈ retained <;> simp [tail, keep, pow_two]

namespace FrozenCell

variable {n : ℕ}
local notation "V" => Coordinates (Fin n)

variable (c : FrozenCell n ι) (b : c.Branch)

omit [DecidableEq ι] in
/-- A complete-band match for each native Cartesian column establishes
normal support for every real trial velocity. -/
theorem complete_normal_of_columns (matched : c.Matches)
    (column : ∀ i, ∃ h : Heights ι,
      GraphFlux.graphFlux (c.basis.field c.receipt.parameters i) c.rows.frozenGraph =
        surface c.rows.parameters c.rows.band h) : c.CompleteNormal := by
  classical
  let coeff (i : Fin n) := Classical.choose (column i)
  have column_eq (i : Fin n) : GraphFlux.graphFlux (c.basis.field c.receipt.parameters i) c.rows.frozenGraph =
      surface c.rows.parameters c.rows.band (coeff i) := Classical.choose_spec (column i)
  intro a
  let combined : Heights ι := fun m ph => ∑ i, a i * coeff i m ph
  have fluxExpand (x : Horizontal) : c.normal a x =
      ∑ i, a i * GraphFlux.graphFlux (c.basis.field c.receipt.parameters i) c.rows.frozenGraph x := by
    simp only [normal, GraphFlux.graphFlux, velocity, WetVolume.velocity, Finset.sum_mul,
      Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  have reconstructed : c.normal a = surface c.rows.parameters c.rows.band combined := by
    funext x
    calc
      _ = ∑ i, a i * GraphFlux.graphFlux (c.basis.field c.receipt.parameters i) c.rows.frozenGraph x := fluxExpand x
      _ = ∑ i, a i * (∑ m, ∑ ph, coeff i m ph * phaseField c.rows.parameters c.rows.band m ph x) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [column_eq i, surface_eq_sum]
      _ = _ := by
        simp only [surface_eq_sum, combined, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ph _ => Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  have rows := matched.trace a
  change heightPhases (rowMap c.rows.trace.matrix a) = project c.rows.parameters c.rows.band (c.normal a) at rows
  rw [reconstructed, project_surface] at rows
  exact reconstructed.trans (congrArg (surface c.rows.parameters c.rows.band) rows.symm)

/-- The reference-slab comparator uses the same Cartesian trial basis. -/
def flatMass : Matrix (Fin n) (Fin n) ℝ :=
  massMatrix c.receipt.parametersQ 1 c.basis.spectrum

def comparedMass (ratio : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => c.mass i j - ratio * c.flatMass i j

private def comparedIntervals (flat : FormRows c.flatMass) (ratio : ℝ) (i j : Fin n) : Bounds :=
  (b.massRows.intervals i j).sub (Interval.mul (Interval.exact ratio) (flat.intervals i j))

/-- The scalar spectral gain is derived from the audited positive flat
and comparison pivots and the actual omitted rows of the complete trace. -/
structure NormalTailCheck where
  flat : FormRows c.flatMass
  flatSymmetric : ∀ i j, c.flatMass i j = c.flatMass j i
  flatPositive : ∀ i, 0 < (Ldl.schurPivotIntervals flat.intervals i).lower
  ratio : ℝ
  ratioPositive : 0 < ratio
  comparisonPositive : ∀ i, 0 < (Ldl.schurPivotIntervals (c.comparedIntervals b flat ratio) i).lower
  forward : PhaseIndex ι → Fin n → Bounds

private def traceRhs (h : PhaseIndex ι) (i : Fin n) : Bounds :=
  Interval.grid (c.rows.trace.intervals h i)

namespace NormalTailCheck

variable {c : FrozenCell n ι} {b : c.Branch}

def flatFactor (check : c.NormalTailCheck b) : Ldl c.flatMass :=
  Ldl.ofSchur _ check.flat.intervals (fun i j _ => check.flat.contains i j)
    check.flatSymmetric check.flatPositive

def comparedFactor (check : c.NormalTailCheck b) : Ldl (c.comparedMass check.ratio) :=
  Ldl.ofSchur _ (c.comparedIntervals b check.flat check.ratio)
    (fun i j _ => Bounds.sub_contains (b.massRows.contains i j)
      (Interval.mul_contains (Interval.exact_contains _) (check.flat.contains i j)))
    (fun i j => by simp only [comparedMass, b.massSymmetric i j, check.flatSymmetric i j])
    check.comparisonPositive


def ForwardChecked (check : c.NormalTailCheck b) (retained : Finset ι) : Prop :=
  ∀ h : PhaseIndex ι, h.1 ∉ retained → check.flatFactor.forward (c.traceRhs h) (check.forward h)

def tailRows (retained : Finset ι) : Finset (PhaseIndex ι) := Finset.univ.filter (fun h => h.1 ∉ retained)

def tailSum (check : c.NormalTailCheck b) (retained : Finset ι) : ℝ :=
  ∑ h ∈ tailRows retained, (check.flatFactor.dualSquare (check.forward h)).upper

def tailGain (check : c.NormalTailCheck b) (retained : Finset ι) : ℝ :=
  sqrtUpper (Bounds.exact (check.tailSum retained / check.ratio))

private def flatMetric (check : c.NormalTailCheck b) : Metric V (Coordinates (PhaseIndex ι)) :=
  check.flatFactor.metric (phaseStiffness c.rows.parameters c.rows.band)
    (phaseStiffness_pos c.rows.parameters c.rows.band)

omit [DecidableEq ι] in
private theorem flat_mass_norm (check : c.NormalTailCheck b) (a : V) :
    ‖check.flatMetric.velocity a‖ ^ 2 = inner ℝ a (rowMap c.flatMass a) := by
  have mass : check.flatMetric.mass = rowMap c.flatMass :=
    check.flatFactor.mass_eq _ (phaseStiffness_pos c.rows.parameters c.rows.band)
  rw [← mass, Metric.mass, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]
  rfl

omit [DecidableEq ι] in
private theorem mass_comparison (check : c.NormalTailCheck b) (a : V) :
    check.ratio * ‖check.flatMetric.velocity a‖ ^ 2 ≤ ‖(b.metric c.rows).velocity a‖ ^ 2 := by
  have wet : ‖(b.metric c.rows).velocity a‖ ^ 2 = inner ℝ a (rowMap c.mass a) := by
    have mass : (b.metric c.rows).mass = rowMap c.mass :=
      b.massFactor.mass_eq _ (phaseStiffness_pos c.rows.parameters c.rows.band)
    rw [← mass, Metric.mass, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
    rfl
  have action : rowMap (c.comparedMass check.ratio) a =
      rowMap c.mass a - check.ratio • rowMap c.flatMass a := by
    apply PiLp.ext
    intro i
    simp only [comparedMass, rowMap_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  have positive := check.comparedFactor.nonnegative a
  rw [action, inner_sub_right, real_inner_smul_right, ← check.flat_mass_norm, ← wet] at positive
  exact sub_nonneg.mp positive

omit [DecidableEq ι] in
private theorem row_square (check : c.NormalTailCheck b) {retained : Finset ι} (checked : check.ForwardChecked retained) (a : V)
    (h : PhaseIndex ι) (omitRow : h.1 ∉ retained) :
    rowMap c.rows.trace.matrix a h ^ 2 ≤
      (check.flatFactor.dualSquare (check.forward h)).upper * (‖(b.metric c.rows).velocity a‖ ^ 2 / check.ratio) := by
  let r : V := WithLp.toLp 2 (c.rows.trace.matrix h)
  let s := check.flatMetric
  have pair : rowMap c.rows.trace.matrix a h = inner ℝ (s.velocity a) (s.dual r) := by
    rw [Metric.dual, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, rowMap_apply, PiLp.inner_apply]
    rfl
  have dot := abs_real_inner_le_norm (s.velocity a) (s.dual r)
  rw [← pair] at dot
  have squared := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 dot
  rw [sq_abs, mul_pow, mul_comm] at squared
  have enclosed := check.flatFactor.dualSquare_contains _ (phaseStiffness_pos c.rows.parameters c.rows.band) r
    (c.traceRhs h) (check.forward h) (fun i => Interval.grid_contains (c.rows.trace.contained h i))
    (checked h omitRow)
  have primal : ‖s.velocity a‖ ^ 2 ≤ ‖(b.metric c.rows).velocity a‖ ^ 2 / check.ratio := by
    apply (le_div_iff₀ check.ratioPositive).2
    simpa only [s, mul_comm] using check.mass_comparison a
  exact squared.trans (mul_le_mul enclosed.2 primal (sq_nonneg _) ((sq_nonneg _).trans enclosed.2))

/-- The outward flat dual squares and positive comparison pivots supply
the physical omitted-normal gain on the entire wet trial space. -/
theorem tailGain_sound (check : c.NormalTailCheck b) {retained : Finset ι} (checked : check.ForwardChecked retained) (complete : c.CompleteNormal) (a : V) :
    rms c.rows.parameters (omitted c.rows.parameters (subBand c.rows.band retained) (c.normal a)) ≤
      check.tailGain retained * ‖(b.metric c.rows).velocity a‖ := by
  have gain := sqrtUpper_sound (Bounds.contains_exact (check.tailSum retained / check.ratio))
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg gain.1 (norm_nonneg _))).1
  change rms c.rows.parameters (omitted c.rows.parameters (subBand c.rows.band retained) (c.normal a)) ^ 2 ≤ _
  rw [complete a, normal_tail_parseval, mul_pow]
  calc
    _ ≤ ∑ h ∈ tailRows retained,
        (check.flatFactor.dualSquare (check.forward h)).upper * (‖(b.metric c.rows).velocity a‖ ^ 2 / check.ratio) := by
      apply Finset.sum_le_sum
      intro h hh
      exact check.row_square checked a h (Finset.mem_filter.mp hh).2
    _ = (check.tailSum retained / check.ratio) * ‖(b.metric c.rows).velocity a‖ ^ 2 := by
      rw [← Finset.sum_mul, tailSum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right gain.2 (sq_nonneg _)

theorem tailGain_nonnegative (check : c.NormalTailCheck b) (retained : Finset ι) : 0 ≤ check.tailGain retained :=
  (sqrtUpper_sound (Bounds.contains_exact (check.tailSum retained / check.ratio))).1

end NormalTailCheck
end FrozenCell
end
end Navier.FreeSurfaceResponseCurl.NonlinearWetStage
