import Navier.Stokes3Analytic.Observation.HeatSignedCollarBounds

/-! Real nonzero heat and inherited-error controls for the signed collar. -/

namespace Navier.Stokes3Analytic.Observation.HeatSignedCollarRegressions

open Set MeasureTheory Bilinear Mild Local HeatIntegral HeatSignedCollar
open Reference.FinitePath

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

def zeroPiece (L : Lengths) : FinitePiece L where
  carrier := ∅
  value := fun _ => 0
  rate := fun _ => 0
  finite := fun _ _ _ => rfl
  finite_rate := fun _ _ _ => rfl
  derivative := fun t _ => hasDerivAt_const t 0
  continuous_rate := fun _ => continuous_const
  solenoidal := fun _ _ => by simp

def mode : Mode := ![1, 0, 0]

/-- One real conjugate pair, transverse to its physical wave vector. -/
def shear : Coeff := fun l => EuclideanSpace.single (1 : Fin 3)
  (if l = mode ∨ l = -mode then (1 : ℂ) else 0)

theorem shear_finite : OnCarrier {mode, -mode} shear := by
  intro l hl
  have off : ¬ (l = mode ∨ l = -mode) := by simpa only [Finset.mem_insert,
    Finset.mem_singleton, not_or] using hl
  simp [shear, off]

theorem shear_nonzero : shear ≠ 0 := by
  intro zero
  have coord := congrArg (fun f : Coeff => f mode 1) zero
  simp [shear] at coord

theorem shear_real : IsReal shear := by
  intro l i
  have reflected : (-l = mode ∨ -l = -mode) ↔ (l = mode ∨ l = -mode) := by
    constructor <;> rintro (h | h)
    · exact Or.inr (by simpa using congrArg Neg.neg h)
    · exact Or.inl (by simpa using congrArg Neg.neg h)
    · exact Or.inr (by simpa using congrArg Neg.neg h)
    · exact Or.inl (by simpa using congrArg Neg.neg h)
  simp only [shear, reflected]
  split_ifs <;> simp

theorem shear_solenoidal (L : Lengths) : Solenoidal L shear := by
  intro l
  by_cases hl : l = mode ∨ l = -mode
  · rcases hl with rfl | rfl <;>
      simp [shear, kappa_apply, mode]
  · simp [shear, hl]

theorem shear_meanZero : MeanZero shear := by
  have hp : (0 : Mode) ≠ mode := by
    intro h
    have h0 := congrFun h 0
    norm_num [mode] at h0
  have hn : (0 : Mode) ≠ -mode := by
    intro h
    have h0 := congrFun h 0
    norm_num [mode] at h0
  simp [MeanZero, shear, hp, hn]

/-- A globally C1 reference extension of the actual decaying shear pair. -/
def heatPiece (L : Lengths) (nu origin : ℝ) : FinitePiece L where
  carrier := {mode, -mode}
  value := fun t l => heat nu (t - origin) L l • shear l
  rate := fun t l => (-(nu * ‖kappa L l‖ ^ 2) * heat nu (t - origin) L l) • shear l
  finite := fun _ l hl => by simp [shear_finite l hl]
  finite_rate := fun _ l hl => by simp [shear_finite l hl]
  derivative := by
    intro t l
    have d : HasDerivAt (fun x : ℝ => -(nu * ‖kappa L l‖ ^ 2 * (x - origin)))
        (-(nu * ‖kappa L l‖ ^ 2)) t := by
      convert! (((hasDerivAt_id t).sub_const origin).const_mul
        (nu * ‖kappa L l‖ ^ 2)).neg using 1
      simp
    simpa only [heat, mul_comm] using d.exp.smul_const (shear l)
  continuous_rate := by intro l; unfold heat; fun_prop
  solenoidal := by
    intro t
    have same : (fun l => heat nu (t - origin) L l • shear l) = S nu (t - origin) L shear := by
      funext l
      exact (Reference.Residual.ofReal_smul _ _).symm
    rw [same]
    exact S_solenoidal nu (t - origin) L (shear_solenoidal L)

theorem heatPiece_value (L : Lengths) (nu origin t : ℝ) :
    (heatPiece L nu origin).value t = S nu (t - origin) L shear := by
  funext l
  exact (Reference.Residual.ofReal_smul _ _).symm

theorem heatPiece_real (L : Lengths) (nu origin t : ℝ) :
    IsReal ((heatPiece L nu origin).value t) := by
  rw [heatPiece_value]
  exact S_isReal nu (t - origin) L shear_real

theorem heatPiece_meanZero (L : Lengths) (nu origin t : ℝ) :
    MeanZero ((heatPiece L nu origin).value t) := by
  rw [heatPiece_value]
  exact S_meanZero nu (t - origin) L shear_meanZero

theorem heatPiece_nonzero (L : Lengths) (nu origin t : ℝ) :
    (heatPiece L nu origin).value t ≠ 0 := by
  intro zero
  have coord := congrArg (fun f : Coeff => f mode 1) zero
  have positive := heat_pos nu (t - origin) L mode
  have scalar : (heat nu (t - origin) L mode : ℂ) = 0 := by
    simpa [heatPiece, shear, PiLp.smul_apply] using coord
  exact (Complex.ofReal_ne_zero.mpr positive.ne') scalar

theorem heatPiece_B_zero (L : Lengths) (nu origin t r : ℝ) :
    B L ((heatPiece L nu origin).value t) ((heatPiece L nu origin).value r) = 0 := by
  funext l
  have term_zero (m : Mode) :
      term L ((heatPiece L nu origin).value t) ((heatPiece L nu origin).value r) l m = 0 := by
    by_cases hm : m = mode ∨ m = -mode
    · rcases hm with rfl | rfl <;>
        simp [term, heatPiece, dot, shear, kappa_apply, mode]
    · simp [term, heatPiece, shear, hm]
  simp [B, convolve, term_zero, leray]

theorem heatPiece_defect_zero (L : Lengths) (nu origin : ℝ) :
    (heatPiece L nu origin).defect nu 0 = 0 := by
  funext t l
  change (heatPiece L nu origin).rate t l +
    Reference.Residual.diagonal nu L ((heatPiece L nu origin).value t - 0) l +
      B L ((heatPiece L nu origin).value t) ((heatPiece L nu origin).value t) l = 0
  rw [heatPiece_B_zero]
  simp only [heatPiece, Reference.Residual.diagonal, Pi.sub_apply, Pi.zero_apply, sub_zero,
    Reference.Residual.ofReal_smul, smul_smul, add_zero]
  module

theorem zero_mild (L : Lengths) (nu t : ℝ) :
    (0 : Coeff) = mild nu L 0 (Reference.Residual.forcing nu L 0) (fun _ => 0) t := by
  funext l
  simp [mild, free, Local.forcing, Mild.duhamel, Reference.Residual.forcing,
    Reference.Residual.diagonal, B_zero_left, S]

theorem heatPiece_nonlinear_zero (L : Lengths) (nu origin : ℝ) :
    HeatReference.nonlinear L (fun _ => 0) (heatPiece L nu origin).value = 0 := by
  funext t
  have sz : Solenoidal L (0 : Coeff) := fun _ => by simp
  have fz : InX 0 L (0 : Coeff) := by simp [InX]
  have h := Error.B_error (ρ := 0) le_rfl sz ((heatPiece L nu origin).solenoidal t)
    fz (inX ((heatPiece L nu origin).finite t) 0 L)
  have bz : B L (0 : Coeff) 0 = 0 := by funext l; exact B_zero_left L 0 l
  rw [heatPiece_B_zero, bz, sub_self] at h
  exact h.symm

private theorem integral_zero (nu : ℝ) (L : Lengths) (T a b : ℝ) :
    heatIntegral nu L T a b 0 = 0 := by
  funext l
  simp [heatIntegral, S]

private theorem semigroup_zero (nu lag : ℝ) (L : Lengths) : S nu lag L 0 = 0 := by
  funext l
  simp [S]

/-- A genuinely nonzero real reference seam on an unchanged zero solution.
The exact error is the negative heat-transported jump. -/
theorem nonzero_seam_control (L : Lengths) (nu a s T : ℝ)
    (start : 0 ≤ a) (first : a ≤ s) (second : s ≤ T) :
    seam (zeroPiece L) (heatPiece L nu s) s = shear ∧
      correction nu 0 a s T (zeroPiece L) (heatPiece L nu s) = -S nu (T - s) L shear ∧
      (0 : Coeff) - (heatPiece L nu s).value T -
        correction nu 0 a s T (zeroPiece L) (heatPiece L nu s) = 0 := by
  have jump : seam (zeroPiece L) (heatPiece L nu s) s = shear := by
    ext l
    simp [seam, zeroPiece, heatPiece, heat]
  have dz : (zeroPiece L).defect nu 0 = 0 := by
    ext t l
    simp [FinitePiece.defect, Reference.Residual.actual, Reference.Residual.diagonal,
      zeroPiece, B_zero_left]
  have corr : correction nu 0 a s T (zeroPiece L) (heatPiece L nu s) = -S nu (T - s) L shear := by
    simp [correction, dz, heatPiece_defect_zero, jump, integral_zero]
  refine ⟨jump, corr, ?_⟩
  have path : PathIn 0 L T (fun _ => 0) := (zeroPiece L).pathIn T
  have solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L ((fun _ => (0 : Coeff)) t) :=
    fun _ _ _ => by simp
  have leftN : HeatReference.nonlinear L (fun _ => 0) (zeroPiece L).value = 0 := by
    ext t l
    simp [HeatReference.nonlinear, zeroPiece, B_zero_left]
  have transported := two_piece_error_eq (nu := nu) (U := 0) (zeroPiece L) (heatPiece L nu s)
    start first second path solenoidal (fun t _ => zero_mild L nu t)
  rw [leftN, heatPiece_nonlinear_zero] at transported
  simpa only [zeroPiece, sub_self, integral_zero, semigroup_zero, add_zero] using transported

/-- With no known sources the correction vanishes, rather than deleting an
incoming error that belongs to the original solution. -/
theorem no_known_sources {L : Lengths} (left right : FinitePiece L) (nu : ℝ) (U : Coeff)
    (a s T : ℝ) (dl : left.defect nu U = 0) (dr : right.defect nu U = 0)
    (jump : seam left right s = 0) : correction nu U a s T left right = 0 := by
  simp [correction, dl, dr, jump, integral_zero, semigroup_zero]

/-- The same real heat reference has nonzero inherited error. The collar
retains its exact homogeneous transport even though seam and defects vanish. -/
theorem inherited_heat_control (L : Lengths) (nu origin a s T : ℝ)
    (start : 0 ≤ a) (first : a ≤ s) (second : s ≤ T) :
    (0 : Coeff) - (heatPiece L nu origin).value a ≠ 0 ∧
      correction nu 0 a s T (heatPiece L nu origin) (heatPiece L nu origin) = 0 ∧
      (0 : Coeff) - (heatPiece L nu origin).value T =
        S nu (T - a) L ((0 : Coeff) - (heatPiece L nu origin).value a) := by
  have incoming : (0 : Coeff) - (heatPiece L nu origin).value a ≠ 0 := by
    simpa using neg_ne_zero.mpr (heatPiece_nonzero L nu origin a)
  have jump : seam (heatPiece L nu origin) (heatPiece L nu origin) s = 0 := by simp [seam]
  have corr := no_known_sources (heatPiece L nu origin) (heatPiece L nu origin) nu 0 a s T
    (heatPiece_defect_zero L nu origin) (heatPiece_defect_zero L nu origin) jump
  have path : PathIn 0 L T (fun _ => 0) := (zeroPiece L).pathIn T
  have solenoidal : ∀ t ∈ Icc 0 T, Solenoidal L ((fun _ => (0 : Coeff)) t) :=
    fun _ _ _ => by simp
  have transported := two_piece_error_eq (nu := nu) (U := 0)
    (heatPiece L nu origin) (heatPiece L nu origin) start first second path solenoidal
      (fun t _ => zero_mild L nu t)
  rw [heatPiece_nonlinear_zero, corr] at transported
  refine ⟨incoming, corr, ?_⟩
  simpa only [sub_zero, integral_zero, add_zero] using transported

/-- A nonzero terminal integrand exceeds the chosen endpoint majorant.
The a.e. integral theorem still gives the complete weighted bound. -/
theorem zero_lag_ae_control (L : Lengths) (s T : ℝ) (order : s ≤ T) :
    Function.update (fun _ : ℝ => (1 : ℝ)) T 0 T < ‖S 0 (T - T) L shear mode‖ ∧
      Summable (fun l => (if l = mode then (1 : ℝ) else 0) *
        ‖heatIntegral 0 L T s T (fun _ => shear) l‖) ∧
      (∑' l, (if l = mode then (1 : ℝ) else 0) *
        ‖heatIntegral 0 L T s T (fun _ => shear) l‖) ≤ T - s := by
  refine ⟨by simp [S, heat, shear], ?_⟩
  have point (τ : ℝ) :
      Summable (fun l => (if l = mode then (1 : ℝ) else 0) * ‖S 0 (T - τ) L shear l‖) ∧
        (∑' l, (if l = mode then (1 : ℝ) else 0) * ‖S 0 (T - τ) L shear l‖) ≤ 1 := by
    constructor
    · apply summable_of_ne_finset_zero (s := {mode})
      intro l hl
      have off : l ≠ mode := by simpa using hl
      simp [off]
    · simp [S, heat, shear]
  have integrable : HeatTerminal.IntegrableOn 0 L T (fun _ => shear) s T := by
    intro l
    simp only [S, heat, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul]
    exact intervalIntegrable_const
  have result := weighted_integral_le_terminal_update (nu := 0) (T := T) (s := s) (t := T)
    (L := L) (f := fun _ => shear) (q := fun l => if l = mode then 1 else 0)
    (M := fun _ => 1) (endpoint := 0) order (fun _ => by split_ifs <;> norm_num)
    integrable intervalIntegrable_const (fun τ _ => point τ)
  have equal : Function.update (fun _ : ℝ => (1 : ℝ)) T 0 =ᵐ[volume] (fun _ => 1) := by
    filter_upwards [volume.ae_ne T] with τ hτ
    simp [hτ]
  have ie : (∫ τ in s..T, Function.update (fun _ : ℝ => (1 : ℝ)) T 0 τ) = T - s := by
    calc
      _ = ∫ τ in s..T, (1 : ℝ) :=
        intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae equal)
      _ = T - s := by simp
  simpa only [ie] using result

/-- A constant reference with two interacting real sine pairs. -/
def interacting : Coeff := fun l =>
  if l = Reference.Residual.TwoMode.p then
    (-Complex.I) • Reference.Residual.complexVector ![0, 1, 1]
  else if l = Reference.Residual.TwoMode.q then
    (-Complex.I) • Reference.Residual.complexVector ![1, 0, 0]
  else if l = -Reference.Residual.TwoMode.p then
    Complex.I • Reference.Residual.complexVector ![0, 1, 1]
  else if l = -Reference.Residual.TwoMode.q then
    Complex.I • Reference.Residual.complexVector ![1, 0, 0]
  else 0

theorem interacting_finite : OnCarrier Reference.Residual.TwoMode.carrier interacting := by
  intro l outside
  simp only [Reference.Residual.TwoMode.carrier, Finset.mem_insert,
    Finset.mem_singleton, not_or] at outside
  simp [interacting, outside.1, outside.2.1, outside.2.2.1, outside.2.2.2]

theorem interacting_solenoidal :
    Solenoidal Reference.Residual.TwoMode.unitLengths interacting := by
  intro l
  unfold interacting
  split_ifs <;> subst_vars <;>
    simp [Reference.Residual.complexVector, PiLp.smul_apply,
      Reference.Residual.TwoMode.p, Reference.Residual.TwoMode.q,
      kappa_apply, Fin.sum_univ_three]

def interactingPiece : FinitePiece Reference.Residual.TwoMode.unitLengths where
  carrier := Reference.Residual.TwoMode.carrier
  value := fun _ => interacting
  rate := fun _ => 0
  finite := fun _ => interacting_finite
  finite_rate := fun _ => onCarrier_zero _
  derivative := fun t _ => hasDerivAt_const t _
  continuous_rate := fun _ => continuous_const
  solenoidal := fun _ => interacting_solenoidal

/-- A genuine nonlinear output lies outside the reference carrier and is
retained in the known carrier of the signed correction. -/
theorem convolution_output_retained (nu t : ℝ) :
    Reference.Residual.TwoMode.output ∉ interactingPiece.carrier ∧
      Reference.Residual.TwoMode.output ∈
        knownCarrier ∅ interactingPiece (zeroPiece Reference.Residual.TwoMode.unitLengths) ∧
      interactingPiece.defect nu 0 t Reference.Residual.TwoMode.output ≠ 0 := by
  let phi : Fin 3 → ℝ := fun _ => 0
  have off : Reference.Residual.TwoMode.output ∉ Reference.Residual.TwoMode.carrier := by decide
  have atp : interacting Reference.Residual.TwoMode.p =
      (-Complex.I * Reference.Residual.phase phi Reference.Residual.TwoMode.p) •
        Reference.Residual.complexVector ![0, (1 : ℝ), 1] := by
    simp [interacting, Reference.Residual.phase, Reference.Residual.phaseAngle, phi]
  have atq : interacting Reference.Residual.TwoMode.q =
      (-Complex.I * Reference.Residual.phase phi Reference.Residual.TwoMode.q) •
        Reference.Residual.complexVector ![(1 : ℝ), 0, 0] := by
    simp [interacting, Reference.Residual.phase, Reference.Residual.phaseAngle, phi,
      show Reference.Residual.TwoMode.q ≠ Reference.Residual.TwoMode.p by decide]
  have value := (Reference.Residual.TwoMode.coefficient_regression phi 1
    interacting_finite atp atq).2.2
  have coefficient := Reference.Residual.TwoMode.coefficient_ne_zero phi (by norm_num : (1 : ℝ) ≠ 0)
  refine ⟨off, ?_, ?_⟩
  · apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨(Reference.Residual.TwoMode.p, Reference.Residual.TwoMode.q), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨by simp [interactingPiece, zeroPiece,
      Reference.Residual.TwoMode.carrier], by simp [interactingPiece, zeroPiece,
      Reference.Residual.TwoMode.carrier]⟩
  · have outside_value := interacting_finite _ off
    change (0 : EuclideanSpace ℂ (Fin 3)) +
      Reference.Residual.diagonal nu Reference.Residual.TwoMode.unitLengths (interacting - 0)
        Reference.Residual.TwoMode.output +
      B Reference.Residual.TwoMode.unitLengths interacting interacting Reference.Residual.TwoMode.output ≠ 0
    rw [value]
    simp only [Reference.Residual.diagonal, Pi.sub_apply, Pi.zero_apply, sub_zero,
      outside_value, smul_zero, zero_add]
    intro zero
    have coord := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 2) zero
    exact coefficient (by simpa using coord)

end
end Navier.Stokes3Analytic.Observation.HeatSignedCollarRegressions

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollar.FinitePiece.reference_duhamel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollar.FinitePiece.reference_duhamel

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollar.FinitePiece.error_duhamel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollar.FinitePiece.error_duhamel

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollar.two_piece_error_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollar.two_piece_error_eq

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollar.correction_onCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollar.correction_onCarrier

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollar.nonlinear_rowMass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollar.nonlinear_rowMass_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollar.RowCell.control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollar.RowCell.control

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollar.remainder_rowMass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollar.remainder_rowMass_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarRegressions.nonzero_seam_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarRegressions.nonzero_seam_control

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarRegressions.inherited_heat_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarRegressions.inherited_heat_control

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarRegressions.zero_lag_ae_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarRegressions.zero_lag_ae_control

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarRegressions.convolution_output_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarRegressions.convolution_output_retained
