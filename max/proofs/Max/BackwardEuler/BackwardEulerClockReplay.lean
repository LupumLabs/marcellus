import Max.BackwardEuler.BackwardEulerClockMoment
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Prod

/-! # Chronological exponential-clock moments and heat -/

namespace Max.BackwardEulerClock

open Matrix MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The head of the word acts first. Each heat is the decrease of the
second-moment trace across that stage. For an accretive word these values
are the expected heats under independent exponential clocks. -/
def clockReplay (word : List (Matrix ι ι ℝ)) (X : Matrix ι ι ℝ) :
    Matrix ι ι ℝ × List ℝ :=
  match word with
  | [] => (X, [])
  | A :: rest =>
    let Y := clockMoment A X
    let outcome := clockReplay rest Y
    (outcome.1, (X.trace - Y.trace) :: outcome.2)

/-- The equations checked on the submitted moments and heats. A stage
starts at the preceding moment and reports its own trace decrease. -/
inductive ClockTrace : List (Matrix ι ι ℝ) → Matrix ι ι ℝ → Matrix ι ι ℝ → List ℝ → Prop
  | nil (X : Matrix ι ι ℝ) : ClockTrace [] X X []
  | cons {A X Y Z : Matrix ι ι ℝ} {rest : List (Matrix ι ι ℝ)} {q : ℝ} {qs : List ℝ}
      (symmetric : Y.IsHermitian) (moment : shifted A Y = X) (heat : q = X.trace - Y.trace)
      (tail : ClockTrace rest Y Z qs) : ClockTrace (A :: rest) X Z (q :: qs)

/-- Each submitted moment equals the corresponding exponential-clock
moment, so the returned matrix and the ordered heat list are exact. -/
theorem ClockTrace.sound {word : List (Matrix ι ι ℝ)} {X Z : Matrix ι ι ℝ} {qs : List ℝ}
    (h : ClockTrace word X Z qs) (hword : ∀ A ∈ word, (A + Aᵀ).PosSemidef) :
    clockReplay word X = (Z, qs) := by
  induction h with
  | nil X => rfl
  | @cons A X Y Z rest q qs _ moment heat _ ih =>
    have ha := hword A List.mem_cons_self
    have here : clockMoment A X = Y := shifted_injective ha
      ((shifted_clockMoment ha X).trans moment.symm)
    have remaining := ih (fun B hB => hword B (List.mem_cons_of_mem _ hB))
    simp only [clockReplay, here, remaining, heat]

/-- The reported heat over the whole word is the total trace decrease. -/
theorem clockReplay_balance (word : List (Matrix ι ι ℝ)) (X : Matrix ι ι ℝ) :
    (clockReplay word X).2.sum = X.trace - (clockReplay word X).1.trace := by
  induction word generalizing X with
  | nil => simp [clockReplay]
  | cons A rest ih =>
    change (X.trace - (clockMoment A X).trace) + (clockReplay rest (clockMoment A X)).2.sum =
      X.trace - (clockReplay rest (clockMoment A X)).1.trace
    rw [ih]
    ring

private theorem trace_mul_nonneg {P Y : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (P * Y).trace := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  rw [← Matrix.trace_mul_cycle B Y (star B)]
  simpa only [Matrix.star_eq_conjTranspose] using (hY.mul_mul_conjTranspose_same B).trace_nonneg

private theorem stage_heat_nonneg {A X : Matrix ι ι ℝ}
    (ha : (A + Aᵀ).PosSemidef) (hX : X.PosSemidef) :
    0 ≤ X.trace - (clockMoment A X).trace := by
  have trace_moment := congrArg Matrix.trace (shifted_clockMoment ha X)
  simp only [shifted, Matrix.trace_add] at trace_moment
  have dissipation := trace_mul_nonneg ha (clockMoment_psd ha hX)
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.trace_mul_comm Aᵀ] at dissipation
  linarith only [trace_moment, dissipation]

/-- Every stage has nonnegative heat for accretive generators and a
positive semidefinite initial moment. -/
theorem clockReplay_heat_nonneg {word : List (Matrix ι ι ℝ)} {X : Matrix ι ι ℝ}
    (hX : X.PosSemidef) (hword : ∀ A ∈ word, (A + Aᵀ).PosSemidef) :
    ∀ q ∈ (clockReplay word X).2, 0 ≤ q := by
  induction word generalizing X with
  | nil => simp [clockReplay]
  | cons A rest ih =>
    have ha := hword A List.mem_cons_self
    intro q hq
    change q ∈ (X.trace - (clockMoment A X).trace) :: (clockReplay rest (clockMoment A X)).2 at hq
    rcases List.mem_cons.mp hq with rfl | later
    · exact stage_heat_nonneg ha hX
    · exact ih (clockMoment_psd ha hX) (fun B hB => hword B (List.mem_cons_of_mem _ hB)) q later

private theorem one_add_isUnit {A : Matrix ι ι ℝ} (ha : (A + Aᵀ).PosSemidef) :
    IsUnit (1 + A) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (Matrix.mulVecLin (1 + A))
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  change (1 + A) *ᵥ v = 0 at hv
  by_contra hne
  have size : 0 < v ⬝ᵥ v := by simpa using Matrix.dotProduct_star_self_pos_iff.mpr hne
  have accretive : 0 ≤ v ⬝ᵥ (A + Aᵀ) *ᵥ v := by simpa using ha.dotProduct_mulVec_nonneg v
  have kernel : v ⬝ᵥ v + v ⬝ᵥ A *ᵥ v = 0 := by
    simpa only [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_zero] using
      congrArg (fun y => v ⬝ᵥ y) hv
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.dotProduct_transpose_mulVec] at accretive
  linarith only [size, accretive, kernel]

private def eulerCongruence (A X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  let R := (1 + A)⁻¹
  R * X * Rᵀ

private theorem eulerCongruence_equation {A : Matrix ι ι ℝ} (ha : (A + Aᵀ).PosSemidef)
    (X : Matrix ι ι ℝ) : (1 + A) * eulerCongruence A X * (1 + A)ᵀ = X := by
  let B := 1 + A
  have inverse : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det B).mp (one_add_isUnit ha))
  calc
    _ = (B * B⁻¹) * X * (B * B⁻¹)ᵀ := by
      simp only [eulerCongruence, B, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = X := by simp [inverse]

/-- Congruence by successive implicit Euler resolvents, in the same order
as the exponential-clock stages. -/
def eulerMomentReplay (word : List (Matrix ι ι ℝ)) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  match word with
  | [] => X
  | A :: rest => eulerMomentReplay rest (eulerCongruence A X)

/-- A checked Euler congruence can supply the next moment in replay. -/
theorem eulerMomentReplay_cons_of_equation {A X Y : Matrix ι ι ℝ}
    (ha : (A + Aᵀ).PosSemidef) (step : (1 + A) * Y * (1 + A)ᵀ = X)
    (rest : List (Matrix ι ι ℝ)) : eulerMomentReplay (A :: rest) X = eulerMomentReplay rest Y := by
  let B := 1 + A
  have inverse : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det B).mp (one_add_isUnit ha))
  change eulerMomentReplay rest (B⁻¹ * X * (B⁻¹)ᵀ) = eulerMomentReplay rest Y
  apply congrArg (eulerMomentReplay rest)
  rw [← step]
  calc
    _ = (B⁻¹ * B) * Y * (B⁻¹ * B)ᵀ := by
      simp only [B, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Y := by simp [inverse]

private theorem terminal_defect_of_inputs (word : List (Matrix ι ι ℝ)) (U V : Matrix ι ι ℝ)
    (hV : V.PosSemidef) (hgap : (U - V).PosSemidef)
    (hword : ∀ A ∈ word, (A + Aᵀ).PosSemidef) :
    ((clockReplay word U).1 - eulerMomentReplay word V).PosSemidef := by
  induction word generalizing U V with
  | nil => exact hgap
  | cons A rest ih =>
    have ha := hword A List.mem_cons_self
    have hU : U.PosSemidef := by simpa only [sub_add_cancel] using hgap.add hV
    have nextV : (eulerCongruence A V).PosSemidef := by
      simpa only [eulerCongruence, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hV.mul_mul_conjTranspose_same (1 + A)⁻¹
    have nextU := clockMoment_psd ha hU
    change ((clockReplay rest (clockMoment A U)).1 -
      eulerMomentReplay rest (eulerCongruence A V)).PosSemidef
    refine ih _ _ nextV ?_ (fun B hB => hword B (List.mem_cons_of_mem _ hB))
    apply psd_of_shifted_psd (nextU.isHermitian.sub nextV.isHermitian) ha
    rw [prefix_step_defect (shifted_clockMoment ha U) (eulerCongruence_equation ha V)]
    exact hgap.add (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      nextV.mul_mul_conjTranspose_same A)

/-- The clock second moment dominates the implicit Euler second moment
after the entire chronological word. -/
theorem clockReplay_terminal_defect {word : List (Matrix ι ι ℝ)} {X : Matrix ι ι ℝ}
    (hX : X.PosSemidef) (hword : ∀ A ∈ word, (A + Aᵀ).PosSemidef) :
    ((clockReplay word X).1 - eulerMomentReplay word X).PosSemidef := by
  apply terminal_defect_of_inputs word X X hX _ hword
  rw [sub_self]
  exact Matrix.PosSemidef.zero

/-- The exponential-clock second-moment map is continuous and linear
in the incoming moment. -/
def clockMomentCLM {A : Matrix ι ι ℝ} (ha : (A + Aᵀ).PosSemidef) :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  ({ toFun := clockMoment A
     map_add' := fun X Y => shifted_injective ha (by
       rw [shifted_add, shifted_clockMoment ha, shifted_clockMoment ha, shifted_clockMoment ha])
     map_smul' := fun r X => shifted_injective ha (by
       rw [RingHom.id_apply, shifted_smul, shifted_clockMoment ha, shifted_clockMoment ha]) } :
    Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ).toContinuousLinearMap

@[simp]
theorem clockMomentCLM_apply {A : Matrix ι ι ℝ} (ha : (A + Aᵀ).PosSemidef)
    (X : Matrix ι ι ℝ) : clockMomentCLM ha X = clockMoment A X := rfl

/-- The normalized unit-rate exponential law, with support on positive times. -/
def clockLaw : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun s => ENNReal.ofReal (Real.exp (-s)))

instance : IsProbabilityMeasure clockLaw := ⟨by
  rw [clockLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0),
    integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]
  exact Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)⟩

private theorem clockLaw_ae_pos : ∀ᵐ s ∂clockLaw, 0 < s :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

private theorem clockMoment_eq_integral_law (A X : Matrix ι ι ℝ) :
    clockMoment A X = ∫ s, clockCongruence A s X ∂clockLaw := by
  rw [clockLaw, integral_withDensity_eq_integral_toReal_smul]
  · simp only [clockMoment, clockIntegrand, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  · fun_prop
  · exact Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)

/-- Under the product law for the prior sample and a fresh exponential
clock, the expected next moment is the clock map of the prior mean.
The expected heat is the corresponding trace decrease. -/
theorem independent_clock_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ]
    {A : Matrix ι ι ℝ} (ha : (A + Aᵀ).PosSemidef) {X : Ω → Matrix ι ι ℝ}
    (hX : Integrable X μ) :
    let Y (p : Ω × ℝ) := clockCongruence A p.2 (X p.1)
    Integrable Y (μ.prod clockLaw) ∧
      (∫ p, Y p ∂μ.prod clockLaw) = clockMoment A (∫ ω, X ω ∂μ) ∧
      Integrable (fun p => (X p.1).trace - (Y p).trace) (μ.prod clockLaw) ∧
      (∫ p, (X p.1).trace - (Y p).trace ∂μ.prod clockLaw) =
        (∫ ω, X ω ∂μ).trace - (clockMoment A (∫ ω, X ω ∂μ)).trace := by
  intro Y
  have hprior : Integrable (fun p : Ω × ℝ => X p.1) (μ.prod clockLaw) :=
    measurePreserving_fst.integrable_comp_of_integrable hX
  have continuous_flow : Continuous (fun s : ℝ => NormedSpace.exp ((-s) • A)) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    simpa only [neg_smul, smul_neg] using (hasDerivAt_exp_smul_const' (-A) s).continuousAt
  have flow : AEStronglyMeasurable (fun p : Ω × ℝ => NormedSpace.exp ((-p.2) • A))
      (μ.prod clockLaw) :=
    (continuous_flow.aestronglyMeasurable (μ := clockLaw)).comp_snd
  have hY : Integrable Y (μ.prod clockLaw) := by
    refine hprior.mono ?_ ?_
    · have prod_meas : AEStronglyMeasurable
          (fun p : Ω × ℝ =>
            NormedSpace.exp ((-p.2) • A) * X p.1 * star (NormedSpace.exp ((-p.2) • A)))
          (μ.prod clockLaw) := (flow.mul hprior.aestronglyMeasurable).mul flow.star
      simpa only [Y, clockCongruence, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using
        prod_meas
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae clockLaw_ae_pos] with p hp
      exact norm_clockCongruence_le ha hp.le (X p.1)
  have hmean : (∫ p, Y p ∂μ.prod clockLaw) = clockMoment A (∫ ω, X ω ∂μ) := by
    rw [integral_prod _ hY]
    change (∫ ω, ∫ s, clockCongruence A s (X ω) ∂clockLaw ∂μ) = _
    simp_rw [← clockMoment_eq_integral_law]
    exact (clockMomentCLM ha).integral_comp_comm hX
  have prior_mean : (∫ p : Ω × ℝ, X p.1 ∂μ.prod clockLaw) = ∫ ω, X ω ∂μ := by
    rw [integral_prod _ hprior]
    simp
  let tr := (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap
  refine ⟨hY, hmean, (tr.integrable_comp hprior).sub (tr.integrable_comp hY), ?_⟩
  change (∫ p, tr (X p.1) - tr (Y p) ∂μ.prod clockLaw) =
    tr (∫ ω, X ω ∂μ) - tr (clockMoment A (∫ ω, X ω ∂μ))
  rw [integral_sub (tr.integrable_comp hprior) (tr.integrable_comp hY),
    tr.integral_comp_comm hprior, tr.integral_comp_comm hY, prior_mean, hmean]

/-- info: 'Max.BackwardEulerClock.ClockTrace.sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ClockTrace.sound

/-- info: 'Max.BackwardEulerClock.clockReplay_balance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockReplay_balance

/-- info: 'Max.BackwardEulerClock.clockReplay_heat_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockReplay_heat_nonneg

/-- info: 'Max.BackwardEulerClock.clockReplay_terminal_defect' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clockReplay_terminal_defect

/-- info: 'Max.BackwardEulerClock.independent_clock_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms independent_clock_step

end

end Max.BackwardEulerClock
