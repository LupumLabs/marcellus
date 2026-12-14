import Navier.FreeSurfaceResponseCurl.MovingWetStage.Residual
import Navier.MovingWetSource.Meaning
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-! A closed-ball root certificate in the exact coordinates of the witnesses. -/

namespace Navier.FreeSurfaceResponseCurl.MovingWetStage

open Aeneas.Std
open NonlinearWetStage (WeightedStages)
open NavierNonlinearWetSource (q48)
open ReciprocalGraph (EnergyState Metric)
open scoped NNReal

set_option autoImplicit false
set_option warningAsError true

noncomputable section

section Newton

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem injective_of_identity_defect (A : X →L[ℝ] X)
    (defect : ‖ContinuousLinearMap.id ℝ X - A‖ < 1) : Function.Injective A := by
  apply (injective_iff_map_eq_zero A).2
  intro z Az
  by_contra nz
  have npos := norm_pos_iff.mpr nz
  have h := (ContinuousLinearMap.id ℝ X - A).le_opNorm z
  simp only [sub_apply, ContinuousLinearMap.id_apply, Az, sub_zero] at h
  exact (not_lt_of_ge h) (by
    simpa only [one_mul] using mul_lt_mul_of_pos_right defect npos)

/-- A checked center product defect already proves injectivity of the
preconditioner in the square finite stage system. -/
theorem inverse_injective [FiniteDimensional ℝ X] (J Q : X →L[ℝ] X)
    (verified : ‖ContinuousLinearMap.id ℝ X - Q.comp J‖ < 1) :
    Function.Injective Q := by
  have onto := (LinearMap.injective_iff_surjective (f := (Q.comp J).toLinearMap)).mp
    (injective_of_identity_defect (Q.comp J) verified)
  apply (LinearMap.injective_iff_surjective (f := Q.toLinearMap)).mpr
  intro y
  obtain ⟨x, hx⟩ := onto y
  exact ⟨J x, hx⟩

/-- A passive inverse defect and the preconditioned Jacobian correction
also give a center gain bound. -/
theorem center_gain_of_passive (P Q J : X →L[ℝ] X) {inverseError correction : ℝ}
    (inverseDefect : ‖ContinuousLinearMap.id ℝ X - Q.comp P‖ ≤ inverseError)
    (difference : ‖Q.comp (J - P)‖ ≤ correction) :
    ‖ContinuousLinearMap.id ℝ X - Q.comp J‖ ≤ inverseError + correction := by
  have split : ContinuousLinearMap.id ℝ X - Q.comp J =
      (ContinuousLinearMap.id ℝ X - Q.comp P) - Q.comp (J - P) := by
    ext z
    simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub]
    abel
  rw [split]
  exact (norm_sub_le _ _).trans (add_le_add inverseDefect difference)

/-- The pointwise derivative comparison extends the center gain to the
entire ball. -/
theorem derivative_gain (Q : Y →L[ℝ] X) (Jc Jx : X →L[ℝ] Y) {mu variation : ℝ}
    (center : ‖ContinuousLinearMap.id ℝ X - Q.comp Jc‖ ≤ mu)
    (changeBound : ‖Q.comp (Jx - Jc)‖ ≤ variation) :
    ‖ContinuousLinearMap.id ℝ X - Q.comp Jx‖ ≤ mu + variation := by
  have parts : ContinuousLinearMap.id ℝ X - Q.comp Jx =
      (ContinuousLinearMap.id ℝ X - Q.comp Jc) - Q.comp (Jx - Jc) := by
    ext z
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [parts]
  exact (norm_sub_le _ _).trans (add_le_add center changeBound)

/-- An operator-norm Hessian bound on the ball and a preconditioner norm
bound suffice for the additive variation operand. -/
theorem variation_of_hessian (Q : Y →L[ℝ] X) (J : X → X →L[ℝ] Y)
    (J' : X → X →L[ℝ] (X →L[ℝ] Y)) (c : X) {r qNorm hessian : ℝ}
    (radius : 0 ≤ r) (preconditioner : ‖Q‖ ≤ qNorm) (hessian_nonnegative : 0 ≤ hessian)
    (derivative : ∀ x ∈ Metric.closedBall c r, HasFDerivAt J (J' x) x)
    (bound : ∀ x ∈ Metric.closedBall c r, ‖J' x‖ ≤ hessian)
    {x : X} (within : x ∈ Metric.closedBall c r) :
    ‖Q.comp (J x - J c)‖ ≤ qNorm * hessian * r := by
  have inCenter : c ∈ Metric.closedBall c r := Metric.mem_closedBall_self radius
  have changeBound := (convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx => (derivative x hx).hasFDerivWithinAt) bound inCenter within
  have distance : ‖x - c‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using within
  calc
    _ ≤ ‖Q‖ * ‖J x - J c‖ := Q.opNorm_comp_le _
    _ ≤ qNorm * (hessian * r) :=
      mul_le_mul preconditioner (changeBound.trans (mul_le_mul_of_nonneg_left distance hessian_nonnegative))
        (norm_nonneg _) ((norm_nonneg _).trans preconditioner)
    _ = qNorm * hessian * r := (mul_assoc _ _ _).symm

/-- Banach's theorem on the closed ball gives existence, uniqueness in
that ball, and a posteriori error from any of its points. -/
theorem newton_enclosure [CompleteSpace X] (F : X → Y) (Q : Y →L[ℝ] X) (J : X → X →L[ℝ] Y)
    (c : X) {r beta : ℝ} {q : ℝ≥0} (radius : 0 ≤ r) (strict : q < 1)
    (injective : Function.Injective Q) (anchor : ‖Q (F c)‖ ≤ beta)
    (invariant : beta ≤ (1 - (q : ℝ)) * r)
    (derivative : ∀ x ∈ Metric.closedBall c r, HasFDerivAt F (J x) x)
    (gain : ∀ x ∈ Metric.closedBall c r, ‖ContinuousLinearMap.id ℝ X - Q.comp (J x)‖ ≤ q) :
    ∃ root ∈ Metric.closedBall c r, F root = 0 ∧ ‖root - c‖ ≤ beta / (1 - (q : ℝ)) ∧
      (∀ y ∈ Metric.closedBall c r, F y = 0 → y = root) ∧
      ∀ y ∈ Metric.closedBall c r, ‖y - root‖ ≤ ‖Q (F y)‖ / (1 - (q : ℝ)) := by
  let T (x : X) := x - Q (F x)
  let S := Metric.closedBall c r
  have cin : c ∈ S := Metric.mem_closedBall_self radius
  have Td (x : X) (hx : x ∈ S) : HasFDerivAt T (ContinuousLinearMap.id ℝ X - Q.comp (J x)) x :=
    (hasFDerivAt_id x).sub (Q.hasFDerivAt.comp x (derivative x hx))
  have lip {x y : X} (hx : x ∈ S) (hy : y ∈ S) : dist (T x) (T y) ≤ (q : ℝ) * dist x y := by
    simp only [dist_eq_norm]
    exact (convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x hx => (Td x hx).hasFDerivWithinAt) gain hy hx
  have into : Set.MapsTo T S S := by
    intro x hx
    change dist (T x) c ≤ r
    have atCenter : dist (T c) c ≤ beta := by
      simpa [T, dist_eq_norm, sub_sub_cancel_left] using anchor
    calc
      _ ≤ dist (T x) (T c) + dist (T c) c := dist_triangle _ _ _
      _ ≤ (q : ℝ) * dist x c + beta := add_le_add (lip hx cin) atCenter
      _ ≤ (q : ℝ) * r + beta := add_le_add (mul_le_mul_of_nonneg_left hx q.coe_nonneg) le_rfl
      _ ≤ r := by linarith only [invariant]
  haveI : CompleteSpace S := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  let step : S → S := fun x => ⟨T x.val, into x.property⟩
  let centerIn : S := ⟨c, cin⟩
  have contract : ContractingWith q step :=
    ⟨strict, LipschitzWith.of_dist_le_mul fun x y => lip x.property y.property⟩
  obtain ⟨x, fixed, _, _⟩ := contract.exists_fixedPoint centerIn (edist_ne_top centerIn (step centerIn))
  have fx : T x.val = x.val := congrArg Subtype.val fixed
  have residual_zero : F x.val = 0 :=
    injective ((sub_eq_self.mp fx).trans Q.map_zero.symm)
  have posterior (y : X) (hy : y ∈ S) : ‖y - x.val‖ ≤ ‖Q (F y)‖ / (1 - (q : ℝ)) := by
    let yIn : S := ⟨y, hy⟩
    have error := contract.dist_le_of_fixedPoint yIn fixed
    change dist y x.val ≤ dist y (T y) / (1 - (q : ℝ)) at error
    simpa [dist_eq_norm, T] using error
  refine ⟨x.val, x.property, residual_zero, ?_, ?_, posterior⟩
  · rw [norm_sub_rev]
    exact (posterior c cin).trans (div_le_div_of_nonneg_right anchor contract.one_sub_K_pos.le)
  · intro y hy fy
    have fix : Function.IsFixedPt step (⟨y, hy⟩ : S) := Subtype.ext (by
      change T y = y
      simp [T, fy])
    exact congrArg Subtype.val (contract.fixedPoint_unique' fix fixed)

end Newton

/-- These words enter the executed decision with outward enclosures
for the center gain, whole-ball variation and relative center defect. -/
structure Admission (r beta centerGain variationGain : ℝ) where
  centerWord : U64
  variationWord : U64
  defectWord : U64
  centerUpper : centerGain ≤ q48 centerWord
  variationUpper : variationGain ≤ q48 variationWord
  defectUpper : beta / r ≤ q48 defectWord
  accepted : NavierMovingWetSource.admit centerWord variationWord defectWord = .ok true

/-- The executed certificate uses the sum of the two decoded Q48 gains. -/
def Admission.gain {r beta mu delta : ℝ} (words : Admission r beta mu delta) : ℝ :=
  q48 words.centerWord + q48 words.variationWord

namespace System

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "X" => WeightedStages (EnergyState V H)
local notation "Z" => EnergyState V H

variable (s : System V H) (σ : StageMetric V H)

/-- The extracted decision and matched analytic bounds give a solution
of both raw moving-stage rows. Uniqueness and posterior estimates are
local to the same closed ball. -/
theorem certified_root [FiniteDimensional ℝ X]
    (center : X) (Q : X →L[ℝ] X) {r beta mu delta : ℝ} (radius : 0 < r)
    (shape : ∀ x ∈ Metric.closedBall center r, ∀ j, s.ShapeAt (heightAt σ j x))
    (centerGap : ‖ContinuousLinearMap.id ℝ X -
      Q.comp (s.jacobian σ center (shape center (Metric.mem_closedBall_self radius.le)))‖ ≤ mu)
    (variation : ∀ x (within : x ∈ Metric.closedBall center r),
      ‖Q.comp (s.jacobian σ x (shape x within) -
        s.jacobian σ center (shape center (Metric.mem_closedBall_self radius.le)))‖ ≤ delta)
    (defect : ‖Q (s.residual σ center)‖ ≤ beta) (words : Admission r beta mu delta) :
    ∃ root ∈ Metric.closedBall center r,
      (∀ j, s.rawRow (rawStages σ root) j = 0) ∧ ‖root - center‖ ≤ beta / (1 - words.gain) ∧
      (∀ y ∈ Metric.closedBall center r, (∀ j, s.rawRow (rawStages σ y) j = 0) → y = root) ∧
      ∀ y ∈ Metric.closedBall center r, ‖y - root‖ ≤ ‖Q (s.residual σ y)‖ / (1 - words.gain) := by
  classical
  obtain ⟨strict, invariant⟩ := NavierMovingWetSource.admit_sound radius
    (le_refl (q48 words.centerWord)) (le_refl (q48 words.variationWord)) words.defectUpper words.accepted
  let J (x : X) : X →L[ℝ] X :=
    if inside : x ∈ Metric.closedBall center r then s.jacobian σ x (shape x inside) else 0
  have inCenter := Metric.mem_closedBall_self (x := center) radius.le
  have derivative (x : X) (inside : x ∈ Metric.closedBall center r) :
      HasFDerivAt (s.residual σ) (J x) x := by
    simpa only [J, dif_pos inside] using s.residual_hasFDerivAt σ x (shape x inside)
  have atCenter : ‖ContinuousLinearMap.id ℝ X - Q.comp (J center)‖ ≤ q48 words.centerWord := by
    simpa only [J, dif_pos inCenter] using centerGap.trans words.centerUpper
  have delta_nonneg := (norm_nonneg _).trans ((variation center inCenter).trans words.variationUpper)
  let q : ℝ≥0 := ⟨words.gain, add_nonneg ((norm_nonneg _).trans atCenter) delta_nonneg⟩
  have qLt : q < 1 := by exact_mod_cast strict
  have injective : Function.Injective Q := inverse_injective (J center) Q
    (atCenter.trans_lt ((le_add_of_nonneg_right delta_nonneg).trans_lt strict))
  have gain (x : X) (within : x ∈ Metric.closedBall center r) :
      ‖ContinuousLinearMap.id ℝ X - Q.comp (J x)‖ ≤ q := by
    apply derivative_gain Q (J center) (J x) atCenter
    simpa only [J, dif_pos inCenter, dif_pos within] using (variation x within).trans words.variationUpper
  obtain ⟨root, inside, zero, bound, unique, posterior⟩ :=
    newton_enclosure (s.residual σ) Q J center radius.le qLt injective defect invariant derivative gain
  refine ⟨root, inside, (s.residual_zero_iff σ root).mp zero, bound, ?_, posterior⟩
  intro y within rows
  exact unique y within ((s.residual_zero_iff σ y).mpr rows)

omit [CompleteSpace V] [CompleteSpace H] in
/-- The stiffly accurate Radau endpoint is the second stage. Its norm
cost is the reciprocal of the fixed second-stage scale. -/
theorem endpoint_error {x y : X} {error : ℝ} (bound : ‖x - y‖ ≤ error) :
    ‖σ.metric.state (rawStages σ x 1) - σ.metric.state (rawStages σ y 1)‖ ≤ error / σ.stageFactor 1 := by
  simp only [rawStages, Metric.state_unscale, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (σ.stageFactor_pos 1))]
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (σ.stageFactor_pos 1).le)
  exact (PiLp.norm_apply_le (x - y) 1).trans bound

end System

end
end Navier.FreeSurfaceResponseCurl.MovingWetStage
