import Max.Contact.LocalResidualTarget
import Max.Contact.WeakBlockTarget
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Original-residual bounds for an invariant observed channel or a composed boundary return. -/

namespace Max.LocalFeedbackBoundary

set_option autoImplicit false

section Observed

variable {X R Z Y : Type*} [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The finite observed solve consumes the original residual through its registered transport. -/
def observedFactor (A : Z →ₗ[ℝ] Z) (Tₒ : Z →ₗ[ℝ] Y) (Qᵣ : R →ₗ[ℝ] Z) (k : ℕ) :
    R →ₗ[ℝ] Y :=
  Tₒ.comp ((WeakBlockTarget.geometric A k).comp Qᵣ)

/-- The observed return margin controls the tail even when the full defect loses rank. -/
theorem observed_tail (D : X →ₗ[ℝ] R) (T : X →ₗ[ℝ] Y) (A : Z →ₗ[ℝ] Z)
    (Qₓ : X →ₗ[ℝ] Z) (Qᵣ : R →ₗ[ℝ] Z) (Tₒ : Z →ₗ[ℝ] Y)
    (intertwine : Qᵣ.comp D = (LinearMap.id - A).comp Qₓ) (target : T = Tₒ.comp Qₓ)
    {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (ha0 : 0 ≤ a)
    (contract : ∀ z, ‖A z‖ ≤ q * ‖z‖) (injection : ∀ r, ‖Qᵣ r‖ ≤ b * ‖r‖)
    (output : ∀ z, ‖Tₒ z‖ ≤ a * ‖z‖) (k : ℕ) (x : X) :
    ‖T x - observedFactor A Tₒ Qᵣ k (D x)‖ ≤ (a * b * q ^ k / (1 - q)) * ‖D x‖ := by
  have eq : Qᵣ (D x) = Qₓ x - A (Qₓ x) := LinearMap.congr_fun intertwine x
  have fixed : Qₓ x = Qᵣ (D x) + A (Qₓ x) := by rw [eq, sub_add_cancel]
  have state := WeakBlockTarget.return_bound hq1 fixed (contract (Qₓ x))
  have stateBound : ‖Qₓ x‖ ≤ (b * ‖D x‖) / (1 - q) :=
    state.trans (div_le_div_of_nonneg_right (injection (D x)) (sub_nonneg.mpr hq1.le))
  rw [target, LinearMap.comp_apply, observedFactor, LinearMap.comp_apply, LinearMap.comp_apply, ← map_sub]
  calc
    _ ≤ a * ‖Qₓ x - WeakBlockTarget.geometric A k (Qᵣ (D x))‖ := output _
    _ ≤ a * (q ^ k * ‖Qₓ x‖) :=
      mul_le_mul_of_nonneg_left (WeakBlockTarget.geometric_error A hq0 contract fixed k) ha0
    _ ≤ a * (q ^ k * ((b * ‖D x‖) / (1 - q))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left stateBound (pow_nonneg hq0 k)) ha0
    _ = _ := by ring

end Observed

section Boundary

variable {X R H Z Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup H] [Module ℝ H]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Compress only invariant, target-invisible trace directions. The injection is the
composition from original residual coordinates into the compressed trace metric. -/
theorem quotient_return_tail (D : X →ₗ[ℝ] R) (T : X →ₗ[ℝ] Y) (W : R →ₗ[ℝ] Y)
    (trace : X →ₗ[ℝ] H) (transmit : H →ₗ[ℝ] Y) (back : H →ₗ[ℝ] H) (inject : R →ₗ[ℝ] H)
    (Q : H →ₗ[ℝ] Z) (J : Z →ₗ[ℝ] Y) (K : Z →ₗ[ℝ] Z)
    (remainder : T - W.comp D = transmit.comp trace)
    (response : (LinearMap.id - back).comp trace = inject.comp D)
    (invariance : Q.comp back = K.comp Q) (invisible : transmit = J.comp Q)
    {κ a b ε : ℝ} (strict : κ < 1) (ha : 0 ≤ a)
    (contraction : ∀ z, ‖K z‖ ≤ κ * ‖z‖) (injection : ∀ r, ‖Q (inject r)‖ ≤ b * ‖r‖)
    (transmission : ∀ z, ‖J z‖ ≤ a * ‖z‖) (budget : a * b ≤ ε * (1 - κ)) (x : X) :
    ‖T x - W (D x)‖ ≤ ε * ‖D x‖ := by
  have tail (y : X) : T y - W (D y) = J (Q (trace y)) := by
    have eq := LinearMap.congr_fun remainder y
    simpa only [LinearMap.comp_apply, LinearMap.sub_apply, invisible] using eq
  have returns (y : X) : Q (trace y) = K (Q (trace y)) + Q (inject (D y)) := by
    have eq : trace y - back (trace y) = inject (D y) := LinearMap.congr_fun response y
    have commute : Q (back (trace y)) = K (Q (trace y)) := LinearMap.congr_fun invariance (trace y)
    have projected := congrArg Q eq
    rw [map_sub, commute] at projected
    exact (sub_eq_iff_eq_add.mp projected).trans (add_comm _ _)
  have gain := WeakBlockTarget.boundary_return_tail D norm T W (fun y => Q (trace y)) J K
    (fun r => Q (inject r)) tail returns strict contraction injection ha transmission x
  exact gain.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ (sub_pos.mpr strict)).mpr budget)
    (norm_nonneg _))

/-- Producers can choose a layer count by a real-valued estimate. Replay needs only this
product inequality at the submitted integer layer count. -/
theorem overlap_budget {a A b q κ ε : ℝ} {layers : ℕ} (attenuation : a ≤ A * q ^ layers)
    (injection_nonneg : 0 ≤ b) (check : A * b * q ^ layers ≤ ε * (1 - κ)) :
    a * b ≤ ε * (1 - κ) := by
  calc
    a * b ≤ (A * q ^ layers) * b := mul_le_mul_of_nonneg_right attenuation injection_nonneg
    _ = A * b * q ^ layers := by ring
    _ ≤ _ := check

end Boundary

section FiniteStep

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem finite_return (A : Z →ₗ[ℝ] Z) {z r : Z} (fixed : z = r + A z) (k : ℕ) :
    z = WeakBlockTarget.geometric A k r + ((A : Z → Z)^[k]) z := by
  induction k with
  | zero => simp [WeakBlockTarget.geometric]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change z = (r + A (WeakBlockTarget.geometric A k r)) + A (((A : Z → Z)^[k]) z)
    calc
      z = r + A z := fixed
      _ = r + A (WeakBlockTarget.geometric A k r + ((A : Z → Z)^[k]) z) := congrArg (fun u => r + A u) ih
      _ = _ := by rw [map_add, add_assoc]

private theorem geometric_nonexpansive (A : Z →ₗ[ℝ] Z) (step : ∀ z, ‖A z‖ ≤ ‖z‖)
    (k : ℕ) (r : Z) : ‖WeakBlockTarget.geometric A k r‖ ≤ (k : ℝ) * ‖r‖ := by
  induction k with
  | zero => simp [WeakBlockTarget.geometric]
  | succ k ih =>
    change ‖r + A (WeakBlockTarget.geometric A k r)‖ ≤ _
    calc
      _ ≤ ‖r‖ + ‖A (WeakBlockTarget.geometric A k r)‖ := norm_add_le _ _
      _ ≤ ‖r‖ + (k : ℝ) * ‖r‖ := add_le_add le_rfl ((step _).trans ih)
      _ = _ := by rw [Nat.cast_succ]; ring

/-- If dissipation appears only after a checked block of steps, charge the forcing once
per step in that block and use the induced contraction of the whole block. -/
theorem finite_step_return_bound (A : Z →ₗ[ℝ] Z) {z r : Z} (fixed : z = r + A z)
    (step : ∀ y, ‖A y‖ ≤ ‖y‖) (k : ℕ) {κ : ℝ} (strict : κ < 1)
    (block : ∀ y, ‖((A : Z → Z)^[k]) y‖ ≤ κ * ‖y‖) :
    ‖z‖ ≤ (k : ℝ) / (1 - κ) * ‖r‖ := by
  have loop := WeakBlockTarget.return_bound strict (finite_return A fixed k) (block z)
  calc
    _ ≤ ((k : ℝ) * ‖r‖) / (1 - κ) :=
      loop.trans (div_le_div_of_nonneg_right (geometric_nonexpansive A step k r) (sub_nonneg.mpr strict.le))
    _ = _ := by ring

end FiniteStep

section RegisteredTail

open scoped RealInnerProductSpace

private theorem inner_metric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    PassiveFeedback.IsMetric (innerₗ E) := by
  refine ⟨⟨fun x y => real_inner_comm _ _⟩, fun x nonzero => ?_⟩
  simpa only [innerₗ_apply_apply, real_inner_self_eq_norm_sq] using
    sq_pos_of_pos (norm_pos_iff.mpr nonzero)

/-- Reuse the supported-tail and load-correction contract when the declared metrics are
the inner products inducing the measured norms. -/
theorem hasTail_of_norm_bound {X R Y : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {D : X →ₗ[ℝ] R} {T : X →ₗ[ℝ] Y} {P : R →ₗ[ℝ] R} {W : R →ₗ[ℝ] Y}
    (support : W.comp P = W) {ε : ℝ} (nonnegative : 0 ≤ ε)
    (bound : ∀ x, ‖T x - W (D x)‖ ≤ ε * ‖D x‖) :
    LocalResidualTarget.HasTail (innerₗ R) (innerₗ Y) D T P W (ε ^ 2) := by
  refine ⟨inner_metric, inner_metric, support, sq_nonneg _, fun x => ?_⟩
  simpa only [innerₗ_apply_apply, real_inner_self_eq_norm_sq, LocalResidualTarget.remainder_apply,
    mul_pow] using (sq_le_sq₀ (norm_nonneg _) (mul_nonneg nonnegative (norm_nonneg _))).mpr (bound x)

end RegisteredTail

end Max.LocalFeedbackBoundary

/-- info: 'Max.LocalFeedbackBoundary.observed_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LocalFeedbackBoundary.observed_tail

/-- info: 'Max.LocalFeedbackBoundary.quotient_return_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LocalFeedbackBoundary.quotient_return_tail

/-- info: 'Max.LocalFeedbackBoundary.finite_step_return_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LocalFeedbackBoundary.finite_step_return_bound

/-- info: 'Max.LocalFeedbackBoundary.hasTail_of_norm_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LocalFeedbackBoundary.hasTail_of_norm_bound
