import Max.BackwardEuler.BoundaryReturnRegressions
import Max.Whitney.ExteriorTargetTransport

/-! Exact controls for finite-horizon loss and the residual-relative transport floor. -/

namespace Max.ExteriorTargetTransportRegressions

set_option autoImplicit false

open ExteriorTargetTransport (horizonLoss horizonLoss_eq block_energy_bound)
open LocalFeedbackBoundary (observedFactor)
open WeakBlockTarget (geometric)
open scoped RealInnerProductSpace

private theorem scalar_pow (q : ℝ) (L : ℕ) (x : ℝ) :
    ((q • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ^ L) x = q ^ L * x := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    change q * (q ^ L * x) = q ^ (L + 1) * x
    rw [pow_succ', mul_assoc]

private theorem scalar_geometric {q : ℝ} (q1 : q < 1) (k : ℕ) (x : ℝ) :
    geometric (q • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) k x = (1 - q ^ k) / (1 - q) * x := by
  have margin := sub_pos.mpr q1
  induction k with
  | zero => simp [geometric]
  | succ k ih =>
    change x + q * geometric (q • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) k x = _
    rw [ih, pow_succ']
    field_simp [margin.ne']
    ring

/-- Opposite signs of the two identity errors attain the full block budget. With a zero
return, every positive horizon attains the floor (f + g) on a unit residual. -/
theorem scalar_approximate_transport_attains {q f g : ℝ}
    (q0 : 0 ≤ q) (q1 : q < 1) (fpos : 0 < f) (g0 : 0 ≤ g) (L : ℕ+) (h : ℕ) :
    let D : ℝ →ₗ[ℝ] ℝ := LinearMap.id
    let A := q • D
    let Qₓ := ((1 + f) / (1 - q)) • D
    let F := (-f) • D
    let E := g • D
    let T := Qₓ + E
    let κ := q ^ (L : ℕ)
    let g_L := (1 - κ) / (1 - q)
    let ε := g_L * (κ ^ h + f) / (1 - κ) + g
    let W := observedFactor A D D (h * (L : ℕ))
    D.comp D = (LinearMap.id - A).comp Qₓ + F ∧
      (∀ x, ‖F x‖ = f * ‖D x‖) ∧ (∀ x, ‖E x‖ = g * ‖D x‖) ∧
      LocalResidualTarget.HasTail (innerₗ ℝ) (innerₗ ℝ) D T D W (ε ^ 2) ∧
      ∀ x, ‖T x - W (D x)‖ = ε * ‖D x‖ := by
  intro D A Qₓ F E T κ g_L ε W
  have margin := sub_pos.mpr q1
  have κ0 : 0 ≤ κ := pow_nonneg q0 _
  have κ1 : κ < 1 := pow_lt_one₀ q0 q1 L.pos.ne'
  have g_L0 : 0 ≤ g_L := div_nonneg (sub_nonneg.mpr κ1.le) margin.le
  have transport : D.comp D = (LinearMap.id - A).comp Qₓ + F := by
    apply LinearMap.ext
    intro x
    change x = ((1 + f) / (1 - q) * x) - q * ((1 + f) / (1 - q) * x) + (-f) * x
    field_simp [margin.ne']
    ring
  have target : T = D.comp Qₓ + E := rfl
  have transportError (x : ℝ) : ‖F x‖ = f * ‖D x‖ := by
    change ‖(-f) * x‖ = f * ‖x‖
    simp [Real.norm_eq_abs, abs_of_nonneg fpos.le]
  have targetError (x : ℝ) : ‖E x‖ = g * ‖D x‖ := by
    change ‖g * x‖ = g * ‖x‖
    simp [Real.norm_eq_abs, abs_of_nonneg g0]
  have block (z : ℝ) : ‖(A ^ (L : ℕ)) z‖ ≤ κ * ‖z‖ := by
    rw [show (A ^ (L : ℕ)) z = κ * z from scalar_pow q (L : ℕ) z]
    simp [Real.norm_eq_abs, abs_of_nonneg κ0]
  have forcing (z : ℝ) : ‖geometric A (L : ℕ) z‖ ≤ g_L * ‖z‖ := by
    rw [show geometric A (L : ℕ) z = g_L * z from scalar_geometric q1 (L : ℕ) z]
    simp [Real.norm_eq_abs, abs_of_nonneg g_L0]
  have unitGain (z : ℝ) : ‖D z‖ ≤ 1 * ‖z‖ := by simp [D]
  have support : W.comp D = W := LinearMap.comp_id W
  have accepted := ExteriorTargetTransport.approximate_transport_hasTail D T D A Qₓ D D F E
    transport target L h support κ0 κ1 zero_le_one zero_le_one fpos.le g0 g_L0
    block forcing unitGain unitGain (fun x => (transportError x).le) (fun x => (targetError x).le)
  have ε_eq : ε = (q ^ (h * (L : ℕ)) + f) / (1 - q) + g := by
    have blockPower : κ ^ h = q ^ (h * (L : ℕ)) := by
      change (q ^ (L : ℕ)) ^ h = _
      rw [← pow_mul, Nat.mul_comm (L : ℕ) h]
    change (1 - κ) / (1 - q) * (κ ^ h + f) / (1 - κ) + g = _
    rw [← blockPower]
    field_simp [margin.ne', (sub_pos.mpr κ1).ne']
  refine ⟨transport, transportError, targetError, ?_, fun x => ?_⟩
  · simpa only [one_mul, ε] using accepted
  · have error : T x - W (D x) = ε * x := by
      rw [ε_eq]
      change (1 + f) / (1 - q) * x + g * x -
        geometric (q • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (h * (L : ℕ)) x = _
      rw [scalar_geometric q1]
      ring
    have ε0 : 0 ≤ ε := add_nonneg
      (div_nonneg (mul_nonneg g_L0 (add_nonneg (pow_nonneg κ0 _) fpos.le)) (sub_nonneg.mpr κ1.le))
      g0
    rw [error]
    change ‖ε * x‖ = ε * ‖x‖
    simp [Real.norm_eq_abs, abs_of_nonneg ε0]

theorem scalar_approximate_transport_floor {f g : ℝ} (fpos : 0 < f) (g0 : 0 ≤ g) (h : ℕ+) :
    let D : ℝ →ₗ[ℝ] ℝ := LinearMap.id
    let T := (1 + f) • D + g • D
    let W := observedFactor 0 D D (h : ℕ)
    ‖T 1 - W (D 1)‖ = f + g := by
  have exactFloor := (scalar_approximate_transport_attains (q := 0) le_rfl (by norm_num)
    fpos g0 (1 : ℕ+) (h : ℕ)).2.2.2.2 1
  have length : ((1 : ℕ+) : ℕ) = 1 := rfl
  simpa only [length, pow_one, zero_pow h.pos.ne', Nat.mul_one, sub_zero, div_one, one_mul, zero_add,
    zero_smul, LinearMap.id_apply, norm_one, mul_one] using exactFloor

open BoundaryReturnRegressions (Plane planeForm nonnormalReturn nonnormal_exact_gains)

/-- The nilpotent return loses the entire metric over two steps, while the first step
preserves the energy of the second coordinate. -/
theorem nonnormal_two_step_loss :
    horizonLoss planeForm nonnormalReturn 2 = planeForm ∧
      ∀ η : ℚ, 0 < η → ¬ (horizonLoss planeForm nonnormalReturn 1 - η • planeForm).IsPosSemidef := by
  have square : nonnormalReturn ^ (2 : ℕ) = 0 := by
    rw [pow_two]
    exact nonnormal_exact_gains.1
  constructor
  · rw [horizonLoss_eq, square]
    apply LinearMap.BilinForm.ext
    intro x y
    simp [LinearMap.compl₁₂_apply]
  · intro η positive loss
    have bound := block_energy_bound nonnormalReturn 1 loss ((0, 1) : Plane)
    rw [pow_one] at bound
    change (1 : ℚ) * 1 + 0 * 0 ≤ (1 - η) * (0 * 0 + 1 * 1) at bound
    linarith

end Max.ExteriorTargetTransportRegressions

/-- info: 'Max.ExteriorTargetTransportRegressions.scalar_approximate_transport_attains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetTransportRegressions.scalar_approximate_transport_attains

/-- info: 'Max.ExteriorTargetTransportRegressions.scalar_approximate_transport_floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetTransportRegressions.scalar_approximate_transport_floor

/-- info: 'Max.ExteriorTargetTransportRegressions.nonnormal_two_step_loss' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetTransportRegressions.nonnormal_two_step_loss
