import Max.BackwardEuler.LocalFeedbackBoundary
import Mathlib.Tactic.FieldSimp

/-! Finite-horizon dissipation and residual-relative errors in separate transports. -/

namespace Max.ExteriorTargetTransport

set_option autoImplicit false

open LinearMap (BilinForm)
open LocalFeedbackBoundary (observedFactor)
open WeakBlockTarget (geometric)
open scoped RealInnerProductSpace

section Dissipation

variable {K Z : Type*} [CommRing K] [AddCommGroup Z] [Module K Z]

/-- Pull back the one-step loss along every state in the return trajectory. -/
def horizonLoss (G : BilinForm K Z) (A : Z →ₗ[K] Z) (L : ℕ) : BilinForm K Z :=
  ∑ j ∈ Finset.range L, (G - G.compl₁₂ A A).compl₁₂ (A ^ j) (A ^ j)

theorem horizonLoss_eq (G : BilinForm K Z) (A : Z →ₗ[K] Z) (L : ℕ) :
    horizonLoss G A L = G - G.compl₁₂ (A ^ L) (A ^ L) := by
  apply BilinForm.ext
  intro x y
  simp only [horizonLoss, LinearMap.sum_apply, LinearMap.compl₁₂_apply, LinearMap.sub_apply]
  have telescope := Finset.sum_range_sub (fun j => G ((A ^ j) x) ((A ^ j) y)) L
  simp only [pow_zero, Module.End.one_apply] at telescope
  calc
    _ = ∑ j ∈ Finset.range L,
        (G ((A ^ j) x) ((A ^ j) y) - G ((A ^ (j + 1)) x) ((A ^ (j + 1)) y)) := by
      simp only [pow_succ', Module.End.mul_apply]
    _ = _ := by
      simpa only [← Finset.sum_neg_distrib, neg_sub] using congrArg Neg.neg telescope

/-- An assembled loss witness controls the block energy in the same form. -/
theorem block_energy_bound [LinearOrder K] [IsStrictOrderedRing K]
    {G : BilinForm K Z} (A : Z →ₗ[K] Z) (L : ℕ) {η : K}
    (loss : (horizonLoss G A L - η • G).IsPosSemidef) (z : Z) :
    G ((A ^ L) z) ((A ^ L) z) ≤ (1 - η) * G z z := by
  have nonneg := loss.isNonneg.nonneg z
  simp only [horizonLoss_eq, LinearMap.sub_apply, LinearMap.compl₁₂_apply, LinearMap.smul_apply,
    smul_eq_mul] at nonneg
  rw [sub_mul, one_mul]
  linarith

end Dissipation

theorem block_contraction_of_horizon_loss {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] (A : Z →ₗ[ℝ] Z) (L : ℕ) {η κ : ℝ}
    (κ0 : 0 ≤ κ) (margin : 1 - η ≤ κ ^ 2)
    (loss : (horizonLoss (innerₗ Z) A L - η • innerₗ Z).IsPosSemidef) (z : Z) :
    ‖(A ^ L) z‖ ≤ κ * ‖z‖ := by
  have energy := block_energy_bound A L loss z
  simp only [innerₗ_apply_apply, real_inner_self_eq_norm_sq] at energy
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg κ0 (norm_nonneg _))).mp
  rw [mul_pow]
  exact energy.trans (mul_le_mul_of_nonneg_right margin (sq_nonneg _))

section Geometric

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem geometric_mul_defect (A : Z →ₗ[ℝ] Z) (L : ℕ) :
    geometric A L * (1 - A) = 1 - A ^ L := by
  induction L with
  | zero => simp [geometric]
  | succ L ih =>
    change (1 + A * geometric A L) * (1 - A) = 1 - A ^ (L + 1)
    rw [add_mul, one_mul, mul_assoc, ih, mul_sub, mul_one, pow_succ']
    abel

private theorem geometric_add (A : Z →ₗ[ℝ] Z) (m n : ℕ) :
    geometric A (m + n) = geometric A m + A ^ m * geometric A n := by
  induction m with
  | zero => simp [geometric]
  | succ m ih =>
    rw [Nat.succ_add]
    change 1 + A * geometric A (m + n) = (1 + A * geometric A m) + A ^ (m + 1) * geometric A n
    rw [ih, mul_add, add_assoc, pow_succ', mul_assoc]

private theorem geometric_blocks (A : Z →ₗ[ℝ] Z) (L h : ℕ) :
    geometric (A ^ L) h * geometric A L = geometric A (h * L) := by
  induction h with
  | zero => simp [geometric]
  | succ h ih =>
    rw [Nat.succ_mul, Nat.add_comm (h * L) L, geometric_add A L (h * L)]
    change (1 + A ^ L * geometric (A ^ L) h) * geometric A L = _
    rw [add_mul, one_mul, mul_assoc, ih]

private theorem perturbed_geometric_bound (A : Z →ₗ[ℝ] Z) {κ : ℝ} (κ0 : 0 ≤ κ) (κ1 : κ < 1)
    (contract : ∀ z, ‖A z‖ ≤ κ * ‖z‖) {z r e : Z} (fixed : z = r - e + A z) (h : ℕ) :
    ‖z - geometric A h r‖ ≤ (κ ^ h * ‖r‖ + ‖e‖) / (1 - κ) := by
  have margin := sub_pos.mpr κ1
  induction h with
  | zero =>
    simpa only [geometric, LinearMap.zero_apply, sub_zero, pow_zero, one_mul] using
      (WeakBlockTarget.return_bound κ1 fixed (contract z)).trans
        (div_le_div_of_nonneg_right (norm_sub_le r e) margin.le)
  | succ h ih =>
    have step : z - geometric A (h + 1) r = A (z - geometric A h r) - e := by
      change z - (r + A (geometric A h r)) = _
      calc
        _ = (r - e + A z) - (r + A (geometric A h r)) := congrArg (· - _) fixed
        _ = _ := by rw [map_sub]; abel
    rw [step]
    calc
      _ ≤ ‖A (z - geometric A h r)‖ + ‖e‖ := norm_sub_le _ _
      _ ≤ κ * ‖z - geometric A h r‖ + ‖e‖ := add_le_add (contract _) le_rfl
      _ ≤ κ * ((κ ^ h * ‖r‖ + ‖e‖) / (1 - κ)) + ‖e‖ := by gcongr
      _ = _ := by
        rw [pow_succ']
        field_simp [margin.ne']
        ring

end Geometric

section Transport

variable {X R Z Y : Type*} [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Return blocks attenuate the original forcing. The transport error contributes a
residual-relative floor independent of the number of blocks. -/
theorem approximate_transport_tail (D : X →ₗ[ℝ] R) (T : X →ₗ[ℝ] Y) (A : Z →ₗ[ℝ] Z)
    (Qₓ : X →ₗ[ℝ] Z) (Qᵣ : R →ₗ[ℝ] Z) (Tₒ : Z →ₗ[ℝ] Y) (F : X →ₗ[ℝ] Z) (E : X →ₗ[ℝ] Y)
    (transport : Qᵣ.comp D = (LinearMap.id - A).comp Qₓ + F)
    (target : T = Tₒ.comp Qₓ + E) (L : ℕ+)
    {κ β t f g g_L : ℝ} (κ0 : 0 ≤ κ) (κ1 : κ < 1) (t0 : 0 ≤ t) (g_L0 : 0 ≤ g_L)
    (block : ∀ z, ‖(A ^ (L : ℕ)) z‖ ≤ κ * ‖z‖)
    (forcing : ∀ z, ‖geometric A (L : ℕ) z‖ ≤ g_L * ‖z‖)
    (injection : ∀ r, ‖Qᵣ r‖ ≤ β * ‖r‖) (readout : ∀ z, ‖Tₒ z‖ ≤ t * ‖z‖)
    (transportError : ∀ x, ‖F x‖ ≤ f * ‖D x‖) (targetError : ∀ x, ‖E x‖ ≤ g * ‖D x‖)
    (h : ℕ) (x : X) :
    ‖T x - observedFactor A Tₒ Qᵣ (h * (L : ℕ)) (D x)‖ ≤
      (t * g_L * (β * κ ^ h + f) / (1 - κ) + g) * ‖D x‖ := by
  let z := Qₓ x
  let r := geometric A (L : ℕ) (Qᵣ (D x))
  let e := geometric A (L : ℕ) (F x)
  have transportAt : Qᵣ (D x) = z - A z + F x := LinearMap.congr_fun transport x
  have blockDefect : r = z - (A ^ (L : ℕ)) z + e := by
    dsimp only [r, e]
    rw [transportAt, map_add]
    exact congrArg (· + geometric A (L : ℕ) (F x))
      (LinearMap.congr_fun (geometric_mul_defect A (L : ℕ)) z)
  have fixed : z = r - e + (A ^ (L : ℕ)) z := by rw [blockDefect]; abel
  have factorAt : observedFactor A Tₒ Qᵣ (h * (L : ℕ)) (D x) =
      Tₒ (geometric (A ^ (L : ℕ)) h r) := by
    simp only [observedFactor, LinearMap.comp_apply, ← geometric_blocks A (L : ℕ) h]
    rfl
  have targetAt : T x = Tₒ z + E x := LinearMap.congr_fun target x
  have response := perturbed_geometric_bound (A ^ (L : ℕ)) κ0 κ1 block fixed h
  have rBound : ‖r‖ ≤ (g_L * β) * ‖D x‖ :=
    (forcing _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (injection _) g_L0)
  have eBound : ‖e‖ ≤ (g_L * f) * ‖D x‖ :=
    (forcing _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (transportError _) g_L0)
  rw [factorAt, targetAt, add_sub_right_comm, ← map_sub]
  calc
    _ ≤ ‖Tₒ (z - geometric (A ^ (L : ℕ)) h r)‖ + ‖E x‖ := norm_add_le _ _
    _ ≤ t * ((κ ^ h * ‖r‖ + ‖e‖) / (1 - κ)) + g * ‖D x‖ :=
      add_le_add ((readout _).trans (mul_le_mul_of_nonneg_left response t0)) (targetError x)
    _ ≤ t * ((κ ^ h * ((g_L * β) * ‖D x‖) + (g_L * f) * ‖D x‖) / (1 - κ)) + g * ‖D x‖ := by
      gcongr
    _ = _ := by ring

end Transport

section Supported

variable {X R Z Y : Type*} [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup R] [InnerProductSpace ℝ R] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The computed factor enters the original-metric tail contract with separately checked support. -/
theorem approximate_transport_hasTail (D : X →ₗ[ℝ] R) (T : X →ₗ[ℝ] Y) (P : R →ₗ[ℝ] R)
    (A : Z →ₗ[ℝ] Z) (Qₓ : X →ₗ[ℝ] Z) (Qᵣ : R →ₗ[ℝ] Z) (Tₒ : Z →ₗ[ℝ] Y)
    (F : X →ₗ[ℝ] Z) (E : X →ₗ[ℝ] Y)
    (transport : Qᵣ.comp D = (LinearMap.id - A).comp Qₓ + F)
    (target : T = Tₒ.comp Qₓ + E) (L : ℕ+) (h : ℕ)
    (support : (observedFactor A Tₒ Qᵣ (h * (L : ℕ))).comp P = observedFactor A Tₒ Qᵣ (h * (L : ℕ)))
    {κ β t f g g_L : ℝ} (κ0 : 0 ≤ κ) (κ1 : κ < 1) (β0 : 0 ≤ β) (t0 : 0 ≤ t)
    (f0 : 0 ≤ f) (g0 : 0 ≤ g) (g_L0 : 0 ≤ g_L)
    (block : ∀ z, ‖(A ^ (L : ℕ)) z‖ ≤ κ * ‖z‖)
    (forcing : ∀ z, ‖geometric A (L : ℕ) z‖ ≤ g_L * ‖z‖)
    (injection : ∀ r, ‖Qᵣ r‖ ≤ β * ‖r‖) (readout : ∀ z, ‖Tₒ z‖ ≤ t * ‖z‖)
    (transportError : ∀ x, ‖F x‖ ≤ f * ‖D x‖) (targetError : ∀ x, ‖E x‖ ≤ g * ‖D x‖) :
    LocalResidualTarget.HasTail (innerₗ R) (innerₗ Y) D T P (observedFactor A Tₒ Qᵣ (h * (L : ℕ)))
      ((t * g_L * (β * κ ^ h + f) / (1 - κ) + g) ^ 2) := by
  refine LocalFeedbackBoundary.hasTail_of_norm_bound support ?_
    (approximate_transport_tail D T A Qₓ Qᵣ Tₒ F E transport target L κ0 κ1 t0 g_L0
      block forcing injection readout transportError targetError h)
  have margin := sub_pos.mpr κ1
  positivity

end Supported

end Max.ExteriorTargetTransport

/-- info: 'Max.ExteriorTargetTransport.horizonLoss_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetTransport.horizonLoss_eq

/-- info: 'Max.ExteriorTargetTransport.block_energy_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetTransport.block_energy_bound

/-- info: 'Max.ExteriorTargetTransport.block_contraction_of_horizon_loss' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetTransport.block_contraction_of_horizon_loss

/-- info: 'Max.ExteriorTargetTransport.approximate_transport_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetTransport.approximate_transport_tail

/-- info: 'Max.ExteriorTargetTransport.approximate_transport_hasTail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetTransport.approximate_transport_hasTail
