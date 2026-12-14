import Max.Hypotheses.Electrostatics.KernelLatitude
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial

/-! # A monic height harmonic in each positive degree

On powers of the height the rotation Laplacian is triangular with a single
lower term. Solving the shifted equation from lower degrees up also tracks
the ordinary interval integral of each constructed polynomial.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude

set_option autoImplicit false
noncomputable section

open Polynomial Module
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (dim : finrank ℝ V = 3) (a : UnitNode V)

private def rate (k : ℕ) : ℝ := k * ((k : ℝ) + 1)

private theorem power_mean (k : ℕ) :
    rate (k + 2) * (∫ t in (-1 : ℝ)..1, t^(k+2)) =
    ((k:ℝ)+2)*((k:ℝ)+1) * (∫ t in (-1 : ℝ)..1, t^k) := by
  rw [integral_pow, integral_pow, show k + 2 + 1 = k + 1 + 2 by omega,
    pow_add (-1 : ℝ) (k+1) 2]
  simp only [rate, Nat.cast_add, Nat.cast_ofNat, one_pow, neg_sq, mul_one]
  field_simp

private theorem rate_lt {k n : ℕ} (h : k < n) : rate k < rate n := by
  have lt : (k : ℝ) < n := by exact_mod_cast h
  unfold rate
  nlinarith

private def liftHeight (a : UnitNode V) (p : ℝ[X]) : V → ℝ :=
  fun z => p.eval ⟪a.val, z⟫

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
private theorem height_mem (k : ℕ) : (⇑(innerₗ V a.val)) ^ k ∈ space V k := by
  have lin : ⇑(innerₗ V a.val) ∈ space V 1 := by
    rw [space_one]
    exact ⟨0, innerₗ V a.val, by simp⟩
  simpa only [one_mul] using pow_mem lin k

include dim in
/-- Fix the target eigenvalue at degree `n`. At degree `k+2`, subtracting
a scalar multiple of the degree-`k` solution cancels the lower power.
At `k = n` the right side of the shifted equation vanishes. -/
private theorem shifted_monic (n k : ℕ) (hk : k ≤ n) :
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ p.coeff k = 1 ∧ liftHeight a p ∈ space V k ∧
      (∀ z, ‖z‖ = 1 → Rotation.laplacian dim (liftHeight a p) z + rate n * liftHeight a p z =
        (rate n - rate k) * ⟪a.val, z⟫ ^ k) ∧
      rate n * (∫ t in (-1 : ℝ)..1, p.eval t) =
        (rate n - rate k) * (∫ t in (-1 : ℝ)..1, t ^ k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      have eq : liftHeight a 1 = fun _ => 1 := by funext z; simp [liftHeight]
      refine ⟨1, by simp, by simp, ?_, ?_, ?_⟩
      · rw [eq]; exact const_mem 1
      · intro z _
        simp [eq, Rotation.laplacian_apply, Rotation.constant, rate]
      · simp [rate]
    | 1 =>
      have eq : liftHeight a X = fun z => ⟪a.val, z⟫ := by funext z; simp [liftHeight]
      refine ⟨X, by simp, by simp, ?_, ?_, ?_⟩
      · rw [eq]; exact (one dim a).1
      · intro z hz
        have eig := Rotation.eigen dim (n := 1) (one dim a) z hz
        simp only [eq, Rotation.laplacian_apply, eig, rate, Nat.cast_one, pow_one]
        ring
      · simp
    | k + 2 =>
      obtain ⟨p, deg, _, mem, eig, avg⟩ := ih k (by omega) (by omega)
      let d := ((k:ℝ)+2)*((k:ℝ)+1)
      let c := d / (rate n - rate k)
      have cancel : c * (rate n - rate k) = d :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr (rate_lt (by omega : k < n)).ne')
      have deg' := (natDegree_C_mul_le c p).trans deg
      have eq : liftHeight a (X^(k+2) - C c * p) =
          ⇑(innerₗ V a.val) ^ (k+2) - c • liftHeight a p := by
        funext z
        simp [liftHeight]
      refine ⟨X^(k+2) - C c * p, (natDegree_sub_le _ _).trans (max_le
        (natDegree_X_pow _).le (by omega)), ?_, ?_, ?_, ?_⟩
      · rw [coeff_sub, coeff_X_pow_self, coeff_eq_zero_of_natDegree_lt
          (show (C c * p).natDegree < k + 2 by omega), sub_zero]
      · rw [eq]
        exact Submodule.sub_mem _ (height_mem a _) (Submodule.smul_mem _ _ (mono (by omega) mem))
      · intro z hz
        rw [eq, map_sub, map_smul]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.pow_apply,
          laplacian_pow dim a k z hz, innerₗ_apply_apply]
        have top : rate (k+2) = ((k:ℝ)+2)*((k:ℝ)+3) := by unfold rate; push_cast; ring
        rw [top]
        dsimp only [d] at cancel
        linear_combination -c * eig z hz - ⟪a.val,z⟫^k * cancel
      · simp only [eval_sub, eval_X_pow, eval_mul, eval_C]
        rw [intervalIntegral.integral_sub (f := fun t : ℝ => t^(k+2)) (g := fun t => c * p.eval t)
          ((continuous_id.pow _).intervalIntegrable _ _)
          ((continuous_const.mul p.continuous).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul]
        dsimp only [d] at cancel
        linear_combination -c * avg - (∫ t in (-1 : ℝ)..1, t^k) * cancel + power_mean k

include dim in
/-- A monic zonal harmonic of degree `n+1`, with zero ordinary latitude mean. -/
theorem exists_monic_layer (n : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ n + 1 ∧ p.coeff (n+1) = 1 ∧
      Band.Layer n (fun z => p.eval ⟪a.val, z⟫) ∧
      (∫ t in (-1 : ℝ)..1, p.eval t) = 0 := by
  obtain ⟨p, deg, lead, mem, eig, avg⟩ := shifted_monic dim a (n+1) (n+1) le_rfl
  refine ⟨p, deg, lead, Rotation.layer_of_eigen dim mem ?_, ?_⟩
  · intro z hz
    have h := eig z hz
    rw [sub_self, zero_mul] at h
    have top : rate (n+1) = ((n:ℝ)+1)*((n:ℝ)+2) := by unfold rate; push_cast; ring
    rw [top] at h
    unfold liftHeight at h
    linear_combination h
  · rw [sub_self, zero_mul] at avg
    exact (mul_eq_zero.mp avg).resolve_left (by unfold rate; positivity)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude
