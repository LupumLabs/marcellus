import Max.Hypotheses.Electrostatics.KernelJetsReproduceLayers
import Max.Hypotheses.Electrostatics.KernelSphereEnergyCore
import Max.Hypotheses.Electrostatics.KernelLatitudeAdjoint

/-! # Evaluation by normalized zonal harmonics

The area norm of each zonal harmonic is determined by the ordinary integral
of its square over heights. Comparing this norm with the difference of two
successive reproducing kernels identifies the layer kernel.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Cubic

set_option autoImplicit false
noncomputable section

open Module JetControl SphereEnergy
open scoped RealInnerProductSpace

private theorem dim : finrank ℝ Ambient = 3 := by simp [Ambient]

section
open Polynomial

def moment := Latitude.integralMoment (fun _ => 1) continuousOn_const

theorem moment_pow (k : ℕ) :
    moment (X ^ k) = (1 ^ (k+1) - (-1) ^ (k+1)) / ((k : ℝ)+1) := by
  simp [moment, Latitude.integralMoment, integral_pow]

theorem height_norm (a : UnitNode Ambient) (f : ℝ → ℝ)
    (p : ℝ[X]) (h : ∀ t, p.eval t = f t) :
    Band.pair (fun z => f ⟪a.val,z⟫) (fun z => f ⟪a.val,z⟫) = moment (p*p) / 2 := by
  have eq : moment (p*p) = ∫ t in (-1 : ℝ)..1, (p*p).eval t := by
    simp [moment, Latitude.integralMoment]
  rw [eq, Latitude.Circle.height_integral dim a]
  simp only [Band.pair, eval_mul, h]
  ring

private theorem four_norm (a : UnitNode Ambient) :
    Band.pair (fun z => P₄ ⟪a.val,z⟫) (fun z => P₄ ⟪a.val,z⟫) = 1 / 9 := by
  let p : ℝ[X] := (8 : ℝ)⁻¹ • ((35 : ℝ) • X^4 - (30 : ℝ) • X^2 + (3 : ℝ) • X^0)
  rw [height_norm a P₄ p]
  · simp only [p, add_mul, sub_mul, smul_mul_assoc, mul_add, mul_sub, mul_smul_comm,
      ← pow_add, map_smul, map_add, map_sub, smul_eq_mul, moment_pow]
    norm_num
  · intro t
    simp only [p, eval_smul, eval_add, eval_sub, eval_X_pow, smul_eq_mul, P₄]
    ring

private theorem six_norm (a : UnitNode Ambient) :
    Band.pair (fun z => P₆ ⟪a.val,z⟫) (fun z => P₆ ⟪a.val,z⟫) = 1 / 13 := by
  let p : ℝ[X] := (16 : ℝ)⁻¹ • ((231 : ℝ) • X^6 - (315 : ℝ) • X^4 +
    (105 : ℝ) • X^2 - (5 : ℝ) • X^0)
  rw [height_norm a P₆ p]
  · simp only [p, add_mul, sub_mul, smul_mul_assoc, mul_add, mul_sub, mul_smul_comm,
      ← pow_add, map_smul, map_add, map_sub, smul_eq_mul, moment_pow]
    norm_num
  · intro t
    simp only [p, eval_smul, eval_add, eval_sub, eval_X_pow, smul_eq_mul, P₆]
    ring

end

theorem reproduce_layer (a : UnitNode Ambient) {n : ℕ} {p f : Ambient → ℝ}
    (hp : Band.Layer n p) (pole : p a.val = 1) {c : ℝ}
    (size : c = 2 * (n : ℝ) + 3) (norm : Band.pair p p = 1 / c) (hf : Band.Layer n f) :
    Band.pair p f = f a.val / c := by
  let K := kernel dim (n+1) a - up (Nat.le_succ n) (kernel dim n a)
  have eval {g : Ambient → ℝ} (hg : Band.Layer n g) :
      ⟪K, restrict hg.1⟫ = g a.val := by
    have zero : ⟪up (Nat.le_succ n) (kernel dim n a), restrict hg.1⟫ = 0 := by
      rw [real_inner_comm]
      obtain ⟨_, q, hq, rfl⟩ := kernel dim n a
      exact hg.2 _ hq
    unfold K
    rw [inner_sub_left, reproduce, zero, sub_zero]
    rfl
  have diag : ⟪K, K⟫ = c := by
    have orth : ⟪K, up (Nat.le_succ n) (kernel dim n a)⟫ = 0 := by
      unfold K
      rw [inner_sub_left, reproduce, inner_up, reproduce]
      exact sub_self _
    rw [show ⟪K,K⟫ = ⟪K,kernel dim (n+1) a⟫ -
      ⟪K,up (Nat.le_succ n) (kernel dim n a)⟫ from inner_sub_right _ _ _,
      orth, sub_zero, real_inner_comm, reproduce]
    change (kernel dim (n+1) a).val a - (kernel dim n a).val a = c
    rw [diagonal, diagonal, Nat.cast_succ, size]
    ring
  have ne : c ≠ 0 := by rw [size]; positivity
  have eq : K = c • restrict hp.1 := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left, inner_sub_right, inner_sub_right (c • restrict hp.1) K _, diag,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm K (restrict hp.1), eval hp, pole,
      inner_restrict, norm]
    field_simp
    ring
  have h := eval hf
  rw [eq, real_inner_smul_left, inner_restrict] at h
  exact (eq_div_iff ne).2 ((mul_comm _ _).trans h)

theorem reproduce_four (a : UnitNode Ambient) {f : Ambient → ℝ} (hf : Band.Layer 3 f) :
    Band.pair (fun z => P₄ ⟪a.val,z⟫) f = f a.val / 9 := by
  refine reproduce_layer a (P₄_layer a) ?_ (by norm_num) (four_norm a) hf
  norm_num [P₄, real_inner_self_eq_norm_sq, a.property]

theorem reproduce_six (a : UnitNode Ambient) {f : Ambient → ℝ} (hf : Band.Layer 5 f) :
    Band.pair (fun z => P₆ ⟪a.val,z⟫) f = f a.val / 13 := by
  refine reproduce_layer a (P₆_layer a) ?_ (by norm_num) (six_norm a) hf
  norm_num [P₆, real_inner_self_eq_norm_sq, a.property]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Cubic
