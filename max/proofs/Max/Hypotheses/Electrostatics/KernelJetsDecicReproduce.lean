import Max.Hypotheses.Electrostatics.KernelJetsReproduce

/-! # Evaluation on the degree-ten layer -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open Module JetControl Cubic
open scoped RealInnerProductSpace

/-- Legendre polynomial of degree ten in the squared height. -/
def P₁₀ (t : ℝ) : ℝ :=
  (46189*t^5 - 109395*t^4 + 90090*t^3 - 30030*t^2 + 3465*t - 63)/256

open Rotation in
theorem P₁₀_layer (a : UnitNode Ambient) :
    Band.Layer 9 (fun u => P₁₀ (⟪a.val,u⟫ ^ 2)) := by
  have dim : finrank ℝ Ambient = 3 := by simp [Ambient]
  let l := innerₗ Ambient a.val
  let q := (46189 : ℝ) • (⇑l ^ 10) - (109395 : ℝ) • (⇑l ^ 8) + (90090 : ℝ) • (⇑l ^ 6) -
    (30030 : ℝ) • (⇑l ^ 4) + (3465 : ℝ) • (⇑l ^ 2) - fun _ => (63 : ℝ)
  have eq : (fun u => P₁₀ (⟪a.val,u⟫ ^ 2)) = (1/256 : ℝ) • q := by
    funext u
    simp only [P₁₀, q, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.pow_apply,
      l, innerₗ_apply_apply]
    ring
  rw [eq]
  have power (k : ℕ) (hk : k ≤ 10) (d : ℝ) : d • (⇑l ^ k) ∈ space Ambient 10 :=
    Submodule.smul_mem _ _ (mono (by simpa using hk) (pow_mem (Latitude.one dim a).1 k))
  have hq : q ∈ space Ambient 10 :=
    Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.sub_mem _ (power 10 le_rfl _) (power 8 (by decide) _))
      (power 6 (by decide) _)) (power 4 (by decide) _)) (power 2 (by decide) _)) (const_mem _)
  refine Band.Layer.smul (layer_of_eigen dim hq ?_) _
  intro u hu
  have const : laplacian dim (fun _ => 63) u = 0 := by
    simp [laplacian_apply, Rotation.constant]
  simp only [q, map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    Pi.pow_apply, smul_eq_mul, const, l]
  rw [Latitude.laplacian_pow dim a 8 u hu, Latitude.laplacian_pow dim a 6 u hu,
    Latitude.laplacian_pow dim a 4 u hu, Latitude.laplacian_pow dim a 2 u hu,
    Latitude.laplacian_pow dim a 0 u hu]
  norm_num
  ring

open Polynomial in
private theorem ten_norm (a : UnitNode Ambient) :
    Band.pair (fun z => P₁₀ (⟪a.val,z⟫ ^ 2)) (fun z => P₁₀ (⟪a.val,z⟫ ^ 2)) = 1 / 21 := by
  let p : ℝ[X] := (256 : ℝ)⁻¹ • ((46189 : ℝ) • X^10 - (109395 : ℝ) • X^8 +
    (90090 : ℝ) • X^6 - (30030 : ℝ) • X^4 + (3465 : ℝ) • X^2 - (63 : ℝ) • X^0)
  rw [height_norm a (fun t => P₁₀ (t^2)) p]
  · simp only [p, add_mul, sub_mul, smul_mul_assoc, mul_add, mul_sub, mul_smul_comm,
      ← pow_add, map_smul, map_add, map_sub, smul_eq_mul, moment_pow]
    norm_num
  · intro t
    simp only [p, eval_smul, eval_add, eval_sub, eval_X_pow, smul_eq_mul, P₁₀]
    ring

theorem reproduce_ten (a : UnitNode Ambient) {f : Ambient → ℝ} (hf : Band.Layer 9 f) :
    Band.pair (fun z => P₁₀ (⟪a.val,z⟫ ^ 2)) f = f a.val / 21 := by
  refine reproduce_layer a (P₁₀_layer a) ?_ (by norm_num) (ten_norm a) hf
  norm_num [P₁₀, real_inner_self_eq_norm_sq, a.property]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
