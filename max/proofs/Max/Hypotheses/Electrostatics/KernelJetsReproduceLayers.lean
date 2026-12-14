import Max.Hypotheses.Electrostatics.KernelJetsCubicLayers
import Max.Hypotheses.Electrostatics.KernelLayerLinear

/-! # Normalized zonal harmonics of degrees four and six -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Cubic

set_option autoImplicit false
noncomputable section

open Module JetControl Rotation
open scoped RealInnerProductSpace

private theorem dim : finrank ℝ Ambient = 3 := by simp [Ambient]

private theorem layer_div {n : ℕ} {f : Ambient → ℝ} (hf : Band.Layer n f) (c : ℝ) :
    Band.Layer n (fun z => f z / c) := by
  have eq : (fun z => f z / c) = c⁻¹ • f := by
    funext z
    rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [eq]
  exact hf.smul _

theorem P₄_layer (a : UnitNode Ambient) :
    Band.Layer 3 (fun z => P₄ ⟪a.val,z⟫) :=
  layer_div (Latitude.four dim a) 8

theorem P₆_layer (a : UnitNode Ambient) :
    Band.Layer 5 (fun z => P₆ ⟪a.val,z⟫) := by
  unfold P₆
  apply layer_div
  let l := innerₗ Ambient a.val
  change Band.Layer 5 ((231 : ℝ) • (⇑l ^ 6) - (315 : ℝ) • (⇑l ^ 4) +
    (105 : ℝ) • (⇑l ^ 2) - fun _ => (5 : ℝ))
  have power (k : ℕ) (hk : k ≤ 6) (d : ℝ) : d • (⇑l ^ k) ∈ space Ambient 6 :=
    Submodule.smul_mem _ _ (mono (by simpa using hk) (pow_mem (Latitude.one dim a).1 k))
  refine layer_of_eigen dim (Submodule.sub_mem _ (Submodule.add_mem _
    (Submodule.sub_mem _ (power 6 le_rfl _) (power 4 (by decide) _))
    (power 2 (by decide) _)) (const_mem _)) fun z hz => ?_
  have const : laplacian dim (fun _ => 5) z = 0 := by
    simp [laplacian_apply, Rotation.constant]
  simp only [map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    Pi.pow_apply, smul_eq_mul, const, l]
  rw [Latitude.laplacian_pow dim a 4 z hz, Latitude.laplacian_pow dim a 2 z hz,
    Latitude.laplacian_pow dim a 0 z hz]
  norm_num
  ring

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Cubic
