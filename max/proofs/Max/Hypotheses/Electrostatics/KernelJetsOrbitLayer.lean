import Max.Hypotheses.Electrostatics.KernelJetsSymmetry
import Max.Hypotheses.Electrostatics.KernelLayerLinear

/-! # Signed horizontal permutations on every spherical layer -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Cubic Cubic.Orbit

theorem node_height (a : UnitNode Ambient) (k : Bool × Signs) :
    (node a k).val 2 ^ 2 = a.val 2 ^ 2 := by
  change (Orbit.sign k.2.2.2 * a.val 2) ^ 2 = _
  rw [mul_pow, sign_sq, one_mul]

private def signedSwap (k : Bool × Signs) : Ambient ≃ₗᵢ[ℝ] Ambient :=
  let T : Ambient →ₗᵢ[ℝ] Ambient :=
    { toFun := fun x => !₂[Orbit.sign k.2.1 * (if k.1 then x 0 else x 1),
        Orbit.sign k.2.2.1 * (if !k.1 then x 0 else x 1), Orbit.sign k.2.2.2 * x 2]
      map_add' := by
        intro x y
        ext j
        fin_cases j <;> cases k.1 <;> simp [mul_add]
      map_smul' := by
        intro r x
        ext j
        fin_cases j <;> cases k.1 <;> simp [mul_left_comm]
      norm_map' := by
        intro x
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_three]
        cases k.1 <;> simp [mul_pow, sign_sq, add_comm, Matrix.cons_val_two] }
  T.toLinearIsometryEquiv rfl

theorem precompose_mem (T : Ambient ≃ₗᵢ[ℝ] Ambient) {n : ℕ} {f : Ambient → ℝ}
    (hf : f ∈ space Ambient n) : (f ∘ T) ∈ space Ambient n := by
  refine Submodule.pow_induction_on_left' (affine Ambient)
    (C := fun k g _ => (g ∘ T) ∈ space Ambient k) ?_ ?_ ?_ hf
  · exact fun r => const_mem r
  · exact fun _ _ _ _ _ ha hb => (space Ambient _).add_mem ha hb
  · intro a ha _ _ _ hb
    rw [Nat.succ_eq_add_one, add_comm]
    refine mul_mem (f := a ∘ T) ?_ hb
    obtain ⟨c, l, h⟩ := mem_affine.mp ha
    rw [space_one]
    exact ⟨c, l.comp T.toLinearEquiv.toLinearMap, fun x => h (T x)⟩

private theorem precompose_layer (T : Ambient ≃ₗᵢ[ℝ] Ambient) {i : ℕ} {g : Ambient → ℝ}
    (hg : Band.Layer i g) : Band.Layer i (g ∘ T) := by
  refine ⟨precompose_mem T hg.1, fun h hh => ?_⟩
  have eq := area_invariant T.symm ((g ∘ T) * h)
    (continuous_of_mem (mul_mem (precompose_mem T hg.1) hh))
  simp only [Pi.mul_apply, Function.comp_apply, T.apply_symm_apply] at eq
  exact eq.trans (hg.2 _ (precompose_mem T.symm hh))

/-- Summing over the sixteen signed swaps preserves a layer in every degree. -/
theorem orbit_layer {i : ℕ} {g : Ambient → ℝ} (hg : Band.Layer i g) :
    ∃ f : Ambient → ℝ, Band.Layer i f ∧ ∀ a : UnitNode Ambient,
      f a.val = ∑ k, g (node a k).val := by
  refine ⟨∑ k, g ∘ signedSwap k, ?_, fun a => ?_⟩
  · induction (Finset.univ : Finset (Bool × Signs)) using Finset.induction_on with
    | empty => simpa using hg.smul 0
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk]
      exact (precompose_layer _ hg).add ih
  · rw [Finset.sum_apply]
    rfl

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
