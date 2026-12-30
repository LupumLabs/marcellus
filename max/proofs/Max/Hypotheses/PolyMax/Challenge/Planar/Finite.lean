import Max.Hypotheses.PolyMax.Challenge.Planar
import Max.Hypotheses.PolyMax.PlanarFinite

/-! # Signed finiteness in any plane containing the sites

Project the direction space isometrically to the complex plane. The
projection preserves displacements between points in the affine plane,
including when that plane misses the origin.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Planar

open Electrostatics EuclideanGeometry AffineSubspace Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {A : AffineSubspace ℝ Space}

/-- All sign choices at these magnitudes together have only finitely many
equilibria in the given plane. No assertion is made off that plane. -/
theorem finite_signs (hp : Function.Injective p) (active : ∃ i, q i ≠ 0)
    (mem : ∀ i, p i ∈ A) (dim : Module.finrank ℝ A.direction = 2) :
    {x ∈ A | ∃ r : Fin n → ℝ, (∀ i, |r i| = |q i|) ∧ Equilibrium p r x}.Finite := by
  let E := A.direction
  let e : E ≃ₗᵢ[ℝ] ℂ := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ ℂ)
    (finCongr (dim.trans Complex.finrank_real_complex.symm))
  let L : Space →L[ℝ] ℂ := e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    E.orthogonalProjectionOnto
  have iso {x y : Space} (hx : x ∈ A) (hy : y ∈ A) : ‖L x - L y‖ = ‖x-y‖ := by
    rw [← map_sub]
    exact (e.norm_map _).trans (E.norm_orthogonalProjectionOnto_apply (vsub_mem_direction hx hy))
  have inj : InjOn L A := by
    intro x hx y hy h
    exact sub_eq_zero.mp (norm_eq_zero.mp ((iso hx hy).symm.trans (by rw [h,sub_self,norm_zero])))
  have sites : Function.Injective (L ∘ p) := fun i j eq => hp (inj (mem i) (mem j) eq)
  refine Finite.of_finite_image ?_ (inj.mono (fun _ hx => hx.1))
  refine (PlanarFinite.finite_signs sites active).subset ?_
  rintro _ ⟨x,⟨hx,r,sign,off,zero⟩,rfl⟩
  refine ⟨fun i eq => off i (inj hx (mem i) eq),r,sign,?_⟩
  have h := congrArg L zero
  rw [field,map_sum,map_zero] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [map_smul,map_sub,weight,dist_eq_norm]
  exact congrArg (fun d : ℝ => (r i / d^3) • (L x - L (p i))) (iso hx (mem i))

theorem finite (hp : Function.Injective p) (active : ∃ i, q i ≠ 0)
    (nc : ¬ Collinear ℝ (range p)) (proper : affineSpan ℝ (range p) ≠ ⊤) :
    (equilibria q p ∩ plane p).Finite := by
  have h := finite_signs (A := affineSpan ℝ (range p)) hp active
    (fun i => mem_affineSpan ℝ (mem_range_self i))
    (by rw [direction_affineSpan]; exact Strength.site_dimension nc proper)
  exact h.subset fun _ hx => ⟨hx.2,q,fun _ => rfl,mem_iff.mp hx.1⟩

theorem isolated_in_plane (hp : Function.Injective p) (active : ∃ i, q i ≠ 0)
    (nc : ¬ Collinear ℝ (range p)) (proper : affineSpan ℝ (range p) ≠ ⊤) (x : Space) :
    ∀ᶠ y in 𝓝 x, Equilibrium p q y → y ∈ affineSpan ℝ (range p) → y = x := by
  have h := ((finite hp active nc proper).sdiff (t := {x})).isClosed.isOpen_compl
  filter_upwards [h.mem_nhds (show x ∈ ((equilibria q p ∩ plane p) \ {x})ᶜ by simp)]
    with y hy hroot hy' using by_contra fun ne => hy ⟨⟨mem_iff.mpr hroot,hy'⟩,ne⟩

end
end Max.Hypotheses.PolyMax.Challenge.Planar
