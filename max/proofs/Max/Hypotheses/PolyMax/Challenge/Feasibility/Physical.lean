import Max.Hypotheses.PolyMax.Challenge.Quartic.Real

/-! # Regularity by three right inverse columns

With positive reciprocal distances the radial variations are forced.
The remaining rows exactly assert that each coordinate vector belongs to
the range of the physical derivative.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Feasibility

open Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {q : Fin n → ℝ} {a : Fin n → Space} {x : Space}
    {u s : Fin n → ℝ} {v : Fin 3 → Space} {w : Fin 3 → Fin n → ℝ}

/-- One point and all its local witnesses. The square equations for s
enforce a weak sign, sufficient since the radial rows exclude zero. -/
def Local (q : Fin n → ℝ) (a : Fin n → Space) (x : Space)
    (u s : Fin n → ℝ) (v : Fin 3 → Space) (w : Fin 3 → Fin n → ℝ) : Prop :=
  (∀ j, u j ^ 2 * ‖x - a j‖ ^ 2 = 1) ∧
  (∀ j, u j = s j ^ 2) ∧
  Quartic.force q a x u = 0 ∧
  ∀ c : Fin 3,
    (∀ j, u j * ‖x - a j‖ ^ 2 * w c j + u j ^ 2 * ⟪x - a j, v c⟫ = 0) ∧
    Quartic.variation q a x u (v c) (w c) = EuclideanSpace.single c 1

private theorem onto (L : Space →L[ℝ] Space)
    (col : ∀ c, L (v c) = EuclideanSpace.single c 1) : Function.Surjective L := by
  intro y
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  refine ⟨∑ c, (e.repr y) c • v c, ?_⟩
  rw [map_sum]
  simpa only [map_smul,col,e,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    using e.sum_repr y

theorem Local.regular (h : Local q a x u s v w) : x ∈ nondegenerateEquilibria q a := by
  obtain ⟨rad,sq,force,cols⟩ := h
  have pos (j) : 0 < u j := by
    have nn : 0 ≤ u j := (sq j).symm ▸ sq_nonneg (s j)
    exact nn.lt_of_ne fun zero => by simpa [← zero] using rad j
  obtain ⟨off,rfl⟩ := Quartic.radial_iff.mp fun j => ⟨pos j,rad j⟩
  have surj : Function.Surjective (jacobian a q x) := by
    apply onto _ (v := v)
    intro c
    obtain ⟨first,last⟩ := cols c
    rwa [(Quartic.tangent_iff off _ _).mp first,Quartic.variation_eq] at last
  rw [mem_nondegenerate_iff]
  refine ⟨⟨off,by rwa [Quartic.force_eq] at force⟩,?_⟩
  rw [fderiv_field off]
  exact ⟨(LinearMap.injective_iff_surjective (f := (jacobian a q x).toLinearMap)).mpr surj,surj⟩

theorem local_iff :
    (∃ u s v w, Local q a x u s v w) ↔ x ∈ nondegenerateEquilibria q a := by
  constructor
  · rintro ⟨u,s,v,w,h⟩
    exact h.regular
  intro h
  obtain ⟨⟨off,force⟩,reg⟩ := mem_nondegenerate_iff.mp h
  rw [fderiv_field off] at reg
  choose v col using fun c : Fin 3 => reg.2 (EuclideanSpace.single c 1)
  have rad := Quartic.radial_iff.mpr
    (show (∀ j, x ≠ a j) ∧ Quartic.reciprocal a x = Quartic.reciprocal a x from ⟨off,rfl⟩)
  refine ⟨Quartic.reciprocal a x,fun j => Real.sqrt (Quartic.reciprocal a x j),v,
    fun c => Quartic.tangent a x (v c),fun j => (rad j).2,
    fun j => (Real.sq_sqrt (rad j).1.le).symm,by rwa [Quartic.force_eq],fun c => ?_⟩
  exact ⟨(Quartic.tangent_iff off _ _).mpr rfl,(Quartic.variation_eq _ _ _ _).trans (col c)⟩

end
end Max.Hypotheses.PolyMax.Challenge.Feasibility
