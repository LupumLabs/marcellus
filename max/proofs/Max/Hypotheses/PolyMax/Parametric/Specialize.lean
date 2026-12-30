import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Algebra.Rat

/-! # Specializing independent real parameters in finite characteristic

Evaluate integer polynomials at the desired residues. Extend the
resulting prime to the maximal ideal of a valuation ring so that
intermediate real algebraic quantities can be reduced at the same place.
-/

namespace Max.Hypotheses.PolyMax.Parametric

open IsLocalRing MvPolynomial

set_option autoImplicit false
noncomputable section

private abbrev Target (V : ValuationSubring ℝ) := AlgebraicClosure (ResidueField V)

private def reduce (V : ValuationSubring ℝ) : V →+* Target V :=
  (algebraMap (ResidueField V) (Target V)).comp (residue V)

private theorem inv_mem {V : ValuationSubring ℝ} (z : V) (nz : reduce V z ≠ 0) :
    (z : ℝ)⁻¹ ∈ V := by
  have unit : IsUnit z := notMem_maximalIdeal.mp fun mem => nz (by
    rw [reduce,RingHom.comp_apply,(residue_eq_zero_iff _).mpr mem,map_zero])
  obtain ⟨w,eq⟩ := isUnit_iff_exists_inv.mp unit
  have h : (z : ℝ) * (w : ℝ) = 1 := congrArg Subtype.val eq
  rw [inv_eq_of_mul_eq_one_right h]
  exact w.property

private theorem vanish {A : Subring ℝ} {V : ValuationSubring ℝ} {I : Ideal A}
    (le : A ≤ V.toSubring) (h : A.subtype '' I ⊆ V.nonunits) {z : A} (hz : z ∈ I) :
    reduce V (Subring.inclusion le z) = 0 := by
  have mem : (z : ℝ) ∈ (V.nonunits : Set ℝ) := h ⟨z,hz,rfl⟩
  rw [← ValuationSubring.image_maximalIdeal] at mem
  obtain ⟨u,hu,eq⟩ := mem
  have same : Subring.inclusion le z = u := Subtype.ext eq.symm
  rw [same,reduce,RingHom.comp_apply,(residue_eq_zero_iff _).mpr hu,map_zero]

/-- Prescribe any tuple of prime-field values, keeping the inverse of
every element with nonzero image available for subsequent reductions. -/
theorem specialize {n p : ℕ} [hp : Fact (Nat.Prime p)] (x : Fin n → ℝ)
    (hx : AlgebraicIndependent ℚ x) (y : Fin n → ℕ) :
    ∃ (V : ValuationSubring ℝ) (mem : ∀ i, x i ∈ V)
      (σ : V →+* AlgebraicClosure (ResidueField V)),
      CharP (AlgebraicClosure (ResidueField V)) p ∧
      (∀ i, σ ⟨x i,mem i⟩ = y i) ∧ ∀ z : V, σ z ≠ 0 → (z : ℝ)⁻¹ ∈ V := by
  have hi : AlgebraicIndependent ℤ x :=
    hx.restrictScalars (FaithfulSMul.algebraMap_injective ℤ ℚ)
  let A := (Algebra.adjoin ℤ (Set.range x)).toSubring
  let f : A →+* ZMod p :=
    (eval₂Hom (Int.castRingHom _) (fun i => (y i : ZMod p))).comp hi.repr.toRingHom
  obtain ⟨V,le,h⟩ := Ideal.image_subset_nonunits_valuationSubring
    (RingHom.ker f) (RingHom.ker_ne_top f)
  have mem (i) : x i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
  refine ⟨V,fun i => le (mem i),reduce V,?_,?_,inv_mem⟩
  · apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
    have zero : (p : A) ∈ RingHom.ker f := by
      rw [RingHom.mem_ker,map_natCast,ZMod.natCast_self]
    simpa only [map_natCast] using vanish le h zero
  intro i
  let z : A := ⟨x i,mem i⟩
  have eq : z = hi.aevalEquiv (X i) := Subtype.ext (aeval_X x i).symm
  have value : f z = y i := by
    rw [eq]
    change eval₂Hom _ _ (hi.aevalEquiv.symm (hi.aevalEquiv (X i))) = _
    rw [AlgEquiv.symm_apply_apply,eval₂Hom_X']
  have zero : z - (y i : A) ∈ RingHom.ker f := by
    rw [RingHom.mem_ker,map_sub,value,map_natCast,sub_self]
  have e := vanish le h zero
  rw [map_sub,map_natCast,map_sub,map_natCast,sub_eq_zero] at e
  exact e

end
end Max.Hypotheses.PolyMax.Parametric
