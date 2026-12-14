import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-! # An algebraic derivative at a transcendental element

Lift an infinitesimal translation of a transcendence basis to the field.
The resulting derivation is purely algebraic.
-/

namespace Max.Hypotheses.Electrostatics.CriticalValues

open MvPolynomial TrivSqZeroExt
open scoped IntermediateField.algebraAdjoinAdjoin

set_option autoImplicit false
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]

theorem exists_derivation {z : L} (hz : Transcendental K z) :
    ∃ D : Derivation K L L, D z = 1 := by
  have h : AlgebraicIndepOn K id {z} :=
    (algebraicIndependent_singleton_iff (x := fun i : ({z} : Set L) => i.val) ⟨z, rfl⟩).mpr hz
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset h
  let v : s → L := Subtype.val
  let A := Algebra.adjoin K (Set.range v)
  let F := IntermediateField.adjoin K (Set.range v)
  haveI : Algebra.IsAlgebraic F L := hb.isAlgebraic_field
  haveI : Algebra.FormallyEtale F L := .of_isSeparable _ _
  haveI : Algebra.FormallySmooth A F := .of_isLocalization (nonZeroDivisors A)
  haveI : Algebra.FormallySmooth A L := .comp _ F _
  let t : s → TrivSqZeroExt L L := fun i => ⟨v i, 1⟩
  let e : MvPolynomial s K ≃ₐ[K] A := hb.1.aevalEquiv
  let f : A →ₐ[K] TrivSqZeroExt L L := (aeval t).comp e.symm.toAlgHom
  have fe (p : MvPolynomial s K) : f (e p) = aeval t p := by simp [f]
  have proj : (fstHom K L L).comp (aeval (R := K) t) = aeval v := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [t]
  have pf (a : A) : (f a).fst = algebraMap A L a := by
    obtain ⟨p, rfl⟩ := e.surjective a
    rw [fe]
    exact (DFunLike.congr_fun proj p).trans (hb.1.algebraMap_aevalEquiv p).symm
  letI : Algebra A (TrivSqZeroExt L L) := f.toRingHom.toAlgebra
  let g : TrivSqZeroExt L L →ₐ[A] L :=
    { (fstHom K L L).toRingHom with commutes' := pf }
  have surj : Function.Surjective g := fun x => ⟨⟨x, 0⟩, rfl⟩
  have nil : IsNilpotent (RingHom.ker g.toRingHom) := ⟨2, kerIdeal_sq L L⟩
  let l := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A L) g surj nil
  have section_eq (x : L) : (l x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A L) g surj nil x
  have base (r : K) : l (algebraMap K L r) = ⟨algebraMap K L r, 0⟩ := by
    rw [IsScalarTower.algebraMap_apply K A L, l.commutes]
    exact f.commutes r
  have rule (x y : L) : (l (x * y)).snd = x * (l y).snd + y * (l x).snd := by
    rw [map_mul, snd_mul, section_eq, section_eq]
    exact congrArg (_ + ·) (mul_comm _ _)
  let d : L →ₗ[K] L :=
    { toFun := fun x => (l x).snd
      map_add' := fun x y => by rw [map_add, snd_add]
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, Algebra.smul_def, rule, base, snd_mk, mul_zero, add_zero] }
  refine ⟨Derivation.mk' d rule, ?_⟩
  let i : s := ⟨z, hs rfl⟩
  have ei : algebraMap A L (e (X i)) = z :=
    (hb.1.algebraMap_aevalEquiv (X i)).trans (aeval_X _ _)
  change (l z).snd = 1
  rw [← ei, l.commutes]
  change (f (e (X i))).snd = 1
  rw [fe, aeval_X]
  rfl

end
end Max.Hypotheses.Electrostatics.CriticalValues
