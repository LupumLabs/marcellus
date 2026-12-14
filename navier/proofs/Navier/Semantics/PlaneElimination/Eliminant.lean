import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Navier.Semantics.PlaneElimination.Degree

/-! # Elimination certificates for two plane curves

`Eliminant p q r`: `r ∈ R[X]` is nonzero and `p a + q b = r` for some cofactors. Checking one is
a polynomial identity; no resultant is computed by the checker. Soundness
(`Eliminant.aeval_eq_zero`): every common zero of `p` and `q`, in any commutative `R`-algebra,
lies over a root of `r`. When the algebra is a domain and `R` embeds in it, common zeros occupy
at most `deg r` fibres (`Eliminant.ncard_fst_le`). Both conditions are needed: over `ℤ` with
`p = q = r = 2`, every point of `𝔽₂ × 𝔽₂` is a common zero.

Existence with a degree bound (`exists_eliminant`): over a field, an irreducible `p` of total
degree at most `d` and a `q` of total degree at most `e` that `p` does not divide have an
eliminant of degree at most `d e`. The resultant serves when `p` has positive `Y`-degree
(Gauss's lemma, `resultant_ne_zero_of_irreducible`). When `p = C a` has none, `a ^ q.natDegree`
serves, or `1` if `q` is constant in `Y` too.
-/

open Polynomial
open scoped Polynomial.Bivariate

namespace Navier.Semantics.PlaneElimination

section Ring

variable {R : Type*} [CommRing R]

/-- `r` eliminates `Y` from `p` and `q`: nonzero, and in the ideal they generate. -/
structure Eliminant (p q : R[X][Y]) (r : R[X]) : Prop where
  ne_zero : r ≠ 0
  combo : ∃ a b : R[X][Y], p * a + q * b = C r

/-- Common zeros of `p` and `q` with coordinates in `A`. -/
def commonZeros (p q : R[X][Y]) (A : Type*) [CommRing A] [Algebra R A] : Set (A × A) :=
  {z | p.aevalAeval z.1 z.2 = 0 ∧ q.aevalAeval z.1 z.2 = 0}

variable {p q : R[X][Y]} {r : R[X]}

theorem Eliminant.symm (h : Eliminant p q r) : Eliminant q p r :=
  ⟨h.ne_zero, let ⟨a, b, hab⟩ := h.combo; ⟨b, a, by rw [add_comm, hab]⟩⟩

/-- **Soundness.** A common zero lies over a root of the eliminant. -/
theorem Eliminant.aeval_eq_zero {A : Type*} [CommRing A] [Algebra R A] (h : Eliminant p q r)
    {x y : A} (hp : p.aevalAeval x y = 0) (hq : q.aevalAeval x y = 0) : aeval x r = 0 := by
  obtain ⟨a, b, hab⟩ := h.combo
  have := congrArg (aevalAeval x y) hab
  rw [map_add, map_mul, map_mul, hp, hq, zero_mul, zero_mul, add_zero, aevalAeval_C] at this
  exact this.symm

/-- Common zeros occupy at most `deg r` fibres. -/
theorem Eliminant.ncard_fst_le {A : Type*} [CommRing A] [IsDomain A] [Algebra R A]
    (hinj : Function.Injective (algebraMap R A)) (h : Eliminant p q r) :
    (Prod.fst '' commonZeros p q A).Finite ∧
      (Prod.fst '' commonZeros p q A).ncard ≤ r.natDegree := by
  have hsub : Prod.fst '' commonZeros p q A ⊆ r.rootSet A := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_rootSet'.2 ⟨(Polynomial.map_ne_zero_iff hinj).2 h.ne_zero,
      h.aeval_eq_zero hz.1 hz.2⟩
  exact ⟨(rootSet_finite r A).subset hsub,
    (Set.ncard_le_ncard hsub (rootSet_finite r A)).trans (ncard_rootSet_le r A)⟩

/-- A nonzero resultant at admissible formal degrees, not both zero, is an eliminant. -/
theorem eliminant_resultant {m n : ℕ} (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n)
    (H : m ≠ 0 ∨ n ≠ 0) (hres : resultant p q m n ≠ 0) : Eliminant p q (resultant p q m n) :=
  ⟨hres, let ⟨a, b, _, _, h⟩ := exists_mul_add_mul_eq_C_resultant p q hm hn H; ⟨a, b, h⟩⟩

end Ring

section Field

variable {K : Type*} [Field K] {p q : K[X][Y]}

/-- **Gauss.** An irreducible `p` of positive `Y`-degree that does not divide `q` has a nonzero
resultant with `q`. -/
theorem resultant_ne_zero_of_irreducible (hp : Irreducible p) (hdeg : p.natDegree ≠ 0)
    (hpq : ¬p ∣ q) : resultant p q ≠ 0 := by
  classical
  let F := FractionRing K[X]
  have hinj : Function.Injective (algebraMap K[X] F) := IsFractionRing.injective _ _
  have hprim : p.IsPrimitive := hp.isPrimitive hdeg
  have hirr : Irreducible (p.map (algebraMap K[X] F)) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map).1 hp
  have hq0 : q ≠ 0 := fun h => hpq (h ▸ dvd_zero p)
  have hndvd : ¬p.map (algebraMap K[X] F) ∣ q.map (algebraMap K[X] F) := by
    intro hd
    have hq : q.map (algebraMap K[X] F) =
        C (algebraMap K[X] F q.content) * q.primPart.map (algebraMap K[X] F) := by
      conv_lhs => rw [q.eq_C_content_mul_primPart]
      rw [Polynomial.map_mul, map_C]
    have hunit : IsUnit (C (algebraMap K[X] F q.content)) :=
      isUnit_C.2 (IsUnit.mk0 _ fun h0 => content_eq_zero_iff.not.2 hq0 (hinj (h0.trans
        (map_zero _).symm)))
    rw [hq] at hd
    have hd' := (hunit.dvd_mul_left).1 hd
    have := hprim.dvd_of_fraction_map_dvd_fraction_map (isPrimitive_primPart q) hd'
    exact hpq (this.trans (Dvd.intro_left _ q.eq_C_content_mul_primPart.symm))
  have hcop : IsCoprime (p.map (algebraMap K[X] F)) (q.map (algebraMap K[X] F)) :=
    hirr.coprime_iff_not_dvd.2 hndvd
  have hres : resultant (p.map (algebraMap K[X] F)) (q.map (algebraMap K[X] F)) ≠ 0 := by
    rw [Ne, resultant_eq_zero_iff]
    exact fun h => h.2 hcop
  rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
    resultant_map_map] at hres
  exact fun h => hres (by rw [h, map_zero])

/-- **Existence with a degree bound.** An irreducible `p` of total degree at most `d` and a `q`
of total degree at most `e` that `p` does not divide have an eliminant of degree at most
`d e`. -/
theorem exists_eliminant {d e : ℕ} (hp : Irreducible p) (hpq : ¬p ∣ q) (hd : TotalDegLE p d)
    (he : TotalDegLE q e) : ∃ r, Eliminant p q r ∧ r.natDegree ≤ d * e := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hq0 : q ≠ 0 := fun h => hpq (h ▸ dvd_zero p)
  have hm := hd.natDegree_le hp0
  have hn := he.natDegree_le hq0
  by_cases hdeg : p.natDegree = 0
  · obtain ⟨a, rfl⟩ := natDegree_eq_zero.1 hdeg
    by_cases hqdeg : q.natDegree = 0
    · obtain ⟨b, rfl⟩ := natDegree_eq_zero.1 hqdeg
      have ha : Irreducible a := by
        refine ⟨fun h => hp.not_isUnit (h.map C), fun x y hxy => ?_⟩
        exact (hp.isUnit_or_isUnit (show C a = C x * C y by rw [hxy, C_mul])).imp
          isUnit_C.1 isUnit_C.1
      have hab : ¬a ∣ b := fun h => hpq (map_dvd C h)
      obtain ⟨u, v, huv⟩ := ha.coprime_iff_not_dvd.2 hab
      refine ⟨1, ⟨one_ne_zero, C u, C v, ?_⟩, by simp⟩
      rw [← C_mul, ← C_mul, ← C_add, mul_comm a, mul_comm b, huv]
    · have hres : resultant (C a) q 0 q.natDegree = a ^ q.natDegree :=
        resultant_C_zero_left _ _ _
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact hp0 (map_zero C)
      refine ⟨a ^ q.natDegree, ?_, ?_⟩
      · rw [← hres]
        exact eliminant_resultant (by simp) le_rfl (Or.inr hqdeg)
          (by rw [hres]; exact pow_ne_zero _ ha0)
      · rw [← hres]
        exact natDegree_resultant_le hd he (Nat.zero_le _) hn
  · exact ⟨resultant p q, eliminant_resultant le_rfl le_rfl (Or.inl hdeg)
      (resultant_ne_zero_of_irreducible hp hdeg hpq), natDegree_resultant_le hd he hm hn⟩

end Field

end Navier.Semantics.PlaneElimination

/-- info: 'Navier.Semantics.PlaneElimination.Eliminant.aeval_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.Eliminant.aeval_eq_zero

/-- info: 'Navier.Semantics.PlaneElimination.Eliminant.ncard_fst_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.Eliminant.ncard_fst_le

/-- info: 'Navier.Semantics.PlaneElimination.exists_eliminant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.exists_eliminant
