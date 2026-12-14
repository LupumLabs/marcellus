import Mathlib.Algebra.CharZero.Infinite
import Mathlib.FieldTheory.Minpoly.Field
import Navier.Semantics.PlaneElimination.Shear

/-! # Cut points of an irreducible plane curve

Point counts that a curve decomposition needs, from `commonZeros_encard_le` alone.

* `polar_encard_le`: an irreducible `p` of positive `Y`-degree and total degree at most `d`, in
  characteristic zero, has at most `d (d - 1)` points with `p = ∂p/∂Y = 0`. These include every
  singular point and every point with a vertical tangent.
* `tests_encard_le`: the points of `p = 0` on which some member of a finite family of tests
  vanishes number at most `d ∑ eᵢ`, when `p` divides no test.
* `fibre_encard_le`: a fibre `X = x` carries at most `deg_Y p` points of `p = 0`.
-/

open Polynomial
open scoped Polynomial.Bivariate

namespace Navier.Semantics.PlaneElimination

variable {K : Type*} [Field K] {A : Type*} [Field A] [Algebra K A] {p : K[X][Y]} {d : ℕ}

/-- In characteristic zero an irreducible polynomial of positive `Y`-degree does not divide its
`Y`-derivative. -/
theorem not_dvd_derivative [CharZero K] (hdeg : p.natDegree ≠ 0) : ¬p ∣ derivative p := by
  intro h
  have h0 : derivative p ≠ 0 := fun h0 => hdeg (derivative_eq_zero.1 h0)
  have := natDegree_le_of_dvd h h0
  have := natDegree_derivative_lt hdeg
  omega

/-- **Polar points.** At most `d (d - 1)` points with `p = ∂p/∂Y = 0`. -/
theorem polar_encard_le [CharZero K] (hp : Irreducible p) (hdeg : p.natDegree ≠ 0)
    (hd : TotalDegLE p d) :
    (commonZeros p (derivative p) A).encard ≤ (d * (d - 1) : ℕ) :=
  commonZeros_encard_le hp (not_dvd_derivative hdeg) hd hd.derivative

/-- **Test points.** At most `d ∑ eᵢ` points of `p = 0` on which some test vanishes. -/
theorem tests_encard_le [Infinite K] {ι : Type*} (s : Finset ι) (T : ι → K[X][Y]) (e : ι → ℕ)
    (hp : Irreducible p) (hd : TotalDegLE p d) (hT : ∀ i ∈ s, ¬p ∣ T i)
    (he : ∀ i ∈ s, TotalDegLE (T i) (e i)) :
    (⋃ i ∈ s, commonZeros p (T i) A).encard ≤ (d * ∑ i ∈ s, e i : ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, mul_add, Nat.cast_add]
    refine (Set.encard_union_le _ _).trans (add_le_add ?_ ?_)
    · exact commonZeros_encard_le hp (hT a (Finset.mem_insert_self a s)) hd
        (he a (Finset.mem_insert_self a s))
    · exact ih (fun i hi => hT i (Finset.mem_insert_of_mem hi))
        (fun i hi => he i (Finset.mem_insert_of_mem hi))

/-- The fibre polynomial `p (x, Y)` over an extension. -/
noncomputable def fibre (p : K[X][Y]) (x : A) : A[X] := p.map (aeval x).toRingHom

theorem eval_fibre (p : K[X][Y]) (x y : A) : (fibre p x).eval y = p.aevalAeval x y := by
  rw [fibre, eval_map]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq]
  | monomial n a =>
    rw [eval₂_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    rfl

/-- No fibre of an irreducible curve of positive `Y`-degree is the whole line. -/
theorem fibre_ne_zero (hp : Irreducible p) (hdeg : p.natDegree ≠ 0) (x : A) : fibre p x ≠ 0 := by
  intro h
  have hall : ∀ k, aeval x (p.coeff k) = 0 := fun k => by
    have := congrArg (fun f : A[X] => f.coeff k) h
    simpa [fibre, coeff_map] using this
  have hdvd : C (minpoly K x) ∣ p :=
    (C_dvd_iff_dvd_coeff _ _).2 fun k => minpoly.dvd K x (hall k)
  exact minpoly.not_isUnit K x (hp.isPrimitive hdeg _ hdvd)

/-- **Sheets.** A fibre carries at most `deg_Y p` points of an irreducible curve of positive
`Y`-degree. -/
theorem fibre_encard_le (hp : Irreducible p) (hdeg : p.natDegree ≠ 0) (x : A) :
    {y : A | p.aevalAeval x y = 0}.encard ≤ p.natDegree := by
  classical
  have h0 := fibre_ne_zero hp hdeg x
  have hsub : {y : A | p.aevalAeval x y = 0} ⊆ ((fibre p x).roots.toFinset : Set A) := by
    intro y hy
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h0, IsRoot.def, eval_fibre]
    exact hy
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (natDegree_map_le))

end Navier.Semantics.PlaneElimination

/-- info: 'Navier.Semantics.PlaneElimination.polar_encard_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.polar_encard_le

/-- info: 'Navier.Semantics.PlaneElimination.tests_encard_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.tests_encard_le

/-- info: 'Navier.Semantics.PlaneElimination.fibre_encard_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.fibre_encard_le
