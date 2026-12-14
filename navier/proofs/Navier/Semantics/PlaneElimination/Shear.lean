import Mathlib.Data.Set.Card
import Navier.Semantics.PlaneElimination.Eliminant

/-! # Shears and the affine Bezout inequality

`shearHom c` substitutes `X - c Y` for `X`. It moves the zero `(x, y)` to `(x + c y, y)`
(`aevalAeval_shearHom`), is invertible (`shearEquiv`), and keeps the total degree bound
(`TotalDegLE.shear`).

`commonZeros_encard_le`: over an infinite field `K`, an irreducible `p` of total degree at most
`d` and a `q` of total degree at most `e` that `p` does not divide have at most `d e` common
zeros in any field extension `A`. Points are counted without multiplicity. Proof: any finite
set of common zeros projects injectively after a shear with parameter in `K`
(`exists_shear_injOn`); the sheared pair has an eliminant of degree at most `d e`.

Consequences: infinitely many common zeros force `p ∣ q` (`dvd_of_infinite_commonZeros`), and
every level curve `q = c` but at most one meets `p = 0` in at most `d e` points
(`dvd_sub_level_subsingleton`, `level_encard_le`).
-/

open Polynomial
open scoped Polynomial.Bivariate

namespace Navier.Semantics.PlaneElimination

section Degree

variable {R : Type*} [CommRing R] {p q : R[X][Y]} {d e : ℕ}

theorem TotalDegLE.mono (hp : TotalDegLE p d) (h : d ≤ e) : TotalDegLE p e :=
  fun k hk => (hp k hk).trans h

theorem TotalDegLE.zero : TotalDegLE (0 : R[X][Y]) d := fun k hk => absurd (coeff_zero k) hk

theorem TotalDegLE.add (hp : TotalDegLE p d) (hq : TotalDegLE q d) : TotalDegLE (p + q) d := by
  intro k hk
  rw [coeff_add] at hk ⊢
  by_cases h1 : p.coeff k = 0
  · rw [h1, zero_add] at hk ⊢
    exact hq k hk
  by_cases h2 : q.coeff k = 0
  · rw [h2, add_zero]
    exact hp k h1
  have := natDegree_add_le (p.coeff k) (q.coeff k)
  have := hp k h1
  have := hq k h2
  omega

theorem TotalDegLE.neg (hp : TotalDegLE p d) : TotalDegLE (-p) d := by
  intro k hk
  rw [coeff_neg] at hk ⊢
  rw [natDegree_neg]
  exact hp k (neg_ne_zero.1 hk)

theorem TotalDegLE.sub (hp : TotalDegLE p d) (hq : TotalDegLE q d) : TotalDegLE (p - q) d := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem TotalDegLE.const (c : R) : TotalDegLE (CC c : R[X][Y]) d := by
  intro k hk
  rw [Polynomial.CC, coeff_C] at hk ⊢
  split_ifs at hk ⊢ with h
  · simp [h]
  · exact absurd rfl hk

/-- Every polynomial has some total degree bound. -/
theorem exists_totalDegLE (p : R[X][Y]) : ∃ d, TotalDegLE p d :=
  ⟨∑ k ∈ p.support, ((p.coeff k).natDegree + k), fun _ hk =>
    Finset.single_le_sum (f := fun k => (p.coeff k).natDegree + k) (fun _ _ => Nat.zero_le _)
      (mem_support_iff.2 hk)⟩

theorem TotalDegLE.sum {ι : Type*} (s : Finset ι) {f : ι → R[X][Y]}
    (h : ∀ i ∈ s, TotalDegLE (f i) d) : TotalDegLE (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TotalDegLE.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem TotalDegLE.mul (hp : TotalDegLE p d) (hq : TotalDegLE q e) :
    TotalDegLE (p * q) (d + e) := by
  intro k hk
  rw [coeff_mul] at hk ⊢
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hxk : x.1 + x.2 = k := Finset.mem_antidiagonal.1 hx
  have h1 := hp _ (left_ne_zero_of_mul hne)
  have h2 := hq _ (right_ne_zero_of_mul hne)
  have hle : (∑ x ∈ Finset.antidiagonal k, p.coeff x.1 * q.coeff x.2).natDegree ≤
      d + e - k := by
    refine natDegree_sum_le_of_forall_le _ _ fun y hy => ?_
    by_cases h0 : p.coeff y.1 * q.coeff y.2 = 0
    · simp [h0]
    · have := hp _ (left_ne_zero_of_mul h0)
      have := hq _ (right_ne_zero_of_mul h0)
      have := Finset.mem_antidiagonal.1 hy
      have := natDegree_mul_le (p := p.coeff y.1) (q := q.coeff y.2)
      omega
  omega

theorem TotalDegLE.one : TotalDegLE (1 : R[X][Y]) 0 := by
  intro k hk
  rw [coeff_one] at hk ⊢
  split_ifs at hk ⊢ with h
  · simp [h]
  · exact absurd rfl hk

theorem TotalDegLE.pow (hp : TotalDegLE p d) (k : ℕ) : TotalDegLE (p ^ k) (k * d) := by
  induction k with
  | zero => simpa using TotalDegLE.one
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hp

theorem TotalDegLE.smul (hp : TotalDegLE p d) (a : R) : TotalDegLE (a • p) d := by
  intro k hk
  rw [coeff_smul] at hk ⊢
  have h1 : p.coeff k ≠ 0 := by
    rintro h
    exact hk (by rw [h, smul_zero])
  exact (Nat.add_le_add_right (natDegree_smul_le a (p.coeff k)) k).trans (hp k h1)

theorem TotalDegLE.Y : TotalDegLE (Y : R[X][Y]) 1 := by
  intro k hk
  rw [coeff_X] at hk ⊢
  split_ifs at hk ⊢ with h
  · simp [← h]
  · exact absurd rfl hk

theorem TotalDegLE.C_X : TotalDegLE (C X : R[X][Y]) 1 := by
  intro k hk
  rw [coeff_C] at hk ⊢
  split_ifs at hk ⊢ with h
  · simpa [h] using natDegree_X_le
  · exact absurd rfl hk

theorem TotalDegLE.derivative (hp : TotalDegLE p d) : TotalDegLE (derivative p) (d - 1) := by
  intro k hk
  rw [coeff_derivative] at hk ⊢
  have h1 := hp _ (left_ne_zero_of_mul hk)
  have := natDegree_mul_le (p := p.coeff (k + 1)) (q := ((k : R[X]) + 1))
  have h2 : ((k : R[X]) + 1).natDegree = 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add, natDegree_natCast]
  omega

end Degree

section Shear

variable {R : Type*} [CommRing R]

/-- The shear `X ↦ X - c Y`, `Y ↦ Y`. -/
noncomputable def shearHom (c : R) : R[X][Y] →ₐ[R] R[X][Y] :=
  aevalAeval (C X - CC c * Y) Y

/-- Every algebra map out of `R[X][Y]` is evaluation at the images of the variables. -/
theorem algHom_eq_aevalAeval {A : Type*} [CommRing A] [Algebra R A] (f : R[X][Y] →ₐ[R] A) :
    f = aevalAeval (f (C X)) (f Y) :=
  ((aevalAevalEquiv R A).apply_symm_apply f).symm

/-- A zero `(x, y)` of `p` becomes the zero `(x + c y, y)` of the sheared polynomial. -/
theorem aevalAeval_shearHom {A : Type*} [CommRing A] [Algebra R A] (c : R) (x y : A)
    (p : R[X][Y]) :
    (shearHom c p).aevalAeval x y = p.aevalAeval (x - algebraMap R A c * y) y := by
  have h := algHom_eq_aevalAeval ((aevalAeval x y).comp (shearHom c))
  have hX : ((aevalAeval x y).comp (shearHom c)) (C X) = x - algebraMap R A c * y := by
    simp [shearHom, CC]
  have hY : ((aevalAeval x y).comp (shearHom c)) Y = y := by simp [shearHom]
  rw [hX, hY] at h
  exact congrArg (fun f : R[X][Y] →ₐ[R] A => f p) h

theorem shearHom_shearHom (c c' : R) (p : R[X][Y]) :
    shearHom c (shearHom c' p) = shearHom (c + c') p := by
  have h := aevalAeval_shearHom c' (C X - CC c * Y : R[X][Y]) Y p
  have e : (C X - CC c * Y : R[X][Y]) - algebraMap R R[X][Y] c' * Y = C X - CC (c + c') * Y := by
    rw [coe_algebraMap_eq_CC]
    simp only [CC, map_add]
    ring
  rw [e] at h
  exact h

theorem shearHom_zero (p : R[X][Y]) : shearHom 0 p = p := by
  have h := algHom_eq_aevalAeval (AlgHom.id R R[X][Y])
  have e : shearHom (0 : R) = AlgHom.id R R[X][Y] := by
    rw [h]
    simp [shearHom, CC]
  rw [e]
  rfl

/-- The shear as an algebra automorphism; its inverse is the opposite shear. -/
noncomputable def shearEquiv (c : R) : R[X][Y] ≃ₐ[R] R[X][Y] :=
  AlgEquiv.ofAlgHom (shearHom c) (shearHom (-c))
    (AlgHom.ext fun p => by
      rw [AlgHom.comp_apply, shearHom_shearHom, add_neg_cancel, shearHom_zero, AlgHom.id_apply])
    (AlgHom.ext fun p => by
      rw [AlgHom.comp_apply, shearHom_shearHom, neg_add_cancel, shearHom_zero, AlgHom.id_apply])

theorem shearEquiv_apply (c : R) (p : R[X][Y]) : shearEquiv c p = shearHom c p := rfl

theorem totalDegLE_shear_var (c : R) : TotalDegLE (C X - CC c * Y : R[X][Y]) 1 := by
  have h : (C X - CC c * Y : R[X][Y]) = C X + (-c) • Y := by
    rw [Algebra.smul_def, coe_algebraMap_eq_CC]
    simp only [CC, map_neg]
    ring
  rw [h]
  exact TotalDegLE.C_X.add (TotalDegLE.Y.smul _)

/-- A shear keeps the total degree bound. -/
theorem TotalDegLE.shear {p : R[X][Y]} {d : ℕ} (hp : TotalDegLE p d) (c : R) :
    TotalDegLE (shearHom c p) d := by
  have hsum : shearHom c p = ∑ k ∈ Finset.range (p.natDegree + 1),
      aeval (C X - CC c * Y : R[X][Y]) (p.coeff k) * Y ^ k := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, shearHom, aevalAeval_C, aevalAeval_Y]
  rw [hsum]
  refine TotalDegLE.sum _ fun k _ => ?_
  by_cases h0 : p.coeff k = 0
  · rw [h0, map_zero, zero_mul]
    exact TotalDegLE.zero
  have hk := hp k h0
  have hcoef : TotalDegLE (aeval (C X - CC c * Y : R[X][Y]) (p.coeff k))
      (p.coeff k).natDegree := by
    rw [aeval_eq_sum_range]
    refine TotalDegLE.sum _ fun j hj => ?_
    have hj' : j ≤ (p.coeff k).natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact (((totalDegLE_shear_var c).pow j).smul _).mono (by omega)
  have := hcoef.mul (TotalDegLE.Y.pow k)
  exact this.mono (by omega)

end Shear

section Bezout

variable {K : Type*} [Field K] [Infinite K] {A : Type*} [Field A] [Algebra K A]

/-- Some shear with parameter in `K` projects a given finite set of points injectively. -/
theorem exists_shear_injOn (S : Finset (A × A)) :
    ∃ c : K, Set.InjOn (fun z : A × A => z.1 + algebraMap K A c * z.2) S := by
  let bad : A × A → A × A → Set K :=
    fun z w => {c | z ≠ w ∧ z.1 + algebraMap K A c * z.2 = w.1 + algebraMap K A c * w.2}
  have hsub : ∀ z w, (bad z w).Subsingleton := by
    rintro z w c ⟨hne, hc⟩ c' ⟨-, hc'⟩
    have h2 : z.2 ≠ w.2 := by
      intro h
      rw [h] at hc
      exact hne (Prod.ext (add_right_cancel hc) h)
    have h3 : (algebraMap K A c - algebraMap K A c') * (z.2 - w.2) = 0 := by
      linear_combination hc - hc'
    rcases mul_eq_zero.1 h3 with h | h
    · exact (algebraMap K A).injective (sub_eq_zero.1 h)
    · exact absurd (sub_eq_zero.1 h) h2
  have hfin : (⋃ z ∈ S, ⋃ w ∈ S, bad z w).Finite :=
    S.finite_toSet.biUnion fun z _ => S.finite_toSet.biUnion fun w _ => (hsub z w).finite
  obtain ⟨c, hc⟩ := hfin.infinite_compl.nonempty
  refine ⟨c, fun z hz w hw hzw => ?_⟩
  by_contra hne
  exact hc (Set.mem_biUnion hz (Set.mem_biUnion hw ⟨hne, hzw⟩))

variable {p q : K[X][Y]} {d e : ℕ}

/-- **Affine Bezout inequality.** An irreducible `p` of total degree at most `d` and a `q` of
total degree at most `e` that `p` does not divide have at most `d e` common zeros over any
field extension of an infinite field. -/
theorem commonZeros_encard_le (hp : Irreducible p) (hpq : ¬p ∣ q) (hd : TotalDegLE p d)
    (he : TotalDegLE q e) : (commonZeros p q A).encard ≤ (d * e : ℕ) := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨t, ht, htcard⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  have htfin : t.Finite := Set.finite_of_encard_eq_coe (k := d * e + 1) (by simpa using htcard)
  obtain ⟨c, hc⟩ := exists_shear_injOn (K := K) htfin.toFinset
  have hp' : Irreducible (shearHom c p) := (MulEquiv.irreducible_iff (shearEquiv c)).2 hp
  have hpq' : ¬shearHom c p ∣ shearHom c q := by
    intro h
    have := map_dvd (shearHom (-c)) h
    rw [shearHom_shearHom, shearHom_shearHom, neg_add_cancel, shearHom_zero,
      shearHom_zero] at this
    exact hpq this
  obtain ⟨r, hr, hrdeg⟩ := exists_eliminant hp' hpq' (hd.shear c) (he.shear c)
  have hroot : ∀ z ∈ htfin.toFinset, z.1 + algebraMap K A c * z.2 ∈ r.rootSet A := by
    intro z hz
    have hz' := ht (htfin.mem_toFinset.1 hz)
    refine mem_rootSet'.2 ⟨(Polynomial.map_ne_zero_iff (algebraMap K A).injective).2 hr.ne_zero,
      hr.aeval_eq_zero (y := z.2) ?_ ?_⟩
    · rw [aevalAeval_shearHom, add_sub_cancel_right]
      exact hz'.1
    · rw [aevalAeval_shearHom, add_sub_cancel_right]
      exact hz'.2
  have hcard : htfin.toFinset.card ≤ (r.rootSet A).ncard := by
    rw [← Finset.card_image_of_injOn hc, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (rootSet_finite r A)
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact hroot z hz
  have h1 : htfin.toFinset.card = d * e + 1 := by
    have := htfin.encard_eq_coe_toFinset_card
    rw [htcard] at this
    exact_mod_cast this.symm
  have := ncard_rootSet_le r A
  omega

/-- The same as finiteness with a cardinality bound. -/
theorem commonZeros_ncard_le (hp : Irreducible p) (hpq : ¬p ∣ q) (hd : TotalDegLE p d)
    (he : TotalDegLE q e) :
    (commonZeros p q A).Finite ∧ (commonZeros p q A).ncard ≤ d * e :=
  Set.encard_le_coe_iff_finite_ncard_le.1 (commonZeros_encard_le hp hpq hd he)

/-- **Infinitely many common zeros force divisibility.** An irreducible `p` that vanishes with
`q` at infinitely many points of a field extension divides `q`. -/
theorem dvd_of_infinite_commonZeros (hp : Irreducible p) (h : (commonZeros p q A).Infinite) :
    p ∣ q := by
  by_contra hpq
  obtain ⟨d, hd⟩ := exists_totalDegLE p
  obtain ⟨e, he⟩ := exists_totalDegLE q
  exact h (commonZeros_ncard_le hp hpq hd he).1

omit [Infinite K] in
/-- At most one level `c` has `p ∣ q - c`. -/
theorem dvd_sub_level_subsingleton (hp : Irreducible p) (q : K[X][Y]) :
    {c : K | p ∣ q - CC c}.Subsingleton := by
  intro c hc c' hc'
  by_contra hne
  have hsub : p ∣ CC (c' - c) := by
    have := dvd_sub hc hc'
    rwa [show q - CC c - (q - CC c') = CC (c' - c) by simp only [Polynomial.CC, map_sub]; ring]
      at this
  have hunit : IsUnit (CC (c' - c) : K[X][Y]) :=
    (isUnit_C.2 (isUnit_C.2 (IsUnit.mk0 _ (sub_ne_zero.2 (Ne.symm hne)))))
  exact hp.not_isUnit (isUnit_of_dvd_unit hsub hunit)

/-- **Level curves.** If `p` does not divide `q - c`, the level `q = c` meets `p = 0` in at
most `d e` points. By `dvd_sub_level_subsingleton` the hypothesis fails for at most one `c`. -/
theorem level_encard_le (hp : Irreducible p) (hd : TotalDegLE p d) (he : TotalDegLE q e) {c : K}
    (hc : ¬p ∣ q - CC c) : (commonZeros p (q - CC c) A).encard ≤ (d * e : ℕ) :=
  commonZeros_encard_le hp hc hd (he.sub (TotalDegLE.const c))

end Bezout

end Navier.Semantics.PlaneElimination

/-- info: 'Navier.Semantics.PlaneElimination.commonZeros_encard_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.commonZeros_encard_le

/-- info: 'Navier.Semantics.PlaneElimination.dvd_of_infinite_commonZeros' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.dvd_of_infinite_commonZeros

/-- info: 'Navier.Semantics.PlaneElimination.level_encard_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.level_encard_le
