import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.Linarith

/-! # Independence of inverse powers of polynomial distance profiles

On an infinite sample set the polynomial evaluation map is injective. Adjoin
the sampled radicals inside its integral closure in the ring of functions.
After clearing denominators, each radical divides its own coefficient times
the product of the others. Coprimality cancels that product. A nonzero scalar
coefficient would make the radical a unit, hence also its defining polynomial
by integrality. This works with repeated roots and arbitrary branch choices.
-/

namespace Max.Hypotheses.Electrostatics.DistanceProfiles

open Polynomial

set_option autoImplicit false
noncomputable section

variable {ι : Type*}

/-- A cleared reciprocal relation forces each denominator to divide
the corresponding coefficient, even over a ring with zero divisors. -/
theorem dvd_coefficient {A : Type*} [CommRing A] [DecidableEq ι]
    (s : Finset ι) (c d : ι → A)
    (cop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (d i) (d j))
    (rel : ∑ i ∈ s, c i * ∏ j ∈ s.erase i, d j = 0) :
    ∀ i ∈ s, d i ∣ c i := by
  intro i hi
  have hprod : IsCoprime (d i) (∏ j ∈ s.erase i, d j) := by
    apply IsCoprime.prod_right
    intro j hj
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hj
    exact cop i hi j hm hne.symm
  apply hprod.dvd_of_dvd_mul_right
  rw [← Finset.add_sum_erase _ _ hi, add_eq_zero_iff_eq_neg] at rel
  rw [rel, dvd_neg]
  refine Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem d ?_) _
  exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, hi⟩

/-- Only a diagonal term can have a double pole in its own radical.
Mixed terms need not be independent. -/
theorem unit_of_quadratic {K : Type*} [Field K] (s : Finset ι) (P : ι → K[X]) (c : ι → ι → K)
    (d : ι → K → K) {n : ℕ} (hn : 0 < n)
    (cop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (P i) (P j))
    {S : Set K} (inf : S.Infinite)
    (rad : ∀ t ∈ S, ∀ i ∈ s, d i t ^ n = (P i).eval t)
    (nz : ∀ t ∈ S, ∀ i ∈ s, d i t ≠ 0)
    (zeros : ∀ t ∈ S, ∑ i ∈ s, ∑ j ∈ s, c i j / d j t / d i t = 0) :
    ∀ i ∈ s, c i i ≠ 0 → IsUnit (P i) := by
  classical
  let ev : K[X] →+* (S → K) := RingHom.pi fun t => evalRingHom t.val
  letI := ev.toAlgebra
  let A := integralClosure K[X] (S → K)
  let φ := algebraMap K[X] A
  have inj : Function.Injective φ := by
    intro p q he
    apply eq_of_infinite_eval_eq
    apply inf.mono
    intro t ht
    exact congrArg (fun a : A => a.val ⟨t, ht⟩) he
  haveI : FaithfulSMul K[X] A := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  have lift (i : ι) (hi : i ∈ s) :
      ∃ r : A, r ^ n = φ (P i) ∧ ∀ t : S, r.val t = d i t := by
    have he : (fun t : S => d i t) ^ n = algebraMap K[X] (S → K) (P i) := by
      funext t
      exact rad t t.property i hi
    have hr : IsIntegral K[X] (fun t : S => d i t) := by
      apply IsIntegral.of_pow hn
      rw [he]
      exact isIntegral_algebraMap
    exact ⟨⟨_, hr⟩, Subtype.ext he, fun _ => rfl⟩
  choose! r hr val using lift
  have pair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (r i) (r j) := by
    intro i hi j hj hne
    apply (IsCoprime.pow_iff hn hn).mp
    rw [hr i hi, hr j hj]
    exact (cop i hi j hj hne).map φ
  let row (i : ι) := ∑ j ∈ s, φ (C (c i j)) * ∏ k ∈ s.erase j, r k
  have rel : ∑ i ∈ s, row i * ∏ j ∈ s.erase i, r j = 0 := by
    apply Subtype.ext
    funext t
    let e : A →+* K := (Pi.evalRingHom (fun _ : S => K) t).comp A.val.toRingHom
    let D := ∏ j ∈ s, e (r j)
    have clear (i : ι) (hi : i ∈ s) (x : K) :
        x * ∏ j ∈ s.erase i, e (r j) = x / d i t * D := by
      unfold D
      rw [← Finset.mul_prod_erase s (fun j => e (r j)) hi,
        ← mul_assoc, show e (r i) = d i t from val i hi t, div_mul_cancel₀ _ (nz t t.property i hi)]
    change e _ = e 0
    rw [map_sum, map_zero]
    refine Eq.trans ?_ (show (∑ i ∈ s, ∑ j ∈ s, c i j / d j t / d i t) * D * D = 0 by
      rw [zeros t t.property, zero_mul, zero_mul])
    simp only [row, map_mul, map_sum, map_prod, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [clear i hi, clear j hj]
    change (eval t.val (C (c i j)) / _ * _ / _ * _) = _
    rw [eval_C, mul_div_right_comm]
  intro i hi hc
  have dvd := dvd_coefficient s row r pair rel i hi
  unfold row at dvd
  rw [← Finset.add_sum_erase _ _ hi] at dvd
  have rest : r i ∣ ∑ j ∈ s.erase i, φ (C (c i j)) * ∏ k ∈ s.erase j, r k := by
    refine Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem r ?_) _
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, hi⟩
  have coprod : IsCoprime (r i) (∏ j ∈ s.erase i, r j) := by
    apply IsCoprime.prod_right
    intro j hj
    obtain ⟨ne, hj⟩ := Finset.mem_erase.mp hj
    exact pair i hi j hj ne.symm
  have hu : IsUnit (r i) := isUnit_of_dvd_unit
    (coprod.dvd_of_dvd_mul_right ((dvd_add_left rest).mp dvd)) ((hc.isUnit.map C).map φ)
  apply (isUnit_map_iff φ _).mp
  rw [← hr i hi]
  exact hu.pow n

/-- A scalar relation among reciprocal radicals of pairwise coprime
polynomials can only involve the constant polynomials. The powers and
the signs of the radicals need not be those of physical distances. -/
theorem unit_of_relation {K : Type*} [Field K] (s : Finset ι) (P : ι → K[X]) (c : ι → K)
    (d : ι → K → K) {n : ℕ} (hn : 0 < n)
    (cop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (P i) (P j))
    {S : Set K} (inf : S.Infinite)
    (rad : ∀ t ∈ S, ∀ i ∈ s, d i t ^ n = (P i).eval t)
    (nz : ∀ t ∈ S, ∀ i ∈ s, d i t ≠ 0)
    (zeros : ∀ t ∈ S, ∑ i ∈ s, c i / d i t = 0) :
    ∀ i ∈ s, c i ≠ 0 → IsUnit (P i) := by
  have square (t : K) (ht : t ∈ S) :
      ∑ i ∈ s, ∑ j ∈ s, c i * c j / d j t / d i t = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have h := zeros t ht
    simp only [div_eq_mul_inv] at h ⊢
    simp only [← Finset.sum_mul, mul_assoc (c i), ← Finset.mul_sum, h, mul_zero, zero_mul]
  exact fun i hi hc => unit_of_quadratic s P (fun i j => c i * c j) d hn cop inf rad nz
    square i hi (mul_ne_zero hc hc)

/-- Independence on any infinite set, for arbitrary nonzero choices of
`n`th roots and any positive integer inverse power. One constant is allowed. -/
theorem radical_interpolate {K : Type*} [Field K] (s : Finset ι) (P : ι → K[X])
    (c : ι → K) (d : ι → K → K) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (cop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (P i) (P j))
    (const : ∀ i ∈ s, ∀ j ∈ s, (P i).natDegree = 0 → (P j).natDegree = 0 → i = j)
    {S : Set K} (inf : S.Infinite)
    (rad : ∀ t ∈ S, ∀ i ∈ s, d i t ^ n = (P i).eval t)
    (nz : ∀ t ∈ S, ∀ i ∈ s, d i t ≠ 0)
    (zeros : ∀ t ∈ S, ∑ i ∈ s, c i / d i t ^ m = 0) :
    ∀ i ∈ s, c i = 0 := by
  have unit := unit_of_relation s (fun i => P i ^ m) c (fun i t => d i t ^ m) hn
    (fun i hi j hj ne => (cop i hi j hj ne).pow) inf
    (fun t ht i hi => by rw [eval_pow, ← rad t ht i hi, ← pow_mul, ← pow_mul, Nat.mul_comm])
    (fun t ht i hi => pow_ne_zero _ (nz t ht i hi)) zeros
  have degree (i : ι) (hi : i ∈ s) (hc : c i ≠ 0) : (P i).natDegree = 0 :=
    natDegree_eq_zero_of_isUnit ((isUnit_pow_iff hm.ne').mp (unit i hi hc))
  intro i hi
  by_contra hc
  obtain ⟨t, ht⟩ := inf.nonempty
  have rel := zeros t ht
  rw [Finset.sum_eq_single_of_mem i hi] at rel
  · exact div_ne_zero hc (pow_ne_zero _ (nz t ht i hi)) rel
  · intro j hj hne
    have h : c j = 0 := by
      by_contra h
      exact hne (const _ hj _ hi (degree j hj h) (degree i hi hc))
    rw [h, zero_div]

/-- Linear independence of inverse cubes of positive square roots.
The polynomials may have arbitrary degrees and root multiplicities. -/
theorem interpolate (s : Finset ι) (P : ι → ℝ[X]) (c : ι → ℝ)
    (cop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (P i) (P j))
    (const : ∀ i ∈ s, ∀ j ∈ s, (P i).natDegree = 0 → (P j).natDegree = 0 → i = j)
    {S : Set ℝ} (inf : S.Infinite) (pos : ∀ t ∈ S, ∀ i ∈ s, 0 < (P i).eval t)
    (zeros : ∀ t ∈ S, ∑ i ∈ s, c i / Real.sqrt ((P i).eval t) ^ 3 = 0) :
    ∀ i ∈ s, c i = 0 :=
  radical_interpolate s P c (fun i t => Real.sqrt ((P i).eval t))
    (by decide : 0 < 3) (by decide : 0 < 2) cop const inf
    (fun t ht i hi => Real.sq_sqrt (pos t ht i hi).le)
    (fun t ht i hi => (Real.sqrt_pos.2 (pos t ht i hi)).ne') zeros

/-- The squared distance to a point of height `z.1` and squared norm `z.2`
along a unit speed line through the origin. -/
def quad (z : ℝ × ℝ) : ℝ[X] := X ^ 2 - C (2 * z.1) * X + C z.2

@[simp] theorem eval_quad (z : ℝ × ℝ) (t : ℝ) :
    (quad z).eval t = t ^ 2 - 2 * z.1 * t + z.2 := by
  simp [quad]

theorem natDegree_quad (z : ℝ × ℝ) : (quad z).natDegree = 2 := by
  simpa [quad, sub_eq_add_neg] using
    natDegree_quadratic (b := -(2 * z.1)) (c := z.2) (one_ne_zero : (1 : ℝ) ≠ 0)

theorem leadingCoeff_quad (z : ℝ × ℝ) : (quad z).leadingCoeff = 1 := by
  simpa [quad, sub_eq_add_neg] using
    leadingCoeff_quadratic (b := -(2 * z.1)) (c := z.2) (one_ne_zero : (1 : ℝ) ≠ 0)

/-- Distinct squared-distance profiles along a line are coprime, including
when one or both sites are on the line itself. -/
theorem quad_coprime {z w : ℝ × ℝ} (hz : z.1 ^ 2 ≤ z.2) (hw : w.1 ^ 2 ≤ w.2)
    (hne : z ≠ w) : IsCoprime (quad z) (quad w) := by
  rcases hz.eq_or_lt with hz | hz
  · have factor : quad z = (X - C z.1) ^ 2 := by
      rw [quad, ← hz, map_mul, map_pow, map_ofNat]
      ring
    rw [factor]
    apply IsCoprime.pow_left
    refine ((irreducible_X_sub_C z.1).isCoprime_or_dvd _).resolve_right ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_quad]
    intro h
    have he : z.1 = w.1 := by nlinarith [sq_nonneg (z.1 - w.1)]
    exact hne (Prod.ext he (by rw [← he] at h; linarith))
  · have irr : Irreducible (quad z) := by
      apply irreducible_of_degree_le_three_of_not_isRoot (by simp [natDegree_quad])
      intro t
      rw [IsRoot.def, eval_quad]
      nlinarith [sq_nonneg (t - z.1)]
    refine (irr.isCoprime_or_dvd _).resolve_right fun h => hne ?_
    have he := eq_of_dvd_of_natDegree_le_of_leadingCoeff h
      (by simp [natDegree_quad]) (by simp [leadingCoeff_quad])
    have h0 := congrArg (eval 0) he
    have h1 := congrArg (eval 1) he
    simp only [eval_quad] at h0 h1
    exact Prod.ext (by linarith) (by linarith)

/-- Independent inverse-cube profiles on arbitrary lines. -/
theorem quad_interpolate (s : Finset (ℝ × ℝ)) (hs : ∀ i ∈ s, i.1 ^ 2 ≤ i.2)
    (c : ℝ × ℝ → ℝ) {S : Set ℝ} (inf : S.Infinite)
    (pos : ∀ t ∈ S, ∀ i ∈ s, 0 < t ^ 2 - 2 * i.1 * t + i.2)
    (zeros : ∀ t ∈ S, ∑ i ∈ s, c i / Real.sqrt (t ^ 2 - 2 * i.1 * t + i.2) ^ 3 = 0) :
    ∀ i ∈ s, c i = 0 := by
  apply interpolate s quad c (fun i hi j hj => quad_coprime (hs i hi) (hs j hj))
    (by simp [natDegree_quad]) inf
  · simpa only [eval_quad] using pos
  · simpa only [eval_quad] using zeros

end
end Max.Hypotheses.Electrostatics.DistanceProfiles
