import Navier.Semantics.UnitSign.Decision.Refutation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Polynomial.Radical

/-! The sign factor of restricted brackets: the radical of `p : ℚ[X]`, Mathlib's
`UniqueFactorizationMonoid.radical`, for `p ≠ 0` associated to the gcd quotient `p / gcd p p'`
that one gcd computes. At `p = 0` the quotient is `0` and the radical is `1`.

Let `p ≠ 0`. Over any characteristic-zero field reached by `φ : ℚ →+* K`, at a root of
multiplicity `m` of `p`, `gcd p p'` has multiplicity `m - 1`: it divides `p'`, which has
multiplicity `m - 1` (`derivative_rootMultiplicity_of_root`), and by Bezout it is a combination
of `p` and `p'`, both divisible by `(X - z)^(m - 1)`. So the quotient has multiplicity one at
each root of `p` and no other root. The quotient divides the radical
(`divRadical_dvd_derivative`); the cofactor has no complex root, since the separable radical has
multiplicity at most one, so it is a unit. -/

namespace Navier.Semantics.UnitSign.Decision.Search

open Polynomial UniqueFactorizationMonoid

set_option autoImplicit false

noncomputable section

variable {K : Type*} [Field K]

theorem map_ne_zero' {p : ℚ[X]} (hp : p ≠ 0) (φ : ℚ →+* K) : p.map φ ≠ 0 :=
  (Polynomial.map_ne_zero_iff φ.injective).mpr hp

theorem gcd_ne_zero' {p : ℚ[X]} (hp : p ≠ 0) : gcd p (derivative p) ≠ 0 :=
  fun h => hp ((gcd_eq_zero_iff _ _).mp h).1

/-- At a root of multiplicity `m` of `p`, `gcd p p'` has multiplicity `m - 1`, over every
characteristic-zero extension of `ℚ`. -/
theorem gcd_rootMultiplicity [CharZero K] {p : ℚ[X]} (hp : p ≠ 0) (φ : ℚ →+* K) (z : K) :
    ((gcd p (derivative p)).map φ).rootMultiplicity z = (p.map φ).rootMultiplicity z - 1 := by
  set g := gcd p (derivative p)
  set P := p.map φ
  have hP : P ≠ 0 := map_ne_zero' hp φ
  have hG : g.map φ ≠ 0 := map_ne_zero' (gcd_ne_zero' hp) φ
  have hdP : derivative P = (derivative p).map φ := derivative_map p φ
  apply le_antisymm
  · by_cases hz : P.IsRoot z
    · have hP' : derivative P ≠ 0 := by
        intro h0
        have hc := eq_C_of_derivative_eq_zero h0
        rw [hc] at hz hP
        rw [IsRoot, eval_C] at hz
        rw [hz, C_0] at hP
        exact hP rfl
      rw [← derivative_rootMultiplicity_of_root hz, le_rootMultiplicity_iff hP']
      refine (pow_rootMultiplicity_dvd (g.map φ) z).trans ?_
      rw [hdP]
      exact Polynomial.map_dvd φ (gcd_dvd_right _ _)
    · have hg : ¬ (g.map φ).IsRoot z := by
        intro h
        obtain ⟨r, hr⟩ := Polynomial.map_dvd φ (gcd_dvd_left p (derivative p))
        apply hz
        change (p.map φ).eval z = 0
        rw [hr, eval_mul, h.eq_zero, zero_mul]
      rw [rootMultiplicity_eq_zero hg]
      exact Nat.zero_le _
  · rw [le_rootMultiplicity_iff hG]
    obtain ⟨x, y, hxy⟩ := exists_gcd_eq_mul_add_mul p (derivative p)
    have h1 : (X - C z) ^ (P.rootMultiplicity z - 1) ∣ P :=
      (pow_dvd_pow _ (Nat.sub_le _ _)).trans (pow_rootMultiplicity_dvd P z)
    have h2 : (X - C z) ^ (P.rootMultiplicity z - 1) ∣ derivative P := by
      by_cases hd : derivative P = 0
      · rw [hd]
        exact dvd_zero _
      · exact (le_rootMultiplicity_iff hd).mp
          (rootMultiplicity_sub_one_le_derivative_rootMultiplicity P z)
    have hmap : g.map φ = P * x.map φ + derivative P * y.map φ := by
      rw [hdP]
      change g.map φ = p.map φ * x.map φ + (derivative p).map φ * y.map φ
      rw [show g = p * x + derivative p * y from hxy, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_mul]
    rw [hmap]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)

theorem gcd_mul_quotient (p : ℚ[X]) (hp : p ≠ 0) :
    gcd p (derivative p) * (p / gcd p (derivative p)) = p :=
  EuclideanDomain.mul_div_cancel' (gcd_ne_zero' hp) (gcd_dvd_left _ _)

theorem quotient_ne_zero {p : ℚ[X]} (hp : p ≠ 0) : p / gcd p (derivative p) ≠ 0 := by
  intro h
  have := gcd_mul_quotient p hp
  rw [h, mul_zero] at this
  exact hp this.symm

open scoped Classical in
/-- The gcd quotient has multiplicity one at each root of `p` and no other root. -/
theorem quotient_rootMultiplicity [CharZero K] {p : ℚ[X]} (hp : p ≠ 0) (φ : ℚ →+* K)
    (z : K) :
    ((p / gcd p (derivative p)).map φ).rootMultiplicity z =
      if (p.map φ).IsRoot z then 1 else 0 := by
  have hm := congrArg (fun q => (q.map φ).rootMultiplicity z) (gcd_mul_quotient p hp)
  have hne : (gcd p (derivative p)).map φ * (p / gcd p (derivative p)).map φ ≠ 0 := by
    rw [← Polynomial.map_mul, gcd_mul_quotient p hp]
    exact map_ne_zero' hp φ
  simp only [Polynomial.map_mul] at hm
  rw [rootMultiplicity_mul hne, gcd_rootMultiplicity hp] at hm
  have hpos := rootMultiplicity_pos (map_ne_zero' hp φ) (x := z)
  split_ifs with hz
  · have := hpos.mpr hz
    omega
  · have : (p.map φ).rootMultiplicity z = 0 := rootMultiplicity_eq_zero hz
    omega

/-- The gcd quotient divides the radical: `p / radical p` divides `p` and `p'`. -/
theorem quotient_dvd_radical {p : ℚ[X]} (hp : p ≠ 0) :
    p / gcd p (derivative p) ∣ radical p := by
  set g := gcd p (derivative p)
  obtain ⟨e, he⟩ : EuclideanDomain.divRadical p ∣ g :=
    dvd_gcd (EuclideanDomain.divRadical_dvd_self p) (divRadical_dvd_derivative p)
  have hd0 : EuclideanDomain.divRadical p ≠ 0 := EuclideanDomain.divRadical_ne_zero hp
  refine ⟨e, mul_left_cancel₀ hd0 ?_⟩
  calc EuclideanDomain.divRadical p * radical p = p := EuclideanDomain.divRadical_mul_radical
    _ = g * (p / g) := (gcd_mul_quotient p hp).symm
    _ = EuclideanDomain.divRadical p * (p / g * e) := by rw [he]; ring

theorem radical_separable (p : ℚ[X]) : (radical p).Separable :=
  PerfectField.separable_iff_squarefree.mpr squarefree_radical

/-- The radical and the gcd quotient agree up to a unit. -/
theorem radical_associated_quotient {p : ℚ[X]} (hp : p ≠ 0) :
    Associated (p / gcd p (derivative p)) (radical p) := by
  set f := p / gcd p (derivative p)
  obtain ⟨e, he⟩ := quotient_dvd_radical hp
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [mul_zero] at he
    exact radical_ne_zero he
  have hroot (z : ℂ) : ¬ (e.map (algebraMap ℚ ℂ)).IsRoot z := by
    intro hz
    have hr0 : (radical p).map (algebraMap ℚ ℂ) ≠ 0 := map_ne_zero' radical_ne_zero _
    have hrm := congrArg (fun q => (q.map (algebraMap ℚ ℂ)).rootMultiplicity z) he
    simp only [Polynomial.map_mul] at hrm
    rw [rootMultiplicity_mul (by rw [← Polynomial.map_mul, ← he]; exact hr0)] at hrm
    have hpz : (p.map (algebraMap ℚ ℂ)).IsRoot z := by
      obtain ⟨r, hr⟩ := radical_dvd_self (a := p)
      have hrz : ((radical p).map (algebraMap ℚ ℂ)).IsRoot z := by
        rw [he, Polynomial.map_mul, IsRoot, eval_mul, hz.eq_zero, mul_zero]
      change (p.map (algebraMap ℚ ℂ)).eval z = 0
      rw [hr, Polynomial.map_mul, eval_mul, hrz.eq_zero, zero_mul]
    rw [quotient_rootMultiplicity hp, if_pos hpz] at hrm
    have he1 := (rootMultiplicity_pos (map_ne_zero' he0 (algebraMap ℚ ℂ))).mpr hz
    have hle := rootMultiplicity_le_one_of_separable
      ((radical_separable p).map (f := algebraMap ℚ ℂ)) z
    omega
  have hdeg : (e.map (algebraMap ℚ ℂ)).degree = 0 := by
    by_contra hne
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hne
    exact hroot z hz
  have hnat : e.natDegree = 0 := by
    rw [← natDegree_map (algebraMap ℚ ℂ)]
    exact natDegree_eq_of_degree_eq_some hdeg
  have hunit : IsUnit e := by
    rw [eq_C_of_natDegree_eq_zero hnat]
    refine isUnit_C.mpr (Ne.isUnit fun h0 => he0 ?_)
    rw [eq_C_of_natDegree_eq_zero hnat, h0, C_0]
  rw [he]
  exact associated_mul_unit_right f e hunit

/-- Associated rational polynomials differ by a nonzero constant factor. -/
theorem eq_C_mul_of_associated {f g : ℚ[X]} (h : Associated f g) :
    ∃ c : ℚ, c ≠ 0 ∧ g = C c * f := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  exact ⟨c, hc.ne_zero, by rw [← hu, ← hcu, mul_comm]⟩

theorem rootMultiplicity_C_mul' [CharZero K] {c : ℚ} (hc : c ≠ 0) (f : ℚ[X])
    (φ : ℚ →+* K) (z : K) :
    ((C c * f).map φ).rootMultiplicity z = (f.map φ).rootMultiplicity z := by
  by_cases hf : f = 0
  · rw [hf, mul_zero]
  rw [Polynomial.map_mul, map_C, rootMultiplicity_mul (mul_ne_zero
      (by rw [Ne, C_eq_zero]; exact (map_ne_zero φ).mpr hc) (map_ne_zero' hf φ)),
    rootMultiplicity_eq_zero (by rw [IsRoot, eval_C]; exact (map_ne_zero φ).mpr hc), zero_add]

open scoped Classical in
/-- The radical has multiplicity one at each root of `p` and no other root, over every
characteristic-zero extension of `ℚ`. -/
theorem radical_rootMultiplicity [CharZero K] {p : ℚ[X]} (hp : p ≠ 0) (φ : ℚ →+* K)
    (z : K) :
    ((radical p).map φ).rootMultiplicity z = if (p.map φ).IsRoot z then 1 else 0 := by
  obtain ⟨c, hc, hrc⟩ := eq_C_mul_of_associated (radical_associated_quotient hp)
  rw [hrc, rootMultiplicity_C_mul' hc, quotient_rootMultiplicity hp]

theorem aeval_eq_map (f : ℚ[X]) (z : ℝ) : aeval z f = (f.map (algebraMap ℚ ℝ)).eval z := by
  rw [aeval_def, eval_map]

/-- Real roots of the radical are the real roots of `p`. -/
theorem radical_aeval_eq_zero_iff {p : ℚ[X]} (hp : p ≠ 0) (z : ℝ) :
    aeval z (radical p) = 0 ↔ aeval z p = 0 := by
  have h := radical_rootMultiplicity hp (algebraMap ℚ ℝ) z
  have h1 : aeval z (radical p) = 0 ↔ ((radical p).map (algebraMap ℚ ℝ)).IsRoot z := by
    rw [aeval_eq_map, IsRoot.def]
  have h2 : aeval z p = 0 ↔ (p.map (algebraMap ℚ ℝ)).IsRoot z := by
    rw [aeval_eq_map, IsRoot.def]
  rw [h1, h2, ← rootMultiplicity_pos (map_ne_zero' radical_ne_zero _), h]
  split_ifs with hz
  · exact ⟨fun _ => hz, fun _ => one_pos⟩
  · exact ⟨fun h0 => absurd h0 (lt_irrefl 0), fun h0 => absurd h0 hz⟩

/-- Each real root of the radical is simple. -/
theorem radical_derivative_ne_zero (p : ℚ[X]) {z : ℝ} (hz : aeval z (radical p) = 0) :
    aeval z (derivative (radical p)) ≠ 0 :=
  (radical_separable p).aeval_derivative_ne_zero hz

end

end Navier.Semantics.UnitSign.Decision.Search

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.gcd_rootMultiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.gcd_rootMultiplicity

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.radical_associated_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.radical_associated_quotient

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.radical_rootMultiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.radical_rootMultiplicity

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.radical_aeval_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.radical_aeval_eq_zero_iff

/-- info: 'Navier.Semantics.UnitSign.Decision.Search.radical_derivative_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Decision.Search.radical_derivative_ne_zero
