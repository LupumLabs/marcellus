import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Law

/-! # The surviving monomials are permutations -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset

variable {n D : ℕ} {p : Fin n → Space} {a : Fin n → ℂ}
  {h : Bounded (Lift.system p) D} {u : Fin n → Fin n}

def monomial (u : Fin n → Fin n) (r : Fin n → ℂ) := ∏ i, r (u i) / r i

theorem product_switch (r : Fin n → ℂ) (j : Fin n) :
    ∏ i, Path.flip (switch j) r i = -∏ i, r i := by
  rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase _ r (mem_univ j)]
  have rest : (∏ i ∈ univ.erase j, Path.flip (switch j) r i) = ∏ i ∈ univ.erase j, r i :=
    prod_congr rfl fun i hi => by simp [Path.flip,switch,(mem_erase.mp hi).1]
  rw [rest]
  simp [Path.flip,switch]

private def numerator (u : Fin n → Fin n) (r : Fin n → ℂ) : ℂ :=
  ∏ i, r (u i) * r i

private theorem balanced (u : Fin n → Fin n) : Form (numerator u) where
  analytic r _ := by
    have proj (i) : AnalyticAt ℂ (fun v : Fin n → ℂ => v i) r :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt r
    exact analyticAt_fun_prod univ fun i _ => (proj (u i)).mul (proj i)
  homogeneous c r := by
    simp only [numerator,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,
      card_univ,Fintype.card_fin]
    rw [mul_comm 2 n,pow_mul]
    ring

private theorem ratio (u : Fin n → Fin n) (r : Fin n → ℂ) :
    quotient (numerator u) r = monomial u r := by
  rw [quotient,numerator,← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : r i = 0
  · simp [h]
  field_simp

theorem monomial_test {M : ℝ} (m : Fractional.Geometry p M) (u : Fin n → Fin n) :
    Test p (fun z => monomial u (Lift.radii z)) := by
  have eq : (fun z => monomial u (Lift.radii z)) = evaluate (numerator u) :=
    funext fun _ => (ratio u _).symm
  rw [eq]
  exact (balanced u).test m

theorem missing (gp : General p) (ha : a ∈ locus h) {j : Fin n} (miss : ∀ i, u i ≠ j) :
    ∑ z ∈ h.fiber a, monomial u (Lift.radii z) = 0 := by
  have vanish := (balanced u).vanish gp ha (switch j)
  have eq : (∑ z ∈ h.fiber a, monomial u (Lift.radii z)) = trace h (evaluate (numerator u)) a :=
    sum_congr rfl fun _ _ => (ratio u _).symm
  rw [eq]
  apply vanish
  intro r _
  have same (i) : Path.flip (switch j) r (u i) = r (u i) := by simp [Path.flip,switch,miss]
  rw [ratio,ratio,monomial,monomial,prod_div_distrib,prod_div_distrib,product_switch]
  simp only [same,div_neg_eq_neg_div]

theorem permutation (gp : General p) (ha : a ∈ locus h) (e : Equiv.Perm (Fin n)) :
    ∑ z ∈ h.fiber a, monomial e (Lift.radii z) = (degree n : ℂ) := by
  have each (z) (hz : z ∈ h.fiber a) : monomial e (Lift.radii z) = 1 := by
    rw [monomial,prod_div_distrib,Equiv.prod_comp e,div_self]
    exact prod_ne_zero_iff.mpr fun i _ => Lift.nonzero ((h.mem).mp hz).root i
  rw [sum_congr rfl each,sum_const,generic_eq gp h ha.1,nsmul_eq_mul,mul_one]

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
