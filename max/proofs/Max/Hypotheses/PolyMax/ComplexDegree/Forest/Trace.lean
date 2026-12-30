import Max.Hypotheses.PolyMax.ComplexDegree.Forest.Spatial
import Max.Hypotheses.PolyMax.ComplexDegree.Forest.Edges

/-! # Constant complex trace of arbitrary forest detectors -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Forest

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Moments

open Lift Distance

variable {n D : ℕ} {ι : Type*} {p : Fin n → Space} {q : Fin n → ℂ}
  {h : Bounded (system p) D} {a b : ι → Fin n} {s : Finset ι}

def edge (a b : ι → Fin n) (L : ι → Ambient →L[ℂ] ℂ) (z : Point n) (i : ι) :=
  L i (lift (z ∘ Sum.inl)) / (radii z (a i) * radii z (b i))

def kernel (a b : ι → Fin n) (s : Finset ι) (L : ι → Ambient →L[ℂ] ℂ) (z : Point n) :=
  ∏ i ∈ s, (1 + edge a b L z i)/2

theorem denominator (a b : ι → Fin n) (s : Finset ι) (r : Fin n → ℂ) :
    (∏ i, r i ^ multiplicity a b s i) = ∏ j ∈ s, r (a j) * r (b j) := by
  simp only [multiplicity,← prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine prod_congr rfl fun j _ => ?_
  simp only [pow_add,prod_mul_distrib]
  simp [pow_ite]

/-- It suffices that the support exceeds the number of factors. There
may be cycles in the support of a single monomial. -/
theorem product_zero (gp : General p) (four : 4 ≤ n) (ha : q ∈ locus h)
    (small : s.card < (vertices a b s).card) (L : ι → Ambient →L[ℂ] ℂ) :
    (∑ z ∈ h.fiber q, ∏ i ∈ s, edge a b L z i) = 0 := by
  obtain ⟨d,cost⟩ := allowance small
  let P := fun x => ∏ i ∈ s, L i x
  have an : AnalyticOnNhd ℂ P Set.univ := fun x _ =>
    analyticAt_fun_prod s fun i _ => (L i).analyticAt x
  have scale (c : ℂ) (x : Ambient) :
      P (c^2 • x) = c^(∑ i, multiplicity a b s i) * P x := by
    simp [P,map_smul,smul_eq_mul,prod_mul_distrib,total_multiplicity,pow_mul]
  simpa only [Moments.trace,monomial,denominator,P,edge,prod_div_distrib] using
    monomial_zero gp four ha cost an scale

/-- An arbitrary homogeneous linear form on the five graph coordinates
is allowed on each edge, including at vertices of unbounded degree. -/
theorem total (gp : General p) (four : 4 ≤ n) (ha : q ∈ locus h)
    (forest : Acyclic a b s) (L : ι → Ambient →L[ℂ] ℂ) :
    Moments.trace h (kernel a b s L) q = (degree n : ℂ) / 2^s.card := by
  simp only [Moments.trace,kernel,prod_div_distrib,prod_const,← sum_div,prod_one_add]
  rw [sum_comm,sum_eq_single ∅]
  · simp [generic_eq gp h ha.1]
  · exact fun t sub ne => product_zero gp four ha
      (forest t (mem_powerset.mp sub) (nonempty_iff_ne_empty.mpr ne)) L
  · simp

end
end Max.Hypotheses.PolyMax.ComplexDegree.Forest
