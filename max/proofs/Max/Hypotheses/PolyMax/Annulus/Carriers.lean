import Max.Hypotheses.PolyMax.Annulus.Carriers.Displace
import Max.Hypotheses.PolyMax.Annulus.Carriers.Order
import Max.Hypotheses.PolyMax.Annulus.Rate

/-! # Polynomial bounds for sites on a bounded number of rational curves -/

namespace Max.Hypotheses.PolyMax.Annulus.Carriers

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n m r d A : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {u : Fin m ↪ Fin n} {M : ℝ}

/-- The exponent depends on the number and degrees of the charts,
independently of the number of samples and of their parameter values. -/
def exponent (r d : ℕ) := 18 + 1200 * (r * (4*d+1) + 1)

/-- Every uncontrolled label costs a factor of two. The roots being
counted need not lie on any of the curves. -/
theorem Covered.count (cover : Covered (p ∘ u) r d) (hm : 0 < m)
    (hp : Function.Injective p) (h : Controlled p q u M) :
    ((isolatedLocus p q).ncard : ℝ) ≤ 2^(n-m) * M^(exponent r d) := by
  obtain ⟨e,ord⟩ := cover.ordered
  exact (ord.count hm hp h).trans (budget_le_power _ _ h.two h.size)

/-- Polynomial growth under a polynomial scale bound, for signed charges.
This counts all isolated equilibria, including singular points. -/
theorem Covered.power (cover : Covered p r d) (hn : 0 < n)
    (hp : Function.Injective p) (h : Controlled p q (Function.Embedding.refl _) M)
    (scale : M ≤ (n:ℝ)^A) :
    (isolatedLocus p q).encard ≤ (n^(A * exponent r d) : ℕ) := by
  have b := Covered.count (u := Function.Embedding.refl _) cover hn hp h
  rw [tsub_self,pow_zero,one_mul] at b
  refine Set.encard_le_coe_iff_finite_ncard_le.mpr ⟨(isolated_equilibria_finite _ _).1,?_⟩
  rw [pow_mul]
  exact_mod_cast b.trans (pow_le_pow_left₀ h.positive.le scale _)

end
end Max.Hypotheses.PolyMax.Annulus.Carriers
