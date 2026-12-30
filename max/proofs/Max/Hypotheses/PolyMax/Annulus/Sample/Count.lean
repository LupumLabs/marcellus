import Max.Hypotheses.PolyMax.Annulus.Sample.Control
import Max.Hypotheses.PolyMax.Annulus.Sample.Motion
import Max.Hypotheses.PolyMax.Annulus.Rate

/-! # A full path with only sampled denominators -/

namespace Max.Hypotheses.PolyMax.Annulus.Sample

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Fractional

variable {n m k : ℕ} {M a T δ : ℝ} {p : Fin n → Space}
    {u : Fin m ↪ Fin n} {q : Fin n → ℝ}

def budget (n m k : ℕ) (M δ a T : ℝ) :=
  128*(n:ℝ)^3 * Real.exp (4 + 2*a*scaleCost n k M (δ + (n:ℝ)⁻¹ + (m:ℝ)⁻¹) +
    n*fee a T + (T+2*a)*gapCost k M)

/-- The error includes a possible change of one cut membership from
the single-site displacement. The path can be chosen afterwards. -/
theorem displaced (hp : Function.Injective p) (hm : 0 < m)
    (ctrl : Controlled p q u M) (geom : Geometry p M)
    (hd : 0 ≤ δ) (h : Tracks p u δ) (j : Fin m) :
    ∃ d, ∀ {e : Equiv.Perm (Fin n)} {k : ℕ}, QuarticOrder (OneSite.move p (u j) d) e k →
      ∀ {a T : ℝ}, 0 < a → 0 < T →
        ((isolatedLocus p q).ncard : ℝ) ≤ budget n m k M δ a T := by
  obtain ⟨d,check,y,inj,roots⟩ := displace hp (ctrl.active j) (regular hm ctrl geom)
  have pos : 0 ≤ δ + (n:ℝ)⁻¹ + (m:ℝ)⁻¹ := by positivity
  letI := (isolated_equilibria_finite p q).1.fintype
  rw [← Set.fintypeCard_eq_ncard]
  exact ⟨d,fun {_ _} ord {_ _} ha hT =>
    check pos (h.move u.injective j d) ord inj roots ha hT⟩

/-- The number of unsampled labels does not enter as a power of two. -/
theorem count :
    ∃ K : ℕ, ∀ {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
      {u : Fin m ↪ Fin n} {M δ : ℝ}, Function.Injective p → 0 < m →
      Controlled p q u M → Geometry p M → 0 ≤ δ → Tracks p u δ →
      ∃ k : ℕ, k^3 ≤ K*n^2 ∧ ∀ {a T : ℝ}, 0 < a → 0 < T →
        ((isolatedLocus p q).ncard : ℝ) ≤ budget n m k M δ a T := by
  obtain ⟨K,cross⟩ := quartic_ordering
  refine ⟨K,?_⟩
  intro n m p q u M δ hp hm h g hd freq
  let j : Fin m := ⟨0,hm⟩
  obtain ⟨d,check⟩ := displaced hp hm h g hd freq j
  obtain ⟨e,k,hk,ord⟩ := cross _ (OneSite.move p (u j) d)
  exact ⟨k,hk,check ord⟩

end
end Max.Hypotheses.PolyMax.Annulus.Sample
