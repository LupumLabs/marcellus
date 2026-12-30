import Max.Hypotheses.PolyMax.Challenge.Low
import Max.Hypotheses.PolyMax.Challenge.Neutral

/-! # Which counts occur under the hypotheses of Polynomial Maxwell?

At every positive site count all counts through the neutral maximum
occur. Above it, precisely the counts of the unrestricted maximum's
parity occur. The proof uses
neutral paths with nonzero dipole, but the conclusion imposes no
condition at infinity. Collinear interpolation supplies the low counts.
-/

namespace Max.Hypotheses.PolyMax.Challenge

open Electrostatics Path

set_option autoImplicit false
noncomputable section

variable {n k : ℕ}

/-- The physical hypotheses of the challenge, with an exact count. -/
def Attainable (n k : ℕ) : Prop :=
  ∃ (q : Fin n → ℝ) (p : Fin n → Space), Function.Injective p ∧ (∀ i, q i ≠ 0) ∧
    (∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) ∧
    (equilibria q p).encard = k

def Allowed (n k : ℕ) : Prop :=
  k ≤ maxCount n ∧ (k ≤ Neutral.maximum n ∨ (k+1)%2 = n%2)

theorem Attainable.allowed (a : Attainable n k) : Allowed n k := by
  obtain ⟨q,p,hp,hq,reg,card⟩ := a
  have good (x) (h : Equilibrium p q x) :=
    mem_nondegenerate_iff.mp ⟨mem_iff.mpr h,reg x (mem_iff.mpr h)⟩
  refine ⟨ENat.coe_le_coe.mp (card.ge.trans (le_maxCount hp hq reg)),?_⟩
  by_cases net : ∑ i, q i = 0
  · exact .inl (ENat.coe_le_coe.mp (card.ge.trans ((Fixed.regular_le hp good).trans
      (ENat.coe_le_coe.mpr (Neutral.le_maximum hq net)))))
  obtain ⟨S,all,par⟩ := regular_parity hp hq net good
  rw [← all,Set.encard_coe_eq_coe_finsetCard,Nat.cast_inj] at card
  exact .inr (card ▸ par)

theorem Path.AtCount.attainable {C : Certificate n k} (h : AtCount (sites C,charges C) k)
    (valid : C.Valid) : Attainable n k :=
  ⟨charges C,sites C,latticeSite_injective.comp valid.2.1,
    fun i => Int.cast_ne_zero.mpr (valid.2.2.1 i),
    fun x hx => (mem_nondegenerate_iff.mpr (h.reg x (mem_iff.mp hx))).2,h.count⟩

/-- The full count follows from the analytic proof, separately from
the decidable lower-bound check on the certificate. -/
theorem Allowed.certify (hn : 0 < n) (a : Allowed n k) :
    ∃ C : Certificate n k, C.Valid ∧ AtCount (sites C,charges C) k := by
  by_cases small : k < n
  · obtain ⟨C,v,r,_⟩ := Axial.below small
    exact ⟨C,v,r⟩
  by_cases par : (k+1)%2 = n%2
  · obtain ⟨C,g⟩ := (certified_spectrum 0 (n := n) (m := k) (by omega)).mpr
      ⟨by omega,a.1,par⟩
    exact ⟨C,g.valid,g.position.nondegenerate,g.count⟩
  have le := a.2.resolve_right par
  have two : 2 ≤ n := by
    by_contra! bad
    obtain rfl : n = 1 := by omega
    rw [Neutral.maximum_one] at le
    omega
  obtain ⟨C,g⟩ := (Neutral.certified_spectrum (k := k) two 0).mpr
    ⟨by omega,le,by omega⟩
  exact ⟨C,g.valid,g.realizes.toAtCount⟩

theorem exact_spectrum (hn : 0 < n) : Attainable n k ↔ Allowed n k := by
  refine ⟨Attainable.allowed,fun h => ?_⟩
  obtain ⟨C,v,r⟩ := h.certify hn
  exact r.attainable v

theorem integral_spectrum (hn : 0 < n) :
    Attainable n k ↔ ∃ C : Certificate n k, C.Valid ∧ AtCount (sites C,charges C) k := by
  refine ⟨fun h => h.allowed.certify hn,?_⟩
  rintro ⟨C,v,r⟩
  exact r.attainable v

end
end Max.Hypotheses.PolyMax.Challenge
