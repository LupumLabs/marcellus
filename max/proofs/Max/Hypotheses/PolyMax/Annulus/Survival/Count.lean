import Max.Hypotheses.PolyMax.Annulus.Survival.Regular
import Max.Hypotheses.PolyMax.Annulus.Survival.Extract
import Max.Hypotheses.PolyMax.OneSite
import Max.Hypotheses.PolyMax.Lift

/-! # A linear saving in the sign exponent from a single anchor -/

namespace Max.Hypotheses.PolyMax.Annulus.Survival

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Electrostatics

private theorem width (B : ℕ) :
    ∃ k : ℕ, 2 ≤ k ∧ 2 ≤ (k - 1 : ℕ) * fraction B := by
  obtain ⟨l,hl⟩ := exists_nat_ge (2 / fraction B)
  refine ⟨l+2,by omega,?_⟩
  exact (div_le_iff₀ (fraction_pos B)).mp (hl.trans (by exact_mod_cast
    (show l ≤ l + 2 - 1 by omega)))

/-- The controlled label can depend on the array. Every other strength
may be arbitrarily small, even zero. -/
theorem count (B : ℕ) :
    ∃ c X₀ : ℝ, 0 < c ∧ ∀ {n : ℕ} {X M : ℝ} {p : Fin n → Space} {q : Fin n → ℝ}
      {o : Fin n}, 2 ≤ X → X₀ ≤ X → X^1024 ≤ (n:ℝ) → M^800 ≤ X^B →
      Function.Injective p → Anchor p q o M →
      ∃ m : ℕ, c*n ≤ (m:ℝ) ∧ ((isolatedLocus p q).ncard : ℝ) ≤ budget n m B := by
  obtain ⟨k,hk,large⟩ := width B
  obtain ⟨c,X₀,pos,groups⟩ := Blocks.extract B k (by omega)
  refine ⟨c,X₀,pos,?_⟩
  intro n X M p q o hx hT hn cover hp h
  have cont : Continuous (OneSite.move p o) :=
    continuous_pi fun i => OneSite.continuous_move p o i
  have tend : Tendsto (OneSite.move p o) (𝓝 0) (𝓝 p) := by
    simpa only [OneSite.move_zero] using (cont.continuousAt (x := 0)).tendsto
  obtain ⟨δ,hδ,ball⟩ := Metric.eventually_nhds_iff.mp
    (tend.eventually (Anchor.regular h hx cover hk large))
  obtain ⟨d,_,hd,_,_,y,inj,roots⟩ :=
    OneSite.regularize_in hp (show q o ≠ 0 from h.active 0) hδ
      (D := univ) (fun _ _ => univ_mem)
  obtain ⟨m,g,size,ok⟩ := groups hx hT hn (OneSite.move p o d) o
  letI := (isolated_equilibria_finite p q).1.fintype
  refine ⟨m,size,?_⟩
  rw [← Set.fintypeCard_eq_ncard]
  exact ball (y := d) (by simpa only [dist_zero_right] using hd) ok inj (fun i => (roots i).2)

end
end Max.Hypotheses.PolyMax.Annulus.Survival
