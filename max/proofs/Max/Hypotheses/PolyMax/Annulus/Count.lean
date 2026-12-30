import Max.Hypotheses.PolyMax.Annulus.Ordering
import Max.Hypotheses.PolyMax.Annulus.Regular
import Max.Hypotheses.PolyMax.OneSite
import Max.Hypotheses.PolyMax.Lift

/-! # Isolated Maxwell equilibria from selected controlled labels

One displaced active site suffices. The ordering is chosen for the
displaced sites, so no stability of a particular path is required. -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Electrostatics

/-- Preserve the whole isolated count and any open constraint on the
sites by moving one designated active charge. -/
theorem displace {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
    (hp : Function.Injective p) (active : q j ≠ 0)
    {P : (Fin n → Space) → Prop} (near : ∀ᶠ w in 𝓝 p, P w) :
    ∃ d, P (OneSite.move p j d) ∧ ∃ y : isolatedLocus p q → Space,
      Function.Injective y ∧ ∀ i, Nondegenerate (OneSite.move p j d) q (y i) := by
  have cont : Continuous (OneSite.move p j) :=
    continuous_pi fun i => OneSite.continuous_move p j i
  have tend : Tendsto (OneSite.move p j) (𝓝 0) (𝓝 p) := by
    simpa only [OneSite.move_zero] using (cont.continuousAt (x := 0)).tendsto
  obtain ⟨δ,pos,ball⟩ := Metric.eventually_nhds_iff.mp (tend.eventually near)
  obtain ⟨d,_,hd,_,_,y,inj,roots⟩ :=
    OneSite.regularize_in hp active pos (D := univ) (fun _ _ => univ_mem)
  have reg := ball (y := d) (by simpa only [dist_zero_right] using hd)
  exact ⟨d,reg,y,inj,fun i => (roots i).2⟩

/-- Select the displaced site first. The order can be chosen after
the small displacement, or inherited from the original array. -/
theorem Controlled.displaced {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {u : Fin m ↪ Fin n} {M : ℝ} (h : Controlled p q u M)
    (hp : Function.Injective p) (j : Fin m) :
    ∃ d, ∀ (e : Equiv.Perm (Fin m)) (k : ℕ),
      Ordered (OneSite.move p (u j) d ∘ u) e k →
      ((isolatedLocus p q).ncard : ℝ) ≤ budget n m k M := by
  have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
  have hn : 0 < n := Nat.zero_lt_of_lt (u j).isLt
  obtain ⟨d,reg,y,inj,roots⟩ := displace hp (h.active j) (h.regular hn hm)
  letI := (isolated_equilibria_finite p q).1.fintype
  refine ⟨d,fun e k ord => ?_⟩
  rw [← Set.fintypeCard_eq_ncard]
  exact reg e k ord inj roots

/-- Each controlled label contributes to the sign saving, even if other
strengths are arbitrarily small or vanish. The constant is universal. -/
theorem count :
    ∃ K : ℕ, ∀ {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
      {u : Fin m ↪ Fin n} {M : ℝ}, 0 < m → Function.Injective p → Controlled p q u M →
      ∃ k : ℕ, k^3 ≤ K * m^2 ∧ ((isolatedLocus p q).ncard : ℝ) ≤ budget n m k M := by
  obtain ⟨K,cross⟩ := ordering
  refine ⟨K,?_⟩
  intro n m p q u M hm hp h
  let j : Fin m := ⟨0,hm⟩
  obtain ⟨d,upper⟩ := h.displaced hp j
  obtain ⟨e,k,le,ord⟩ := cross _ (OneSite.move p (u j) d ∘ u)
  exact ⟨k,le,upper e k ord⟩

end
end Max.Hypotheses.PolyMax.Annulus
