import Max.Hypotheses.PolyMax.Projective.Perturb.Pattern
import Mathlib.Order.Filter.Curry

/-! # A common perturbation controls the entire collision pattern -/

namespace Max.Hypotheses.PolyMax.Projective.Perturb

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Metric
open scoped Classical

variable {n b : ℕ} {d w c : Fin n → ℝ} {r : Fin b → ℝ}
  {y z a : Fin b → ℂ} {l : Fin b → ℕ} {ε δ : ℝ}
  {S : Finset (Fin b → ℂ)} {k : ℕ} {e : Fin b → Fin k}
  {v : Fin k → ℂ} {c' : Fin n → ℝ}

private theorem simultaneous {E : Type*} {F : Filter E}
    {P : ∀ {k : ℕ}, (Fin b → Fin k) → E → Prop}
    (h : ∀ {k} (e : Fin b → Fin k), Function.Surjective e → ∀ᶠ x in F, P e x) :
    ∀ᶠ x in F, ∀ {k} (e : Fin b → Fin k), Function.Surjective e → P e x := by
  have hh : ∀ᶠ x in F, ∀ k : Fin (b+1), ∀ e : Fin b → Fin k,
      Function.Surjective e → P e x := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun e => ?_
    by_cases sur : Function.Surjective e
    · exact (h e sur).mono fun _ hx _ => hx
    exact Eventually.of_forall fun _ hs => (sur hs).elim
  filter_upwards [hh] with x hx k e sur
  have le := Fintype.card_le_of_surjective e sur
  rw [Fintype.card_fin,Fintype.card_fin] at le
  exact hx ⟨k,Nat.lt_succ_of_le le⟩ e sur

/-- A label records the branch chosen near the original value. Distinct words
give the count of injective ordered roots even when the original slots coincide. -/
theorem injective_window (hd : Function.Injective d) (nc : ∃ j, c j ≠ 0)
    (hr : ∀ i, 0 ≤ r i) (hn : NoPole d z) (eq : system d c r z = 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ c' in 𝓝 c, RegularMerges d c' r →
      ∀ S, Fiber d c' r S →
        ((window S z δ).filter Function.Injective).card =
        ((words z (rowOrder d (weights d c r z))).filter Function.Injective).card := by
  let W := words z (rowOrder d (weights d c r z))
  let P := fun {k : ℕ} (e : Fin b → Fin k) (p : ℝ × (Fin n → ℝ)) =>
    RegularMerges d p.2 r → ∀ S, Fiber d p.2 r S →
      ((window S z p.1).filter fun y => Setoid.ker e ≤ Setoid.ker y).card =
      (W.filter fun y => Setoid.ker e ≤ Setoid.ker y).card
  have all := simultaneous (P := @P) (F := (𝓝[>] (0 : ℝ)).curry (𝓝 c))
    (fun {_} _ sur => pattern sur hd nc hr hn eq)
  rw [eventually_curry_iff] at all
  filter_upwards [all] with δ near
  filter_upwards [near] with c' h good S g
  exact Pattern.distinct_card _ _ fun e sur => h e sur good S g

end
end Max.Hypotheses.PolyMax.Projective.Perturb
