import Max.Hypotheses.PolyMax.Regular

/-! # The integer-input counting problem -/

namespace Max.Hypotheses.PolyMax

open Electrostatics

set_option autoImplicit false
noncomputable section

def latticeSite (v : Fin 3 → ℤ) : Space :=
  WithLp.toLp 2 (fun k => (v k : ℝ))

theorem latticeSite_injective : Function.Injective latticeSite := by
  intro u v eq
  funext k
  have h : (u k : ℝ) = v k := congrArg (fun z : Space => z k) eq
  exact_mod_cast h

/-- Count arbitrary finite families of regular roots for integer data.
The roots themselves are real and need not have rational coordinates. -/
def IntegerBound (B : ℕ → ℕ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    (p : I → Fin 3 → ℤ) (q : I → ℤ) (x : J → Space),
    Function.Injective p → (∀ i, q i ≠ 0) → Function.Injective x →
    (∀ j, Nondegenerate (latticeSite ∘ p) (fun i => (q i : ℝ)) (x j)) →
    Fintype.card J ≤ B (Fintype.card I)

end
end Max.Hypotheses.PolyMax
