import Max.Hypotheses.PolyMax.Challenge.Differential
import Max.Hypotheses.PolyMax.Conditioned.Cone

/-! # The narrow double cone, R2.H2.R3.H1

This is the potential formulation from the open-math-agents reduction
R2.H2.R3 of the polynomial Maxwell conjecture. The angular mass criterion
gives exponent one, without any global regularity assumptions.
-/

namespace Max.Hypotheses.PolyMax.Challenge

open Conditioned
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- A linear bound even after dropping the requirement that the reference
site itself meet the significance threshold. -/
theorem cone_linear {n : ℕ} (q : Fin n → ℝ) (a : Fin n → Space) (active : ∃ j, q j ≠ 0) :
    {x ∈ equilibria q a |
      ∃ (p : Fin n) (v : Space) (sg : ℝ), ‖v‖ = 1 ∧ |sg| = 1 ∧
        ∀ i, ((1/1024 : ℝ)/n)*(|q p|/‖x-a p‖^3) ≤ |q i|/‖x-a i‖^3 →
          0 ≤ sg*q i ∧ (15/16 : ℝ)*‖x-a i‖ ≤ |⟪v,x-a i⟫|}.encard ≤ budget n 1 := by
  refine le_trans (Set.encard_mono ?_) (Cone.encard active a 1)
  rintro x ⟨hx,p,v,sg,unit,sign,good⟩
  have eq := mem_iff.mp hx
  exact ⟨eq,Cone.narrow eq.1 p unit sign good⟩

/-- R2.H2.R3.H1 with its original quantifiers and constants in the site test. -/
theorem cone :
    ∃ C d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → Space), (∀ j, q j ≠ 0) →
      {x ∈ equilibria q a |
        ∃ (p : Fin n) (v : Space) (sg : ℝ), ‖v‖ = 1 ∧ |sg| = 1 ∧
          ((1/1024 : ℝ)/n)*(|q p|/‖x-a p‖^3) ≤ |q p|/‖x-a p‖^3 ∧
          ∀ i, ((1/1024 : ℝ)/n)*(|q p|/‖x-a p‖^3) ≤ |q i|/‖x-a i‖^3 →
            0 ≤ sg*q i ∧ (15/16 : ℝ)*‖x-a i‖ ≤ |⟪v,x-a i⟫|}.encard ≤
        (C*n^d : ℕ) := by
  refine ⟨31 * (2464+64084)^3,1,fun n hn q a nz => ?_⟩
  have le := cone_linear q a ⟨⟨0,hn⟩,nz _⟩
  rw [show 31 * (2464+64084)^3 * n^1 = budget n 1 by unfold budget; ring]
  refine le_trans (Set.encard_mono ?_) le
  rintro x ⟨hx,p,v,sg,unit,sign,_,good⟩
  exact ⟨hx,p,v,sg,unit,sign,good⟩

end
end Max.Hypotheses.PolyMax.Challenge
