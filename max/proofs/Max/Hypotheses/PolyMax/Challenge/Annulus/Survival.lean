import Max.Hypotheses.PolyMax.Challenge.Annulus.Grid
import Max.Hypotheses.PolyMax.Annulus.Survival

/-! # Polynomial grid height alone excludes a base of two -/

namespace Max.Hypotheses.PolyMax.Challenge

open Filter Topology Set
open Annulus.Distance

set_option autoImplicit false
noncomputable section

namespace Grid

open Annulus.Survival

/-- At polynomial grid height, no choice of real strengths can attain
the exponential rate of the full complex degree. Only one nonzero charge
is required. -/
theorem below_two (A : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.log 2 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {b : Fin n → Fin 3 → ℤ} {q : Fin n → ℝ}, Function.Injective b →
        GeneralPosition (latticeSite ∘ b) → (∀ i j, |(b i j : ℝ)| ≤ (n:ℝ)^A) →
        (∃ i, q i ≠ 0) → (isolatedLocus (latticeSite ∘ b) q).encard ≤
          (⌊Real.exp ((Real.log 2 - δ)*n)⌋₊ : ℕ) := by
  obtain ⟨δ,pδ,less,cmp⟩ := Annulus.Survival.below_two ((A+1)*50)
  refine ⟨δ,pδ,less,?_⟩
  filter_upwards [cmp,eventually_ge_atTop 4] with n upper hn b q hb gp coords act
  obtain ⟨l,hl⟩ := act
  obtain ⟨o,_,maximal⟩ := Finset.exists_max_image Finset.univ (fun i => |q i|)
    ⟨l,Finset.mem_univ _⟩
  have ha : q o ≠ 0 := abs_pos.mp ((abs_pos.mpr hl).trans_le (maximal _ (Finset.mem_univ l)))
  have one : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  let H := (n:ℝ)^(A+1)
  have size : (n:ℝ) ≤ H := le_self_pow₀ one (by omega)
  have grid (i j) : |(b i j:ℝ)| ≤ H := (coords i j).trans (pow_le_pow_right₀ one (by omega))
  have spread (i) : |q i| ≤ H * |q o| :=
    (maximal i (Finset.mem_univ _)).trans (le_mul_of_one_le_left (abs_nonneg _) (one.trans size))
  have h : Anchor (latticeSite ∘ b) q o (H^50) :=
    controlled hn gp size grid (fun _ => ha) (fun i _ => spread i)
  exact upper (latticeSite_injective.comp hb) h (pow_mul _ _ _).ge

end Grid

end
end Max.Hypotheses.PolyMax.Challenge
