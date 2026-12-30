import Max.Hypotheses.PolyMax.Sheet.Orthant.Discrepancy

/-! # From signed discrepancy to a count on the positive ratio graph

For any finite sample of the softened distance graph, weights equal to
one on the positive orthant are arbitrary elsewhere. A uniform bound
for weighted polynomial signs of logarithmic bidegree bounds the number
of positive-orthant samples up to a factor of three halves.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Orthant

open Relative Finset
open Bidegree (Degree level)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {J : Type*} [Fintype J] {z : J → Point j}
    {p : Fin n → Space} {t C : ℝ}

/-- Exact cost of the four-sign expansion, including any ties. -/
theorem count_sharp (ht : 0 < t) (graph : ∀ k, ∃ s x, z k = lift p j t s x)
    (w : J → ℝ) (one : ∀ k, (∀ i, 0 < v j (z k) i) → w k = 1)
    (bound : Discrepancy z w (4*order n,16*order n) C) :
    (∑ k, if ∀ i, 0 < v j (z k) i then (1:ℝ) else 0) ≤ 3*C/2 := by
  obtain ⟨T,A,B,Q,dT,dA,dB,dQ,formula⟩ := detector p ht j
  let τ (k : J) := strict (T (z k))
  let a (k : J) := strict (A (z k))
  let b (k : J) := strict (B (z k))
  let c (k : J) := strict (Q (z k))
  let L (f : J → ℝ) := ∑ k, w k * ((1 + τ k) * f k)
  let I (k : J) := if ∀ i, 0 < v j (z k) i then (1:ℝ) else 0
  have identity : 8 * (∑ k, I k) = 2 * L 1 + L a + L b + L (c*a) - L (c*b) := by
    unfold L
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    have value : 8 * I k =
        (1 + τ k) * (2 + a k + b k + c k * a k - c k * b k) := by
      unfold I τ a b c
      obtain ⟨s,x,hx⟩ := graph k
      rw [hx]
      exact formula s x
    have keep : w k * I k = I k := by
      by_cases pos : ∀ i, 0 < v j (z k) i
      · simp [one k pos]
      simp [I,pos]
    simp only [Pi.one_apply,Pi.mul_apply]
    linear_combination w k * value - 8 * keep
  have le := exponent_le n
  have pos : 0 < order n := by unfold order; omega
  have τ' := realize z dT
  have a' := realize z dA
  have b' := realize z dB
  have c' := realize z dQ
  have h₁ : |L 1| ≤ 2*C :=
    bound.mask τ' Realizes.one (by constructor <;> simp; omega)
  have h₂ : |L a| ≤ 2*C := bound.mask τ' a' (by constructor <;> simp <;> omega)
  have h₃ : |L b| ≤ 2*C := bound.mask τ' b' (by constructor <;> simp <;> omega)
  have h₄ : |L (c*a)| ≤ 2*C :=
    bound.mask τ' (c'.mul a') (by constructor <;> simp <;> omega)
  have h₅ : |L (c*b)| ≤ 2*C :=
    bound.mask τ' (c'.mul b') (by constructor <;> simp <;> omega)
  change (∑ k, I k) ≤ _
  linarith only [identity,(abs_le.mp h₁).2,(abs_le.mp h₂).2,(abs_le.mp h₃).2,
    (abs_le.mp h₄).2,(abs_le.mp h₅).1]

/-- A discrepancy budget on all sheets controls the count on one sheet. -/
theorem count (ht : 0 < t) (graph : ∀ k, ∃ s x, z k = lift p j t s x)
    (w : J → ℝ) (one : ∀ k, (∀ i, 0 < v j (z k) i) → w k = 1)
    (bound : ∀ P ∈ level Spatial (Ratio j) (4*order n,16*order n),
      (∀ k, P (z k) ≠ 0) → |∑ k, w k * (if 0 < P (z k) then (1:ℝ) else -1)| ≤ C) :
    (∑ k, if ∀ i, 0 < v j (z k) i then (1:ℝ) else 0) ≤ 2*C := by
  have pos := (abs_nonneg _).trans (bound _ (Bidegree.constant 1 _) fun _ => one_ne_zero)
  exact (count_sharp ht graph w one bound).trans (by linarith)

end
end Max.Hypotheses.PolyMax.Sheet.Orthant
