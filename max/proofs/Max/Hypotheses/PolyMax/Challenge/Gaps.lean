import Max.Hypotheses.PolyMax.Challenge.Gaps.Inputs

/-! # A charge criterion for polynomially many distance intervals

At each selected equilibrium x take a site j maximizing the absolute
inverse-cube mass. Let t be the distance from x to that site, and Q the
signed sum of strengths in the closed ball of radius t about the site.
We ask for |Q| ≥ α |qⱼ| at just one such maximum per point.

The cover costs at most n² (⌈log₂(1/α)⌉₊ + ⌊log₂ n⌋ + 9) labelled
intervals, with unrestricted locations and signs. The finite-family
version `cover` requires no nondegeneracy. `count` applies to marked
parts of a maximizing family. `integer_model` gives a sufficient
hypothesis in terms of the bit length of the strengths alone.

The final implication uses `Transverse.Test 1`. On n+2 sites it
requires comparison with all sizes through n. This is stronger than
the board's transverse counting hypothesis, which first requires a
record through n+1. The relative net condition is also a hypothesis.
The proof gives no lower bound on nonzero signed sums in general.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Gaps

open Electrostatics Record Transverse

set_option autoImplicit false
noncomputable section

variable {n L C d A e : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {B : ℕ → ℕ} {α : ℝ}

theorem relative_model (pos : 0 < α) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {y : Fin (maxCount n) → Space} (inj : Function.Injective y)
    (roots : ∀ a, Nondegenerate p q (y a))
    (peaks : ∀ a, ∃ j, (∀ i, mass p q (y a) i ≤ mass p q (y a) j) ∧
      α * |q j| ≤ |net q (core p j ‖y a-p j‖)|) :
    RadiusModel n (cost n (precision α)) := by
  refine model hp hq inj roots fun a => ?_
  obtain ⟨j,big,live⟩ := peaks a
  exact ⟨j,relative_peak pos big live⟩

/-- A maximizing regular family with the stated relative precision.
The bound on the reciprocal net ratio is 2^L at the selected labels. -/
def Admits (n L : ℕ) : Prop :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (y : Fin (maxCount n) → Space),
    Function.Injective p ∧ (∀ i, q i ≠ 0) ∧ Function.Injective y ∧
    (∀ a, Nondegenerate p q (y a)) ∧ ∀ a, ∃ j, Peak L p q (y a) j

theorem Admits.radius (h : Admits n L) : RadiusModel n (cost n L) := by
  obtain ⟨_,_,_,hp,hq,inj,roots,pk⟩ := h
  exact model hp hq inj roots pk

theorem Admits.bound (h : Admits n L) (test : RadiusTest n B) (hn : 2 ≤ n) :
    maxCount n ≤ 2 * (n^2 * (L + Nat.log 2 n + 9)) * B (n+2) :=
  test.model hn h.radius

private theorem cost_le (hn : 2 ≤ n) (A e : ℕ) :
    cost n (A*n^e) ≤ (A+10)*n^(2 + max 1 e) := by
  have h : 0 < n := by omega
  have le : n ≤ n^max 1 e := by
    simpa only [pow_one] using Nat.pow_le_pow_right h (le_max_left 1 e)
  have inc := Nat.mul_le_mul_left A (Nat.pow_le_pow_right h (le_max_right 1 e))
  have log := Nat.log_le_self 2 n
  rw [cost,pow_add,mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [add_mul]
  omega

/-- The exponent loses two powers for the pairs of labels and the
larger of one and the precision exponent for the scale intervals. -/
theorem power (test : Test 1 (fun n => C*n^d))
    (live : ∀ n, 2 ≤ n → Admits n (A*n^e)) :
    Bound (fun n => (maxCount 1 + 2*(A+10)*C*2^d)*n^(2 + max 1 e + d)) := by
  refine Transverse.power test fun n hn => ?_
  obtain ⟨p,q,y,hp,hq,inj,roots,m,le,rest⟩ := (live n hn).radius
  exact ⟨p,q,y,hp,hq,inj,roots,m,le.trans (cost_le hn A e),rest⟩

end
end Max.Hypotheses.PolyMax.Challenge.Gaps
