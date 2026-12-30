import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Exceptional

/-! # The primitive three-logarithm estimate

The large valuation alternative yields a short relation. A fresh permutation
moves a nonzero coefficient of this relation to the pivot, independently of
the unit coordinate used to form the original determinant. The two-logarithm
bound then closes the exceptional case with the same integer parameter n.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Quartic

open Pullback Powered
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

variable {p s n B : ℕ} {γ a c : Triple}

theorem model (m : Model p s γ) (e : Relabel.Perm) : Model p s (γ ∘ e) := by
  obtain ⟨q, h⟩ := m.detect
  refine ⟨m.prime, m.depth, m.even, fun i => m.large (e i), fun i => m.principal (e i),
    by rw [Relabel.prod]; exact m.prod, fun i => m.largest (e i), q ∘ e, ?_⟩
  intro i
  obtain ⟨hp, hd, hn⟩ := h (e i)
  exact ⟨hp, hd, fun j hj => hn (e j) (e.injective.ne hj)⟩

theorem permute (γ c : Triple) (e : Relabel.Perm) :
    Form.value (γ ∘ e) (c ∘ e) = Form.value γ c := by
  simpa only [Form.value, Function.comp_apply, Fin.prod_univ_three] using
    Equiv.prod_comp e (fun j => (γ j : ℚ) ^ c j)

theorem exceptional (S : RealLogSpec) (m : Model p s γ) (hn : 20 ≤ n) (hb : 0 < B)
    (ceil : S.L (2 * B) ≤ n) (bound : vecInfNorm c ≤ B) (hc : IsPrimitive3 c)
    (ha : a ≠ 0) (ort : Orthogonal a c) (short : vecInfNorm a < 50000 * n) :
    padicValRat p (Form.value γ c - 1) < (s : ℤ) * 160000000000000000 * n ^ 4 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! bad
    exact ha (funext bad)
  let e : Relabel.Perm := Equiv.swap i 2
  have u : (a ∘ e) 2 ≠ 0 := by simpa [e] using hi
  have h := Exceptional.fixed S (model m e) hn hb ceil (by rwa [Relabel.norm])
    (Relabel.primitive hc e) u (Relabel.orthogonal ort e) (by rwa [Relabel.norm])
  rwa [permute] at h

theorem primitive (S : RealLogSpec) (m : Model p s γ) (hn : 20 ≤ n) (hb : 0 < B)
    (ceil : S.L (2 * B) ≤ n) (bound : vecInfNorm c ≤ B) (hc : IsPrimitive3 c) :
    padicValRat p (Form.value γ c - 1) < (s : ℤ) * 160000000000000000 * n ^ 4 := by
  rcases alternative S m hn hb ceil bound hc with small | ⟨a, ha, ort, short⟩
  · refine small.trans_le (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · exact mul_le_mul_of_nonneg_left (by norm_num) (Int.natCast_nonneg s)
    exact pow_le_pow_right₀ (by omega) (by decide)
  exact exceptional S m hn hb ceil bound hc (Exceptional.nonzero ha) ort short

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Quartic
