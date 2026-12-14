import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real-Interval Schwarz Failure and Exact Three-Log Relation Elimination

Mechanizes:
1. `realSchwarz_counterexample`: refutation of real-interval `[0, 2]`
   multiplicity-`N` Schwarz decay via `P_N(X) = X^N * (2 - X)^N` (`0 ≤ P_N ≤ 1`
   on `[0, 2]` yet `P_N(1) = 1 > (1/2)^N`).
2. `h1c_three_log_elimination` and `h1c_three_log_abs_bound`: exact algebraic
   elimination of one variable from a 3-log linear form under an integer
   dependence relation `u_1 b_1 + u_2 b_2 + u_3 b_3 = 0`.
-/

namespace Max.Hypotheses.Diophantine.RealSchwarzAndThreeLog

set_option autoImplicit false

/-- Counterexample polynomial `P_N(X) = X^N * (2 - X)^N` on `[0, 2]`. -/
noncomputable def realSchwarzPoly (N : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ N * (Polynomial.C 2 - Polynomial.X) ^ N

/-- Pointwise evaluation `F_N(x) = x^N * (2 - x)^N` of `realSchwarzPoly N`. -/
def realSchwarzWitness (N : ℕ) (x : ℝ) : ℝ :=
  x ^ N * (2 - x) ^ N

lemma realSchwarzPoly_eval (N : ℕ) (x : ℝ) :
    (realSchwarzPoly N).eval x = realSchwarzWitness N x := by
  simp [realSchwarzPoly, realSchwarzWitness]

/-- H4a (Refutation of real-interval `[0, 2]` multiplicity-`N` Schwarz decay):
for every `N ≥ 1`, `P_N(X) = X^N * (2 - X)^N` vanishes to order at least `N` at BOTH
endpoints `0` and `2` (`X^N ∣ P_N` and `(X - 2)^N ∣ P_N`), satisfies `0 ≤ P_N(x) ≤ 1`
for all `x ∈ [0, 2]`, yet `P_N(1) = 1 > (1 / 2)^N`. -/
theorem realSchwarz_counterexample {N : ℕ} (hN : 1 ≤ N) :
    (Polynomial.X ^ N ∣ realSchwarzPoly N) ∧
    ((Polynomial.X - Polynomial.C 2) ^ N ∣ realSchwarzPoly N) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 2 →
      0 ≤ (realSchwarzPoly N).eval x ∧ (realSchwarzPoly N).eval x ≤ 1) ∧
    (1 / 2 : ℝ) ^ N < (realSchwarzPoly N).eval 1 := by
  refine ⟨⟨(Polynomial.C 2 - Polynomial.X) ^ N, rfl⟩, ?_, ?_, ?_⟩
  · refine ⟨(-1 : Polynomial ℝ) ^ N * Polynomial.X ^ N, ?_⟩
    unfold realSchwarzPoly
    have hneg : Polynomial.C (2 : ℝ) - Polynomial.X = (-1) * (Polynomial.X - Polynomial.C 2) := by
      ring
    rw [hneg, mul_pow]
    ring
  · intro x hx0 hx2
    rw [realSchwarzPoly_eval]
    unfold realSchwarzWitness
    rw [← mul_pow]
    have h0 : 0 ≤ x * (2 - x) := mul_nonneg hx0 (by linarith)
    have h1 : x * (2 - x) ≤ 1 := by nlinarith [sq_nonneg (x - 1)]
    exact ⟨pow_nonneg h0 N, pow_le_one₀ h0 h1⟩
  · rw [realSchwarzPoly_eval]
    unfold realSchwarzWitness
    have hval : (1 : ℝ) ^ N * (2 - 1) ^ N = 1 := by norm_num
    rw [hval]
    have hlt : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
    linarith

/-- H4b (Positive H1c exact 3-log relation elimination identity):
any linear relation `u_1 * b_1 + u_2 * b_2 + u_3 * b_3 = 0` eliminates `b_1` exactly. -/
theorem h1c_three_log_elimination {R : Type*} [CommRing R]
    {u1 u2 u3 b1 b2 b3 L1 L2 L3 : R}
    (hrel : u1 * b1 + u2 * b2 + u3 * b3 = 0) :
    u1 * (b1 * L1 + b2 * L2 - b3 * L3) =
      b2 * (u1 * L2 - u2 * L1) - b3 * (u1 * L3 + u3 * L1) := by
  have hb1 : u1 * b1 = -(u2 * b2 + u3 * b3) := by
    calc u1 * b1 = (u1 * b1 + u2 * b2 + u3 * b3) - (u2 * b2 + u3 * b3) := by ring
      _ = 0 - (u2 * b2 + u3 * b3) := by rw [hrel]
      _ = -(u2 * b2 + u3 * b3) := by ring
  calc u1 * (b1 * L1 + b2 * L2 - b3 * L3)
      = (u1 * b1) * L1 + u1 * b2 * L2 - u1 * b3 * L3 := by ring
    _ = -(u2 * b2 + u3 * b3) * L1 + u1 * b2 * L2 - u1 * b3 * L3 := by rw [hb1]
    _ = b2 * (u1 * L2 - u2 * L1) - b3 * (u1 * L3 + u3 * L1) := by ring

/-- H4b (Triangle inequality corollary for eliminated two-log linear forms). -/
theorem h1c_three_log_abs_bound {u1 u2 u3 b1 b2 b3 L1 L2 L3 δ2 δ3 : ℝ}
    (hrel : u1 * b1 + u2 * b2 + u3 * b3 = 0)
    (h2 : |u1 * L2 - u2 * L1| ≤ δ2) (h3 : |u1 * L3 + u3 * L1| ≤ δ3) :
    |u1| * |b1 * L1 + b2 * L2 - b3 * L3| ≤ |b2| * δ2 + |b3| * δ3 := by
  rw [← abs_mul, h1c_three_log_elimination hrel]
  calc |b2 * (u1 * L2 - u2 * L1) - b3 * (u1 * L3 + u3 * L1)|
      ≤ |b2 * (u1 * L2 - u2 * L1)| + |b3 * (u1 * L3 + u3 * L1)| := abs_sub _ _
    _ = |b2| * |u1 * L2 - u2 * L1| + |b3| * |u1 * L3 + u3 * L1| := by
        rw [abs_mul, abs_mul]
    _ ≤ |b2| * δ2 + |b3| * δ3 :=
        add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))

end Max.Hypotheses.Diophantine.RealSchwarzAndThreeLog
