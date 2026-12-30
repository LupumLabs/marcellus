import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Packed

/-! # Clearing three denominators before the integer sign test

Every variable is represented by an integer polynomial divided by another.
Products add denominator exponents. Sums use the coordinatewise maximum to
avoid large spurious degrees. The real inputs are related to the polynomial
numerators by multiplication, so positivity of the denominators is only used
at the final sign transfer.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PackedExpr

open Packed

set_option autoImplicit false

/-- Expressions in the contact square h, horizontal parameter u and test square z. -/
inductive E where
  | h | u | z
  | lit : ℕ → E
  | add : E → E → E
  | neg : E → E
  | mul : E → E → E
  | pow : E → ℕ → E

instance (n : ℕ) : OfNat E n := ⟨E.lit n⟩
instance : Add E := ⟨E.add⟩
instance : Neg E := ⟨E.neg⟩
instance : Sub E := ⟨fun x y => E.add x (E.neg y)⟩
instance : Mul E := ⟨E.mul⟩
instance : Pow E ℕ := ⟨E.pow⟩

/-- Three numerators and three denominators in a rational parametrization. -/
structure Context where
  a : Info
  b : Info
  c : Info
  x : Info
  y : Info
  z : Info

/-- Denominator exponents and cleared numerator of the result. -/
structure Fraction where
  d : D
  p : Info

/-- The denominator raised to a triple of exponents. -/
def factor (b : ℕ) (g : Context) (d : D) : Info :=
  power b g.x d.1 * power b g.y d.2.1 * power b g.z d.2.2

/-- Raise a numerator to a given common denominator. -/
def raise (b : ℕ) (g : Context) (r : Fraction) (d : D) : Info :=
  r.p * factor b g (d - r.d)

/-- Addition with a common denominator. -/
def plus (b : ℕ) (g : Context) (r s : Fraction) : Fraction :=
  let d := r.d ⊔ s.d
  ⟨d, raise b g r d + raise b g s d⟩

/-- A power in the fraction representation. -/
def times (b : ℕ) (r : Fraction) : ℕ → Fraction
  | 0 => ⟨0, term b 1 0⟩
  | n + 1 => ⟨(times b r n).d + r.d, (times b r n).p * r.p⟩

/-- Evaluation in the fraction representation. -/
def compile (b : ℕ) (g : Context) : E → Fraction
  | .h => ⟨(1, 0, 0), g.a⟩
  | .u => ⟨(0, 1, 0), g.b⟩
  | .z => ⟨(0, 0, 1), g.c⟩
  | .lit a => ⟨0, term b a 0⟩
  | .add x y => plus b g (compile b g x) (compile b g y)
  | .neg x => ⟨(compile b g x).d, -(compile b g x).p⟩
  | .mul x y => ⟨(compile b g x).d + (compile b g y).d, (compile b g x).p * (compile b g y).p⟩
  | .pow x n => times b (compile b g x) n

noncomputable section

/-- Ordinary real evaluation of the same syntax. -/
def eval (t : Args) : E → ℝ
  | .h => t.1
  | .u => t.2.1
  | .z => t.2.2
  | .lit a => if a = 1 then 1 else a
  | .add x y => eval t x + eval t y
  | .neg x => -eval t x
  | .mul x y => eval t x * eval t y
  | .pow x n => eval t x ^ n

/-- Componentwise correctness of all input polynomials. -/
structure Realizes (b : ℕ) (g : Context) (v t w : Args) : Prop where
  a : Correct b v (t.1 * w.1) g.a
  u : Correct b v (t.2.1 * w.2.1) g.b
  c : Correct b v (t.2.2 * w.2.2) g.c
  x : Correct b v w.1 g.x
  y : Correct b v w.2.1 g.y
  z : Correct b v w.2.2 g.z

/-- Correctness after clearing denominators. -/
def Matches (b : ℕ) (v w : Args) (x : ℝ) (r : Fraction) : Prop :=
  Correct b v (x * value w r.d) r.p

variable {b : ℕ} {g : Context} {v t w : Args} {x y : ℝ} {r s : Fraction}

private theorem eval_add (w : Args) (d e : D) :
    value w (d + e) = value w d * value w e := by
  simp [value, pow_add]; ring

theorem Realizes.factor_correct (a : Realizes b g v t w) (d : D) :
    Correct b v (value w d) (factor b g d) :=
  ((a.x.pow d.1).mul (a.y.pow d.2.1)).mul (a.z.pow d.2.2)

theorem Matches.raise (a : Realizes b g v t w) (h : Matches b v w x r)
    {d : D} (le : r.d ≤ d) : Correct b v (x * value w d) (raise b g r d) := by
  have e : r.d + (d - r.d) = d := Prod.ext (Nat.add_sub_of_le le.1)
    (Prod.ext (Nat.add_sub_of_le le.2.1) (Nat.add_sub_of_le le.2.2))
  unfold Matches at h
  have k := h.mul (a.factor_correct (d - r.d))
  rw [mul_assoc, ← eval_add, e] at k
  exact k

theorem Matches.add (a : Realizes b g v t w) (h : Matches b v w x r)
    (k : Matches b v w y s) : Matches b v w (x + y) (plus b g r s) := by
  unfold Matches
  rw [add_mul]
  exact (h.raise a le_sup_left).add (k.raise a le_sup_right)

theorem Matches.neg (h : Matches b v w x r) : Matches b v w (-x) ⟨r.d, -r.p⟩ := by
  unfold Matches at *
  rw [neg_mul]
  exact h.neg

theorem Matches.mul (h : Matches b v w x r) (k : Matches b v w y s) :
    Matches b v w (x * y) ⟨r.d + s.d, r.p * s.p⟩ := by
  unfold Matches at *
  simp only [eval_add]
  rw [mul_mul_mul_comm]
  exact h.mul k

theorem Matches.pow (h : Matches b v w x r) (n : ℕ) :
    Matches b v w (x ^ n) (times b r n) := by
  induction n with
  | zero => simpa [Matches, value, times] using const b 1 v
  | succ n ih => rw [pow_succ, times]; exact ih.mul h

theorem Realizes.correct (a : Realizes b g v t w) (e : E) :
    Matches b v w (eval t e) (compile b g e) := by
  induction e with
  | h => simpa [Matches, value, compile, eval] using a.a
  | u => simpa [Matches, value, compile, eval] using a.u
  | z => simpa [Matches, value, compile, eval] using a.c
  | lit n =>
    by_cases h : n = 1 <;> simpa [Matches, value, compile, eval, h] using const b n v
  | add x y hx hy => exact hx.add a hy
  | neg x hx => exact hx.neg
  | mul x y hx hy => exact hx.mul hy
  | pow x n hx => exact hx.pow n

/-- Transfer the kernel-checked integer test to a sign on the original real expression. -/
theorem Realizes.sign (a : Realizes b g v t w) {e : E} (test : Valid b (compile b g e).p)
    (dx : 0 < w.1) (dy : 0 < w.2.1) (dz : 0 < w.2.2)
    (hx : 0 < v.1) (hy : 0 < v.2.1) (hz : 0 ≤ v.2.2) :
    0 ≤ eval t e ∧ (0 < v.2.2 → 0 < eval t e) := by
  have h := a.correct e
  unfold Matches at h
  obtain ⟨nn, pos⟩ := h.sign test hx.le hy.le hz
  have d : 0 < value w (compile b g e).d := by unfold value; positivity
  exact ⟨nonneg_of_mul_nonneg_left nn d, fun k => pos_of_mul_pos_left (pos hx hy k) d.le⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PackedExpr
