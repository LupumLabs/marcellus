import Max.Hypotheses.PolyMax.Height.Term
import Max.Hypotheses.PolyMax.Height.Dependence.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Lemmas

/-! # Computable size bounds for an integer expression

Bound the coefficient weight during evaluation. This also handles
rescaled variables without expanding a single monomial.
-/

namespace Max.Hypotheses.PolyMax.Height.Term

open MvPolynomial

set_option autoImplicit false

variable {σ τ : Type}

def degree : Term σ → ℕ
  | var _ => 1
  | lit _ => 0
  | add p q => max p.degree q.degree
  | mul p q => p.degree + q.degree
  | pow p k => k * p.degree

/-- Coefficient weight budget for inputs of weight at most R. -/
def bound (p : Term σ) (R : ℕ) : ℕ :=
  match p with
  | var _ => R
  | lit a => a.natAbs
  | add p q => p.bound R + q.bound R
  | mul p q => p.bound R * q.bound R
  | pow p k => p.bound R ^ k

theorem degree_eval (p : Term σ) {y : σ → Poly τ} (lin : ∀ i, (y i).totalDegree ≤ 1) :
    (p.eval y).totalDegree ≤ p.degree := by
  induction p with
  | var i => exact lin i
  | lit a => rw [eval,← map_intCast (C : ℤ →+* Poly τ),totalDegree_C]; rfl
  | add f g hf hg => exact (totalDegree_add ..).trans (max_le_max hf hg)
  | mul f g hf hg => exact (totalDegree_mul ..).trans (Nat.add_le_add hf hg)
  | pow f k hf => exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left k hf)

theorem weight_eval (p : Term σ) {y : σ → Poly τ} {R : ℕ} (size : ∀ i, weight (y i) ≤ R) :
    weight (p.eval y) ≤ p.bound R := by
  induction p with
  | var i => exact size i
  | lit a => rw [eval,← map_intCast (C : ℤ →+* Poly τ),weight_C]; rfl
  | add f g hf hg => exact (weight_add_le ..).trans (Nat.add_le_add hf hg)
  | mul f g hf hg => exact (weight_mul_le ..).trans (Nat.mul_le_mul hf hg)
  | pow f k hf => exact (weight_pow_le _ _).trans (Nat.pow_le_pow_left hf k)

theorem value_eval (p : Term σ) (y : σ → Poly τ) (x : τ → ℝ) :
    value (p.eval y) x = p.eval (fun i => value (y i) x) := by
  induction p with
  | lit a => simp [eval,value_eq_aeval]
  | _ => simp_all [eval]

@[simp] theorem cast_eval (p : Term σ) (x : σ → ℚ) :
    ((p.eval x : ℚ) : ℝ) = p.eval (fun i => (x i : ℝ)) := by
  induction p <;> simp_all [eval]

theorem specification (p : Term σ) :
    (p.eval (X : σ → Poly σ)).totalDegree ≤ p.degree ∧
    weight (p.eval (X : σ → Poly σ)) ≤ 2 ^ Nat.clog 2 (p.bound 1) ∧
    ∀ x, value (p.eval (X : σ → Poly σ)) x = p.eval x :=
  ⟨p.degree_eval (fun _ => (totalDegree_X _).le),
   (p.weight_eval (R := 1) (fun _ => (weight_X _).le)).trans (Nat.le_pow_clog (by decide) _),
   fun _ => by simp [value_eval]⟩

end Max.Hypotheses.PolyMax.Height.Term
