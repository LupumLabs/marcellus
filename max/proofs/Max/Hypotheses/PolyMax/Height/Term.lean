import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Integer polynomial expressions for exact searches

The expression is executable over the rationals. Its real interpretation
is used in the specification, so the search need never compare real numbers.
-/

namespace Max.Hypotheses.PolyMax.Height

set_option autoImplicit false

inductive Term (σ : Type) where
  | var (i : σ)
  | lit (c : ℤ)
  | add (p q : Term σ)
  | mul (p q : Term σ)
  | pow (p : Term σ) (k : ℕ)

namespace Term

variable {σ : Type} {R : Type} [CommRing R]

instance : Add (Term σ) := ⟨add⟩
instance : Mul (Term σ) := ⟨mul⟩
instance : Pow (Term σ) ℕ := ⟨pow⟩
instance : Neg (Term σ) := ⟨fun p => lit (-1) * p⟩
instance : Sub (Term σ) := ⟨fun p q => p + -q⟩
instance (n : ℕ) : OfNat (Term σ) n := ⟨lit n⟩

/-- Fixed order makes the syntax independent of enumeration choices. -/
def sum {n : ℕ} (f : Fin n → Term σ) : Term σ :=
  (List.ofFn f).foldr (· + ·) 0

def eval (p : Term σ) (x : σ → R) : R :=
  match p with
  | var i => x i
  | lit a => a
  | add f g => f.eval x + g.eval x
  | mul f g => f.eval x * g.eval x
  | pow f k => f.eval x ^ k

variable (p q : Term σ) (i : σ) (a : ℤ) (k : ℕ) (x : σ → R)

@[simp] theorem eval_var : (var i).eval x = x i := rfl
@[simp] theorem eval_lit : (lit a).eval x = a := rfl
@[simp] theorem eval_add : (p + q).eval x = p.eval x + q.eval x := rfl
@[simp] theorem eval_mul : (p * q).eval x = p.eval x * q.eval x := rfl
@[simp] theorem eval_pow : (p ^ k).eval x = p.eval x ^ k := rfl

@[simp] theorem eval_neg : (-p).eval x = -p.eval x := by
  change (lit (-1) * p).eval x = _
  simp

@[simp] theorem eval_sub : (p - q).eval x = p.eval x - q.eval x := by
  change (p + -q).eval x = _
  simp [sub_eq_add_neg]

@[simp] theorem eval_ofNat [k.AtLeastTwo] : (ofNat(k) : Term σ).eval x = (ofNat(k) : R) := by
  change ((k : ℤ) : R) = (k : R)
  simp

@[simp] theorem eval_zero : (0 : Term σ).eval x = 0 := by
  change ((0 : ℤ) : R) = 0
  simp

@[simp] theorem eval_one : (1 : Term σ).eval x = 1 := by
  change ((1 : ℤ) : R) = 1
  simp

@[simp] theorem eval_sum {n : ℕ} (f : Fin n → Term σ) : (sum f).eval x = ∑ j, (f j).eval x := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    simpa only [sum,List.ofFn_succ,List.foldr_cons,eval_add,Fin.sum_univ_succ] using
      congrArg ((f 0).eval x + ·) (ih fun i => f i.succ)

end Term
end Max.Hypotheses.PolyMax.Height
