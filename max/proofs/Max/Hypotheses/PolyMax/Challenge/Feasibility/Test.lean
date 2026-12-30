import Max.Hypotheses.PolyMax.Height.Term
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! # One integer polynomial for a regular Maxwell fiber

For each point store its three coordinates, reciprocal distances and
their square roots. For each of the three unit output vectors store a
preimage under the field derivative and the corresponding reciprocal
variations. The remaining variables certify pairwise separation.

All residuals before squaring have degree at most four. Only the syntax
tree is built here, so this module does not need Euclidean analysis.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Feasibility

open Height

set_option autoImplicit false

abbrev Slot (n k : ℕ) :=
  Fin k × ((Fin 3 ⊕ Fin n) ⊕ Fin n ⊕ (Fin 3 × (Fin 3 ⊕ Fin n)) ⊕ Fin k)

-- Resolve the inner sum separately to stay within the instance search limit.
instance slotDecidableEq (n k : ℕ) : DecidableEq (Slot n k) := by
  letI : DecidableEq ((Fin 3 ⊕ Fin n) ⊕ Fin n ⊕ (Fin 3 × (Fin 3 ⊕ Fin n)) ⊕ Fin k) :=
    inferInstance
  unfold Slot
  infer_instance

variable {n k : ℕ}

def loc (i : Fin k) (a : Fin 3) : Slot n k := (i,.inl (.inl a))

def radius (i : Fin k) (j : Fin n) : Slot n k := (i,.inl (.inr j))

def aux (i : Fin k) (j : Fin n) : Slot n k := (i,.inr (.inl j))

def column (i : Fin k) (a c : Fin 3) : Slot n k :=
  (i,.inr (.inr (.inl (a,.inl c))))

def slope (i : Fin k) (a : Fin 3) (j : Fin n) : Slot n k :=
  (i,.inr (.inr (.inl (a,.inr j))))

def gap (i l : Fin k) : Slot n k := (i,.inr (.inr (.inr l)))

variable (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ) (i : Fin k)

def diff (j : Fin n) (c : Fin 3) : Term (Slot n k) :=
  Term.var (loc i c) - Term.lit (b j c)

def distance (j : Fin n) : Term (Slot n k) :=
  Term.sum fun c => diff b i j c ^ 2

def radial (j : Fin n) : Term (Slot n k) :=
  Term.var (radius i j) ^ 2 * distance b i j - 1

def positive (j : Fin n) : Term (Slot n k) :=
  Term.var (radius i j) - Term.var (aux i j) ^ 2

def force (c : Fin 3) : Term (Slot n k) :=
  Term.sum fun j => Term.lit (p j) * Term.var (radius i j) ^ 3 * diff b i j c

def radialColumn (a : Fin 3) (j : Fin n) : Term (Slot n k) :=
  Term.var (radius i j) * distance b i j * Term.var (slope i a j) +
    Term.var (radius i j) ^ 2 *
      Term.sum (fun c => Term.var (column i a c) * diff b i j c)

def forceColumn (a c : Fin 3) : Term (Slot n k) :=
  (Term.sum fun j =>
    Term.lit (p j) * Term.var (radius i j) ^ 3 * Term.var (column i a c) +
    3 * Term.lit (p j) * Term.var (radius i j) ^ 2 * Term.var (slope i a j) *
      diff b i j c) - (if c = a then 1 else 0)

def separate (l : Fin k) : Term (Slot n k) :=
  if i = l then 0 else
    Term.var (gap i l) *
      Term.sum (fun c : Fin 3 => (Term.var (loc i c) - Term.var (loc l c)) ^ 2) - 1

def squares {σ : Type} {m : ℕ} (f : Fin m → Term σ) : Term σ :=
  Term.sum fun j => f j ^ 2

def residual : Term (Slot n k) :=
  squares (radial b i) + (squares (positive i) + (squares (force p b i) +
    ((Term.sum fun a => squares (radialColumn b i a) + squares (forceColumn p b i a)) +
      squares (separate i))))

/-- The executable term for k distinct nondegenerate equilibria.
Its variables take real values, even for integral input. -/
def test (k : ℕ) (p : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ) : Term (Slot n k) :=
  Term.sum (residual p b)

end Max.Hypotheses.PolyMax.Challenge.Feasibility
