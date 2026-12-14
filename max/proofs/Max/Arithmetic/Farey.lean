import Max.Arithmetic.FourLogWordSearch

/-!. Adjacent fractions in the basis of the relation and its mate. -/

namespace Max.Arithmetic.Farey

open FourLogProjection FourLogDescent FourLogProducer

set_option autoImplicit false

/-- The endpoints are a/b and d/e in increasing order when adjacent. -/
structure Node where
  a : ℤ
  b : ℤ
  d : ℤ
  e : ℤ
  deriving DecidableEq, Repr

def Node.Adj (n : Node) : Prop :=
  0 < n.b ∧ 0 < n.e ∧ n.b * n.d - n.a * n.e = 1

def Node.strip (k : ℤ) : Node := ⟨k, 1, k + 1, 1⟩

def Node.left (n : Node) : Node := ⟨n.a, n.b, n.a + n.d, n.b + n.e⟩

def Node.right (n : Node) : Node := ⟨n.a + n.d, n.b + n.e, n.d, n.e⟩

def Node.crosses (n : Node) (r s : ℤ) : Prop :=
  (n.a * r + n.b * s) * (n.d * r + n.e * s) < 0

/-- Include both children of a crossing. The first child without a crossing
can dominate its descendants even when the parent is inadmissible. -/
def Node.Representative (n : Node) (c m : Vector4) : Prop :=
  (∃ k, n = Node.strip k) ∨ ∃ p : Node, p.Adj ∧ (∃ i, p.crosses (c i) (m i)) ∧
    (n = p.left ∨ n = p.right)

structure Line where
  base : Node
  step : Node
  deriving DecidableEq, Repr

def Line.eval (l : Line) (k : ℤ) : Node :=
  ⟨l.base.a + k * l.step.a, l.base.b + k * l.step.b,
   l.base.d + k * l.step.d, l.base.e + k * l.step.e⟩

/-- Extend quotient runs to entire lines, imposing the positive denominator
and exponent bounds separately. -/
def Line.Unimodular (l : Line) : Prop :=
  ∀ k, (l.eval k).b * (l.eval k).d - (l.eval k).a * (l.eval k).e = 1

def Represents (ls : List Line) (n : Node) : Prop := ∃ l ∈ ls, ∃ k, l.eval k = n

/-- A sign change can send an admissible signed endpoint out of range. -/
structure Lift where
  negU : Bool
  negV : Bool
  swap : Bool
  deriving DecidableEq, Repr

def Lift.sign (b : Bool) : ℤ := if b then -1 else 1

def Node.terms (n : Node) (c m : Vector4) (l : Lift) : Terms :=
  let x := Lift.sign l.negU
  let y := Lift.sign l.negV
  let t : Terms := ⟨combine c m (x * n.a) (x * n.b), combine c m (y * n.d) (y * n.e),
    x * -n.e, y * n.b⟩
  if l.swap then t.swap else t

end Max.Arithmetic.Farey
