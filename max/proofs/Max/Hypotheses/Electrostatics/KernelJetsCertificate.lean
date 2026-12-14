import Mathlib.Data.Int.Basic

/-! # Integer checks for the finite strip obstructions

Each site represents a full orbit with squared coordinates on the 5120 grid.
Keep the positive and negative parts separate throughout Bonnet's recurrence
so all intermediate products reduce by the kernel's natural number primitives.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Certificate

set_option autoImplicit false

structure Site where
  a : Nat
  b : Nat
  c : Nat
  w : Nat

def valid (x : Site) : Bool :=
  decide (x.a + x.b + x.c = 5120 ∧ (x.a * x.b = 0 ∨ 10*x.c ≤ 5120) ∧ 0 < x.w)

def horizontal (x : Site) : Int :=
  (x.w : Int) * ((x.a : Int)*x.a + (x.b : Int)*x.b - 6*x.a*x.b)

def fourth (x : Site) : Int :=
  (x.w : Int) * (35*(x.c : Int)*x.c + 3*5120*5120 - 30*x.c*5120)

/-- Square-free basis for three radicals A, B, C. At even stages the
coordinates multiply 1, AB, AC, BC. At odd stages they multiply A, B, C, ABC. -/
structure Vec where
  x : Nat
  y : Nat
  z : Nat
  t : Nat

-- Use the primitives directly in the inner loop of kernel reduction.
local infixl:65 " +ₙ " => Nat.add
local infixl:70 " *ₙ " => Nat.mul

def step (a b c k : Nat) (old cur : Vec) : Vec :=
  let x := cur.x
  let y := cur.y
  let z := cur.z
  let t := cur.t
  let m := 2 *ₙ k +ₙ 1
  let l := k *ₙ k *ₙ 5120 *ₙ 5120
  let p : Vec :=
    if k % 2 = 1 then
      ⟨a *ₙ x +ₙ b *ₙ y +ₙ c *ₙ z, x +ₙ y +ₙ c *ₙ t, x +ₙ z +ₙ b *ₙ t, y +ₙ z +ₙ a *ₙ t⟩
    else
      ⟨x +ₙ b *ₙ y +ₙ c *ₙ z, x +ₙ a *ₙ y +ₙ c *ₙ t, x +ₙ a *ₙ z +ₙ b *ₙ t, y +ₙ z +ₙ t⟩
  ⟨m *ₙ p.x +ₙ l *ₙ old.x, m *ₙ p.y +ₙ l *ₙ old.y,
    m *ₙ p.z +ₙ l *ₙ old.z, m *ₙ p.t +ₙ l *ₙ old.t⟩

structure State where
  prevPos : Vec
  prevNeg : Vec
  pos : Vec
  neg : Vec

-- Subtract the previous term by crossing the two sign channels.
def advance (a b c k : Nat) (s : State) : State :=
  ⟨s.pos, s.neg, step a b c k s.prevNeg s.pos, step a b c k s.prevPos s.neg⟩

def stages (a b c : Nat) : Nat → State
  | 0 => ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  | k+1 => advance a b c k (stages a b c k)

/-- Scalar coefficient of n! · 5120ⁿ · Pₙ((A+B+C)/5120) for even n. -/
def signed (n a b c : Nat) : Int :=
  let s := stages a b c n
  (s.pos.x : Int) - s.neg.x

def entry (n : Nat) (x y : Site) : Int :=
  signed n (x.a*y.a) (x.b*y.b) (x.c*y.c) + signed n (x.a*y.b) (x.b*y.a) (x.c*y.c)

def row (n : Nat) (x : Site) (ys : List Site) : Int :=
  (ys.map fun y => (y.w : Int) * entry n x y).sum

/-- Finite test for even degree n. The soundness theorem supplies parity.
Checking each weighted row separately avoids a second product of large masses. -/
def check (n : Nat) (xs : List Site) : Bool :=
  xs.all valid && decide ((xs.map horizontal).sum = 0) &&
    decide ((xs.map fourth).sum < 0) && xs.all (fun x => decide (row n x xs = 0))

-- Separate kernel reductions bound the live arithmetic expressions per proof.
theorem batch {xs : List Site} {f : Site → Bool}
    (head : (xs.take 4).all f = true) (tail : (xs.drop 4).all f = true) :
    xs.all f = true := by
  rw [← List.take_append_drop 4 xs, List.all_append, head, tail]
  rfl

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Certificate
