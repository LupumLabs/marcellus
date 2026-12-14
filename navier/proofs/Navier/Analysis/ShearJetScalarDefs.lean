/-!
# Scalar terms for the finite shear jet replay

The two exponential rates distinguish terminal time and running time.
Collecting like terms only needs integer arithmetic.
-/

namespace Navier.Shear.Nonlinear.Fourier.Jet

set_option autoImplicit false

structure Mon where
  seed : Int
  rate : Int
  degree : Nat
  num : Int
  den : Nat
  terminalDegree : Nat := 0

abbrev Poly := List Mon

def scale (n : Int) (p : Poly) : Poly :=
  p.map fun m => { m with num := n * m.num }

def Mon.mul (a b : Mon) : Mon :=
  ⟨a.seed + b.seed, a.rate + b.rate, a.degree + b.degree, a.num * b.num, a.den * b.den,
   a.terminalDegree + b.terminalDegree⟩

def mul (p q : Poly) : Poly := p.flatMap fun a => q.map a.mul

def Mon.diff (m : Mon) : Poly :=
  let e := { m with num := -m.rate * m.num }
  if m.degree == 0 then [e]
  else [e, { m with degree := m.degree - 1, num := m.degree * m.num }]

def diff (p : Poly) : Poly := p.flatMap Mon.diff

def start (p : Poly) : Poly :=
  p.filterMap fun m => if m.degree == 0 then some { m with rate := 0 } else none

def finish (p : Poly) : Poly :=
  p.map fun m =>
    { m with
      seed := 0
      rate := m.seed + m.rate
      degree := m.terminalDegree + m.degree
      terminalDegree := 0 }

def Mon.merge (m a : Mon) : Mon :=
  { m with num := m.num * a.den + a.num * m.den, den := m.den * a.den }

def collect (m : Mon) : Poly → Poly
  | [] => [m]
  | a :: q =>
    if m.rate == a.rate && m.seed == a.seed && m.degree == a.degree &&
        m.terminalDegree == a.terminalDegree then
      (if a.den == 0 then m else m.merge a) :: q
    else a :: collect m q

def normalize (p : Poly) : Poly :=
  p.foldr (fun m q => if m.den == 0 || m.num == 0 then q else collect m q) []

def zero (p : Poly) : Bool := (normalize p).all fun m => m.num == 0

end Navier.Shear.Nonlinear.Fourier.Jet
