import Navier.Analysis.ShearJetModel
import Navier.Analysis.ShearQuartic

/-!
# Finite checks for the primal and adjoint jets

The support of each residual includes missing outputs, even when a
convolution or a shift generates a mode outside the proposed table.
-/

namespace Navier.Shear.Nonlinear.Fourier.Jet

set_option autoImplicit false

abbrev Table := List (K × V)

def keys (a : Table) : List K := (a.map Prod.fst).dedup

def row (a : Table) (k : K) : V :=
  match a with
  | [] => 0
  | (l, v) :: tail => if k == l then v else row tail k

theorem keys_nodup (a : Table) : (keys a).Nodup := List.nodup_dedup _

theorem row_off {a : Table} {k : K} (h : k ∉ keys a) : row a k = 0 := by
  induction a with
  | nil => rfl
  | cons entry tail ih =>
    rcases entry with ⟨l, v⟩
    simp only [keys, List.mem_dedup, List.map_cons, List.mem_cons, not_or] at h
    rw [row, if_neg (by simpa using h.1)]
    exact ih (by simpa only [keys, List.mem_dedup] using h.2)

def pairing (a b : Table) : Poly := (keys a).flatMap fun k => (row a k).dot (row b k)

def waves (a initial force : Table) : List K :=
  (keys initial ++ keys force ++ keys a ++
    (keys a).map (· + (0,1)) ++ (keys a).map (· - (0,1))).dedup

def outputs (a b force : Table) : List K :=
  (keys force ++ (keys a).flatMap fun l => (keys b).map (l + ·)).dedup

def convolve (back : Bool) (a b : Table) (k : K) : V :=
  (keys a).foldr (fun l total => triad back l (k-l) (row a l) (row b (k-l)) + total) 0

def rhs (s : Symbol) (back : Bool) (a force : Table) (k : K) : V :=
  let shift := shear s back (row a (k-(0,1))) + shear s back (row a (k+(0,1)))
  let r := (row a k).map (scale (-s.rate)) + (shift + row force k)
  if back then r.map (scale (-1)) else r

def exactSymbol (k : K) := some (symbol k)

def flow (σ : K → Option Symbol) (back : Bool) (a initial force : Table) : Bool :=
  (waves a initial force).all fun k => (σ k).any fun s =>
    let endpoint := if back then finish else start
    ((row a k).map endpoint).same ((row initial k).map endpoint) &&
    ((row a k).map diff).same (rhs s back a force k)

def forcing (σ : K → Option Symbol) (back : Bool) (a b force : Table) : Bool :=
  (outputs a b force).all fun k => (σ k).any fun s =>
    (row force k).same (project s (convolve back a b k))

def streak : V := ⟨[⟨0,0,0,1,1,0⟩], [], []⟩
def terminal : Table := [((1,1), streak), ((-1,-1), streak)]

def encode (ms : List Polynomial.Term) : Poly :=
  ms.map fun m => ⟨0, m.decay, m.degree, m.num, m.den.val, 0⟩

def target : Poly := encode positiveTerms ++ scale (-1) (encode negativeTerms)

/-- Double the numerator to keep the kinetic energy convention explicit. -/
def balance (q : Poly) (v : Table) : Bool :=
  zero (scale 2 (finish q) ++ scale (-2) (finish (start q)) ++
    finish (start (pairing v v)) ++ scale (-2) target)

/-- Linear detector and free launch, projected forward force and response,
projected adjoint force and response, and a primitive of the signed pairing. -/
structure Certificate where
  p : Table
  f : Table
  b : Table
  g : Table
  a : Table
  v : Table
  q : Poly

def validPoly (p : Poly) := p.all fun m => m.den != 0

def validTable (a : Table) : Bool :=
  decide (a.map Prod.fst).Nodup && a.all fun (_, r) =>
    validPoly r.x && validPoly r.y && validPoly r.z

def Certificate.valid (C : Certificate) : Bool :=
  [C.p, C.f, C.b, C.g, C.a, C.v].all validTable && validPoly C.q

def Certificate.check (C : Certificate) (σ : K → Option Symbol) : Bool :=
  C.valid &&
  flow σ true C.p terminal [] &&
  flow σ false C.f C.p [] &&
  forcing σ false C.f C.f C.b &&
  flow σ false C.g [] C.b &&
  forcing σ true C.f C.p C.a &&
  flow σ true C.v [] C.a &&
  zero (diff C.q ++ scale (-1) (pairing C.g C.a)) &&
  balance C.q C.v

end Navier.Shear.Nonlinear.Fourier.Jet
