/-! # The verifier's harness for the matrix Peano kernel (Lean `Float`, refuted route)

`p` (no arguments): 150 random triples (fixed seed), the integral identity of R1 by the midpoint
rule on 4000 nodes, and the search for a negative direction of `M(t)` in the plane of the first
two coordinates. Prints the first negative samples and one `PEANO` summary line.

Claim backed: refuted-peano-matrix of `reports/SupportCheck.txt` (the identity holds to 1e-6, e.g.
ρ = (0.2308, 0.5705, 1.5644), t = 0.975, `vᵀ M v = -1.96`). The definition of `M(t)` is copied
from the prover's `PeanoMain.lean` (here `Peano.lean`), so this confirms the computation, not an
independent derivation. Written by the verifier of the fifteenth session, round two (`P.lean` of
`max.JT447p3q`).

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/p.c Max/Hypotheses/PolyMax/Scratch/Maxima/Support/PeanoCheck.lean` and
`leanc -O2 $TMPDIR/p.c -o $TMPDIR/p` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Support.PeanoCheck

-- P.lean: definitions of M(t) copied from the report's PeanoMain.lean (lines 8..74), own harness
--   below
def s5 (x y : Float) : Float := x*x*x*x + x*x*x*y + x*x*y*y + x*y*y*y + y*y*y*y
def a1k (x y : Float) : Float := (x-y)*(x-y)*(x+y)*(2.0*x*x + x*y + 2.0*y*y)/(2.0*s5 x y)
def a2k (x y : Float) : Float := (x-y)*(x-y)*(x*x + 3.0*x*y + y*y)/(2.0*s5 x y)

def psiDirect (r c : Array Float) : Float := Id.run do
  let mut l0 := 0.0
  let mut l1 := 0.0
  let mut m1 := 0.0
  for k in [0:3] do
    l0 := l0 + c[k]!
    l1 := l1 + c[k]!/(r[k]!*r[k]!)
    m1 := m1 + c[k]!*r[k]!
  let mut q1 := 0.0
  let mut q2 := 0.0
  for i in [0:3] do
    for j in [i+1:3] do
      q1 := q1 + c[i]!*c[j]!*a1k r[i]! r[j]!
      q2 := q2 + c[i]!*c[j]!*a2k r[i]! r[j]!/(r[i]!*r[i]!*r[j]!*r[j]!)
  return m1/(l0*Float.sqrt l0) - 1.0/Float.sqrt l1 - q1/(l0*l0*Float.sqrt l0)
    - q2/(l1*l1*Float.sqrt l1)

/-- kappa_ij(t) and theta^(ij)_km(t) for the ordered pair (i,j) with rho_i > rho_j -/
def kappaTheta (r : Array Float) (e : Array Float) (i j : Nat) : Float × (Nat → Nat → Float) :=
  let ri := r[i]!
  let rj := r[j]!
  let rr := ri/rj
  let v := e[j]!/e[i]!
  let z := rr/v
  let kk := (v*(z-1.0)*(s5 z 1.0)/(5.0*z*z))*(a2k rr 1.0 - a2k z 1.0)
  let kap := 5.0*rj*(ri-rj)*kk*e[i]!*e[i]!*e[i]!
  let mu (k : Nat) : Float := (r[k]! - rj)/(ri - rj)
  let w (k : Nat) : Float := e[j]!/e[k]!
  let th (k m : Nat) : Float :=
    1.5*v*(mu m - mu k)*(mu m - mu k) + 2.0*(w k)*(w m)*(mu m + mu k - 2.0*(mu k)*(mu m))
  (kap, th)

/-- the matrix M(t): returns #[M00, M11, M22, M01, M02, M12] (index k of W_k = product of the other
two c) -/
def mMat (r : Array Float) (t : Float) : Array Float := Id.run do
  let e : Array Float :=
    #[1.0/(1.0 + t*(r[0]!-1.0)), 1.0/(1.0 + t*(r[1]!-1.0)), 1.0/(1.0 + t*(r[2]!-1.0))]
  let et : Array Float := #[e[0]!^4, e[1]!^4, e[2]!^4]
  -- ordered pairs with rho_i > rho_j
  let ord (i j : Nat) : Nat × Nat := if r[i]! > r[j]! then (i, j) else (j, i)
  let pr (i j : Nat) : Float × (Nat → Nat → Float) :=
    let (a, b) := ord i j
    kappaTheta r e a b
  let mut diag : Array Float := #[0.0, 0.0, 0.0]
  let mut off : Array Float := #[0.0, 0.0, 0.0]   -- M01, M02, M12
  for k in [0:3] do
    let i := (k + 1) % 3
    let j := (k + 2) % 3
    let (kap, th) := pr i j
    diag := diag.set! k (2.0*kap*(th i j)*et[i]!*et[j]!)
  -- off-diagonal M_ij with third index k
  let offIdx (i j : Nat) : Nat := if i + j == 1 then 0 else if i + j == 2 then 1 else 2
  for k in [0:3] do
    let i := (k + 1) % 3
    let j := (k + 2) % 3
    let (kij, thij) := pr i j
    let (kjk, thjk) := pr j k
    let (kik, thik) := pr i k
    let val := kij*(thij k k)*et[k]!*et[k]! + 2.0*kjk*(thjk k i)*et[k]!*et[i]!
      + 2.0*kik*(thik k j)*et[k]!*et[j]!
    off := off.set! (offIdx i j) (val/2.0)
  return #[diag[0]!, diag[1]!, diag[2]!, off[0]!, off[1]!, off[2]!]

def quadW (m : Array Float) (w : Array Float) : Float :=
  m[0]!*w[0]!*w[0]! + m[1]!*w[1]!*w[1]! + m[2]!*w[2]!*w[2]!
    + 2.0*(m[3]!*w[0]!*w[1]! + m[4]!*w[0]!*w[2]! + m[5]!*w[1]!*w[2]!)


structure Rng where
  s : UInt64
def Rng.next (g : Rng) : Float × Rng :=
  let z0 := g.s + 0x9E3779B97F4A7C15
  let z1 := (z0 ^^^ (z0 >>> 30)) * 0xBF58476D1CE4E5B9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94D049BB133111EB
  let z3 := z2 ^^^ (z2 >>> 31)
  ((z3 >>> 11).toFloat / 9007199254740992.0, ⟨z0⟩)
def rnd (r : IO.Ref Rng) : IO Float := r.modifyGet fun g => g.next

/-- own harness: midpoint rule for the identity; an explicit vector w with w^T M(t) w < 0 -/
def run (_ : List String) : IO Unit := do
  let r ← IO.mkRef (Rng.mk 20261219)
  let nT := 4000
  let mut worstId := 0.0
  let mut worstNeg := 0.0
  let mut nNeg := 0
  let mut nTot := 0
  let mut minDiag := 1.0e300
  let mut shown := 0
  for _ in [0:150] do
    let u1 ← rnd r
    let u2 ← rnd r
    let u3 ← rnd r
    let u4 ← rnd r
    let u5 ← rnd r
    let u6 ← rnd r
    let rho : Array Float :=
      #[Float.exp (3.0*(u1-0.5)), Float.exp (3.0*(u2-0.5)), Float.exp (3.0*(u3-0.5))]
    let c : Array Float := #[0.2 + u4, 0.2 + u5, 0.2 + u6]
    let w : Array Float := #[c[1]!*c[2]!, c[0]!*c[2]!, c[0]!*c[1]!]
    let mut integ := 0.0
    for it in [0:nT] do
      let t := (it.toFloat + 0.5)/nT.toFloat
      let m := mMat rho t
      let mut lt := 0.0
      for k in [0:3] do
        let ek := 1.0/(1.0 + t*(rho[k]!-1.0))
        lt := lt + c[k]!*ek*ek
      integ := integ + quadW m w/(lt^4*Float.sqrt lt)
      if it % 40 == 20 then
        nTot := nTot + 1
        let dmin := if m[0]! < m[1]! then (if m[0]! < m[2]! then m[0]! else m[2]!)
          else (if m[1]! < m[2]! then m[1]! else m[2]!)
        if dmin < minDiag then minDiag := dmin
        -- best vector in the plane (e0, e1): w = (-M01/M00, 1, 0)
        let v : Array Float := #[-(m[3]!/m[0]!), 1.0, 0.0]
        let qv := quadW m v
        let nrm := (v[0]!*v[0]! + 1.0)*(Float.abs m[0]! + Float.abs m[1]! + Float.abs m[3]!)
        if qv < 0.0 then
          nNeg := nNeg + 1
          if qv/nrm < worstNeg then worstNeg := qv/nrm
          if shown < 3 then
            shown := shown + 1
            IO.println <| s!"rho={rho} t={t}: M00={m[0]!} M11={m[1]!} M01={m[3]!}; v={v}: v^T " ++
                s!"M v = {qv}"
    integ := integ/nT.toFloat
    let pd := psiDirect rho c
    let rel := Float.abs (integ - pd)/(Float.abs pd + 1.0e-300)
    if rel > worstId then worstId := rel
  IO.println <| s!"PEANO own harness: 150 triples, midpoint rule {nT} nodes: max rel. error of " ++
      s!"the integral identity = {worstId}; min diagonal entry = {minDiag}; (triple, t) " ++
      s!"samples with a negative direction in the (0,1) plane: {nNeg} of {nTot}; worst " ++
      s!"normalised value {worstNeg}"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Support.PeanoCheck

open Max.Hypotheses.PolyMax.Scratch.Maxima.Support.PeanoCheck in
/-- Entry point: `PeanoCheck.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
