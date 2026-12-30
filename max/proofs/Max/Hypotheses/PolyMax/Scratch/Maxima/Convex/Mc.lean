/-! # Matrix concavity of the Hessian form in the angle chart, (N3) (Lean `Float`, evidence only)

`mc NTRIAL SEED RESTRICT`: random segments of the simplex of angles (RESTRICT 1: both ends in K;
0: anywhere with x + y > 0; 2: anywhere); prints, for e = -3, -2.5, ..., 3, the number of
segments where midpoint concavity of (sin A_1 sin A_2 sin A_3)^e times the Hessian form fails.

Claim backed: the refutation of (N3) (`mc 400000 1 1`: failures on 2618 to 4928 of 4928 segments
for every e; `mc 100000 2 0` likewise).

Written by the convexity prover of round two (fifteenth session, `max.6uwah8D8`). Source: `Mc.lean`
of the prover directory, the concatenation of the parts `Jet`, `McMain` (in this order) that its
`build.sh` compiled to the binary `mc`. Moved here with a namespace, the name `run` for the old
`main`, a top-level `main` that calls it and wrapped lines; what it computes and prints is
unchanged.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/mc.c Max/Hypotheses/PolyMax/Scratch/Maxima/Convex/Mc.lean` and
`leanc -O2 $TMPDIR/mc.c -o $TMPDIR/mc` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.Mc

-- Jet.lean: truncated Taylor arithmetic in two variables, total degree <= 4 (15 coefficients).
-- index of the monomial X^i Y^j : d(d+1)/2 + j with d = i + j.
def c0 : Float := 0.0
def c1 : Float := 1.0
def c2 : Float := 2.0
def c3 : Float := 3.0
def c4 : Float := 4.0
def chalf : Float := 0.5
def cquart : Float := 0.25

abbrev Jet := FloatArray

@[inline] def jix (d j : Nat) : Nat := d*(d+1)/2 + j

def jzero : Jet := FloatArray.mk #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def jconst (a : Float) : Jet := jzero.set! 0 a
def jvarX (a : Float) : Jet := (jzero.set! 0 a).set! 1 c1
def jvarY (a : Float) : Jet := (jzero.set! 0 a).set! 2 c1

def jadd (a b : Jet) : Jet := Id.run do
  let mut r := a
  for i in [0:15] do
    r := r.set! i (a[i]! + b[i]!)
  return r

def jsub (a b : Jet) : Jet := Id.run do
  let mut r := a
  for i in [0:15] do
    r := r.set! i (a[i]! - b[i]!)
  return r

def jscale (s : Float) (a : Jet) : Jet := Id.run do
  let mut r := a
  for i in [0:15] do
    r := r.set! i (s * a[i]!)
  return r

def jaddc (a : Jet) (s : Float) : Jet := a.set! 0 (a[0]! + s)

def jmul (a b : Jet) : Jet := Id.run do
  let mut r := jzero
  for d1 in [0:5] do
    for j1 in [0:d1+1] do
      let x := a[jix d1 j1]!
      if x != c0 then
        for d2 in [0:5-d1] do
          for j2 in [0:d2+1] do
            let k := jix (d1+d2) (j1+j2)
            r := r.set! k (r[k]! + x * b[jix d2 j2]!)
  return r

-- composition with a scalar function given by its Taylor coefficients g0..g4 at a[0]
def jcomp (a : Jet) (g0 g1 g2 g3 g4 : Float) : Jet :=
  let h := a.set! 0 c0
  let r := jconst g4
  let r := jaddc (jmul r h) g3
  let r := jaddc (jmul r h) g2
  let r := jaddc (jmul r h) g1
  jaddc (jmul r h) g0

def jpow (a : Jet) (r : Float) : Jet :=
  let a0 := a[0]!
  let g0 := Float.pow a0 r
  let g1 := g0 * r / a0
  let g2 := g1 * (r - 1.0) / (2.0 * a0)
  let g3 := g2 * (r - 2.0) / (3.0 * a0)
  let g4 := g3 * (r - 3.0) / (4.0 * a0)
  jcomp a g0 g1 g2 g3 g4

def jsqrt (a : Jet) : Jet := jpow a 0.5
def jinv (a : Jet) : Jet := jpow a (-1.0)

def jlog (a : Jet) : Jet :=
  let a0 := a[0]!
  let i := 1.0 / a0
  jcomp a (Float.log a0) i (-(i*i)/2.0) (i*i*i/3.0) (-(i*i*i*i)/4.0)

-- partial derivatives (result valid to one order less)
def jdx (a : Jet) : Jet := Id.run do
  let mut r := jzero
  for d in [0:4] do
    for j in [0:d+1] do
      -- coefficient of X^(d-j) Y^j in da/dX is (d-j+1) * a[X^(d-j+1) Y^j]
      r := r.set! (jix d j) ((d - j + 1).toFloat * a[jix (d+1) j]!)
  return r

def jdy (a : Jet) : Jet := Id.run do
  let mut r := jzero
  for d in [0:4] do
    for j in [0:d+1] do
      r := r.set! (jix d j) ((j + 1).toFloat * a[jix (d+1) (j+1)]!)
  return r

-- random numbers
structure Rng where
  s : UInt64
def Rng.next (g : Rng) : Float × Rng :=
  let s := g.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 11).toFloat / 9007199254740992.0, ⟨s⟩)

def fmt (x : Float) : String := toString x
-- McMain: is the Hessian form of one far charge, written in the angle chart and multiplied by a
-- universal weight rho = (sin A1 sin A2 sin A3)^e, "matrix concave" (h(A) = rho * (-H)[zeta, zeta]
-- concave for each fixed vector zeta)?  Test by second differences on random segments of the
-- simplex of angles.
-- usage: mc NTRIAL SEED RESTRICT   (RESTRICT 1: both end points in K_y; 0: anywhere in the simplex
-- with x + y > 0;
--                                   2: anywhere in the simplex)
def cpi : Float := 3.141592653589793
def cot (t : Float) : Float := Float.cos t / Float.sin t

-- M[zeta] = L^(-3/2) sum_k (3 z_i z_j/(L tau_k) - x_k)(x_i zeta_i - x_j zeta_j)^2
def mform (a1 a2 a3 b1 b2 b3 z1 z2 z3 : Float) : Float :=
  let x1 := cot a1
  let x2 := cot a2
  let x3 := cot a3
  let w1 := x1 + cot b1
  let w2 := x2 + cot b2
  let w3 := x3 + cot b3
  let l := w1*w2 + w2*w3 + w3*w1
  let t1 := x2 + x3
  let t2 := x1 + x3
  let t3 := x1 + x2
  let e1 := 3.0*w2*w3/(l*t1) - x1
  let e2 := 3.0*w1*w3/(l*t2) - x2
  let e3 := 3.0*w1*w2/(l*t3) - x3
  let d1 := x1*z1
  let d2 := x2*z2
  let d3 := x3*z3
  (e1*(d2-d3)*(d2-d3) + e2*(d1-d3)*(d1-d3) + e3*(d1-d2)*(d1-d2)) / (l * Float.sqrt l)

def inKy (a1 a2 a3 b1 b2 b3 : Float) : Bool :=
  if a1 + b1 >= cpi || a2 + b2 >= cpi || a3 + b3 >= cpi then false else
  let g := 1.0/(cot a1 + cot b1) + 1.0/(cot a2 + cot b2) + 1.0/(cot a3 + cot b3)
  g < 4.5 * Float.sin a1 * Float.sin a2 * Float.sin a3

def randTri (g : Rng) : (Float × Float × Float) × Rng :=
  let (u1, g1) := g.next
  let (u2, g2) := g1.next
  let (s, t) := if u1 + u2 > 1.0 then (1.0 - u1, 1.0 - u2) else (u1, u2)
  ((cpi*(0.02 + 0.94*s), cpi*(0.02 + 0.94*t), cpi*(1.0 - (0.02 + 0.94*s) - (0.02 + 0.94*t)) ), g2)

def run (args : List String) : IO Unit := do
  let geti (i : Nat) (d : Nat) : Nat := (args[i]? >>= String.toNat?).getD d
  let nTrial := geti 0 200000
  let seed := geti 1 1
  let restrict := geti 2 1
  let nE := 13
  let mut bad : Array Nat := Array.replicate nE 0
  let mut tot := 0
  let mut g : Rng := ⟨UInt64.ofNat (seed * 7919 + 5)⟩
  for _ in [0:nTrial] do
    let ((b1, b2, b3), g1) := randTri g
    let ((a1, a2, a3), g2) := randTri g1
    let ((c1, c2, c3), g3) := randTri g2
    let (v1, g4) := g3.next
    g := g4
    -- shorten the segment at random
    let (v2, g5) := g.next
    g := g5
    let c1 := a1 + v2*(c1 - a1)
    let c2 := a2 + v2*(c2 - a2)
    let c3 := a3 + v2*(c3 - a3)
    let ok :=
      if restrict == 1 then inKy a1 a2 a3 b1 b2 b3 && inKy c1 c2 c3 b1 b2 b3
      else if restrict == 0 then
        a1 + b1 < cpi && a2 + b2 < cpi && a3 + b3 < cpi &&
          c1 + b1 < cpi && c2 + b2 < cpi && c3 + b3 < cpi
      else true
    if ok then
      tot := tot + 1
      let th := cpi * v1
      -- zeta in the plane sum = 0
      let z1 := Float.cos th
      let z2 := Float.cos (th + 2.0*cpi/3.0)
      let z3 := -(z1 + z2)
      let m1 := 0.5*(a1+c1)
      let m2 := 0.5*(a2+c2)
      let m3 := 0.5*(a3+c3)
      let ha := mform a1 a2 a3 b1 b2 b3 z1 z2 z3
      let hc := mform c1 c2 c3 b1 b2 b3 z1 z2 z3
      let hm := mform m1 m2 m3 b1 b2 b3 z1 z2 z3
      let pa := Float.sin a1 * Float.sin a2 * Float.sin a3
      let pc := Float.sin c1 * Float.sin c2 * Float.sin c3
      let pm := Float.sin m1 * Float.sin m2 * Float.sin m3
      for k in [0:nE] do
        let e := -3.0 + 0.5 * k.toFloat
        let fa := Float.pow pa e * ha
        let fc := Float.pow pc e * hc
        let fm := Float.pow pm e * hm
        -- concave: fm >= (fa + fc)/2
        if fm < 0.5*(fa+fc) - 1.0e-9*(Float.abs fa + Float.abs fc + Float.abs fm) then
          bad := bad.set! k (bad[k]! + 1)
  IO.println (s!"segments {tot} (restrict {restrict}); failures of midpoint concavity for e = " ++
      s!"-3, -2.5, ..., 3: {bad}")

end Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.Mc

open Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.Mc in
/-- Entry point: `Mc.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
