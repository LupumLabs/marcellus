/-! # (N1) fourth derivatives and (N3) matrix concavity (Lean `Float`, evidence only)

`v4 n1`: the fourth derivatives d⁴/du_b⁴ of R²/|x - (R, -1)| and d⁴/du_a⁴ of R²/|x - (-R, -1)|
at u = (0.4, 0.45) for R = 50, 200, 1000, 10⁴ (five-point stencil, Richardson) and their limits
-30 u_b⁻⁶, -30 u_a⁻⁶. `v4 n3 NTRIAL SEED`: midpoint concavity of the Hessian form of one charge
in the angle chart times (sin A_1 sin A_2 sin A_3)^e, e = -3, ..., 3, with and without the factor
η^(-1/2).

Claims backed: N-no-linear-condition, (N1) (`v4 n1`: -3015.52, -5527.30 at R = 50, tending to
-3612.8, -7324.2) and N3-matrix-concavity (`v4 n3 400000 7`); both identical to the checker's
`n_out.txt`.

Written by the checker of round two (fifteenth session, `max.7QrDMqtq`). Source: `V4.lean` of the
checker directory, the concatenation of the parts `VLib`, `V4Main` (in this order) that its
`build.sh` compiled to the binary `v4`. Moved here with a namespace, the name `run` for the old
`main`, a top-level `main` that calls it and wrapped lines; what it computes and prints is
unchanged.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/v4.c Max/Hypotheses/PolyMax/Scratch/Maxima/Convex/V4.lean` and
`leanc -O2 $TMPDIR/v4.c -o $TMPDIR/v4` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.V4

-- VLib.lean (verifier): independent evaluation of K for one-sided planar configurations.
-- Sites a = (-1,0), b = (1,0); positive charges q_k at (px_k, -h_k), h_k > 0; point (x, y), y > 0.
def f0 : Float := 0.0
def f1 : Float := 1.0
def f2 : Float := 2.0
def f3 : Float := 3.0
def fhalf : Float := 0.5
def cpi : Float := 3.141592653589793
def fsqrt2 : Float := 1.4142135623730951

structure Rng where
  s : UInt64

def Rng.next (g : Rng) : Float × Rng :=
  let s := g.s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  let z := z ^^^ (z >>> 31)
  ((z >>> 11).toFloat / 9007199254740992.0, ⟨s⟩)

structure Cfg where
  px : FloatArray
  h : FloatArray
  q : FloatArray

def Cfg.show (c : Cfg) : String := Id.run do
  let mut s := ""
  for k in [0:c.px.size] do
    s := s ++ s!"[({c.px[k]!}, {-(c.h[k]!)}) q={c.q[k]!}] "
  return s

def cot (t : Float) : Float := Float.cos t / Float.sin t

def ptOfAng (a1 a2 : Float) : Float × Float :=
  let x1 := cot a1
  let x2 := cot a2
  ((x2 - x1)/(x1 + x2), f2/(x1 + x2))

def angOfPt (x y : Float) : Float × Float := (Float.atan2 y (f1 - x), Float.atan2 y (f1 + x))

def uOf (x y : Float) : Float × Float :=
  (f1 / Float.sqrt ((x+f1)*(x+f1) + y*y), f1 / Float.sqrt ((x-f1)*(x-f1) + y*y))

def xOfU (ua ub : Float) : Option (Float × Float) :=
  if ua > f0 && ub > f0 then
    let sa := f1/(ua*ua)
    let sb := f1/(ub*ub)
    let xi := (sa - sb)/4.0
    let y2 := sa - (xi+f1)*(xi+f1)
    if y2 > f0 then some (xi, Float.sqrt y2) else none
  else none

-- planar evaluation: P, F = (alpha, beta), Hess_x f_F, Hess_u P (by the chain rule; no shape
-- formulas)
structure Pl where
  p : Float
  al : Float
  be : Float
  hxx : Float
  hxy : Float
  hyy : Float
  uaa : Float
  uab : Float
  ubb : Float
deriving Inhabited

def planar (c : Cfg) (x y : Float) : Pl := Id.run do
  let mut p := f0
  let mut gx := f0
  let mut gy := f0
  let mut hxx := f0
  let mut hxy := f0
  let mut hyy := f0
  for k in [0:c.px.size] do
    let dx := x - c.px[k]!
    let dy := y + c.h[k]!
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let r3 := r2*r
    let r5 := r3*r2
    let qq := c.q[k]!
    p := p + qq/r
    gx := gx - qq*dx/r3
    gy := gy - qq*dy/r3
    hxx := hxx + qq*(f3*dx*dx - r2)/r5
    hxy := hxy + qq*(f3*dx*dy)/r5
    hyy := hyy + qq*(f3*dy*dy - r2)/r5
  let ax := x + f1
  let bx := x - f1
  let ra2 := ax*ax + y*y
  let rb2 := bx*bx + y*y
  let ra := Float.sqrt ra2
  let rb := Float.sqrt rb2
  let ra3 := ra2*ra
  let rb3 := rb2*rb
  let aX := -ax/ra3
  let aY := -y/ra3
  let bX := -bx/rb3
  let bY := -y/rb3
  let d := aX*bY - aY*bX
  let al := (gx*bY - gy*bX)/d
  let be := (aX*gy - aY*gx)/d
  let ra5 := ra3*ra2
  let rb5 := rb3*rb2
  let kxx := hxx - al*(f3*ax*ax - ra2)/ra5 - be*(f3*bx*bx - rb2)/rb5
  let kxy := hxy - al*(f3*ax*y)/ra5 - be*(f3*bx*y)/rb5
  let kyy := hyy - al*(f3*y*y - ra2)/ra5 - be*(f3*y*y - rb2)/rb5
  -- columns of J^{-1}: dx/du_a = (bY, -bX)/d, dx/du_b = (-aY, aX)/d
  let m1x := bY/d
  let m1y := -bX/d
  let m2x := -aY/d
  let m2y := aX/d
  let uaa := kxx*m1x*m1x + f2*kxy*m1x*m1y + kyy*m1y*m1y
  let uab := kxx*m1x*m2x + kxy*(m1x*m2y + m1y*m2x) + kyy*m1y*m2y
  let ubb := kxx*m2x*m2x + f2*kxy*m2x*m2y + kyy*m2y*m2y
  return { p, al, be, hxx := kxx, hxy := kxy, hyy := kyy, uaa, uab, ubb }

def Pl.inK (e : Pl) : Bool := e.hxx + e.hyy < f0 && e.hxx*e.hyy - e.hxy*e.hxy > f0
def Pl.dn (e : Pl) : Float :=
  let t := e.hxx + e.hyy
  (e.hxx*e.hyy - e.hxy*e.hxy)/(t*t)
def Pl.dnU (e : Pl) : Float :=
  let t := e.uaa + e.ubb
  (e.uaa*e.ubb - e.uab*e.uab)/(t*t)

-- shape evaluation (the report's Theorem B / E)
structure Sh where
  crit : Float     -- e_2(Ebar)/S_0^2  = (1 - 9|Xi|^2)/4
  s0 : Float
  eb1 : Float
  eb2 : Float
  eb3 : Float
  x1 : Float
  x2 : Float
  x3 : Float
  g1 : Float       -- gamma_k = sqrt 2 tau_k^(3/2) mu_k
  g2 : Float
  g3 : Float
  minz : Float     -- min over charges and k of z^p_k
deriving Inhabited

def shape (c : Cfg) (x y : Float) : Sh := Id.run do
  let x1 := (f1 - x)/y
  let x2 := (f1 + x)/y
  let x3 := (x*x + y*y - f1)/(f2*y)
  let t1 := x2 + x3
  let t2 := x1 + x3
  let t3 := x1 + x2
  let mut r1 := f0
  let mut r2 := f0
  let mut r3 := f0
  let mut s0 := f0
  let mut m1 := f0
  let mut m2 := f0
  let mut m3 := f0
  let mut minz := 1.0e300
  for k in [0:c.px.size] do
    let h := c.h[k]!
    let px := c.px[k]!
    let z1 := x1 + (f1 - px)/h
    let z2 := x2 + (f1 + px)/h
    let z3 := x3 + (px*px + h*h - f1)/(f2*h)
    let l := z1*z2 + z2*z3 + z3*z1
    let w := c.q[k]! / (Float.sqrt h * l * Float.sqrt l)
    r1 := r1 + w*z2*z3/l
    r2 := r2 + w*z1*z3/l
    r3 := r3 + w*z1*z2/l
    s0 := s0 + w
    m1 := m1 + w*z1
    m2 := m2 + w*z2
    m3 := m3 + w*z3
    if z1 < minz then minz := z1
    if z2 < minz then minz := z2
    if z3 < minz then minz := z3
  let e1 := f3*r1/t1 - s0*x1
  let e2 := f3*r2/t2 - s0*x2
  let e3 := f3*r3/t3 - s0*x3
  let crit := (e1*e2 + e2*e3 + e3*e1)/(s0*s0)
  return { crit, s0, eb1 := e1, eb2 := e2, eb3 := e3, x1, x2, x3,
           g1 := fsqrt2 * t1 * Float.sqrt t1 * m1, g2 := fsqrt2 * t2 * Float.sqrt t2 * m2,
           g3 := fsqrt2 * t3 * Float.sqrt t3 * m3, minz }

def critAt (c : Cfg) (x y : Float) : Float := (shape c x y).crit

def inKang (c : Cfg) (a1 a2 : Float) : Bool :=
  if a1 > f0 && a2 > f0 && a1 + a2 < cpi then
    let (x, y) := ptOfAng a1 a2
    y > f0 && critAt c x y > f0
  else false

-- first exit from K along a ray of the angle chart starting at a point of K; bisection; returns the
-- last parameter found in K
def exitAng (c : Cfg) (a10 a20 dx dy : Float) : Float := Id.run do
  let mut s := f0
  let mut st := 1.0e-9
  let mut hi := f0
  let mut found := false
  for _ in [0:400] do
    let s1 := s + st
    if inKang c (a10 + s1*dx) (a20 + s1*dy) then
      s := s1
      st := st * 1.15
    else
      hi := s1
      found := true
      break
  if !found then return s
  let mut lo := s
  for _ in [0:70] do
    let mid := fhalf*(lo+hi)
    if inKang c (a10 + mid*dx) (a20 + mid*dy) then lo := mid else hi := mid
  return lo

-- frontier of K by rays of the angle chart from (a10, a20); the points returned are in K (inner
-- side); output as points (x, y) of the plane
def traceAng (c : Cfg) (a10 a20 : Float) (n : Nat) (shrink : Float) :
    Array (Float × Float) := Id.run do
  let mut pts : Array (Float × Float) := #[]
  for r in [0:n] do
    let th := f2 * cpi * (r.toFloat + 0.37) / n.toFloat
    let dx := Float.cos th
    let dy := Float.sin th
    let s := shrink * exitAng c a10 a20 dx dy
    pts := pts.push (ptOfAng (a10 + s*dx) (a20 + s*dy))
  return pts

-- signed area of a closed polygon
def polyArea (p : Array (Float × Float)) : Float := Id.run do
  let n := p.size
  let mut a := f0
  for i in [0:n] do
    let (x1, y1) := p[i]!
    let (x2, y2) := p[(i+1) % n]!
    a := a + (x1*y2 - x2*y1)
  return fhalf*a

-- convexity of a closed polygon: number of reflex vertices and the most negative sine of a turning
-- angle (after orienting the polygon positively)
def polyConv (p : Array (Float × Float)) : Nat × Float := Id.run do
  let n := p.size
  let sg := if polyArea p >= f0 then f1 else -f1
  let mut bad := 0
  let mut worst := 1.0e30
  for i in [0:n] do
    let (x0, y0) := p[(i + n - 1) % n]!
    let (x1, y1) := p[i]!
    let (x2, y2) := p[(i+1) % n]!
    let e1x := x1 - x0
    let e1y := y1 - y0
    let e2x := x2 - x1
    let e2y := y2 - y1
    let cr :=
        sg*(e1x*e2y - e1y*e2x)/(Float.sqrt (e1x*e1x + e1y*e1y) * Float.sqrt (e2x*e2x + e2y*e2y))
    if cr < worst then worst := cr
    if cr < -1.0e-9 then bad := bad + 1
  return (bad, worst)

def mapPts (p : Array (Float × Float)) (f : Float → Float → Float × Float) :
    Array (Float × Float) :=
  p.map (fun (x, y) => f x y)

-- chart (r_a^p, r_b^p); p = 0 means the log chart
def chartP (pw : Float) (x y : Float) : Float × Float :=
  let ra := Float.sqrt ((x+f1)*(x+f1) + y*y)
  let rb := Float.sqrt ((x-f1)*(x-f1) + y*y)
  if pw == f0 then (Float.log ra, Float.log rb) else (Float.pow ra pw, Float.pow rb pw)

def argF (args : List String) (i : Nat) (d : Float) : Float :=
  match args[i]? with
  | some s =>
    -- decimal parser: optional sign, digits, optional fraction, optional exponent e[-]dd
    let cs := s.toList
    let (neg, cs) := match cs with
      | '-' :: t => (true, t)
      | t => (false, t)
    let rec go (l : List Char) (mant : Nat) (frac : Nat) (seenDot : Bool) : Nat × Nat × List Char :=
      match l with
      | [] => (mant, frac, [])
      | ch :: t =>
        if ch.isDigit then
          go t (mant*10 + (ch.toNat - 48)) (if seenDot then frac + 1 else frac) seenDot
        else if ch == '.' then go t mant frac true
        else (mant, frac, l)
    let (mant, frac, rest) := go cs 0 0 false
    let v := Float.ofScientific mant true frac
    let v := match rest with
      | 'e' :: '-' :: t => v * Float.exp (-(Float.log 10.0) * (String.ofList t).toNat!.toFloat)
      | 'e' :: t => v * Float.exp ((Float.log 10.0) * (String.ofList t).toNat!.toFloat)
      | _ => v
    if neg then -v else v
  | none => d

def argN (args : List String) (i : Nat) (d : Nat) : Nat := (args[i]? >>= String.toNat?).getD d

def mk1 (px h q : Float) : Cfg :=
  { px := FloatArray.mk #[px], h := FloatArray.mk #[h], q := FloatArray.mk #[q] }

def sci (x : Float) : String :=
  if x == f0 then "0" else
  if x != x then "NaN" else
  let e := Float.floor (Float.log10 (Float.abs x))
  let m := x / Float.exp (e * Float.log 10.0)
  s!"{m}e{e.toInt64.toInt}"
-- V4Main: (N1) fourth derivatives along the u-axes of the potential of one far charge; (N3) matrix
-- concavity.
-- usage: v4 n1 | v4 n3 NTRIAL SEED
def pU (c : Cfg) (ua ub : Float) : Float :=
  match xOfU ua ub with
  | some (x, y) => (planar c x y).p
  | none => 0.0/0.0

-- fourth derivative along direction (da, db) by the five-point stencil with step s, Richardson with
-- s/2
def d4 (c : Cfg) (ua ub da db s : Float) : Float :=
  let st (h : Float) : Float :=
    (pU c (ua - 2.0*h*da) (ub - 2.0*h*db) - 4.0*pU c (ua - h*da) (ub - h*db) + 6.0*pU c ua ub
      - 4.0*pU c (ua + h*da) (ub + h*db) + pU c (ua + 2.0*h*da) (ub + 2.0*h*db))/(h*h*h*h)
  (4.0*st (0.5*s) - st s)/3.0

-- the form tested in the report's N3 (their `mform`), with an optional extra factor eta^(-1/2)
def mform (a1 a2 a3 b1 b2 b3 z1 z2 z3 : Float) (withEta : Bool) : Float :=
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
  let v := (e1*(d2-d3)*(d2-d3) + e2*(d1-d3)*(d1-d3) + e3*(d1-d2)*(d1-d2)) / (l * Float.sqrt l)
  if withEta then v * Float.sqrt (0.5*t3) else v

def inKy (a1 a2 a3 b1 b2 b3 : Float) : Bool :=
  if a1 <= 0.0 || a2 <= 0.0 || a3 <= 0.0 || a1 + b1 >= cpi || a2 + b2 >= cpi ||
      a3 + b3 >= cpi then false else
  let g := Float.sin b1/(Float.sin (a1+b1)*Float.sin a2*Float.sin a3)
         + Float.sin b2/(Float.sin (a2+b2)*Float.sin a1*Float.sin a3)
         + Float.sin b3/(Float.sin (a3+b3)*Float.sin a1*Float.sin a2)
  g < 4.5

def randTri (g : Rng) : (Float × Float × Float) × Rng :=
  let (u1, g1) := g.next
  let (u2, g2) := g1.next
  let (s, t) := if u1 + u2 > 1.0 then (1.0 - u1, 1.0 - u2) else (u1, u2)
  let a := cpi*(0.02 + 0.94*s)
  let b := cpi*(0.02 + 0.94*t)
  ((a, b, cpi - a - b), g2)

def run (args : List String) : IO Unit := do
  let cmd := args[0]?.getD "n1"
  if cmd == "n1" then
    let ua := 0.4
    let ub := 0.45
    IO.println (s!"limits: d^4 xi/du_b^4 = -30 u_b^-6 = {-30.0/Float.pow ub 6.0};  " ++
        s!"d^4(-xi)/du_a^4 = -30 u_a^-6 = {-30.0/Float.pow ua 6.0}")
    for rr in [50.0, 200.0, 1000.0, 10000.0] do
      let cb := mk1 rr 1.0 (rr*rr)
      let ca := mk1 (-rr) 1.0 (rr*rr)
      IO.println (s!"R = {rr}: d^4/du_b^4 of R^2/|x-(R,-1)| = {d4 cb ua ub 0.0 1.0 4.0e-3} " ++
          s!"(step 2e-3: {d4 cb ua ub 0.0 1.0 2.0e-3});  d^4/du_a^4 of R^2/|x-(-R,-1)| = " ++
          s!"{d4 ca ua ub 1.0 0.0 4.0e-3}")
  else
    let nTrial := argN args 1 400000
    let seed := argN args 2 1
    let nE := 13
    for variant in [false, true] do
      let mut bad : Array Nat := Array.replicate nE 0
      let mut tot := 0
      let mut g : Rng := ⟨UInt64.ofNat (seed * 15485863 + 5)⟩
      for _ in [0:nTrial] do
        let ((b1, b2, b3), g1) := randTri g
        let ((a1, a2, a3), g2) := randTri g1
        let ((c1, c2, c3), g3) := randTri g2
        let (v1, g4) := g3.next
        let (v2, g5) := g4.next
        g := g5
        let c1 := a1 + v2*(c1 - a1)
        let c2 := a2 + v2*(c2 - a2)
        let c3 := a3 + v2*(c3 - a3)
        if inKy a1 a2 a3 b1 b2 b3 && inKy c1 c2 c3 b1 b2 b3 then
          tot := tot + 1
          let th := cpi * v1
          let z1 := Float.cos th
          let z2 := Float.cos (th + 2.0*cpi/3.0)
          let z3 := -(z1 + z2)
          let m1 := 0.5*(a1+c1)
          let m2 := 0.5*(a2+c2)
          let m3 := 0.5*(a3+c3)
          let ha := mform a1 a2 a3 b1 b2 b3 z1 z2 z3 variant
          let hc := mform c1 c2 c3 b1 b2 b3 z1 z2 z3 variant
          let hm := mform m1 m2 m3 b1 b2 b3 z1 z2 z3 variant
          let pa := Float.sin a1 * Float.sin a2 * Float.sin a3
          let pc := Float.sin c1 * Float.sin c2 * Float.sin c3
          let pm := Float.sin m1 * Float.sin m2 * Float.sin m3
          for k in [0:nE] do
            let e := -3.0 + 0.5 * k.toFloat
            let fa := Float.pow pa e * ha
            let fc := Float.pow pc e * hc
            let fm := Float.pow pm e * hm
            if fm < 0.5*(fa+fc) - 1.0e-9*(Float.abs fa + Float.abs fc + Float.abs fm) then
              bad := bad.set! k (bad[k]! + 1)
      IO.println (s!"N3 (extra factor eta^(-1/2): {variant}): segments with both ends in K: " ++
          s!"{tot}; midpoint-concavity failures for e = -3, -2.5, ..., 3: {bad}")

end Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.V4

open Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.V4 in
/-- Entry point: `V4.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
