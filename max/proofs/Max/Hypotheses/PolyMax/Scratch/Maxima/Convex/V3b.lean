/-! # Sums: K rasterised globally, all chords in three charts (Lean `Float`, evidence only)

`v3b M NCFG SEED MODE [NP] [verbose]`: NCFG random one-sided configurations of M positive charges
(the generator modes of the checker report, section 2; mode 4 balances the weights within two
decades at a random point); K rasterised in three log-polar charts, K points next to the frontier,
all pairs with 7 points per chord in the angle chart, the log chart and the u-chart. Prints the
configurations with a failing chord in each chart, chords leaving u(H+), (U1) and (GK) failures,
the largest R outside K and min cot A_k.

Claims backed: U1-conjecture, GK-conjecture, angle-convex-sums, N4-inclusions and the sums part of
C4-angle-bound (2800 configurations, 6 749 149 chords: `v3b 2 400 11 0`, `v3b 3 400 12 0`,
`v3b 3 400 13 2` (run by the earlier `v3`, see below), `v3b 2 300 14 3`, `v3b 2 400 21 4`,
`v3b 3 400 22 4`, `v3b 4 300 23 4`, `v3b 5 200 24 1`).

The checker's earlier `V3.lean` (binary `v3`) made the first three runs; it differs from this
file only in the generator mode 4 (absent there), the rounding guard of (GK) (pairs with
|e|²/|u|² <= 1e-8 are skipped here, 1e-20 there) and a line printed for each (GK) failure. So
these three runs give here the same configuration counts, a few unordered pairs fewer, and (GK)
maxima that may differ.

Written by the checker of round two (fifteenth session, `max.7QrDMqtq`). Source: `V3b.lean` of the
checker directory, the concatenation of the parts `VLib`, `V3bMain` (in this order) that its
`build.sh` compiled to the binary `v3b`. Moved here with a namespace, the name `run` for the old
`main`, a top-level `main` that calls it and wrapped lines; what it computes and prints is
unchanged.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/v3b.c Max/Hypotheses/PolyMax/Scratch/Maxima/Convex/V3b.lean` and
`leanc -O2 $TMPDIR/v3b.c -o $TMPDIR/v3b` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.V3b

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
-- V3Main: sums.  Raster K in three log-polar charts (around a, b and around the origin), take K
-- points next to the frontier, and test all pairs: convexity of K in the angle chart, in the log
-- chart and in the u-chart, chords leaving u(H+), (U1), (GK).
-- usage: v3 M NCFG SEED MODE [NP] [verbose]
def fullF (x : Float) : String :=
  if x == f0 then "0" else
  let a := Float.abs x
  let e := Float.floor (Float.log10 a)
  let m := a / Float.exp (e * Float.log 10.0)
  let d := (m * 1.0e15).round.toUInt64.toNat
  s!"{if x < f0 then "-" else ""}{d}e{e.toInt64.toInt - 15}"

def Cfg.fullS (c : Cfg) : String := Id.run do
  let mut s := ""
  for k in [0:c.px.size] do
    s := s ++ s!"[px={fullF (c.px[k]!)} h={fullF (c.h[k]!)} q={fullF (c.q[k]!)}] "
  return s

structure Ras where
  cx : Float
  lr0 : Float
  lr1 : Float
  nr : Nat
  nphi : Nat

def Ras.pt (r : Ras) (i j : Nat) : Float × Float :=
  let lr := r.lr0 + (r.lr1 - r.lr0) * (i.toFloat + fhalf) / r.nr.toFloat
  let ph := cpi * (j.toFloat + fhalf) / r.nphi.toFloat
  let rho := Float.exp lr
  (r.cx + rho * Float.cos ph, rho * Float.sin ph)

-- K points of the raster that have a neighbour outside K ("edge"), and the number of K points
def rasterK (c : Cfg) (r : Ras) : Array (Float × Float) × Array (Float × Float) × Nat := Id.run do
  let mut flags : Array Bool := Array.replicate (r.nr * r.nphi) false
  let mut cnt := 0
  for i in [0:r.nr] do
    for j in [0:r.nphi] do
      let (x, y) := r.pt i j
      if critAt c x y > f0 then
        flags := flags.set! (i*r.nphi + j) true
        cnt := cnt + 1
  let mut edge : Array (Float × Float) := #[]
  let mut inner : Array (Float × Float) := #[]
  for i in [0:r.nr] do
    for j in [0:r.nphi] do
      if flags[i*r.nphi + j]! then
        let nb (ii jj : Nat) : Bool := flags[ii*r.nphi + jj]!
        let allIn := (i == 0 || nb (i-1) j) && (i + 1 >= r.nr || nb (i+1) j) &&
                     (j == 0 || nb i (j-1)) && (j + 1 >= r.nphi || nb i (j+1))
        if allIn then inner := inner.push (r.pt i j) else edge := edge.push (r.pt i j)
  return (edge, inner, cnt)

-- push a K point outwards to the frontier along the ray of the angle chart from the point `ctr` of
-- K
def toFrontier (c : Cfg) (ctr pt : Float × Float) : Float × Float :=
  let (a10, a20) := angOfPt ctr.1 ctr.2
  let (a1, a2) := angOfPt pt.1 pt.2
  let dx := a1 - a10
  let dy := a2 - a20
  let nn := Float.sqrt (dx*dx + dy*dy)
  if nn < 1.0e-14 then pt else
  let s := exitAng c a10 a20 (dx/nn) (dy/nn)
  ptOfAng (a10 + s*dx/nn) (a20 + s*dy/nn)

def subsample (p : Array (Float × Float)) (k : Nat) : Array (Float × Float) := Id.run do
  if p.size <= k then return p
  let mut o : Array (Float × Float) := #[]
  for i in [0:k] do
    o := o.push p[(i * p.size) / k]!
  return o

def genCfg (m mode : Nat) (g0 : Rng) : Cfg × Rng := Id.run do
  let mut g := g0
  let mut pxl : Array Float := #[]
  let mut hl : Array Float := #[]
  let mut ql : Array Float := #[]
  for k in [0:m] do
    let (u1, g1) := g.next
    let (u2, g2) := g1.next
    let (u3, g3) := g2.next
    let (u4, g4) := g3.next
    g := g4
    let ln10 := Float.log 10.0
    if mode == 1 then
      pxl := pxl.push (8.0*u1 - 4.0)
      hl := hl.push (Float.exp (ln10 * (-3.0 + 3.5*u2)))
      ql := ql.push (Float.exp (ln10 * (-1.5 + 2.0*u3)))
    else
      let ty := if mode == 2 then k % 3 else (u4 * 4.0).floor.toUInt64.toNat
      let (px, h) :=
        if ty == 0 then
          let hh := Float.exp (ln10 * (-3.0 + 2.7*u2))
          (-1.0 + hh*(6.0*u1 - 3.0), hh)
        else if ty == 1 then
          let hh := Float.exp (ln10 * (-3.0 + 2.7*u2))
          (1.0 + hh*(6.0*u1 - 3.0), hh)
        else if ty == 2 then
          let hh := Float.exp (ln10 * (0.5 + 2.5*u2))
          ((6.0*u1 - 3.0), hh)
        else
          (8.0*u1 - 4.0, Float.exp (ln10 * (-2.0 + 3.0*u2)))
      -- weights at the equilateral point (0, sqrt 3) within three decades
      let d2 := px*px + (h + 1.7320508)*(h + 1.7320508)
      let spread := if mode == 3 then 6.0 else 3.0
      pxl := pxl.push px
      hl := hl.push h
      ql := ql.push (Float.exp (ln10 * (spread*u3 - 0.5*spread)) * d2 * Float.sqrt d2 / h)
  return ({ px := FloatArray.mk pxl, h := FloatArray.mk hl, q := FloatArray.mk ql }, g)

def genCfg4 (m : Nat) (g0 : Rng) : Cfg × Rng := Id.run do
  let mut g := g0
  let ln10 := Float.log 10.0
  -- a reference point where the weights of the charges are balanced within two decades
  let (v1, g1) := g.next
  let (v2, g2) := g1.next
  let (v3, g3) := g2.next
  g := g3
  let cx := if v3 < 0.33 then -1.0 else if v3 < 0.66 then 1.0 else 0.0
  let rho :=
      if cx == 0.0 then Float.exp (ln10 * (-0.5 + 3.0*v1)) else Float.exp (ln10 * (-3.0 + 3.0*v1))
  let ph := cpi*(0.05 + 0.9*v2)
  let xr := cx + rho*Float.cos ph
  let yr := rho*Float.sin ph
  let mut pxl : Array Float := #[]
  let mut hl : Array Float := #[]
  let mut ql : Array Float := #[]
  for _ in [0:m] do
    let (u1, g1) := g.next
    let (u2, g2) := g1.next
    let (u3, g3) := g2.next
    let (u4, g4) := g3.next
    g := g4
    let ty := (u4 * 5.0).floor.toUInt64.toNat
    let (px, h) :=
      if ty == 0 then (1.0 + Float.exp (ln10 * (-1.5 + 2.5*u1)), Float.exp (ln10 * (-3.0 + 2.5*u2)))
      else if ty == 1 then
        (-1.0 - Float.exp (ln10 * (-1.5 + 2.5*u1)), Float.exp (ln10 * (-3.0 + 2.5*u2)))
      else if ty == 2 then (1.9*u1 - 0.95, Float.exp (ln10 * (-3.0 + 2.5*u2)))
      else if ty == 3 then
        (Float.exp (ln10 * 3.0*u2) * (2.0*u1 - 1.0), Float.exp (ln10 * (0.5 + 2.5*u2)))
      else (8.0*u1 - 4.0, Float.exp (ln10 * (-2.0 + 3.0*u2)))
    let d2 := (px - xr)*(px - xr) + (h + yr)*(h + yr)
    pxl := pxl.push px
    hl := hl.push h
    ql := ql.push (Float.exp (ln10 * (2.0*u3 - 1.0)) * d2 * Float.sqrt d2 / h)
  return ({ px := FloatArray.mk pxl, h := FloatArray.mk hl, q := FloatArray.mk ql }, g)

def run (args : List String) : IO Unit := do
  let m := argN args 0 2
  let nCfg := argN args 1 100
  let seed := argN args 2 1
  let mode := argN args 3 0
  let np := argN args 4 120
  let verbose := argN args 5 0
  let rasters : Array Ras := #[
    { cx := 0.0, lr0 := Float.log 0.2, lr1 := Float.log 2000.0, nr := 130, nphi := 64 },
    { cx := -1.0, lr0 := Float.log 1.0e-4, lr1 := Float.log 2.0, nr := 130, nphi := 64 },
    { cx := 1.0, lr0 := Float.log 1.0e-4, lr1 := Float.log 2.0, nr := 130, nphi := 64 } ]
  let mut g : Rng := ⟨UInt64.ofNat (seed * 104729 + 29)⟩
  let mut nEmpty := 0
  let mut nAngBad := 0
  let mut nLogBad := 0
  let mut nUBad := 0
  let mut nExitCfg := 0
  let mut nU1Cfg := 0
  let mut nGKCfg := 0
  let mut nOutDB := 0
  let mut minCot := 1.0e30
  let mut tPairs := 0
  let mut tAng := 0
  let mut tExit := 0
  let mut tU1 := 0
  let mut tGK := 0
  let mut wR := -1.0e30
  let mut wGK := -1.0e30
  let mut wAngCrit := 1.0e30
  for t in [0:nCfg] do
    let (c, g1) := if mode >= 4 then genCfg4 m g else genCfg m mode g
    g := g1
    let mut edge : Array (Float × Float) := #[]
    let mut inner : Array (Float × Float) := #[]
    let mut cnt := 0
    for r in rasters do
      let (e, i, k) := rasterK c r
      edge := edge ++ e
      inner := inner ++ i
      cnt := cnt + k
    if cnt == 0 then
      nEmpty := nEmpty + 1
      if verbose > 0 then IO.println s!"cfg {t}: K not found; {c.fullS}"
    else
      -- the K point with the largest crit as centre; push the edge points to the frontier along
      -- rays
      let mut ctr := (if inner.size > 0 then inner[0]! else edge[0]!)
      let mut best := -1.0e30
      for p in inner ++ edge do
        let v := critAt c p.1 p.2
        if v > best then
          best := v
          ctr := p
      let e0 := subsample edge np
      let mut pts : Array (Float × Float) := #[]
      for p in e0 do
        pts := pts.push p                       -- raster point (in K, close to the frontier)
        pts := pts.push (toFrontier c ctr p)    -- frontier point on the ray through it
      let n := pts.size
      let mut cfgAng := 0
      let mut cfgLog := 0
      let mut cfgU := 0
      let mut cfgExit := 0
      let mut cfgU1 := 0
      let mut cfgGK := 0
      let mut cfgOut := 0
      let mut cfgCot := 1.0e30
      let mut cfgWorstAng := 1.0e30
      let mut wa : (Float × Float) × (Float × Float) := ((0.0, 0.0), (0.0, 0.0))
      let pls := pts.map (fun (x, y) => planar c x y)
      for (x, y) in pts do
        let sh := shape c x y
        if sh.minz <= f0 then cfgOut := cfgOut + 1
        if sh.x1 < cfgCot then cfgCot := sh.x1
        if sh.x2 < cfgCot then cfgCot := sh.x2
        if sh.x3 < cfgCot then cfgCot := sh.x3
      for i in [0:n] do
        let (x1, y1) := pts[i]!
        let (a1, a2) := angOfPt x1 y1
        let (ua1, ub1) := uOf x1 y1
        let p1 := pls[i]!
        let tr1 := Float.abs (p1.uaa + p1.ubb)
        for j in [0:n] do
          if j != i then
            let (x2, y2) := pts[j]!
            let (ua2, ub2) := uOf x2 y2
            let ex := ua2 - ua1
            let ey := ub2 - ub1
            let e2 := ex*ex + ey*ey
            if e2 > 1.0e-8*(ua1*ua1 + ub1*ub1) then
              let p2 := pls[j]!
              let gk := (p2.p - p1.p - (p1.al*ex + p1.be*ey))/(tr1*e2)
              if gk > wGK then wGK := gk
              if gk > 1.0e-7 then
                cfgGK := cfgGK + 1
                IO.println (s!"   GK pair: x1=({fullF x1},{fullF y1}) " ++
                    s!"x2=({fullF x2},{fullF y2}) gk={sci gk} " ++
                    s!"|e|^2/|u|^2={sci (e2/(ua1*ua1+ub1*ub1))} P1={fullF p1.p} P2={fullF p2.p} " ++
                    s!"F1=({fullF p1.al},{fullF p1.be}) tr1={sci tr1} " ++
                    s!"crit1={sci (critAt c x1 y1)} crit2={sci (critAt c x2 y2)}")
              if j > i then
                tPairs := tPairs + 1
                let (b1, b2) := angOfPt x2 y2
                let l1a := Float.log ua1
                let l1b := Float.log ub1
                let l2a := Float.log ua2
                let l2b := Float.log ub2
                let mut bAng := false
                let mut bLog := false
                let mut bU := false
                let mut bE := false
                let mut bU1 := false
                for k in [1:8] do
                  let s := k.toFloat / 8.0
                  -- angle chart
                  let (x, y) := ptOfAng (a1 + s*(b1-a1)) (a2 + s*(b2-a2))
                  let v := critAt c x y
                  if v <= f0 then
                    bAng := true
                    if v < cfgWorstAng then
                      cfgWorstAng := v
                      wa := ((x1, y1), (x2, y2))
                  -- log chart
                  match xOfU (Float.exp (l1a + s*(l2a-l1a))) (Float.exp (l1b + s*(l2b-l1b))) with
                  | some (x, y) => if critAt c x y <= f0 then bLog := true
                  | none => bLog := true
                  -- u chart
                  match xOfU (ua1 + s*ex) (ub1 + s*ey) with
                  | some (x, y) =>
                    if critAt c x y <= f0 then
                      bU := true
                      let pl := planar c x y
                      let d2 := pl.uaa*ex*ex + f2*pl.uab*ex*ey + pl.ubb*ey*ey
                      let r := d2/(Float.abs (pl.uaa + pl.ubb) * e2)
                      if r > wR then wR := r
                      if r > 1.0e-7 then bU1 := true
                  | none => bE := true
                if bAng then cfgAng := cfgAng + 1
                if bLog then cfgLog := cfgLog + 1
                if bU then cfgU := cfgU + 1
                if bE then cfgExit := cfgExit + 1
                if bU1 then cfgU1 := cfgU1 + 1
      if cfgAng > 0 then nAngBad := nAngBad + 1
      if cfgLog > 0 then nLogBad := nLogBad + 1
      if cfgU > 0 then nUBad := nUBad + 1
      if cfgExit > 0 then nExitCfg := nExitCfg + 1
      if cfgU1 > 0 then nU1Cfg := nU1Cfg + 1
      if cfgGK > 0 then nGKCfg := nGKCfg + 1
      if cfgOut > 0 then nOutDB := nOutDB + 1
      if cfgCot < minCot then minCot := cfgCot
      if cfgWorstAng < wAngCrit then wAngCrit := cfgWorstAng
      tAng := tAng + cfgAng
      tExit := tExit + cfgExit
      tU1 := tU1 + cfgU1
      tGK := tGK + cfgGK
      if verbose > 0 || cfgAng > 0 || cfgExit > 0 || cfgU1 > 0 || cfgGK > 0 then
        IO.println (s!"cfg {t}: Kpts {cnt} edge {edge.size} used {n}; chords failing: angle " ++
            s!"{cfgAng} (worst crit {sci cfgWorstAng} between ({fullF wa.1.1},{fullF wa.1.2}) " ++
            s!"and ({fullF wa.2.1},{fullF wa.2.2})) log {cfgLog} u {cfgU} leaveH {cfgExit} U1 " ++
            s!"{cfgU1} GK {cfgGK}; minCot {cfgCot}; outDB pts {cfgOut}; centre " ++
            s!"({ctr.1},{ctr.2}) crit {best}")
        IO.println s!"     {c.fullS}"
        (← IO.getStdout).flush
  IO.println (s!"SUMMARY m={m} mode={mode} seed={seed}: configs {nCfg}, K not found {nEmpty}; " ++
      s!"configs with a failing chord: angle chart {nAngBad}, log chart {nLogBad}, u chart " ++
      s!"{nUBad}, chord leaves u(H+) {nExitCfg}, (U1) {nU1Cfg}, (GK) {nGKCfg}; configs with a K " ++
      s!"point outside D_B of a charge {nOutDB}")
  IO.println (s!"   unordered pairs {tPairs}: angle-chart failures {tAng} (worst crit " ++
      s!"{sci wAngCrit}), leave u(H+) {tExit}, (U1) failures {tU1} (max R outside K {sci wR}), " ++
      s!"(GK) failures {tGK} (max {sci wGK}); min cot A_k {minCot}")

end Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.V3b

open Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.V3b in
/-- Entry point: `V3b.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
