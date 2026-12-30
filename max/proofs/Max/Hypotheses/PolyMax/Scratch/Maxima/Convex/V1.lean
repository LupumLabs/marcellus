/-! # Theorems A, B, E and (C1)-(C3) against the planar Hessian (Lean `Float`, evidence only)

`v1 NTRIAL SEED`: random one-sided configurations (m = 1..6) and random points; compares the
distance formula of Theorem A, the matrix (2.1) of Theorem B, the sign of e_2(Ebar), the charge
map of Theorem E and the identities of (C1)-(C3) with an independent evaluation (the Hessian of
P in the u-chart by the chain rule from the planar Hessian; central differences as a control).
Prints the largest relative errors and the mismatch counts.

Claims backed (checker verdicts): A-distance, B-hessian, C1-closed-form, C2-C3-hyperbolic-centre,
E-charge-map (`v1 400000 3`, the checker's `v1_out.txt`: Theorem A max rel err 2.2e-11, (2.1)
6.0e-11, 0 sign mismatches).

Written by the checker of round two (fifteenth session, `max.7QrDMqtq`). Library `VLib`: the planar
Hessian by the chain rule, frontier by rays uniform in the angle chart (the raw method; on lobes
near a site or far away it produces the artefacts of section 4 of the checker report). Source:
`V1.lean` of the checker directory, the concatenation of the parts `VLib`, `V1Main` (in this order)
that its `build.sh` compiled to the binary `v1`. Moved here with a namespace, the name `run` for the
old `main`, a top-level `main` that calls it and wrapped lines; what it computes and prints is
unchanged.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/v1.c Max/Hypotheses/PolyMax/Scratch/Maxima/Convex/V1.lean` and
`leanc -O2 $TMPDIR/v1.c -o $TMPDIR/v1` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.V1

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
-- V1Main: Theorems A, B, E and (C1)-(C3) against the planar Hessian (chain rule), random
-- configurations.
-- usage: v1 NTRIAL SEED
def relErr (a b s : Float) : Float := Float.abs (a - b) / s

def run (args : List String) : IO Unit := do
  let nTrial := argN args 0 100000
  let seed := argN args 1 1
  let mut g : Rng := ⟨UInt64.ofNat (seed * 104729 + 3)⟩
  let mut worstA := 0.0
  let mut worstB := 0.0
  let mut worstE := 0.0
  let mut worstP := 0.0
  let mut worstFD := 0.0
  let mut nFD := 0
  let mut nFDt := 0
  let mut signBad := 0
  let mut nIn := 0
  let mut nInByM : Array Nat := #[0,0,0,0,0,0,0,0]
  let mut worstG := 0.0
  let mut worstC2 := 0.0
  let mut worstC3 := 0.0
  let mut minG := 1.0e30
  let mut nG := 0
  let mut e1neg := 0     -- points with crit > 0 but e_1(Ebar) <= 0
  for t in [0:nTrial] do
    let (um, g1) := g.next
    g := g1
    let m := 1 + (um * 6.0).floor.toUInt64.toNat
    let mut pxl : Array Float := #[]
    let mut hl : Array Float := #[]
    let mut ql : Array Float := #[]
    for _ in [0:m] do
      let (u1, g1) := g.next
      let (u2, g2) := g1.next
      let (u3, g3) := g2.next
      g := g3
      pxl := pxl.push (8.0*u1 - 4.0)
      hl := hl.push (Float.exp (Float.log 10.0 * (-2.5 + 4.0*u2)))
      ql := ql.push (Float.exp (Float.log 10.0 * (-1.5 + 3.0*u3)))
    let c : Cfg := { px := FloatArray.mk pxl, h := FloatArray.mk hl, q := FloatArray.mk ql }
    -- a point: half of the time uniform in the angle simplex, otherwise log-uniform height
    let (u1, g1) := g.next
    let (u2, g2) := g1.next
    let (u3, g3) := g2.next
    g := g3
    let (x, y) :=
      if u3 < 0.5 then
        let (s, tt) := if u1 + u2 > 1.0 then (1.0 - u1, 1.0 - u2) else (u1, u2)
        ptOfAng (cpi*(0.01 + 0.97*s)) (cpi*(0.01 + 0.97*tt))
      else (10.0*u1 - 5.0, Float.exp (Float.log 10.0 * (-1.5 + 3.0*u2)))
    let pl := planar c x y
    let sh := shape c x y
    let (ua, ub) := uOf x y
    -- Theorem A
    for k in [0:m] do
      let h := hl[k]!
      let px := pxl[k]!
      let z1 := sh.x1 + (1.0 - px)/h
      let z2 := sh.x2 + (1.0 + px)/h
      let z3 := sh.x3 + (px*px + h*h - 1.0)/(2.0*h)
      let l := z1*z2 + z2*z3 + z3*z1
      let d2 := (x-px)*(x-px) + (y+h)*(y+h)
      let e := relErr d2 (y*h*l) d2
      if e > worstA then worstA := e
    -- Theorem B (2.1): -Hess_u P = eta^(-1/2) tau1 tau2 tau3 [[ (E2+E3)/ua^2, -E3/(ua ub)], [.,
    -- (E1+E3)/ub^2 ]]
    let t1 := sh.x2 + sh.x3
    let t2 := sh.x1 + sh.x3
    let t3 := sh.x1 + sh.x2
    let fac := t1*t2*t3/Float.sqrt y
    let baa := -fac*(sh.eb2 + sh.eb3)/(ua*ua)
    let bab := fac*sh.eb3/(ua*ub)
    let bbb := -fac*(sh.eb1 + sh.eb3)/(ub*ub)
    let sc := Float.abs pl.uaa + Float.abs pl.uab + Float.abs pl.ubb
    let eB := (Float.abs (baa - pl.uaa) + Float.abs (bab - pl.uab) + Float.abs (bbb - pl.ubb))/sc
    if eB > worstB then worstB := eB
    -- sign agreement
    let inPl := pl.inK
    let inSh := sh.crit > 0.0
    if inPl then
      nIn := nIn + 1
      nInByM := nInByM.set! m (nInByM[m]! + 1)
    if inPl != inSh && Float.abs sh.crit > 1.0e-7 then
      signBad := signBad + 1
      if signBad <= 5 then IO.println (s!"SIGN MISMATCH at ({x},{y}) crit={sh.crit} planar " ++
          s!"dn={pl.dn} cfg {c.show}")
    if inSh && sh.eb1 + sh.eb2 + sh.eb3 <= 0.0 then e1neg := e1neg + 1
    -- Theorem E
    let eE :=
        (Float.abs (sh.g1 - pl.al) + Float.abs (sh.g2 - pl.be))/(Float.abs pl.al + Float.abs pl.be)
    if eE > worstE then worstE := eE
    let eP := relErr pl.p (sh.g1*ua + sh.g2*ub + 0.5*sh.g3) pl.p
    if eP > worstP then worstP := eP
    -- finite differences of P in the u-chart (every 50th trial)
    if t % 50 == 0 then
      let d := 2.0e-5
      let da := d*ua
      let db := d*ub
      let pu (va vb : Float) : Float :=
        match xOfU va vb with
        | some (xx, yy) => (planar c xx yy).p
        | none => 0.0/0.0
      let p00 := pu ua ub
      let faa := (pu (ua+da) ub - 2.0*p00 + pu (ua-da) ub)/(da*da)
      let fbb := (pu ua (ub+db) - 2.0*p00 + pu ua (ub-db))/(db*db)
      let fab := (pu (ua+da) (ub+db) - pu (ua+da) (ub-db) - pu (ua-da) (ub+db) +
          pu (ua-da) (ub-db))/(4.0*da*db)
      let eF := (Float.abs (faa - pl.uaa) + Float.abs (fab - pl.uab) + Float.abs (fbb - pl.ubb))/sc
      if eF == eF && y > 0.7 && y < 6.0 && x > -3.0 && x < 3.0 then
        nFDt := nFDt + 1
        if eF > worstFD then worstFD := eF
        if eF > 1.0e-4 then
          nFD := nFD + 1
          if nFD <= 3 then IO.println (s!"FD large: {sci eF} at ({x},{y}) u=({ua},{ub}) " ++
              s!"H=({pl.uaa},{pl.uab},{pl.ubb}) FD=({faa},{fab},{fbb})")
    -- one charge: (C1), (C2), (C3)
    if m == 1 then
      let h := hl[0]!
      let px := pxl[0]!
      let (a1, a2) := angOfPt x y
      let a3 := cpi - a1 - a2
      let (b1, b2) := angOfPt px h
      let b3 := cpi - b1 - b2
      if a1 + b1 < cpi - 1.0e-3 && a2 + b2 < cpi - 1.0e-3 && a3 + b3 < cpi - 1.0e-3 then
        nG := nG + 1
        let gA := Float.sin b1/(Float.sin (a1+b1) * Float.sin a2 * Float.sin a3)
                + Float.sin b2/(Float.sin (a2+b2) * Float.sin a1 * Float.sin a3)
                + Float.sin b3/(Float.sin (a3+b3) * Float.sin a1 * Float.sin a2)
        if gA < minG then minG := gA
        -- crit = 9/g - 2
        let eG := Float.abs (sh.crit - (9.0/gA - 2.0))/(1.0 + Float.abs sh.crit)
        if eG > worstG then worstG := eG
        -- (C2): c from a_k = z_k tau_k / L
        let z1 := sh.x1 + cot b1
        let z2 := sh.x2 + cot b2
        let z3 := sh.x3 + cot b3
        let l := z1*z2 + z2*z3 + z3*z1
        let k1 := z1*t1/l
        let k2 := z2*t2/l
        let k3 := z3*t3/l
        let sq := Float.sqrt (k1*k2*k3)
        let c1 := k2*k3/sq
        let c2 := k1*k3/sq
        let c3 := k1*k2/sq
        let bxc := 0.5*(t1*c1 + t2*c2 + t3*c3)
        let e2c := c1*c2 + c2*c3 + c3*c1
        let eC :=
            Float.abs (k1+k2+k3 - 1.0) + Float.abs (e2c - 1.0) + Float.abs (gA - 4.0*bxc*bxc)/gA
        -- |Xi|^2 = 1 - 4 crit... : (1 - 9|Xi|^2)/4 = crit  and  |Xi|^2 = 1 - 1/B^2
        let xi2 := (1.0 - 4.0*sh.crit)/9.0
        let eC := eC + Float.abs (xi2 - (1.0 - 1.0/(bxc*bxc)))
        if eC > worstC2 then worstC2 := eC
      -- (C3): the centre
      let c1 := 0.5*(cpi - b1)
      let c2 := 0.5*(cpi - b2)
      let (xc, yc) := ptOfAng c1 c2
      let shc := shape c xc yc
      let e3 := Float.abs (shc.crit - 0.25)
      if e3 > worstC3 then worstC3 := e3
  IO.println s!"trials {nTrial}; points in K (planar) {nIn}, by m: {nInByM}"
  IO.println s!"Theorem A  max rel err {sci worstA}"
  IO.println (s!"Theorem B  max rel err of the matrix (2.1) against the chain-rule Hessian " ++
      s!"{sci worstB}; sign mismatches {signBad}; crit>0 with e1(Ebar)<=0: {e1neg}")
  IO.println (s!"chain-rule Hessian against finite differences of P(u): max rel err " ++
      s!"{sci worstFD} (errors above 1e-4: {nFD} of {nFDt} points with 0.7<y<6, |x|<3)")
  IO.println (s!"Theorem E  max rel err of (alpha,beta) {sci worstE}; of P = alpha ua + beta ub " ++
      s!"+ gamma3/2: {sci worstP}")
  IO.println (s!"one charge: points in D_B {nG}; (C1) crit = 9/g - 2 max err {sci worstG}; (C2) " ++
      s!"max err {sci worstC2}; min g {minG}; (C3) |crit(centre) - 1/4| max {sci worstC3}")

end Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.V1

open Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.V1 in
/-- Entry point: `V1.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
