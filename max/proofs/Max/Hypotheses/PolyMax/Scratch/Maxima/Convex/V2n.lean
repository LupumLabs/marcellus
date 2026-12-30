/-! # Certificates and single-charge lobes, corrected method (Lean `Float`, evidence only)

`v2n cert`: the numbers of the two certificates by the chain rule (no closed form, no jets): at
the three points of certificate 1 and, for q = h² at (0, -h) with h = 40, 400, 4000, 10^5, at the
three points of certificate 2, det/tr² of Hess_u P and of the planar Hessian; the closed form of
the uniform field. `v2n lobe PX H N NT STRIDE SHRINK`: one charge at (PX, -H), N frontier rays;
reflex vertices of the frontier polygon in the angle, u and log charts, cusps, rotation of the
tangent and of the kernel, all chords (NT points each, every STRIDE-th point), and p_-, p_+ by
bisection. `v2n rand NCFG SEED N NT STRIDE MODE`: the same for NCFG random single charges.

Claims backed: C4-angle-bound, D-angle-convex, L7-cusp-count and U1-conjecture / GK-conjecture for
one charge (`v2n rand 150 2 240 8 1 1`, `v2n rand 150 3 240 8 1 2`, the checker's `randn_m1.txt`,
`randn_m2.txt`), L6-chart-exponent and p-range (`v2n lobe PX H 1440 NT STRIDE 1.0` for the charges
of `records/prange_out.txt`, the checker's log, where the lines were extracted from this output;
NT and STRIDE are not recorded and do not change p_-, p_+: p_- = -0.750078 at (1, -1e-4));
`v2n cert` prints the same as `v2 cert`.

Written by the checker of round two (fifteenth session, `max.7QrDMqtq`). Library `VLibN`: as `VLib`,
with rays spread evenly as seen from the centre and polygon convexity tested after whitening (the
corrected method). Source: `V2n.lean` of the checker directory, the concatenation of the parts
`VLibN`, `ALibN`, `V2Main` (in this order) that its `build.sh` compiled to the binary `v2n`. Moved
here with a namespace, the name `run` for the old `main`, a top-level `main` that calls it and
wrapped lines; what it computes and prints is unchanged.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/v2n.c Max/Hypotheses/PolyMax/Scratch/Maxima/Convex/V2n.lean` and
`leanc -O2 $TMPDIR/v2n.c -o $TMPDIR/v2n` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.V2n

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
  let mut st := 1.0e-13
  let mut hi := f0
  let mut found := false
  for _ in [0:600] do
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
  -- ray directions: uniform in the angle seen in the upper half plane at the centre, pushed to the
  -- angle chart by the Jacobian of (xi, eta) -> (A1, A2); the rays themselves are straight in the
  -- angle chart
  let (xc, yc) := ptOfAng a10 a20
  let ra2 := (xc+f1)*(xc+f1) + yc*yc
  let rb2 := (xc-f1)*(xc-f1) + yc*yc
  let j11 := yc/rb2
  let j12 := (f1 - xc)/rb2
  let j21 := -yc/ra2
  let j22 := (f1 + xc)/ra2
  for r in [0:n] do
    let th := f2 * cpi * (r.toFloat + 0.37) / n.toFloat
    let ex := Float.cos th
    let ey := Float.sin th
    let dx0 := j11*ex + j12*ey
    let dy0 := j21*ex + j22*ey
    let nn := Float.sqrt (dx0*dx0 + dy0*dy0)
    let dx := dx0/nn
    let dy := dy0/nn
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
def polyConv (p0 : Array (Float × Float)) : Nat × Float := Id.run do
  let n := p0.size
  -- whiten: an affine map (convexity is unchanged) that makes the point cloud isotropic
  let mut mx := f0
  let mut my := f0
  for (x, y) in p0 do
    mx := mx + x
    my := my + y
  mx := mx / n.toFloat
  my := my / n.toFloat
  let mut sxx := f0
  let mut sxy := f0
  let mut syy := f0
  for (x, y) in p0 do
    sxx := sxx + (x-mx)*(x-mx)
    sxy := sxy + (x-mx)*(y-my)
    syy := syy + (y-my)*(y-my)
  let l11 := Float.sqrt sxx
  let l21 := sxy / l11
  let l22 := Float.sqrt (syy - l21*l21)
  let p := p0.map (fun (x, y) =>
    let wx := (x - mx)/l11
    let wy := ((y - my) - l21*wx)/l22
    (wx, wy))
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
-- ALib: analysis of one lobe (the component of K seen by rays of the angle chart from a given point
-- of K).
structure Res where
  n : Nat
  minCot : Float
  badAng : Nat
  wAng : Float
  badU : Nat
  wU : Float
  badLog : Nat
  wLog : Float
  cusps : Nat
  rotT : Float       -- total rotation of the tangent in the u-chart (K on the left), in units of pi
  rotV : Float       -- total rotation of the kernel line, in units of pi
  maxdV : Float      -- largest increment of the kernel angle (negative everywhere <=> "turns")
  nPairs : Nat
  nU : Nat           -- chords with a sampled point outside K
  nExit : Nat        -- chords with a sampled point outside u(H+)
  maxR : Float       -- max over chord points of Hess_u P[e,e]/(|tr| |e|^2)
  maxRout : Float    -- the same over chord points outside K
  nU1 : Nat          -- chords with Hess_u P[e,e] > 0 at a sampled point
  maxGK : Float      -- max over ordered pairs of (P2 - P1 - <F1, u2-u1>)/(|tr H1| |e|^2)
  nGK : Nat
  outDB : Nat        -- frontier points with some z^p_k <= 0
deriving Inhabited

def wrapPi (a : Float) : Float :=      -- into (-pi, pi]
  let t := a - f2*cpi*Float.floor ((a + cpi)/(f2*cpi))
  t
def wrapHalf (a : Float) : Float :=    -- into (-pi/2, pi/2]
  a - cpi*Float.floor ((a + fhalf*cpi)/cpi)

-- kernel direction of the symmetric matrix [[a,b],[b,d]] (eigenvector of the eigenvalue of smaller
-- modulus)
def kerDir (a b d : Float) : Float × Float :=
  let tr := a + d
  let df := a - d
  let rt := Float.sqrt (df*df + 4.0*b*b)
  let l1 := fhalf*(tr + rt)
  let l2 := fhalf*(tr - rt)
  let l := if Float.abs l1 < Float.abs l2 then l1 else l2
  -- (b, l - a) or (l - d, b)
  let (vx, vy) := if Float.abs (l - a) > Float.abs (l - d) then (b, l - a) else (l - d, b)
  let nn := Float.sqrt (vx*vx + vy*vy)
  (vx/nn, vy/nn)

def analyse (c : Cfg) (a10 a20 : Float) (n nT stride : Nat) (shrink : Float)
    (doPairs : Bool) : Res := Id.run do
  let fr0 := traceAng c a10 a20 n f1
  -- orient positively in the u-chart
  let u0 := mapPts fr0 uOf
  let fr := if polyArea u0 >= f0 then fr0 else fr0.reverse
  let up := mapPts fr uOf
  let mut minCot := 1.0e30
  let mut outDB := 0
  for (x, y) in fr do
    let sh := shape c x y
    if sh.x1 < minCot then minCot := sh.x1
    if sh.x2 < minCot then minCot := sh.x2
    if sh.x3 < minCot then minCot := sh.x3
    if sh.minz <= f0 then outDB := outDB + 1
  let (badAng, wAng) := polyConv (mapPts fr angOfPt)
  let (badU, wU) := polyConv up
  let (badLog, wLog) := polyConv (mapPts fr (chartP f0))
  -- kernel and tangent, in whitened coordinates y = L^{-1}(u - mean) of the u-chart (a linear
  -- change: the kernel line, the tangent and the sign of T x v are transported; rotation numbers
  -- are unchanged)
  let mut wmx := f0
  let mut wmy := f0
  for (x, y) in up do
    wmx := wmx + x
    wmy := wmy + y
  wmx := wmx / n.toFloat
  wmy := wmy / n.toFloat
  let mut sxx := f0
  let mut sxy := f0
  let mut syy := f0
  for (x, y) in up do
    sxx := sxx + (x-wmx)*(x-wmx)
    sxy := sxy + (x-wmx)*(y-wmy)
    syy := syy + (y-wmy)*(y-wmy)
  let l11 := Float.sqrt sxx
  let l21 := sxy / l11
  let l22 := Float.sqrt (syy - l21*l21)
  let upRaw := up
  let up := upRaw.map (fun (x, y) =>
    let wx := (x - wmx)/l11
    ((wx, ((y - wmy) - l21*wx)/l22) : Float × Float))
  let mut vs : Array (Float × Float) := #[]
  for (x, y) in fr do
    let pl := planar c x y
    let (kx, ky) := kerDir pl.uaa pl.uab pl.ubb
    let wx := kx/l11
    let wy := (ky - l21*wx)/l22
    let nn := Float.sqrt (wx*wx + wy*wy)
    vs := vs.push (wx/nn, wy/nn)
  let mut rotT := f0
  let mut rotV := f0
  let mut maxdV := -1.0e30
  let mut cusps := 0
  let mut pvx := f0
  let mut pvy := f0
  let mut ps := f0
  let mut pT := f0
  let mut pV := f0
  for i in [0:n+1] do
    let j := i % n
    let (x0, y0) := up[(j + n - 1) % n]!
    let (x2, y2) := up[(j + 1) % n]!
    let tx := x2 - x0
    let ty := y2 - y0
    let (vx0, vy0) := vs[j]!
    let (vx, vy) := if i > 0 && vx0*pvx + vy0*pvy < f0 then (-vx0, -vy0) else (vx0, vy0)
    let s := tx*vy - ty*vx
    let aT := Float.atan2 ty tx
    let aV := Float.atan2 vy vx
    if i > 0 then
      if s * ps < f0 then cusps := cusps + 1
      rotT := rotT + wrapPi (aT - pT)
      let dv := wrapHalf (aV - pV)
      rotV := rotV + dv
      if dv > maxdV then maxdV := dv
    pvx := vx
    pvy := vy
    ps := s
    pT := aT
    pV := aV
  let mut nPairs := 0
  let mut nU := 0
  let mut nExit := 0
  let mut maxR := -1.0e30
  let mut maxRout := -1.0e30
  let mut nU1 := 0
  let mut maxGK := -1.0e30
  let mut nGK := 0
  if doPairs then
    -- points shrunk towards the centre in the angle chart
    let frs := if shrink >= f1 then fr else traceAng c a10 a20 n shrink
    let us := mapPts frs uOf
    let pls := frs.map (fun (x, y) => planar c x y)
    for i in [0:n] do
      let (a1, a2) := us[i]!
      let p1 := pls[i]!
      let tr1 := Float.abs (p1.uaa + p1.ubb)
      let mut k := 1
      while k < n do
        let j := (i + k) % n
        let (b1, b2) := us[j]!
        let p2 := pls[j]!
        let ex := b1 - a1
        let ey := b2 - a2
        let e2 := ex*ex + ey*ey
        let gk := (p2.p - p1.p - (p1.al*ex + p1.be*ey))/(tr1*e2)
        -- a failure must be well above the rounding of P (30 ulp)
        let raw := p2.p - p1.p - (p1.al*ex + p1.be*ey)
        let sig := raw > 4.0e-15*Float.abs p1.p
        if sig && gk > maxGK then maxGK := gk
        if sig && gk > 1.0e-9 then nGK := nGK + 1
        if j > i then
          nPairs := nPairs + 1
          let mut bU := false
          let mut bE := false
          let mut bU1 := false
          for t in [1:nT] do
            let s := t.toFloat / nT.toFloat
            match xOfU (a1 + s*ex) (a2 + s*ey) with
            | some (x, y) =>
              let pl := planar c x y
              let d2 := pl.uaa*ex*ex + f2*pl.uab*ex*ey + pl.ubb*ey*ey
              let r := d2/(Float.abs (pl.uaa + pl.ubb) * e2)
              let ink := critAt c x y > f0
              if !ink then
                bU := true
                if r > maxRout then maxRout := r
              if r > maxR then maxR := r
              if r > 1.0e-9 then bU1 := true
            | none => bE := true
          if bU then nU := nU + 1
          if bE then nExit := nExit + 1
          if bU1 then nU1 := nU1 + 1
        k := k + stride
  return { n, minCot, badAng, wAng, badU, wU, badLog, wLog, cusps, rotT := rotT/cpi,
           rotV := rotV/cpi, maxdV,
           nPairs, nU, nExit, maxR, maxRout, nU1, maxGK, nGK, outDB }

def Res.show (r : Res) : String :=
  (s!"n={r.n} minCot={r.minCot} reflex(angle)={r.badAng} [{sci r.wAng}] reflex(u)={r.badU} " ++
      s!"[{sci r.wU}] reflex(log)={r.badLog} [{sci r.wLog}] cusps={r.cusps} rotT/pi={r.rotT} " ++
      s!"rotV/pi={r.rotV} max dV={sci r.maxdV} outDB={r.outDB}") ++
  (if r.nPairs > 0 then (s!" | chords {r.nPairs}: leaveK {r.nU} leaveH {r.nExit} U1fail {r.nU1} " ++
      s!"maxR {sci r.maxR} maxRoutK {sci r.maxRout} | GK fail {r.nGK} max {sci r.maxGK}") else "")

-- convexity of the lobe in the chart (r_a^p, r_b^p)
def convP (fr : Array (Float × Float)) (pw : Float) : Bool := Id.run do
  -- normalise r_a, r_b by their geometric means over the frontier (a diagonal linear map: convexity
  -- is unchanged)
  let mut sa := f0
  let mut sb := f0
  for (x, y) in fr do
    let (la, lb) := chartP f0 x y
    sa := sa + la
    sb := sb + lb
  let ma := sa / fr.size.toFloat
  let mb := sb / fr.size.toFloat
  let pts := fr.map (fun (x, y) =>
    let (la, lb) := chartP f0 x y
    if pw == f0 then (la, lb) else (Float.exp (pw*(la - ma)), Float.exp (pw*(lb - mb))))
  return (polyConv pts).1 == 0
-- V2Main: certificates and one-charge lobes.
-- usage: v2 cert | v2 lobe PX H N NT STRIDE SHRINK | v2 rand NCFG SEED N NT STRIDE MODE
def centre1 (px h : Float) : Float × Float :=
  let (b1, b2) := angOfPt px h
  (fhalf*(cpi - b1), fhalf*(cpi - b2))

def certPoint (c : Cfg) (name : String) (ua ub : Float) : IO Unit := do
  match xOfU ua ub with
  | some (x, y) =>
    let pl := planar c x y
    let sh := shape c x y
    IO.println (s!"  {name}: u=({ua},{ub}) x=({x},{y}) crit(shape)={sci sh.crit} [9/g-2] " ++
        s!"g-9/2={sci (9.0/(sh.crit+2.0) - 4.5)} minz={sh.minz} | chain rule: tr " ++
        s!"Hess_u={sci (pl.uaa+pl.ubb)} det/tr^2={sci pl.dnU} | planar Hess f_F: " ++
        s!"tr={sci (pl.hxx+pl.hyy)} det/tr^2={sci pl.dn}")
  | none => IO.println s!"  {name}: not in u(H+)"

def run (args : List String) : IO Unit := do
  let cmd := args[0]?.getD "cert"
  if cmd == "cert" then
    IO.println "Certificate 1: q = 1 at (1, -1/10)"
    let c := mk1 1.0 0.1 1.0
    certPoint c "u1" (89.0/200.0) (117.0/400.0)
    certPoint c "um" (413.0/800.0) (6277.0/20000.0)
    certPoint c "u2" (47.0/80.0) (419.0/1250.0)
    for hh in [40.0, 400.0, 4000.0, 1.0e5] do
      IO.println s!"Certificate 2: q = h^2 at (0, -h), h = {hh}"
      let c := mk1 0.0 hh (hh*hh)
      certPoint c "u1" (7.0/8.0) (91.0/120.0)
      certPoint c "um" (49.0/60.0) (49.0/60.0)
      certPoint c "u2" (91.0/120.0) (7.0/8.0)
    -- uniform field: 9 eta^2 (1 - xi^2) - 2 ra^2 rb^2
    for (ua, ub) in [(7.0/8.0, 91.0/120.0), (49.0/60.0, 49.0/60.0), (91.0/120.0, 7.0/8.0)] do
      match xOfU ua ub with
      | some (x, y) =>
        let ra2 := 1.0/(ua*ua)
        let rb2 := 1.0/(ub*ub)
        IO.println (s!"  field: u=({ua},{ub}) x=({x},{y}) 9 eta^2(1-xi^2) - 2 ra^2 rb^2 = " ++
            s!"{sci (9.0*y*y*(1.0-x*x) - 2.0*ra2*rb2)}")
      | none => pure ()
  else if cmd == "lobe" then
    let px := argF args 1 1.0
    let h := argF args 2 0.1
    let n := argN args 3 720
    let nT := argN args 4 16
    let stride := argN args 5 1
    let shrink := argF args 6 1.0
    let c := mk1 px h 1.0
    let (a10, a20) := centre1 px h
    let (xc, yc) := ptOfAng a10 a20
    IO.println (s!"charge ({px}, {-h}); centre angles ({a10}, {a20}) = point ({xc}, {yc}); crit " ++
        s!"at centre {critAt c xc yc}")
    let r := analyse c a10 a20 n nT stride shrink true
    IO.println r.show
    -- the range of exponents p for which the lobe is convex in (r_a^p, r_b^p)
    let fr := traceAng c a10 a20 n f1
    let mut line := "convex in (r_a^p, r_b^p): "
    for pw in [-3.0, -2.0, -1.5, -1.2, -1.0, -0.9, -0.8, -0.76, -0.74, -0.7, -0.5, 0.0,
        1.0, 2.0, 5.0, 10.0, 15.0, 18.0, 20.0, 25.0, 30.0, 40.0] do
      line := line ++ s!"p={pw}:{if convP fr pw then "Y" else "n"} "
    IO.println line
    -- bisection for p_- and p_+ (assuming an interval around 0)
    if convP fr 0.0 then
      let mut lo := -8.0
      let mut hi := 0.0
      for _ in [0:40] do
        let mid := 0.5*(lo+hi)
        if convP fr mid then hi := mid else lo := mid
      let pm := hi
      lo := 0.0
      hi := 80.0
      for _ in [0:40] do
        let mid := 0.5*(lo+hi)
        if convP fr mid then lo := mid else hi := mid
      IO.println s!"p_- ~ {pm}, p_+ ~ {lo}"
  else if cmd == "rand" then
    let nCfg := argN args 1 100
    let seed := argN args 2 1
    let n := argN args 3 360
    let nT := argN args 4 8
    let stride := argN args 5 1
    let mode := argN args 6 0
    let mut g : Rng := ⟨UInt64.ofNat (seed * 104729 + 17)⟩
    let mut nBadAng := 0
    let mut nBadU := 0
    let mut nBadLog := 0
    let mut cuspHist : Array Nat := #[0,0,0,0,0,0,0,0]
    let mut minCot := 1.0e30
    let mut nTurnBad := 0
    let mut nRot := 0
    let mut tPairs := 0
    let mut tU := 0
    let mut tExit := 0
    let mut tU1 := 0
    let mut tGK := 0
    let mut wR := -1.0e30
    let mut wRout := -1.0e30
    let mut wGK := -1.0e30
    let mut tOut := 0
    for t in [0:nCfg] do
      let (u1, g1) := g.next
      let (u2, g2) := g1.next
      let (u3, g3) := g2.next
      g := g3
      let (px, h) :=
        if mode == 0 then
          -- shape B uniform in the simplex of angles
          let (s, tt) := if u1 + u2 > 1.0 then (1.0 - u1, 1.0 - u2) else (u1, u2)
          let (x, y) := ptOfAng (cpi*(0.005 + 0.985*s)) (cpi*(0.005 + 0.985*tt))
          (x, y)
        else if mode == 1 then
          -- just below b or a
          let hh := Float.exp (Float.log 10.0 * (-4.0 + 4.0*u1))
          let sgn := if u3 < 0.5 then 1.0 else -1.0
          (sgn*(1.0 - (6.0*u2 - 3.0)*hh), hh)
        else
          -- far below
          let hh := Float.exp (Float.log 10.0 * (0.5 + 3.0*u1))
          ((6.0*u2 - 3.0)*(if u3 < 0.5 then 1.0 else hh), hh)
      let c := mk1 px h 1.0
      let (a10, a20) := centre1 px h
      let r := analyse c a10 a20 n nT stride 1.0 true
      if r.badAng > 0 then nBadAng := nBadAng + 1
      if r.badU > 0 then nBadU := nBadU + 1
      if r.badLog > 0 then nBadLog := nBadLog + 1
      cuspHist := cuspHist.set! (if r.cusps < 7 then r.cusps else 7)
        (cuspHist[if r.cusps < 7 then r.cusps else 7]! + 1)
      if r.minCot < minCot then minCot := r.minCot
      if r.maxdV >= 0.0 then nTurnBad := nTurnBad + 1
      if Float.abs (r.rotT - 2.0) > 0.01 || Float.abs (r.rotV + 1.0) > 0.01 then nRot := nRot + 1
      tPairs := tPairs + r.nPairs
      tU := tU + r.nU
      tExit := tExit + r.nExit
      tU1 := tU1 + r.nU1
      tGK := tGK + r.nGK
      tOut := tOut + r.outDB
      if r.maxR > wR then wR := r.maxR
      if r.maxRout > wRout then wRout := r.maxRout
      if r.maxGK > wGK then wGK := r.maxGK
      if r.badAng > 0 || r.cusps != 3 || r.maxdV >= 0.0 || r.nU1 > 0 || r.nGK > 0 ||
          r.nExit > 0 || r.minCot < -0.3535534 || t < 3 then
        IO.println s!"cfg {t} charge ({px}, {-h}): {r.show}"
    IO.println (s!"SUMMARY one charge, mode {mode}, seed {seed}: lobes {nCfg}; angle-nonconvex " ++
        s!"{nBadAng}; u-nonconvex {nBadU}; log-nonconvex {nBadLog}; cusp histogram {cuspHist}; " ++
        s!"kernel not monotone {nTurnBad}; rotation not (2,-1) {nRot}")
    IO.println s!"   min cot A_k {minCot} (bound -0.3535534); frontier points outside D_B {tOut}"
    IO.println (s!"   chords {tPairs}: leave K {tU}, leave u(H+) {tExit}, (U1) fails {tU1} (max " ++
        s!"R {sci wR}, max R outside K {sci wRout}); (GK) fails {tGK} (max {sci wGK})")

end Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.V2n

open Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.V2n in
/-- Entry point: `V2n.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
