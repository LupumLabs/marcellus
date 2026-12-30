/-! # Search for a failure of (U1) for one charge, corrected method (Lean `Float`, evidence only)

The largest R = Hess_u P[e,e] / (|tr Hess_u P| |e|²) over points outside K of u-chords e with both
ends on the frontier of K; (U1) fails iff R > 0. `v7b grid NB N NT`: shapes B on a grid of mesh NB,
N rays, NT points per chord. `v7b near NH NC N NT`: charges near the sites and far away. `v7b climb
PX H N NT ITER SEED`: hill climb on the charge from (PX, -H). `v7b fam H C0 C1 NC N NT` (new here):
the family of charges (1 - c H, -H), NC values of c from C0 to C1.

Claim backed: U1-conjecture, the family (1 - c h, -h), h = 1e-4 (`v7b fam`, the defaults H =
1e-4, C0 = -2.8, C1 = -2.3, NC = 26, N = 720, NT = 16, and `v7b fam 0.0001 2.1 2.6 26`; the
checker's `fam_neg.txt`, `fam_pos.txt`): pocket for c >= -2.68, R = -5.9e-3 at c = -2.68. The
subcommands `grid`, `near`, `climb` are those of `V7` on the corrected library; the checker ran
them with `v7` (the two give different numbers).

Written by the checker of round two (fifteenth session, `max.7QrDMqtq`). Library `VLibN`: as `VLib`,
with rays spread evenly as seen from the centre and polygon convexity tested after whitening (the
corrected method). Source: `V7b.lean` of the checker directory, the concatenation of the parts
`VLibN`, `V7bMain` (in this order) that its `build.sh` compiled to the binary `v7b`. Moved here with
a namespace, the name `run` for the old `main`, a top-level `main` that calls it and wrapped lines;
what it computes and prints is unchanged.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/v7b.c Max/Hypotheses/PolyMax/Scratch/Maxima/Convex/V7b.lean` and
`leanc -O2 $TMPDIR/v7b.c -o $TMPDIR/v7b` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.V7b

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
-- V7Main: search for a failure of (U1) for one charge: the largest value of
--   R = Hess_u P[e,e] / (|tr Hess_u P| |e|^2)
-- over points OUTSIDE K of u-chords e = u_2 - u_1 with both ends on the frontier of K.  (U1) fails
-- iff R > 0.
-- usage: v7 grid NB N NT | v7 near NH NC N NT | v7 climb PX H N NT ITER SEED
def centre1 (px h : Float) : Float × Float :=
  let (b1, b2) := angOfPt px h
  (fhalf*(cpi - b1), fhalf*(cpi - b2))

-- returns (max R outside K, number of chords leaving K, number of chords leaving u(H+))
def pocket (c : Cfg) (a10 a20 : Float) (n nT : Nat) : Float × Nat × Nat := Id.run do
  let fr := traceAng c a10 a20 n f1
  let us := mapPts fr uOf
  let mut best := -1.0e30
  let mut nOut := 0
  let mut nExit := 0
  for i in [0:n] do
    let (a1, a2) := us[i]!
    for j in [i+1:n] do
      let (b1, b2) := us[j]!
      let ex := b1 - a1
      let ey := b2 - a2
      let e2 := ex*ex + ey*ey
      let mut out := false
      let mut exi := false
      for t in [1:nT] do
        let s := t.toFloat / nT.toFloat
        match xOfU (a1 + s*ex) (a2 + s*ey) with
        | some (x, y) =>
          if critAt c x y <= f0 then
            out := true
            let pl := planar c x y
            let d2 := pl.uaa*ex*ex + f2*pl.uab*ex*ey + pl.ubb*ey*ey
            let r := d2/(Float.abs (pl.uaa + pl.ubb) * e2)
            if r > best then best := r
        | none => exi := true
      if out then nOut := nOut + 1
      if exi then nExit := nExit + 1
  return (best, nOut, nExit)

def run (args : List String) : IO Unit := do
  let cmd := args[0]?.getD "grid"
  if cmd == "grid" then
    let nb := argN args 1 40
    let n := argN args 2 240
    let nT := argN args 3 8
    let mut top : Array (Float × Float × Float × Nat) := #[]
    let mut nLobe := 0
    let mut nNonconv := 0
    let mut nExitTot := 0
    for i in [1:nb] do
      for j in [1:nb - i] do
        let b1 := cpi * i.toFloat / nb.toFloat
        let b2 := cpi * j.toFloat / nb.toFloat
        let (px, h) := ptOfAng b1 b2
        let c := mk1 px h 1.0
        let (a10, a20) := centre1 px h
        let (r, no, ne) := pocket c a10 a20 n nT
        nLobe := nLobe + 1
        if no > 0 then nNonconv := nNonconv + 1
        nExitTot := nExitTot + ne
        if no > 0 then top := top.push (r, px, h, no)
    let srt := top.qsort (fun a b => a.1 > b.1)
    IO.println (s!"grid of shapes B: {nLobe} lobes, {nNonconv} not u-convex (some chord leaves " ++
        s!"K), chords leaving u(H+): {nExitTot}")
    for k in [0:(if srt.size < 12 then srt.size else 12)] do
      let (r, px, h, no) := srt[k]!
      IO.println s!"  max R outside K = {sci r} for the charge ({px}, {-h}); chords leaving K: {no}"
  else if cmd == "fam" then
    -- the family (1 - c h, -h): charge tending to b from the direction (-c, -1)
    let h := argF args 1 0.0001
    let c0 := argF args 2 (-2.8)
    let c1 := argF args 3 (-2.3)
    let nc := argN args 4 26
    let n := argN args 5 720
    let nT := argN args 6 16
    for i in [0:nc] do
      let cc := c0 + (c1 - c0) * i.toFloat / (nc.toFloat - 1.0)
      let c := mk1 (1.0 - cc*h) h 1.0
      let (a10, a20) := centre1 (1.0 - cc*h) h
      let (r, no, ne) := pocket c a10 a20 n nT
      IO.println (s!"  c = {cc}: chords leaving K {no} (leaving u(H+) {ne}); max R outside K = " ++
          s!"{sci r}")
      (← IO.getStdout).flush
  else if cmd == "near" then
    let nh := argN args 1 12
    let nc := argN args 2 13
    let n := argN args 3 240
    let nT := argN args 4 8
    let mut top : Array (Float × Float × Float × Nat) := #[]
    for kind in [0, 1, 2] do
      for i in [0:nh] do
        for j in [0:nc] do
          let cc := -3.0 + 6.0 * j.toFloat / (nc.toFloat - 1.0)
          let (px, h) :=
            if kind == 0 then
              let hh := Float.exp (Float.log 10.0 * (-4.0 + 4.0 * i.toFloat / nh.toFloat))
              (1.0 - cc*hh, hh)
            else if kind == 1 then
              let hh := Float.exp (Float.log 10.0 * (0.5 + 3.5 * i.toFloat / nh.toFloat))
              (cc*hh*0.3, hh)
            else
              -- near the line outside the segment, and below the middle of the segment
              let hh := Float.exp (Float.log 10.0 * (-3.0 + 3.0 * i.toFloat / nh.toFloat))
              (cc, hh)
          let c := mk1 px h 1.0
          let (a10, a20) := centre1 px h
          let (r, no, _) := pocket c a10 a20 n nT
          if no > 0 then top := top.push (r, px, h, no)
    let srt := top.qsort (fun a b => a.1 > b.1)
    IO.println s!"non-u-convex lobes found: {srt.size}"
    for k in [0:(if srt.size < 15 then srt.size else 15)] do
      let (r, px, h, no) := srt[k]!
      IO.println s!"  max R outside K = {sci r} for the charge ({px}, {-h}); chords leaving K: {no}"
  else
    let px0 := argF args 1 1.0
    let h0 := argF args 2 0.1
    let n := argN args 3 240
    let nT := argN args 4 8
    let iter := argN args 5 200
    let seed := argN args 6 1
    let mut g : Rng := ⟨UInt64.ofNat (seed * 7907 + 1)⟩
    let (b10, b20) := angOfPt px0 h0
    let mut b1 := b10
    let mut b2 := b20
    let c0 := mk1 px0 h0 1.0
    let (a10, a20) := centre1 px0 h0
    let (r0, _, _) := pocket c0 a10 a20 n nT
    let mut best := r0
    let mut step := 0.05
    IO.println s!"start: charge ({px0}, {-h0}) max R outside K = {sci best}"
    for it in [0:iter] do
      let (u1, g1) := g.next
      let (u2, g2) := g1.next
      g := g2
      let nb1 := b1 + step*(2.0*u1 - 1.0)
      let nb2 := b2 + step*(2.0*u2 - 1.0)
      if nb1 > 1.0e-5 && nb2 > 1.0e-5 && nb1 + nb2 < cpi - 1.0e-5 then
        let (px, h) := ptOfAng nb1 nb2
        let c := mk1 px h 1.0
        let (a1, a2) := centre1 px h
        let (r, no, _) := pocket c a1 a2 n nT
        if no > 0 && r > best then
          best := r
          b1 := nb1
          b2 := nb2
          IO.println (s!"  it {it}: charge ({px}, {-h}) B=({b1},{b2}) max R outside K = " ++
              s!"{sci best} (chords leaving K {no})")
          (← IO.getStdout).flush
        else if it % 20 == 19 then step := step * 0.7
    IO.println s!"final: B=({b1},{b2}) max R outside K = {sci best}"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.V7b

open Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.V7b in
/-- Entry point: `V7b.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
