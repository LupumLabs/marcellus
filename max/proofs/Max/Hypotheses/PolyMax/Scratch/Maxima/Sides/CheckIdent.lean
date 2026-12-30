/-! # The verifier's tests of the identities and its ridge tracer (Lean `Float`, evidence only)

Same library as `Check.lean` (the verifier's `VLib`).

Arguments (subcommands of the binary `checkident`):
- `ident NCFG SEED NPOS MODE`: at ridge points of scanned max-arcs of planted configurations
  (MODE 0: positives in H-, 1: random sides, 2: near-collinear), tests P3 (max ⇔ ridge and Schur
  complement < 0; dQ/dr = r² · Schur), the three inequalities of P2, h' = 1/r and the formula for
  h'' of P5, the criterion and dq/dt of P6.
- `orb NCFG SEED NPOS MODE`: P8 (i) midpoint convexity of P and P_*, concavity of P^-2, P_*^-2,
  (h + N)^-2 at random pairs of orbit points; (ii) P_* = P where Y ≤ 0; (iv) Hess_s P ≥ 0 by
  finite differences.
- `trace FILE IDX PX PY R0 X0 Y0 R1 RATIO NTH`: follows the ridge branch of the pole (PX, PY)
  through the ridge point nearest to (X0, Y0) on the circle R0 up to radius R1 and prints the
  changes of type and where the branch ends.

Claims checked (`reports/SidesCheck.txt`): P2, P3, P5, P6 (`ident 40 5 2 0`, `ident 40 6 2 1`,
`ident 40 7 2 2`, `ident 30 9 4 1`, `ident 30 10 1 1`), P8 (`orb 40 3 2 1`, `orb 40 4 3 0`,
`orb 40 5 2 2`, `orb 30 6 5 1`), X2 (`trace records/equi.txt 0 -1.038 0.61 0.3 -1.038 0.91 2.0
1.002 4000`, `trace records/equi.txt 0 -1.038 0.61 1.52 0 1.73 0.3 0.998 4000`,
`trace records/gadB_far.txt 0 -0.0599 0.6599 0.01 -0.0499 0.6599 1.0 1.002 4000`; the report
names only the log `trace_x2.txt`, which these commands, found again when the program was moved,
reproduce exactly). Built by the verifier (`max.D2371qPZ`, binary `vi`) from the parts `VLib`
and `VIdent`, inlined here in that order.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Sides.CheckIdent

-- Verifier library (max.D2371qPZ), written independently of max.uQiZQVNJ.
-- Planar potential f(x) = sum_j q_j / |x - p_j|; sites 0,1 = a,b (negative), the rest positive.

@[noinline] def z0 : Float := 0.0
@[noinline] def z1 : Float := 1.0
@[noinline] def z2 : Float := 2.0
@[noinline] def z3 : Float := 3.0
@[noinline] def zH : Float := 0.5
@[noinline] def zTwoPi : Float := 6.283185307179586
@[noinline] def zPi : Float := 3.141592653589793
@[noinline] def zTiny : Float := 1e-300

structure Site where
  x : Float
  y : Float
  q : Float
deriving Inhabited

-- ---------------------------------------------------------------- parsing
def natOfDigits (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else
  cs.foldl (fun a c => match a with
    | none => none
    | some n => if c.isDigit then some (10*n + (c.toNat - 48)) else none) (some 0)

def floatOf (cs : List Char) : Option Float := Id.run do
  let (neg, cs) := match cs with
    | '-' :: t => (true, t)
    | '+' :: t => (false, t)
    | t => (false, t)
  let isE := fun (c : Char) => c == 'e' || c == 'E'
  let mant := cs.takeWhile (fun c => !isE c)
  let ex := cs.dropWhile (fun c => !isE c)
  let ip := mant.takeWhile (· != '.')
  let fp := (mant.dropWhile (· != '.')).drop 1
  let some M := natOfDigits (ip ++ fp) | return none
  let eo : Option Int := match ex with
    | [] => some 0
    | _ :: '-' :: d => (natOfDigits d).map (fun n => -(Int.ofNat n))
    | _ :: '+' :: d => (natOfDigits d).map Int.ofNat
    | _ :: d => (natOfDigits d).map Int.ofNat
  let some e := eo | return none
  let k : Int := e - Int.ofNat fp.length
  let v := if k < 0 then Float.ofScientific M true k.natAbs else Float.ofScientific M false k.natAbs
  return some (if neg then -v else v)

def splitWs (cs : List Char) : List (List Char) := Id.run do
  let mut out : Array (List Char) := #[]
  let mut cur : Array Char := #[]
  for c in cs do
    if c == ' ' || c == '\t' || c == '\r' || c == ',' || c == '(' || c == ')' then
      if cur.size > 0 then out := out.push cur.toList; cur := #[]
    else cur := cur.push c
  if cur.size > 0 then out := out.push cur.toList
  return out.toList

def splitLines (cs : List Char) : List (List Char) := Id.run do
  let mut out : Array (List Char) := #[]
  let mut cur : Array Char := #[]
  for c in cs do
    if c == '\n' then out := out.push cur.toList; cur := #[]
    else cur := cur.push c
  out := out.push cur.toList
  return out.toList

def sitesOf (nums : Array Float) : Array Site := Id.run do
  let mut out : Array Site := #[]
  let n := nums.size / 4
  for i in [0:n] do
    out := out.push { x := nums[4*i]!, y := nums[4*i+1]!, q := nums[4*i+3]! }
  return out

-- all CFG lines of a file; if none, the rows "x y z q" as one configuration
def readCfgs (txt : String) : Array (Array Site) := Id.run do
  let mut cfgs : Array (Array Site) := #[]
  let mut rows : Array Float := #[]
  for l in splitLines txt.toList do
    let l := l.takeWhile (· != '#')
    match splitWs l with
    | [] => pure ()
    | w :: t =>
      if w == ['C','F','G'] then
        cfgs := cfgs.push (sitesOf (t.filterMap floatOf).toArray)
      else
        let nums := (w :: t).filterMap floatOf
        if nums.length == 4 then rows := rows ++ nums.toArray
  if cfgs.size > 0 then return cfgs else return #[sitesOf rows]

-- similarity sending site 0 to (-1,0), site 1 to (1,0); charges unchanged
def normCfg (ss : Array Site) : Array Site :=
  let a := ss[0]!; let b := ss[1]!
  let mx := (a.x + b.x) / 2.0; let my := (a.y + b.y) / 2.0
  let dx := (b.x - a.x) / 2.0; let dy := (b.y - a.y) / 2.0
  let n2 := dx*dx + dy*dy
  ss.map fun s =>
    let ux := s.x - mx; let uy := s.y - my
    { x := (ux*dx + uy*dy) / n2, y := (uy*dx - ux*dy) / n2, q := s.q }

def fS (x : Float) : String :=
  if x == 0.0 then "0" else
  let a := x.abs
  if a >= 1e-3 && a < 1e6 then (Float.round (x * 1e7) / 1e7).toString
  else
    let e := Float.floor (Float.log10 a)
    let m := x / Float.pow 10.0 e
    (Float.round (m * 1e5) / 1e5).toString ++ "e" ++ toString (e.toInt64.toInt)

-- ---------------------------------------------------------------- jets
structure J where
  f : Float
  gx : Float
  gy : Float
  hxx : Float
  hxy : Float
  hyy : Float
  dmin : Float
deriving Inhabited

def jetAt (ss : Array Site) (x y : Float) : J := Id.run do
  let mut f := z0; let mut gx := z0; let mut gy := z0
  let mut hxx := z0; let mut hxy := z0; let mut hyy := z0
  let mut dm := 1e300
  for s in ss do
    let dx := x - s.x; let dy := y - s.y
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let ir := z1 / r
    let ir3 := ir*ir*ir
    let ir5 := ir3*ir*ir
    f := f + s.q*ir
    gx := gx - s.q*dx*ir3
    gy := gy - s.q*dy*ir3
    hxx := hxx + s.q*(z3*dx*dx*ir5 - ir3)
    hxy := hxy + s.q*z3*dx*dy*ir5
    hyy := hyy + s.q*(z3*dy*dy*ir5 - ir3)
    if r < dm then dm := r
  return {f, gx, gy, hxx, hxy, hyy, dmin := dm}

-- ---------------------------------------------------------------- random numbers
structure Rng where
  s : UInt64

def Rng.next (g : Rng) : Rng × Float :=
  let s := g.s
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  let s := s ^^^ (s <<< 17)
  ({ s := s }, (s >>> 11).toFloat / 9007199254740992.0)

def Rng.uni (g : Rng) (lo hi : Float) : Rng × Float :=
  let (g, u) := g.next
  (g, lo + (hi - lo) * u)

def mkRng (seed : Nat) : Rng := Id.run do
  let mut g : Rng := { s := (UInt64.ofNat (seed * 2654435761 + 88172645463325252)) ||| 1 }
  for _ in [0:20] do g := (g.next).1
  return g

-- ---------------------------------------------------------------- Newton and census
structure CP where
  x : Float
  y : Float
  kind : Nat    -- 0 max, 1 min, 2 saddle, 3 degenerate
  f : Float
  tr : Float
  det : Float
deriving Inhabited

-- Newton on grad f = 0 with a step cap of 0.25 * distance to the nearest site.
def newton (ss : Array Site) (x0 y0 : Float) : Option (Float × Float) := Id.run do
  let mut x := x0; let mut y := y0
  let mut ok := false
  for _ in [0:80] do
    let j := jetAt ss x y
    let det := j.hxx*j.hyy - j.hxy*j.hxy
    if det == z0 || j.dmin < 1e-12 then break
    let dx := -(j.hyy*j.gx - j.hxy*j.gy) / det
    let dy := -(j.hxx*j.gy - j.hxy*j.gx) / det
    let d := Float.sqrt (dx*dx + dy*dy)
    let cap := 0.25 * j.dmin
    let sc := if d > cap then cap / d else z1
    x := x + sc*dx; y := y + sc*dy
    if x.isNaN || y.isNaN || x.abs > 1e4 || y.abs > 1e4 then break
    if d < 1e-13 * (z1 + j.dmin) then ok := true; break
  if ok then return some (x, y) else return none

def classify (ss : Array Site) (x y : Float) : CP :=
  let j := jetAt ss x y
  let tr := j.hxx + j.hyy
  let det := j.hxx*j.hyy - j.hxy*j.hxy
  let sc := j.hxx*j.hxx + 2.0*j.hxy*j.hxy + j.hyy*j.hyy
  let kind := if det.abs < 1e-9 * sc then 3 else if det < 0.0 then 2 else if tr < 0.0 then 0 else 1
  { x, y, kind, f := j.f, tr, det }

def addCP (ss : Array Site) (acc : Array CP) (x y : Float) : Array CP := Id.run do
  let j := jetAt ss x y
  -- accept only genuine zeros of the gradient
  let g := Float.sqrt (j.gx*j.gx + j.gy*j.gy)
  let hs := Float.sqrt (j.hxx*j.hxx + 2.0*j.hxy*j.hxy + j.hyy*j.hyy)
  if g > 1e-9 * hs * j.dmin then return acc
  for c in acc do
    let d := Float.sqrt ((c.x - x)*(c.x - x) + (c.y - y)*(c.y - y))
    if d < 1e-7 * (z1 + j.dmin) then return acc
  return acc.push (classify ss x y)

-- starts: box grid [-xb,xb] x [ylo,yhi] (both signs of y if both), log-polar rings about every
-- site, extra random starts.
def census (ss : Array Site) (nx ny nring : Nat) (xb yb : Float) (seed : Nat) (nrand : Nat) :
    Array CP := Id.run do
  let mut acc : Array CP := #[]
  for i in [0:nx] do
    for k in [0:ny] do
      let x := -xb + 2.0*xb*(i.toFloat + 0.5)/nx.toFloat
      let y := -yb + 2.0*yb*(k.toFloat + 0.5)/ny.toFloat
      match newton ss x y with
      | some (u, v) => acc := addCP ss acc u v
      | none => pure ()
  for s in ss do
    let mut r := 2e-4
    while r < 8.0 do
      for k in [0:nring] do
        let th := zTwoPi*(k.toFloat + 0.37)/nring.toFloat
        match newton ss (s.x + r*Float.cos th) (s.y + r*Float.sin th) with
        | some (u, v) => acc := addCP ss acc u v
        | none => pure ()
      r := r*1.3
  let mut g := mkRng seed
  for _ in [0:nrand] do
    let (g1, x) := g.uni (-xb) xb
    let (g2, y) := g1.uni (-yb) yb
    g := g2
    match newton ss x y with
    | some (u, v) => acc := addCP ss acc u v
    | none => pure ()
  return acc

def countMaxUp (cs : Array CP) : Nat := (cs.filter fun c => c.kind == 0 && c.y > 0.0).size
def countMaxDown (cs : Array CP) : Nat := (cs.filter fun c => c.kind == 0 && c.y < 0.0).size

def kindName (k : Nat) : String :=
  match k with | 0 => "MAX" | 1 => "min" | 2 => "sad" | _ => "DEG"

-- ---------------------------------------------------------------- ridge scan (my own)
structure RP where
  r : Float
  th : Float
  x : Float
  y : Float
  q : Float
  isMax : Bool
  arc : Nat
deriving Inhabited

-- Theta = e' . grad f_0 at p + r(c,s)
def thetaAt (ss : Array Site) (px py r c s : Float) : Float :=
  let j := jetAt ss (px + r*c) (py + r*s)
  (-s)*j.gx + c*j.gy

-- ridge points (local maxima of f_0 on the circle) in y > 0 with Q > 0, each tagged max / not max
def ridgeCircle (ss : Array Site) (px py r : Float) (nth : Nat) : Array RP := Id.run do
  let mut out : Array RP := #[]
  let dth := zTwoPi / nth.toFloat
  let mut prev := thetaAt ss px py r z1 z0
  for i in [1:nth+1] do
    let th := dth * i.toFloat
    let c := Float.cos th; let s := Float.sin th
    let cur := thetaAt ss px py r c s
    if prev > z0 && cur <= z0 then
      let mut lo := th - dth; let mut hi := th
      for _ in [0:50] do
        let mid := (lo + hi) * zH
        if thetaAt ss px py r (Float.cos mid) (Float.sin mid) > z0 then lo := mid else hi := mid
      let t := (lo + hi) * zH
      let c := Float.cos t; let s := Float.sin t
      let x := px + r*c; let y := py + r*s
      if y > z0 then
        let j := jetAt ss x y
        -- discard sign changes through a site (pole of Theta) : gradient must be finite and
        -- tangential part tiny
        let gr := c*j.gx + s*j.gy
        let gt := (-s)*j.gx + c*j.gy
        if gt.abs <= 1e-6 * (gr.abs + 1e-300) || gt.abs < 1e-12 then
          let q := r*r*gr
          if q > z0 then
            let w := q/(r*r*r)
            let hxx := j.hxx + w*(z3*c*c - z1)
            let hxy := j.hxy + w*z3*c*s
            let hyy := j.hyy + w*(z3*s*s - z1)
            let isM := (hxx + hyy < z0) && (hxx*hyy - hxy*hxy > z0)
            out := out.push { r, th := t, x, y, q, isMax := isM, arc := 0 }
    prev := cur
  return out

structure Arc where
  qlo : Float
  qhi : Float
  rlo : Float
  rhi : Float
  n : Nat
  bad : Nat       -- number of steps where Q did not decrease with r (violations of P4)
  pts : Array RP
deriving Inhabited

-- link max-type points of consecutive radii by nearest position (relative to the radial step)
def scanArcs (ss : Array Site) (px py rmin rmax ratio : Float) (nth : Nat) : Array Arc := Id.run do
  let mut arcs : Array Arc := #[]
  let mut prev : Array RP := #[]
  let mut r := rmin
  while r <= rmax do
    let cur0 := (ridgeCircle ss px py r nth).filter (·.isMax)
    let mut cur : Array RP := #[]
    let mut used : Array Bool := Array.replicate prev.size false
    for pt in cur0 do
      let mut best := prev.size
      let mut bd := 0.35 * r       -- at most 0.35 r away in the plane
      for k in [0:prev.size] do
        if !used[k]! then
          let p0 := prev[k]!
          let d := Float.sqrt ((p0.x - pt.x)*(p0.x - pt.x) + (p0.y - pt.y)*(p0.y - pt.y))
          if d < bd then bd := d; best := k
      if best < prev.size then
        used := used.set! best true
        let p0 := prev[best]!
        let a := p0.arc
        let A := arcs[a]!
        let A := { A with n := A.n + 1, rhi := r, pts := A.pts.push pt,
                          bad := if pt.q < p0.q then A.bad else A.bad + 1,
                          qlo := if pt.q < A.qlo then pt.q else A.qlo,
                          qhi := if pt.q > A.qhi then pt.q else A.qhi }
        arcs := arcs.set! a A
        cur := cur.push { pt with arc := a }
      else
        let a := arcs.size
        arcs := arcs.push
          { qlo := pt.q, qhi := pt.q, rlo := r, rhi := r, n := 1, bad := 0, pts := #[pt] }
        cur := cur.push { pt with arc := a }
    prev := cur
    r := r * ratio
  return arcs

-- exact maximal overlap of the closed Q-intervals of the arcs with at least nmin points
def depthOf (arcs : Array Arc) (nmin : Nat) : Nat × Float := Id.run do
  let good := arcs.filter fun a => a.n >= nmin
  let mut best := 0
  let mut bq := z0
  for a in good do
    for t in [a.qlo, a.qhi, Float.sqrt (a.qlo * a.qhi)] do
      let mut c := 0
      for b in good do
        if b.qlo <= t && t <= b.qhi then c := c + 1
      if c > best then best := c; bq := t
  return (best, bq)

-- widest common window of the deepest overlap: returns (depth, lo, hi)
def depthWindow (arcs : Array Arc) (nmin : Nat) : Nat × Float × Float := Id.run do
  let good := arcs.filter fun a => a.n >= nmin
  let (d, _) := depthOf arcs nmin
  if d == 0 then return (0, z0, z0)
  let mut blo := z0; let mut bhi := z0; let mut bw := -1.0
  for a in good do
    let t := a.qlo
    let mut c := 0
    let mut hi := 1e300
    for b in good do
      if b.qlo <= t && t <= b.qhi then
        c := c + 1
        if b.qhi < hi then hi := b.qhi
    if c == d && Float.log (hi/t) > bw then bw := Float.log (hi/t); blo := t; bhi := hi
  return (d, blo, bhi)

def withPole (bg : Array Site) (px py q : Float) : Array Site :=
  bg.push { x := px, y := py, q := q }

-- direct count of maxima of f_q in H+ : Newton for f_q started from every scanned max-point whose Q
-- is within a factor of q, plus a full census.  Independent of the arc linking.
def maxOfQ (bg : Array Site) (px py q : Float) (arcs : Array Arc) (full : Bool) :
    Array CP := Id.run do
  let ss := withPole bg px py q
  let mut acc : Array CP := #[]
  for a in arcs do
    for pt in a.pts do
      if pt.q > 0.5*q && pt.q < 2.0*q then
        match newton ss pt.x pt.y with
        | some (u, v) => acc := addCP ss acc u v
        | none => pure ()
  if full then
    let cs := census ss 50 50 16 4.0 4.0 5 500
    for c in cs do acc := addCP ss acc c.x c.y
  return acc.filter fun c => c.kind == 0 && c.y > 0.0

-- (alpha, beta) making x0 critical for the positive sites ps (charge map F)
def chargeMap (ps : Array Site) (x y : Float) : Float × Float :=
  let j := jetAt ps x y
  -- alpha (x-a)/ra^3 + beta (x-b)/rb^3 = -grad P
  let ax := x + 1.0; let bx := x - 1.0
  let ra := Float.sqrt (ax*ax + y*y); let rb := Float.sqrt (bx*bx + y*y)
  let a1 := ax/(ra*ra*ra); let a2 := y/(ra*ra*ra)
  let b1 := bx/(rb*rb*rb); let b2 := y/(rb*rb*rb)
  let det := a1*b2 - a2*b1
  let r1 := -j.gx; let r2 := -j.gy
  ((r1*b2 - r2*b1)/det, (a1*r2 - a2*r1)/det)

def mkCfg (alpha beta : Float) (ps : Array Site) : Array Site :=
  #[{ x := -1.0, y := 0.0, q := -alpha }, { x := 1.0, y := 0.0, q := -beta }] ++ ps

def cfgStr (ss : Array Site) : String := Id.run do
  let mut l := "CFG"
  for s in ss do l := l ++ s!" {s.x} {s.y} 0 {s.q}"
  return l
-- Verifier: numerical tests of the Paper identities P3, P5, P6, P8 and a ridge tracer (X2).

def argF (args : List String) (i : Nat) (d : Float) : Float :=
  match args[i]? with
  | some s => (floatOf s.toList).getD d
  | none => d

def argN (args : List String) (i : Nat) (d : Nat) : Nat :=
  match args[i]? with
  | some s => s.toNat?.getD d
  | none => d

def randPos (g : Rng) (n : Nat) (mode : Nat) : Rng × Array Site := Id.run do
  -- mode 0: all in H-, mode 1: random sides, mode 2: all in H- and near the line (near-collinear)
  let mut g := g
  let mut ps : Array Site := #[]
  for _ in [0:n] do
    let (g1, x) := g.uni (-3.0) 3.0
    let (g2, ly) := if mode == 2 then g1.uni (-4.0) (-2.0) else g1.uni (-1.7) 0.5
    let (g3, lq) := g2.uni (-2.0) 1.0
    let (g4, u) := g3.next
    g := g4
    let sgn := if mode == 1 && u < 0.5 then 1.0 else -1.0
    ps := ps.push { x := x, y := sgn * Float.pow 10.0 ly, q := Float.pow 10.0 lq }
  return (g, ps)

-- nearest ridge point (any type, Q > 0, y > 0) to (x, y) on the circle of radius r
def nearestRidge (ss : Array Site) (px py r x y : Float) (nth : Nat) : Option RP := Id.run do
  let pts := ridgeCircle ss px py r nth
  let mut best : Option RP := none
  let mut bd := 1e300
  for p in pts do
    let d := Float.sqrt ((p.x - x)*(p.x - x) + (p.y - y)*(p.y - y))
    if d < bd then bd := d; best := some p
  return best

-- Newton for g_t = f_0 - (t/2)|x - p|^2
def newtonWell (ss : Array Site) (px py t x0 y0 : Float) : Option (Float × Float) := Id.run do
  let mut x := x0; let mut y := y0
  for _ in [0:60] do
    let j := jetAt ss x y
    let gx := j.gx - t*(x - px); let gy := j.gy - t*(y - py)
    let hxx := j.hxx - t; let hyy := j.hyy - t; let hxy := j.hxy
    let det := hxx*hyy - hxy*hxy
    if det == 0.0 then return none
    let dx := -(hyy*gx - hxy*gy)/det
    let dy := -(hxx*gy - hxy*gx)/det
    x := x + dx; y := y + dy
    if x.isNaN then return none
    if Float.sqrt (dx*dx + dy*dy) < 1e-14 then return some (x, y)
  return none

-- orbit-space potential of the positive sites ps
def Porb (ps : Array Site) (sa sb z : Float) : Float := Id.run do
  let x := (sa - sb)/4.0
  let n2 := (sa + sb)/2.0 - 1.0      -- x^2 + rho^2
  let mut P := 0.0
  for s in ps do
    let l := n2 - 2.0*s.x*x + s.x*s.x + s.y*s.y - 2.0*s.y*z
    P := P + s.q / Float.sqrt l
  return P

def rhoOf (sa sb : Float) : Float :=
  let v := (sa + sb)/2.0 - 1.0 - (sa - sb)*(sa - sb)/16.0
  if v > 0.0 then Float.sqrt v else 0.0

-- min over |z| <= rho of the convex function z -> P(s, z), by ternary search
def Pstar (ps : Array Site) (sa sb : Float) : Float := Id.run do
  let rho := rhoOf sa sb
  let mut lo := -rho; let mut hi := rho
  for _ in [0:200] do
    let m1 := lo + (hi - lo)/3.0; let m2 := hi - (hi - lo)/3.0
    if Porb ps sa sb m1 < Porb ps sa sb m2 then hi := m2 else lo := m1
  let zm := (lo + hi)/2.0
  let a := Porb ps sa sb zm; let b := Porb ps sa sb rho; let c := Porb ps sa sb (-rho)
  return (if a < b then (if a < c then a else c) else (if b < c then b else c))

def run (args : List String) : IO Unit := do
  let cmd := args[0]!
  if cmd == "trace" then
    -- trace FILE idx px py r0 x0 y0 r1 ratio nth : follow the ridge branch through the ridge point
    -- nearest to (x0,y0) on the circle r0, up to radius r1, printing type changes
    let txt ← IO.FS.readFile args[1]!
    let ss := normCfg (readCfgs txt)[argN args 2 0]!
    let px := argF args 3 0.0; let py := argF args 4 1.0
    let r0 := argF args 5 0.1; let x0 := argF args 6 0.0; let y0 := argF args 7 1.0
    let r1 := argF args 8 1.0; let ratio := argF args 9 1.002; let nth := argN args 10 4000
    let mut r := r0; let mut x := x0; let mut y := y0
    let mut lastType := 2
    let mut maxJump := 0.0
    let mut first := true
    let mut broken := false
    let mut prevR := r0; let mut prevQ := 0.0
    while (if ratio > 1.0 then r <= r1 else r >= r1) && !broken do
      match nearestRidge ss px py r x y nth with
      | none =>
        IO.println s!"  no ridge point at r={fS r}: branch ends (last r={fS prevR}, Q={fS prevQ})"
        broken := true
      | some p =>
        let d := Float.sqrt ((p.x - x)*(p.x - x) + (p.y - y)*(p.y - y))
        let step := (r - prevR).abs
        if !first && d > 12.0*step + 1e-9 then
          IO.println (s!"  JUMP of {fS d} (radial step {fS step}) at r={fS r}: " ++
            s!"branch ends (last r={fS prevR}, Q={fS prevQ})")
          broken := true
        else
          if !first && d/step > maxJump then maxJump := d/step
          let ty := if p.isMax then 0 else 1
          if ty != lastType then
            IO.println (s!"  r={fS r} ({fS p.x}, {fS p.y}) Q={fS p.q}: " ++
              s!"type becomes {if p.isMax then "MAX" else "not max"}")
            lastType := ty
          x := p.x; y := p.y; prevR := r; prevQ := p.q; first := false
      r := r * ratio
    IO.println (s!"  end of trace at r={fS prevR}, Q={fS prevQ}, last point ({fS x}, {fS y}); " ++
      s!"largest step ratio |dx|/|dr| = {fS maxJump}")
  else if cmd == "ident" then
    -- ident ncfg seed npos mode
    let ncfg := argN args 1 50
    let seed := argN args 2 1
    let npos := argN args 3 2
    let mode := argN args 4 0
    let mut g := mkRng seed
    let mut nR := 0          -- ridge points tested
    let mut errQ := 0.0      -- max relative error of Q' against the Schur formula
    let mut badQ := 0
    let mut nIff3 := 0       -- failures of: max <=> ridge and (r^2G')' < 0
    let mut nIff6 := 0       -- failures of: max <=> A < 0 and 1 + 3t e.A^-1 e > 0
    let mut nMax := 0
    let mut err5a := 0.0; let mut err5b := 0.0; let mut n5 := 0
    let mut err6 := 0.0; let mut n6 := 0
    let mut p2fail := 0
    for _ in [0:ncfg] do
      let (g1, ps) := randPos g npos mode
      g := g1
      let mut al := 1.0; let mut be := 1.0
      for _ in [0:300] do
        let (g2, xx) := g.uni (-2.5) 2.5
        let (g3, ly) := g2.uni (-1.0) 0.5
        g := g3
        let yy := Float.pow 10.0 ly
        let (a1, b1) := chargeMap ps xx yy
        al := a1; be := b1
        if a1 > 0.0 && b1 > 0.0 && (classify (mkCfg a1 b1 ps) xx yy).kind == 0 then break
      -- keep alpha, beta > 0 (else take absolute values: still a configuration of the problem)
      let ss := mkCfg (al.abs + 1e-3) (be.abs + 1e-3) ps
      for _ in [0:6] do
        let (g4, px) := g.uni (-3.0) 3.0
        let (g5, lpy) := g4.uni (-1.5) 0.5
        let (g6, lr) := g5.uni (-2.0) 0.5
        g := g6
        let py := Float.pow 10.0 lpy
        let rr0 := Float.pow 10.0 lr
        let mut pts := ridgeCircle ss px py rr0 720
        for a in scanArcs ss px py 1e-3 20.0 1.07 360 do
          for k in [0:a.pts.size] do
            if k % 4 == 1 then pts := pts.push a.pts[k]!
        for p in pts do
          let r := p.r
          let c := Float.cos p.th; let s := Float.sin p.th
          let j := jetAt ss p.x p.y
          let a0 := c*c*j.hxx + 2.0*c*s*j.hxy + s*s*j.hyy
          let b0 := (c*c - s*s)*j.hxy + c*s*(j.hyy - j.hxx)
          let c0 := s*s*j.hxx - 2.0*c*s*j.hxy + c*c*j.hyy
          let w := p.q/(r*r*r)
          let schur := a0 + 2.0*w - b0*b0/(c0 - w)
          let ridge := c0 - w < 0.0
          if !ridge then nIff3 := nIff3 + 1   -- every point returned must be a ridge point
          let pred3 := ridge && schur < 0.0
          if pred3 != p.isMax then nIff3 := nIff3 + 1
          -- P6: A = H0 - t I, t = w
          let axx := j.hxx - w; let ayy := j.hyy - w; let axy := j.hxy
          let detA := axx*ayy - axy*axy
          let eAe := (ayy*c*c - 2.0*axy*c*s + axx*s*s)/detA
          let pred6 := (axx + ayy < 0.0) && detA > 0.0 && (1.0 + 3.0*w*eAe > 0.0)
          if pred6 != p.isMax then nIff6 := nIff6 + 1
          nR := nR + 1
          -- finite difference of Q along the branch
          let dl := 1e-5
          match nearestRidge ss px py (r*(1.0 + dl)) p.x p.y 720,
              nearestRidge ss px py (r*(1.0 - dl)) p.x p.y 720 with
          | some pp, some pm =>
            let dpp := Float.sqrt ((pp.x - p.x)*(pp.x - p.x) + (pp.y - p.y)*(pp.y - p.y))
            if dpp < 50.0*r*dl then
              let dQ := (pp.q - pm.q)/(2.0*r*dl)
              let pred := r*r*schur
              let e := (dQ - pred).abs/(dQ.abs + pred.abs + 1e-300)
              if e > errQ then errQ := e
              if e > 1e-3 then badQ := badQ + 1
          | _, _ => pure ()
          if p.isMax then
            nMax := nMax + 1
            -- P2
            let gn := Float.sqrt (j.gx*j.gx + j.gy*j.gy)
            let hn := Float.sqrt (j.hxx*j.hxx + 2.0*j.hxy*j.hxy + j.hyy*j.hyy)
            if !(a0 < -2.0*gn/r && c0 < gn/r && 2.0*gn < r*hn) then p2fail := p2fail + 1
            -- P5: branch in q
            let q := p.q
            let dq := 1e-4*q
            let ssq := fun (qq : Float) => withPole ss px py qq
            match newton (ssq q) p.x p.y, newton (ssq (q + dq)) p.x p.y,
                newton (ssq (q - dq)) p.x p.y with
            | some (x0, y0), some (x1, y1), some (x2, y2) =>
              let h0 := (jetAt (ssq q) x0 y0).f
              let h1 := (jetAt (ssq (q + dq)) x1 y1).f
              let h2 := (jetAt (ssq (q - dq)) x2 y2).f
              let r0 := Float.sqrt ((x0 - px)*(x0 - px) + (y0 - py)*(y0 - py))
              let r1 := Float.sqrt ((x1 - px)*(x1 - px) + (y1 - py)*(y1 - py))
              let r2 := Float.sqrt ((x2 - px)*(x2 - px) + (y2 - py)*(y2 - py))
              let d1 := (h1 - h2)/(2.0*dq)
              let e1 := (d1 - 1.0/r0).abs*r0
              -- h'' = d(1/r)/dq
              let d2 := (1.0/r1 - 1.0/r2)/(2.0*dq)
              let jq := jetAt (ssq q) x0 y0
              let gx := -(x0 - px)/(r0*r0*r0); let gy := -(y0 - py)/(r0*r0*r0)
              let det := jq.hxx*jq.hyy - jq.hxy*jq.hxy
              let pred := -(jq.hyy*gx*gx - 2.0*jq.hxy*gx*gy + jq.hxx*gy*gy)/det
              let e2 := (d2 - pred).abs/(d2.abs + pred.abs + 1e-300)
              -- the value test is limited by cancellation in h1 - h2; record both
              if e1 > err5a then err5a := e1
              if e2 > err5b then err5b := e2
              if !(pred > 0.0 && r1 < r2) then p2fail := p2fail + 1000000
              let _ := h0
              n5 := n5 + 1
              -- P6 (iii): dq/dt along the branch of g_t
              let t := q/(r0*r0*r0)
              let dt := 1e-5*t
              match newtonWell ss px py (t + dt) x0 y0, newtonWell ss px py (t - dt) x0 y0 with
              | some (u1, v1), some (u2, v2) =>
                let ra := Float.sqrt ((u1 - px)*(u1 - px) + (v1 - py)*(v1 - py))
                let rb := Float.sqrt ((u2 - px)*(u2 - px) + (v2 - py)*(v2 - py))
                let dqdt := ((t + dt)*ra*ra*ra - (t - dt)*rb*rb*rb)/(2.0*dt)
                let j0 := jetAt ss x0 y0
                let c := (x0 - px)/r0; let s := (y0 - py)/r0
                let axx := j0.hxx - t; let ayy := j0.hyy - t; let axy := j0.hxy
                let detA := axx*ayy - axy*axy
                let eAe := (ayy*c*c - 2.0*axy*c*s + axx*s*s)/detA
                let pred := r0*r0*r0*(1.0 + 3.0*t*eAe)
                let e := (dqdt - pred).abs/(dqdt.abs + pred.abs + 1e-300)
                if e > err6 then err6 := e
                n6 := n6 + 1
              | _, _ => pure ()
            | _, _, _ => pure ()
    IO.println (s!"ident ncfg={ncfg} seed={seed} npos={npos} mode={mode}: ridge points {nR}, " ++
      s!"of max type {nMax}")
    IO.println (s!"  P3: failures of (max <=> ridge and Schur < 0): {nIff3};  " ++
      s!"max rel. error of dQ/dr against r^2*Schur: {errQ} (points above 1e-3: {badQ})")
    IO.println (s!"  P2: failures of the three inequalities at max points " ++
      s!"(1e6 per P5 sign failure): {p2fail}")
    IO.println s!"  P5: {n5} branches; max |h' r - 1| = {err5a}; max rel. error of h'' = {err5b}"
    IO.println (s!"  P6: failures of (max <=> A<0 and 1+3t eA^-1e > 0): {nIff6}; " ++
      s!"{n6} branches, max rel. error of dq/dt = {err6}")
  else if cmd == "orb" then
    -- orb ncfg seed npos mode : P8 (i) midpoint convexity of P and P_*, concavity of P^-2, P_*^-2,
    -- (h+N)^-2;
    -- (iv) Hess_s P >= 0 on {Y <= 0} by finite differences
    let ncfg := argN args 1 50
    let seed := argN args 2 1
    let npos := argN args 3 2
    let mode := argN args 4 1
    let mut g := mkRng seed
    let mut nPair := 0
    let mut fP := 0; let mut fPm2 := 0; let mut fPs := 0; let mut fPsm2 := 0; let mut fN := 0
    let mut worst := 0.0
    let mut nH := 0; let mut fH := 0; let mut worstH := 0.0
    let mut nEq := 0; let mut fEq := 0
    for _ in [0:ncfg] do
      let (g1, ps) := randPos g npos mode
      g := g1
      for _ in [0:200] do
        -- two random orbit points (s, z)
        let (g2, x1) := g.uni (-3.0) 3.0
        let (g3, l1) := g2.uni (-2.0) 0.6
        let (g4, x2) := g3.uni (-3.0) 3.0
        let (g5, l2) := g4.uni (-2.0) 0.6
        let (g6, u1) := g5.uni (-1.0) 1.0
        let (g7, u2) := g6.uni (-1.0) 1.0
        let (g8, hh) := g7.uni 0.0 3.0
        g := g8
        let y1 := Float.pow 10.0 l1; let y2 := Float.pow 10.0 l2
        let sa1 := (x1 + 1.0)*(x1 + 1.0) + y1*y1; let sb1 := (x1 - 1.0)*(x1 - 1.0) + y1*y1
        let sa2 := (x2 + 1.0)*(x2 + 1.0) + y2*y2; let sb2 := (x2 - 1.0)*(x2 - 1.0) + y2*y2
        let z1 := u1*y1; let z2 := u2*y2
        let sam := (sa1 + sa2)/2.0; let sbm := (sb1 + sb2)/2.0; let zm := (z1 + z2)/2.0
        let rm := rhoOf sam sbm
        if zm.abs <= rm then
          nPair := nPair + 1
          let p1 := Porb ps sa1 sb1 z1; let p2 := Porb ps sa2 sb2 z2; let pm := Porb ps sam sbm zm
          if pm > (p1 + p2)/2.0*(1.0 + 1e-12) then fP := fP + 1
          if 1.0/(pm*pm) < (1.0/(p1*p1) + 1.0/(p2*p2))/2.0*(1.0 - 1e-12) then fPm2 := fPm2 + 1
          let q1 := Pstar ps sa1 sb1; let q2 := Pstar ps sa2 sb2; let qm := Pstar ps sam sbm
          if qm > (q1 + q2)/2.0*(1.0 + 1e-9) then
            fPs := fPs + 1
            let e := qm/((q1 + q2)/2.0) - 1.0
            if e > worst then worst := e
          if 1.0/(qm*qm) < (1.0/(q1*q1) + 1.0/(q2*q2))/2.0*(1.0 - 1e-9) then fPsm2 := fPsm2 + 1
          let nn := fun (sa sb : Float) => hh + 0.7/Float.sqrt sa + 1.3/Float.sqrt sb
          let n1 := nn sa1 sb1; let n2 := nn sa2 sb2; let nm := nn sam sbm
          if 1.0/(nm*nm) < (1.0/(n1*n1) + 1.0/(n2*n2))/2.0*(1.0 - 1e-12) then fN := fN + 1
        -- (ii): on Y <= 0 in H+, P_* = P ; (iv): Hess_s P(s, rho(s)) >= 0 there
        let mut Y := 0.0
        for s in ps do
          let dx := x1 - s.x; let dy := y1 - s.y
          let rr := Float.sqrt (dx*dx + dy*dy)
          Y := Y + s.q*s.y/(rr*rr*rr)
        if Y <= 0.0 then
          nEq := nEq + 1
          let pp := Porb ps sa1 sb1 y1
          let qq := Pstar ps sa1 sb1
          if (pp - qq).abs > 1e-9*pp then fEq := fEq + 1
          let F := fun (sa sb : Float) => Porb ps sa sb (rhoOf sa sb)
          let d := 2e-3*y1*y1
          let f0 := F sa1 sb1
          let haa := (F (sa1 + d) sb1 - 2.0*f0 + F (sa1 - d) sb1)/(d*d)
          let hbb := (F sa1 (sb1 + d) - 2.0*f0 + F sa1 (sb1 - d))/(d*d)
          let hab := (F (sa1 + d) (sb1 + d) - F (sa1 + d) (sb1 - d) - F (sa1 - d) (sb1 + d)
            + F (sa1 - d) (sb1 - d))/(4.0*d*d)
          nH := nH + 1
          let tr := haa + hbb; let det := haa*hbb - hab*hab
          let lmin := tr/2.0 - Float.sqrt (tr*tr/4.0 - det)
          if !(lmin >= -1e-4*tr.abs) then
            fH := fH + 1
            if -lmin/tr.abs > worstH then worstH := -lmin/tr.abs
    IO.println s!"orb ncfg={ncfg} seed={seed} npos={npos} mode={mode}: pairs {nPair}"
    IO.println (s!"  P8(i) failures: P convex {fP}, P^-2 concave {fPm2}, " ++
      s!"P_* convex {fPs} (worst rel {worst}), P_*^-2 concave {fPsm2}, (h+N)^-2 concave {fN}")
    IO.println s!"  P8(ii) points with Y<=0: {nEq}, failures of P_* = P: {fEq}"
    IO.println s!"  P8(iv) Hessians {nH}, not PSD: {fH} (worst -lmin/|tr| {worstH})"
  else
    IO.println "unknown command"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Sides.CheckIdent

open Max.Hypotheses.PolyMax.Scratch.Maxima.Sides.CheckIdent in
/-- Entry point: `CheckIdent.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
