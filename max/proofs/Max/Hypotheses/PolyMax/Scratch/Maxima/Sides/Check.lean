/-! # The verifier's census and Gamma scan (Lean `Float`, evidence only)

The adversarial verifier's own code (`max.D2371qPZ`), written independently of the prover's:
Newton census (box grid, log-polar rings about every site, random starts), ridge scan on the
circles about the pole with linking of max-type points by nearest position, exact overlap depth of
the Q-intervals, and a direct count of the maxima of f_q in H+ (Newton for f_q from the scanned
points plus a full census). Records are read as `CFG` lines or as rows `x y z q`.

Arguments (subcommands of the binary `check`):
- `chk FILE [VERBOSE]`: census in H+ of every configuration of FILE (VERBOSE = 1 lists every
  critical point, otherwise the maxima).
- `scan FILE IDX STRIP PX PY RMIN RMAX RATIO NTH NMIN`: the arcs of the pole (PX, PY) on
  configuration IDX (STRIP = 1: the pole is the last site), the depth window and the direct count.
- `rnd NFAR NNEAR NCFG SEED NPOLE NTH RATIO`: random planted backgrounds, NPOLE random poles each;
  depth histograms, direct counts, violations of the monotonicity of Q (P4).
- `mir NCFG SEED NFAR`: M+ against M+ of the configuration with the near charge mirrored (P9).
- `lvl NCFG SEED NFAR [NNEAR]`: sign of the level at planted maxima (G3 (b)).

Claims checked (`reports/SidesCheck.txt`, its labels): F1 (`chk records/sym3.txt 1`), chk3
(`chk records/chk3.txt`), F2 (b) (`rnd 1 0 60 101 12 600 1.03`, `rnd 2 0 60 102 12 600 1.03`,
`rnd 3 0 40 103 12 600 1.03`), F2 (c) (`scan records/dep2.txt i 1 0 0 1e-4 40 1.012 2000 2`,
i = 0..30), F4 (`rnd 1 1 50 141 8 600 1.03`), the beds (`chk` on the 13 beds of `records/beds/`),
X1 and X3 (`scan records/equi.txt 0 0 -1.038 0.61 0.3 3.0 1.003 4000 2`, the same with the pole
(-1.042, 0.61), `chk records/equi.txt 1`), X2 (b) and X4 (`chk records/x4.txt`), P9
(`mir 150 31 1`, `chk records/x4m.txt`), G3 (b) (`lvl 400 7 1`, `lvl 400 8 2`, `lvl 300 9 3`,
`lvl 400 17 1 1`, `lvl 400 18 2 2`). This is the verifier's last build `v3`; `v` and `v2` lacked
the progress lines of `rnd` (`v` also the NNEAR argument of `lvl`). Built from the parts `VLib`
and `VMain`, inlined here in that order.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Sides.Check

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
-- Verifier main: subcommands chk, scan, rnd, mir, lvl.

def argF (args : List String) (i : Nat) (d : Float) : Float :=
  match args[i]? with
  | some s => (floatOf s.toList).getD d
  | none => d

def argN (args : List String) (i : Nat) (d : Nat) : Nat :=
  match args[i]? with
  | some s => s.toNat?.getD d
  | none => d

def printCensus (ss : Array Site) (verbose : Bool) : IO Unit := do
  let cs := census ss 80 80 24 5.0 5.0 11 3000
  let up := cs.filter fun c => c.y > 0.0
  let nk := fun (k : Nat) => (up.filter fun c => c.kind == k).size
  let mplus := (ss.filter fun s => s.q > 0.0 && s.y > 0.0).size
  IO.println s!"  m+={mplus} M+={nk 0} sad+={nk 2} min+={nk 1} deg+={nk 3}   M-={countMaxDown cs}"
  for c in up do
    if verbose || c.kind == 0 then
      IO.println
        s!"    {kindName c.kind} ({fS c.x}, {fS c.y}) f={fS c.f} tr={fS c.tr} det={fS c.det}"

def printArcs (bg : Array Site) (px py : Float) (arcs : Array Arc) (nmin : Nat) : IO Unit := do
  for a in arcs do
    if a.n >= nmin then
      let p0 := a.pts[0]!; let p1 := a.pts[a.pts.size - 1]!
      IO.println (s!"   arc n={a.n} bad={a.bad} Q in [{fS a.qlo}, {fS a.qhi}]" ++
        s!" r in [{fS a.rlo}, {fS a.rhi}]" ++
        s!" near end ({fS p0.x},{fS p0.y}) far end ({fS p1.x},{fS p1.y})")
  let (d, lo, hi) := depthWindow arcs nmin
  IO.println s!"   depth={d} window [{fS lo}, {fS hi}]"
  if d >= 1 then
    let q := Float.sqrt (lo*hi)
    let ms := maxOfQ bg px py q arcs true
    IO.println s!"   direct count at q={fS q}: {ms.size} maxima in H+"
    for c in ms do IO.println s!"      MAX ({fS c.x}, {fS c.y}) f={fS c.f}"

-- random far background as in the report: x in [-3,3], y = -10^[-1.7,0.5], q = 10^[-2,1]
def randFar (g : Rng) (n : Nat) (sgn : Float) : Rng × Array Site := Id.run do
  let mut g := g
  let mut ps : Array Site := #[]
  for _ in [0:n] do
    let (g1, x) := g.uni (-3.0) 3.0
    let (g2, ly) := g1.uni (-1.7) 0.5
    let (g3, lq) := g2.uni (-2.0) 1.0
    g := g3
    ps := ps.push { x := x, y := sgn * Float.pow 10.0 ly, q := Float.pow 10.0 lq }
  return (g, ps)

-- plant a maximum: a point x0 in H+ with alpha, beta > 0 and negative definite Hessian
def plant (g : Rng) (ps : Array Site) (tries : Nat) :
    Rng × Option (Array Site × Float × Float) := Id.run do
  let mut g := g
  for _ in [0:tries] do
    let (g1, x) := g.uni (-3.0) 3.0
    let (g2, ly) := g1.uni (-1.5) 0.6
    g := g2
    let y := Float.pow 10.0 ly
    let (al, be) := chargeMap ps x y
    if al > 0.0 && be > 0.0 then
      let ss := mkCfg al be ps
      let c := classify ss x y
      if c.kind == 0 then return (g, some (ss, x, y))
  return (g, none)

def run (args : List String) : IO Unit := do
  let cmd := args[0]!
  if cmd == "chk" then
    -- chk FILE [verbose]
    let txt ← IO.FS.readFile args[1]!
    let verbose := argN args 2 0 == 1
    let cfgs := readCfgs txt
    for i in [0:cfgs.size] do
      let ss := normCfg cfgs[i]!
      IO.println s!"cfg {i}: {cfgStr ss}"
      printCensus ss verbose
  else if cmd == "scan" then
    -- scan FILE idx strip px py rmin rmax ratio nth nmin ; strip=1: the pole is the last site of
    -- the config
    let txt ← IO.FS.readFile args[1]!
    let cfgs := readCfgs txt
    let ss := normCfg cfgs[argN args 2 0]!
    let strip := argN args 3 0 == 1
    let bg := if strip then ss.pop else ss
    let px := if strip then ss[ss.size-1]!.x else argF args 4 0.0
    let py := if strip then ss[ss.size-1]!.y else argF args 5 1.0
    let rmin := argF args 6 1e-3
    let rmax := argF args 7 10.0
    let ratio := argF args 8 1.01
    let nth := argN args 9 1440
    let nmin := argN args 10 2
    IO.println s!"background {cfgStr bg}"
    IO.println s!"pole ({fS px}, {fS py}) r in [{fS rmin}, {fS rmax}] ratio {ratio} nth {nth}"
    let arcs := scanArcs bg px py rmin rmax ratio nth
    printArcs bg px py arcs nmin
  else if cmd == "rnd" then
    -- rnd nfar nnear ncfg seed npole nth ratio
    let nfar := argN args 1 1
    let nnear := argN args 2 0
    let ncfg := argN args 3 50
    let seed := argN args 4 1
    let npole := argN args 5 12
    let nth := argN args 6 600
    let ratio := argF args 7 1.03
    let mut g := mkRng seed
    let mut hd : Array Nat := Array.replicate 8 0
    let mut hd2 : Array Nat := Array.replicate 8 0
    let mut hdir : Array Nat := Array.replicate 8 0
    let mut bad := 0
    let mut steps := 0
    let mut planted := 0
    let mut npoles := 0
    for ic in [0:ncfg] do
      let (g1, far) := randFar g nfar (-1.0)
      let (g2, near) := randFar g1 nnear 1.0
      let (g3, pl) := plant g2 (far ++ near) 400
      g := g3
      match pl with
      | none => pure ()
      | some (bg, _, _) =>
        planted := planted + 1
        for ip in [0:npole] do
          let (g4, px) := g.uni (-3.0) 3.0
          let (g5, lpy) := g4.uni (-1.5) 0.5
          g := g5
          let py := Float.pow 10.0 lpy
          let arcs := scanArcs bg px py 1e-4 40.0 ratio nth
          npoles := npoles + 1
          for a in arcs do
            bad := bad + a.bad; steps := steps + (a.n - 1)
          let (d3, _) := depthOf arcs 3
          let (d2, lo, hi) := depthWindow arcs 2
          hd := hd.modify (min d3 7) (· + 1)
          hd2 := hd2.modify (min d2 7) (· + 1)
          if d2 >= 2 then
            let q := Float.sqrt (lo*hi)
            let ms := maxOfQ bg px py q arcs true
            hdir := hdir.modify (min ms.size 7) (· + 1)
            IO.println s!"  cfg {ic} pole {ip}: depth {d2} window [{lo}, {hi}] direct {ms.size}"
            (← IO.getStdout).flush
            if ms.size >= nnear + 3 || d2 >= nnear + 3 then
              IO.println (s!"CANDIDATE cfg {ic} pole {ip}: depth2={d2} direct={ms.size} q={q} " ++
                s!"pole=({px}, {py})  {cfgStr bg}")
              for c in ms do IO.println s!"      MAX ({c.x}, {c.y}) f={c.f}"
    IO.println (s!"rnd nfar={nfar} nnear={nnear} ncfg={ncfg} seed={seed} npole={npole} " ++
      s!"nth={nth} ratio={ratio}: planted {planted}, poles {npoles}")
    IO.println s!"  depth hist (arcs >= 3 radii): {hd}"
    IO.println s!"  depth hist (arcs >= 2 radii): {hd2}"
    IO.println s!"  direct count of maxima at mid window, for depth >= 2: {hdir}"
    IO.println s!"  P4 monotonicity: {bad} violations in {steps} linked steps"
  else if cmd == "mir" then
    -- mir ncfg seed nfar : one near charge; compare M+ with M+ of the configuration with the near
    -- charge mirrored
    let ncfg := argN args 1 200
    let seed := argN args 2 1
    let nfar := argN args 3 1
    let mut g := mkRng seed
    let mut tab : Array Nat := Array.replicate 16 0   -- index 4*M+(f) + M+(mirror)
    for ic in [0:ncfg] do
      let (g1, far) := randFar g nfar (-1.0)
      let (g2, near) := randFar g1 1 1.0
      let (g3, pl) := plant g2 (far ++ near) 400
      g := g3
      match pl with
      | none => pure ()
      | some (ss, _, _) =>
        let cs := census ss 40 40 12 4.0 4.0 3 300
        let mp := countMaxUp cs
        let n := ss.size
        let pm := ss[n-1]!
        let ssm := ss.set! (n-1) { pm with y := -pm.y }
        let csm := census ssm 40 40 12 4.0 4.0 3 300
        let mm := countMaxUp csm
        tab := tab.modify (4*(min mp 3) + min mm 3) (· + 1)
        if mp > mm + 1 || mp >= 3 then
          IO.println s!"mir cfg {ic}: M+={mp} mirrored M+={mm}  {cfgStr ss}"
    IO.println s!"mir ncfg={ncfg} seed={seed} nfar={nfar}: table[4*M+ + M+mirror] = {tab}"
  else if cmd == "lvl" then
    -- lvl ncfg seed nfar : sign of the level at planted maxima of one-sided configurations (far
    -- charges with y = -10^[-1.7,0.5]); also with the far charges inside the unit disc
    let ncfg := argN args 1 200
    let seed := argN args 2 1
    let nfar := argN args 3 1
    let mut g := mkRng seed
    let mut npos := 0; let mut nneg := 0
    let mut shown := 0
    for _ in [0:ncfg] do
      let (g1, far0) := randFar g nfar (-1.0)
      let (g1, nr) := randFar g1 (argN args 4 0) 1.0
      let far := far0 ++ nr
      let (g3, pl) := plant g1 far 400
      g := g3
      match pl with
      | none => pure ()
      | some (ss, x, y) =>
        let c := classify ss x y
        if c.f > 0.0 then npos := npos + 1 else
          nneg := nneg + 1
          if shown < 5 then
            shown := shown + 1
            IO.println (s!"negative level {c.f} at maximum ({x}, {y}) tr={c.tr} det={c.det}  " ++
              s!"{cfgStr ss}")
    IO.println (s!"lvl ncfg={ncfg} seed={seed} nfar={nfar}: maxima with level > 0: {npos}, " ++
      s!"level <= 0: {nneg}")
  else
    IO.println "unknown command"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Sides.Check

open Max.Hypotheses.PolyMax.Scratch.Maxima.Sides.Check in
/-- Entry point: `Check.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
