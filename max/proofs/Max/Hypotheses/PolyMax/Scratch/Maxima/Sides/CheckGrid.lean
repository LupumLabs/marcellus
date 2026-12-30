/-! # The verifier's pole grid on a fixed background (Lean `Float`, evidence only)

Same library as `Check.lean` (the verifier's `VLib`). For every pole of the NX × NY grid of
[X0, X1] × [Y0, Y1] on configuration IDX of FILE: the arcs, the depth (arcs of at least two
radii), a direct count of maxima at the middle of the deepest window when the depth is ≥ 2, the
violations of the monotonicity of Q, and the smallest log-gap that three Q-intervals leave
between them (≤ 0 would be depth 3).

Arguments: `checkgrid FILE IDX X0 X1 Y0 Y1 NX NY NTH RATIO RMIN RMAX`.

Claims checked (`reports/SidesCheck.txt`): F2 (d) (`checkgrid records/equi.txt 0 0 0 0.03 8 1 60
1200 1.012 0.01 12`: 60 axis poles, depth 1), F2 (e) and section 5 (`checkgrid records/equi.txt
0 -1.046 -1.030 0.59 0.63 9 9 3000 1.004 0.3 3`: no depth 3; `checkgrid records/equi.txt 0
-1.075 -1.040 0.57 0.62 8 6 2000 1.006 0.45 1.8`: closest gap exp(0.054)). Built by the verifier
(`max.D2371qPZ`, binary `vg`) from the parts `VLib` and `VGrid`, inlined here in that order.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Sides.CheckGrid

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
-- Verifier: pole grid on a fixed far background.
-- grid FILE idx x0 x1 y0 y1 nx ny nth ratio rmin rmax
def argF (args : List String) (i : Nat) (d : Float) : Float :=
  match args[i]? with
  | some s => (floatOf s.toList).getD d
  | none => d

def argN (args : List String) (i : Nat) (d : Nat) : Nat :=
  match args[i]? with
  | some s => s.toNat?.getD d
  | none => d

def run (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let bg := normCfg (readCfgs txt)[argN args 1 0]!
  let x0 := argF args 2 (-3.0); let x1 := argF args 3 3.0
  let y0 := argF args 4 0.1; let y1 := argF args 5 4.0
  let nx := argN args 6 20; let ny := argN args 7 20
  let nth := argN args 8 1200
  let ratio := argF args 9 1.01
  let rmin := argF args 10 0.01; let rmax := argF args 11 10.0
  IO.println s!"grid background {cfgStr bg}"
  let mut hd : Array Nat := Array.replicate 8 0
  let mut ha : Array Nat := Array.replicate 8 0
  let mut hdir : Array Nat := Array.replicate 8 0
  let mut bad := 0; let mut steps := 0
  -- for poles with >= 3 arcs: smallest log-gap needed to bring three Q-intervals together
  let mut minGap := 1e300
  let mut gapInfo := ""
  for i in [0:nx] do
    for k in [0:ny] do
      let px := if nx == 1 then x0 else x0 + (x1 - x0)*i.toFloat/(nx.toFloat - 1.0)
      let py := if ny == 1 then y0 else y0 + (y1 - y0)*k.toFloat/(ny.toFloat - 1.0)
      let arcs := scanArcs bg px py rmin rmax ratio nth
      for a in arcs do
        bad := bad + a.bad; steps := steps + (a.n - 1)
      let good := arcs.filter fun a => a.n >= 2
      let (d, lo, hi) := depthWindow arcs 2
      hd := hd.modify (min d 7) (· + 1)
      ha := ha.modify (min good.size 7) (· + 1)
      if d >= 2 then
        let q := Float.sqrt (lo*hi)
        let ms := maxOfQ bg px py q arcs (d >= 3)
        hdir := hdir.modify (min ms.size 7) (· + 1)
        if d >= 3 || ms.size >= 3 then
          IO.println s!"CANDIDATE pole=({px}, {py}) depth={d} direct={ms.size} q={q}"
          for c in ms do IO.println s!"      MAX ({c.x}, {c.y}) f={c.f}"
      if good.size >= 3 then
        -- three intervals: the gap is max(lo) / min(hi) over the best triple (<= 1 means common
        -- point)
        for a in [0:good.size] do
          for b in [a+1:good.size] do
            for c in [b+1:good.size] do
              let A := good[a]!; let B := good[b]!; let C := good[c]!
              let lo := max A.qlo (max B.qlo C.qlo)
              let hi := min A.qhi (min B.qhi C.qhi)
              let gp := Float.log (lo/hi)
              if gp < minGap then
                minGap := gp
                gapInfo := s!"pole=({px}, {py}) intervals [{A.qlo}, {A.qhi}] " ++
                  s!"[{B.qlo}, {B.qhi}] [{C.qlo}, {C.qhi}]"
  IO.println (s!"  poles {nx*ny}; depth hist {hd}; arcs hist {ha}; " ++
    s!"direct count for depth >= 2: {hdir}")
  IO.println s!"  P4 monotonicity: {bad} violations in {steps} linked steps"
  IO.println s!"  smallest log-gap of three Q-intervals: {minGap}  {gapInfo}"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Sides.CheckGrid

open Max.Hypotheses.PolyMax.Scratch.Maxima.Sides.CheckGrid in
/-- Entry point: `CheckGrid.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
