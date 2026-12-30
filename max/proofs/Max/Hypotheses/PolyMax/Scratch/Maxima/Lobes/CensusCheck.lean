/-! # Independent planar census, separatrices and peak graph (Lean `Float`, evidence only)

The verifier's check of the scout (`PeakGraph.lean`), written from scratch in the fifteenth
session (`max.dnofoxjV`, its `Cen.lean`, the build `cen2` after the separatrix fix); see
`README.md` in this directory and `reports/ScoutCheck.txt`.

Planar census of f = V restricted to z = 0: damped Newton on grad f (step at most 0.3 of the
distance to the nearest site; starts on 50 log radii × 14 jittered angles around every site, a
45 × 45 grid over a box of half-width 2 diam, 40 random points near every pair segment), run
twice (DENSE and DENSE + 1, different seeds) with both counts printed; the Poincaré–Hopf check
S + S_h = M + μ + m + 1. Flag `3`: the vertical 3-D separatrix of every maximum, RK4 on
grad V / |grad V| from x* + ε dmin e_z for (ε, step factor) = (10⁻³, .02), (10⁻⁵, .02),
(10⁻⁷, .02), (10⁻⁵, .005), ending at a positive site once it dominates; the nearest positive
site, argmax q/r², argmax q/r³, the largest charge. Flag `g`: both planar ascending separatrices
of every saddle (no end test before 30 start offsets), the peak graph, clusters of maxima joined
by max-max saddles, Kuhn matchings (all saddles, light saddles, cluster adjacency).

Arguments: `DENSE FLAGS FILE...`. Every `CFG` line of each FILE is a configuration (so the logs
of `PeakGraph pert` can be read as they are); a file without `CFG` lines is one configuration
of rows `x y z q`.

Claims backed (verifier): its checks of C1, C2, C3, C4, C10 and of the census.
Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/x.c <this file>` and
`$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin/leanc -O2 $TMPDIR/x.c -o $TMPDIR/x`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Lobes.CensusCheck

-- Independent planar census, 3-D vertical separatrices, planar peak graph, matchings.
-- Verifier program (max.dnofoxjV).  Lean 4 Float only.

structure Site where
  x : Float
  y : Float
  z : Float
  q : Float
deriving Inhabited

structure Crit where
  x : Float
  y : Float
  kind : Nat   -- 0 max, 1 light saddle, 2 heavy saddle, 3 min, 4 degenerate
  W : Float
  hs : Float
  l1 : Float
  l2 : Float
  ex : Float
  ey : Float
  f : Float
  dmin : Float
  rel : Float
deriving Inhabited

def fmtE (x : Float) (dig : Nat := 9) : String := Id.run do
  if x.isNaN then return "nan"
  if x == 0.0 then return "0"
  let neg := x < 0.0
  let a := x.abs
  let mut e : Int := (Float.floor (Float.log a / Float.log 10.0)).toInt64.toInt
  let p := (10.0 : Float) ^ (Float.ofInt (-e))
  let mut m := a * p
  let sc := (10.0 : Float) ^ (Float.ofNat (dig - 1))
  let mut n := (Float.round (m * sc)).toUInt64.toNat
  if n >= 10 ^ dig then
    n := n / 10
    e := e + 1
  if n < 10 ^ (dig - 1) then
    n := n * 10
    e := e - 1
  let ds := (toString n).toList
  let body := String.ofList (ds.head! :: '.' :: ds.tail!)
  return (if neg then "-" else "") ++ body ++ "e" ++ toString e

def fmtF (x : Float) : String := fmtE x 7

def tokens (s : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur : List Char := []
  for c in s.toList do
    if c == ' ' || c == '\t' || c == '\r' || c == '\n' then
      if !cur.isEmpty then
        out := out.push (String.ofList cur.reverse)
        cur := []
    else
      cur := c :: cur
  if !cur.isEmpty then out := out.push (String.ofList cur.reverse)
  return out

def parseFloat (s : String) : Option Float := Id.run do
  let cs := s.toList.toArray
  if cs.size == 0 then return none
  let mut i := 0
  let mut neg := false
  if cs[0]! == '-' then
    neg := true
    i := 1
  else if cs[0]! == '+' then
    i := 1
  let mut m : Nat := 0
  let mut d : Nat := 0
  let mut dot := false
  let mut nd := 0
  while i < cs.size && (cs[i]!.isDigit || cs[i]! == '.') do
    let c := cs[i]!
    if c == '.' then
      dot := true
    else
      m := m * 10 + (c.toNat - '0'.toNat)
      nd := nd + 1
      if dot then d := d + 1
    i := i + 1
  if nd == 0 then return none
  let mut e : Int := 0
  if i < cs.size && (cs[i]! == 'e' || cs[i]! == 'E') then
    i := i + 1
    let mut eneg := false
    if i < cs.size && cs[i]! == '-' then
      eneg := true
      i := i + 1
    else if i < cs.size && cs[i]! == '+' then
      i := i + 1
    let mut ev : Nat := 0
    while i < cs.size && cs[i]!.isDigit do
      ev := ev * 10 + (cs[i]!.toNat - '0'.toNat)
      i := i + 1
    e := if eneg then -(Int.ofNat ev) else Int.ofNat ev
  if i != cs.size then return none
  let ex : Int := e - Int.ofNat d
  let v := if ex < 0 then Float.ofScientific m true ex.natAbs
    else Float.ofScientific m false ex.natAbs
  return some (if neg then -v else v)

def readConfigs (path : String) : IO (Array (Array Site)) := do
  let ls ← IO.FS.lines path
  let mut cfgs : Array (Array Site) := #[]
  let mut rows : Array Site := #[]
  let mut anyCfg := false
  for l in ls do
    let t := tokens l
    if t.size == 0 then continue
    if t[0]! == "CFG" then
      anyCfg := true
      let mut vals : Array Float := #[]
      for k in [1:t.size] do
        if (t[k]!.toList.head?) == some '#' then break
        match parseFloat t[k]! with
        | some v => vals := vals.push v
        | none => break
      let mut c : Array Site := #[]
      let mut k := 0
      while k + 3 < vals.size do
        c := c.push { x := vals[k]!, y := vals[k+1]!, z := vals[k+2]!, q := vals[k+3]! }
        k := k + 4
      cfgs := cfgs.push c
    else if t.size == 4 then
      match parseFloat t[0]!, parseFloat t[1]!, parseFloat t[2]!, parseFloat t[3]! with
      | some a, some b, some c, some d => rows := rows.push { x := a, y := b, z := c, q := d }
      | _, _, _, _ => pure ()
  if !anyCfg && rows.size > 0 then cfgs := cfgs.push rows
  return cfgs

structure J2 where
  f : Float
  gx : Float
  gy : Float
  hxx : Float
  hxy : Float
  hyy : Float
  W : Float
  gs : Float
  hs : Float
  dmin : Float
  imin : Nat

def jet2 (s : Array Site) (x y : Float) : J2 := Id.run do
  let mut f := 0.0
  let mut gx := 0.0
  let mut gy := 0.0
  let mut hxx := 0.0
  let mut hxy := 0.0
  let mut hyy := 0.0
  let mut W := 0.0
  let mut gs := 0.0
  let mut hs := 0.0
  let mut dmin := 1.0e300
  let mut imin := 0
  for i in [0:s.size] do
    let p := s[i]!
    let dx := x - p.x
    let dy := y - p.y
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let r3 := r * r2
    let r5 := r3 * r2
    f := f + p.q / r
    gx := gx - p.q * dx / r3
    gy := gy - p.q * dy / r3
    hxx := hxx + p.q * (3.0*dx*dx - r2) / r5
    hxy := hxy + p.q * 3.0 * dx * dy / r5
    hyy := hyy + p.q * (3.0*dy*dy - r2) / r5
    W := W + p.q / r3
    gs := gs + p.q.abs / r2
    hs := hs + p.q.abs / r3
    if r < dmin then
      dmin := r
      imin := i
  return { f, gx, gy, hxx, hxy, hyy, W, gs, hs, dmin, imin }

-- eigen of [[a,b],[b,c]]: (l1 >= l2, unit eigenvector of l1)
def eig2 (a b c : Float) : Float × Float × Float × Float := Id.run do
  let t := (a + c) / 2.0
  let d := Float.sqrt (((a - c)/2.0)^2 + b*b)
  let l1 := t + d
  let l2 := t - d
  let v1x := l1 - c
  let v1y := b
  let v2x := b
  let v2y := l1 - a
  let n1 := Float.sqrt (v1x*v1x + v1y*v1y)
  let n2 := Float.sqrt (v2x*v2x + v2y*v2y)
  if n1 >= n2 then
    if n1 == 0.0 then return (l1, l2, 1.0, 0.0)
    return (l1, l2, v1x/n1, v1y/n1)
  else
    return (l1, l2, v2x/n2, v2y/n2)

def newton2 (s : Array Site) (x0 y0 : Float) (iters : Nat := 300) :
    Option (Float × Float) := Id.run do
  let mut x := x0
  let mut y := y0
  let mut good := 0
  for _ in [0:iters] do
    let j := jet2 s x y
    let rel := Float.sqrt (j.gx*j.gx + j.gy*j.gy) / j.gs
    if rel < 2.0e-15 then
      good := good + 1
      if good >= 2 then return some (x, y)
    let det := j.hxx*j.hyy - j.hxy*j.hxy
    if det.abs < 1.0e-300 || det.isNaN then return none
    let dx := -(j.hyy*j.gx - j.hxy*j.gy) / det
    let dy := -(-j.hxy*j.gx + j.hxx*j.gy) / det
    let n := Float.sqrt (dx*dx + dy*dy)
    let cap := 0.3 * j.dmin
    let fac := if n > cap then cap / n else 1.0
    x := x + fac*dx
    y := y + fac*dy
    if x.isNaN || y.isNaN || x.abs > 1.0e6 || y.abs > 1.0e6 then return none
  let j := jet2 s x y
  if Float.sqrt (j.gx*j.gx + j.gy*j.gy) / j.gs < 1.0e-12 then return some (x, y) else return none

-- LCG
def lcg (st : UInt64) : UInt64 := st * 6364136223846793005 + 1442695040888963407
def unif (st : UInt64) : Float := (Float.ofNat ((st >>> 11).toNat)) / 9007199254740992.0

def census (s : Array Site) (dense : Nat) (seed : UInt64) : Array Crit := Id.run do
  let n := s.size
  let mut starts : Array (Float × Float) := #[]
  let mut diam := 0.0
  let mut cx := 0.0
  let mut cy := 0.0
  for p in s do
    cx := cx + p.x / Float.ofNat n
    cy := cy + p.y / Float.ofNat n
  for i in [0:n] do
    for j in [0:n] do
      let d := Float.sqrt ((s[i]!.x - s[j]!.x)^2 + (s[i]!.y - s[j]!.y)^2)
      if d > diam then diam := d
  let mut st := seed
  -- per-site log-radial starts
  let nr := 50 * dense
  let na := 14 * dense
  for i in [0:n] do
    let mut dj := 1.0e300
    for j in [0:n] do
      if j != i then
        let d := Float.sqrt ((s[i]!.x - s[j]!.x)^2 + (s[i]!.y - s[j]!.y)^2)
        if d < dj then dj := d
    for a in [0:nr] do
      let t := -24.0 + 25.5 * Float.ofNat a / Float.ofNat (nr - 1)
      let r := dj * Float.exp t
      for b in [0:na] do
        st := lcg st
        let th := 6.283185307179586 * (Float.ofNat b + unif st) / Float.ofNat na
        starts := starts.push (s[i]!.x + r * Float.cos th, s[i]!.y + r * Float.sin th)
  -- grid
  let ng := 45 * dense
  let half := 2.0 * diam
  for a in [0:ng] do
    for b in [0:ng] do
      starts := starts.push (cx - half + 2.0*half*(Float.ofNat a + 0.37)/Float.ofNat ng,
                             cy - half + 2.0*half*(Float.ofNat b + 0.61)/Float.ofNat ng)
  -- random near pairs (gaussian-ish around segment points)
  for i in [0:n] do
    for j in [i+1:n] do
      for _ in [0:40*dense] do
        st := lcg st
        let u := unif st
        st := lcg st
        let v := unif st - 0.5
        st := lcg st
        let w := unif st - 0.5
        let dx := s[j]!.x - s[i]!.x
        let dy := s[j]!.y - s[i]!.y
        starts := starts.push (s[i]!.x + u*dx - v*dy + w*0.1*dx, s[i]!.y + u*dy + v*dx + w*0.1*dy)
  let mut res : Array Crit := #[]
  for (x0, y0) in starts do
    match newton2 s x0 y0 with
    | none => pure ()
    | some (x, y) =>
      let j := jet2 s x y
      let mut dup := false
      for c in res do
        if Float.sqrt ((c.x - x)^2 + (c.y - y)^2) < 1.0e-7 * j.dmin then dup := true
      if !dup then
        let (l1, l2, ex, ey) := eig2 j.hxx j.hxy j.hyy
        let mn := if l1.abs < l2.abs then l1.abs else l2.abs
        let kind :=
          if mn < 1.0e-9 * j.hs then 4
          else if l1 < 0.0 then 0
          else if l2 > 0.0 then 3
          else if j.W < 0.0 then 1 else 2
        res := res.push
          { x, y, kind, W := j.W, hs := j.hs, l1, l2, ex, ey, f := j.f, dmin := j.dmin,
            rel := Float.sqrt (j.gx*j.gx + j.gy*j.gy)/j.gs }
  return res

-- 3-D gradient
def grad3 (s : Array Site) (x y z : Float) : Float × Float × Float × Float × Float := Id.run do
  let mut gx := 0.0
  let mut gy := 0.0
  let mut gz := 0.0
  let mut hs := 0.0
  let mut dmin := 1.0e300
  for p in s do
    let dx := x - p.x
    let dy := y - p.y
    let dz := z - p.z
    let r2 := dx*dx + dy*dy + dz*dz
    let r := Float.sqrt r2
    let r3 := r * r2
    gx := gx - p.q * dx / r3
    gy := gy - p.q * dy / r3
    gz := gz - p.q * dz / r3
    hs := hs + 2.0 * p.q.abs / r3
    if r < dmin then dmin := r
  return (gx, gy, gz, hs, dmin)

def unit3 (s : Array Site) (x y z : Float) : Float × Float × Float :=
  let (gx, gy, gz, _, _) := grad3 s x y z
  let n := Float.sqrt (gx*gx + gy*gy + gz*gz)
  (gx/n, gy/n, gz/n)

-- positive site k dominating: q_k/r^2 > 1e3 |rest|, and r < 0.2 d_k
def dominated (s : Array Site) (dk : Array Float) (x y z gx gy gz : Float) : Option Nat := Id.run do
  for k in [2:s.size] do
    let p := s[k]!
    if p.q > 0.0 then
      let dx := x - p.x
      let dy := y - p.y
      let dz := z - p.z
      let r2 := dx*dx + dy*dy + dz*dz
      let r := Float.sqrt r2
      if r < 0.2 * dk[k]! then
        let r3 := r * r2
        let ox := gx + p.q*dx/r3
        let oy := gy + p.q*dy/r3
        let oz := gz + p.q*dz/r3
        let rest := Float.sqrt (ox*ox + oy*oy + oz*oz)
        if p.q / r2 > 1.0e3 * rest || r < 1.0e-12 * dk[k]! then return some k
  return none

def siteDists (s : Array Site) : Array Float := Id.run do
  let mut out : Array Float := #[]
  for i in [0:s.size] do
    let mut dj := 1.0e300
    for j in [0:s.size] do
      if j != i then
        let d := Float.sqrt ((s[i]!.x - s[j]!.x)^2 + (s[i]!.y - s[j]!.y)^2 + (s[i]!.z - s[j]!.z)^2)
        if d < dj then dj := d
    out := out.push dj
  return out

-- ascending flow in R^3; returns (code, steps, zmax, min dmin along path / scale)
-- code: k >= 0 site; -1 escape; -2 stall; -3 steps exhausted
def flow3 (s : Array Site) (x0 y0 z0 : Float) (fac : Float) (maxSteps : Nat) :
    Int × Nat × Float := Id.run do
  let dk := siteDists s
  let mut x := x0
  let mut y := y0
  let mut z := z0
  let mut zmax := z0.abs
  for it in [0:maxSteps] do
    let (gx, gy, gz, hs, dmin) := grad3 s x y z
    let g := Float.sqrt (gx*gx + gy*gy + gz*gz)
    match dominated s dk x y z gx gy gz with
    | some k => return (Int.ofNat k, it, zmax)
    | none => pure ()
    if g < 1.0e-300 || g.isNaN then return (-2, it, zmax)
    if Float.sqrt (x*x + y*y + z*z) > 1.0e7 then return (-1, it, zmax)
    let h0 := fac * dmin
    let h1 := 0.3 * g / hs
    let h := if h1 < h0 then h1 else h0
    if h < 1.0e-14 * dmin then return (-2, it, zmax)
    let (ax, ay, az) := unit3 s x y z
    let (bx, by_, bz) := unit3 s (x + h/2.0*ax) (y + h/2.0*ay) (z + h/2.0*az)
    let (cx, cy, cz) := unit3 s (x + h/2.0*bx) (y + h/2.0*by_) (z + h/2.0*bz)
    let (ddx, ddy, ddz) := unit3 s (x + h*cx) (y + h*cy) (z + h*cz)
    x := x + h/6.0*(ax + 2.0*bx + 2.0*cx + ddx)
    y := y + h/6.0*(ay + 2.0*by_ + 2.0*cy + ddy)
    z := z + h/6.0*(az + 2.0*bz + 2.0*cz + ddz)
    if z.abs > zmax then zmax := z.abs
  return (-3, maxSteps, zmax)

-- planar ascending flow; returns code: site k (k < n), n + index of crit reached, or -1/-2/-3
def unit2 (s : Array Site) (x y : Float) : Float × Float :=
  let j := jet2 s x y
  let n := Float.sqrt (j.gx*j.gx + j.gy*j.gy)
  (j.gx/n, j.gy/n)

def flow2 (s : Array Site) (cr : Array Crit) (x0 y0 : Float) (fac : Float) (maxSteps : Nat)
    (minTrav : Float := 0.0) : Int × Nat := Id.run do
  let dk := siteDists s
  let mut x := x0
  let mut y := y0
  for it in [0:maxSteps] do
    let j := jet2 s x y
    let g := Float.sqrt (j.gx*j.gx + j.gy*j.gy)
    match dominated s dk x y 0.0 j.gx j.gy 0.0 with
    | some k => return (Int.ofNat k, it)
    | none => pure ()
    if g.isNaN then return (-2, it)
    -- near a critical point? (only after leaving the start by 30 start offsets)
    let trav := Float.sqrt ((x - x0)^2 + (y - y0)^2)
    if trav > minTrav && g / j.hs < 1.0e-9 * j.dmin then
      match newton2 s x y 60 with
      | some (xc, yc) =>
        let mut best := 0
        let mut bd := 1.0e300
        for i in [0:cr.size] do
          let d := Float.sqrt ((cr[i]!.x - xc)^2 + (cr[i]!.y - yc)^2)
          if d < bd then
            bd := d
            best := i
        if bd < 1.0e-6 * j.dmin then return (Int.ofNat (s.size + best), it)
        else return (-4, it)
      | none => return (-2, it)
    let h0 := fac * j.dmin
    let h1 := 0.3 * g / j.hs
    let h := if h1 < h0 then h1 else h0
    let (ax, ay) := unit2 s x y
    let (bx, by_) := unit2 s (x + h/2.0*ax) (y + h/2.0*ay)
    let (cx, cy) := unit2 s (x + h/2.0*bx) (y + h/2.0*by_)
    let (ddx, ddy) := unit2 s (x + h*cx) (y + h*cy)
    x := x + h/6.0*(ax + 2.0*bx + 2.0*cx + ddx)
    y := y + h/6.0*(ay + 2.0*by_ + 2.0*cy + ddy)
  return (-3, maxSteps)

-- Kuhn matching: left vertices with adjacency lists (right indices < nr)
partial def tryAug (adj : Array (Array Nat)) (u : Nat) (vis : Array Bool)
    (mt : Array (Option Nat)) :
    Bool × Array Bool × Array (Option Nat) := Id.run do
  let mut vis := vis
  let mut mt := mt
  for v in adj[u]! do
    if !vis[v]! then
      vis := vis.set! v true
      match mt[v]! with
      | none =>
        mt := mt.set! v (some u)
        return (true, vis, mt)
      | some w =>
        let (ok, vis2, mt2) := tryAug adj w vis mt
        vis := vis2
        mt := mt2
        if ok then
          mt := mt.set! v (some u)
          return (true, vis, mt)
  return (false, vis, mt)

def matchSize (adj : Array (Array Nat)) (nr : Nat) : Nat := Id.run do
  let mut mt : Array (Option Nat) := Array.replicate nr none
  let mut cnt := 0
  for u in [0:adj.size] do
    let (ok, _, mt2) := tryAug adj u (Array.replicate nr false) mt
    mt := mt2
    if ok then cnt := cnt + 1
  return cnt

partial def find (par : Array Nat) (i : Nat) : Nat :=
  if par[i]! == i then i else find par par[i]!

def kindName (k : Nat) : String :=
  match k with
  | 0 => "max" | 1 => "lightS" | 2 => "heavyS" | 3 => "min" | _ => "DEGEN"

def endName (n : Nat) (cr : Array Crit) (maxIdx : Array Nat) (c : Int) : String :=
  if c < 0 then "FAIL" ++ toString c
  else
    let k := c.toNat
    if k < n then "p" ++ toString k
    else
      let i := k - n
      match maxIdx.findIdx? (· == i) with
      | some j => "X" ++ toString j
      | none => "crit" ++ toString i ++ "(" ++ kindName cr[i]!.kind ++ ")"

def analyse (name : String) (s : Array Site) (dense : Nat) (doFlow3 : Bool) (doGraph : Bool) :
    IO Unit := do
  let n := s.size
  let m := n - 2
  let mut Q := 0.0
  for p in s do Q := Q + p.q
  let cr := census s dense 12345
  let cr2 := census s (dense + 1) 987654321
  let cnt (c : Array Crit) (k : Nat) : Nat := (c.filter (·.kind == k)).size
  let M := cnt cr 0
  let S := cnt cr 1
  let Sh := cnt cr 2
  let mu := cnt cr 3
  let dg := cnt cr 4
  let ph := S + Sh == M + mu + m + 1
  IO.println (s!"== {name} n={n} m={m} Q={fmtF Q} M={M} S={S} Sh={Sh} mu={mu} degen={dg} " ++
    s!"PH(S+Sh=M+mu+m+1)={ph} | rerun(dense+1,seed2): M={cnt cr2 0} S={cnt cr2 1} " ++
    s!"Sh={cnt cr2 2} mu={cnt cr2 3} degen={cnt cr2 4} total {cr.size}/{cr2.size}")
  let maxIdx : Array Nat := (List.range cr.size).toArray.filter (fun i => cr[i]!.kind == 0)
  -- largest positive charge
  let mut big := 2
  for k in [2:n] do
    if s[k]!.q > s[big]!.q then big := k
  let mut ends3 : Array Int := #[]
  let mut nearA : Array Nat := #[]
  let mut q2A : Array Nat := #[]
  let mut q3A : Array Nat := #[]
  for xi in [0:maxIdx.size] do
    let c := cr[maxIdx[xi]!]!
    let mut nearK := 2
    let mut q2K := 2
    let mut q3K := 2
    let mut bn := 1.0e300
    let mut b2 := -1.0
    let mut b3 := -1.0
    for k in [2:n] do
      let r := Float.sqrt ((c.x - s[k]!.x)^2 + (c.y - s[k]!.y)^2)
      if r < bn then
        bn := r
        nearK := k
      if s[k]!.q / (r*r) > b2 then
        b2 := s[k]!.q/(r*r)
        q2K := k
      if s[k]!.q / (r*r*r) > b3 then
        b3 := s[k]!.q/(r*r*r)
        q3K := k
    nearA := nearA.push nearK
    q2A := q2A.push q2K
    q3A := q3A.push q3K
    let mut e3s : Array String := #[]
    let mut e0 : Int := -9
    if doFlow3 then
      for (eps, fac) in [(1.0e-3, 0.02), (1.0e-5, 0.02), (1.0e-7, 0.02), (1.0e-5, 0.005)] do
        let (code, steps, zmax) := flow3 s c.x c.y (eps * c.dmin) fac 3000000
        if eps == 1.0e-5 && fac == 0.02 then e0 := code
        e3s := e3s.push (s!"eps{fmtE eps 1}/h{fac}->" ++
          s!"{if code >= 0 then "p" ++ toString code else "FAIL" ++ toString code}" ++
          s!"(steps {steps}, zmax {fmtF zmax})")
    ends3 := ends3.push e0
    IO.println (s!"  X{xi} ({fmtE c.x 10}, {fmtE c.y 10}) f={fmtF c.f} " ++
      s!"W/hs={fmtF (c.W/c.hs)} eig/hs=({fmtF (c.l1/c.hs)},{fmtF (c.l2/c.hs)}) " ++
      s!"dmin={fmtF c.dmin} rel|g|={fmtE c.rel 2} nearestPos=p{nearK} q/r2=p{q2K} " ++
      s!"q/r3=p{q3K} largest=p{big}")
    if doFlow3 then IO.println s!"     3d: {e3s}"
  let injOf (a : Array Nat) : Bool := Id.run do
    for i in [0:a.size] do
      for j in [i+1:a.size] do
        if a[i]! == a[j]! then return false
    return true
  let e3n : Array Nat := ends3.map (fun c => if c >= 0 then c.toNat else 1000)
  let nBig := (e3n.filter (· == big)).size
  IO.println (s!"  inj3d={injOf e3n} endsAtLargest={nBig}/{maxIdx.size} " ++
    s!"injNear={injOf nearA} injQ2={injOf q2A} injQ3={injOf q3A}")
  if doGraph then
    -- saddles
    let mut edges : Array (Int × Int × Nat) := #[]   -- ends and saddle crit idx
    let mut fails := 0
    for i in [0:cr.size] do
      let c := cr[i]!
      if c.kind == 1 || c.kind == 2 then
        -- scale: distance to nearest site or other critical point
        let mut sc := c.dmin
        for j in [0:cr.size] do
          if j != i then
            let d := Float.sqrt ((cr[j]!.x - c.x)^2 + (cr[j]!.y - c.y)^2)
            if d < sc then sc := d
        let del := 1.0e-4 * sc
        let (e1, _) := flow2 s cr (c.x + del*c.ex) (c.y + del*c.ey) 0.02 3000000 (30.0 * del)
        let (e2, _) := flow2 s cr (c.x - del*c.ex) (c.y - del*c.ey) 0.02 3000000 (30.0 * del)
        if e1 < 0 || e2 < 0 then fails := fails + 1
        edges := edges.push (e1, e2, i)
        IO.println (s!"   saddle c{i} {kindName c.kind} ({fmtE c.x 8}, {fmtE c.y 8}) " ++
          s!"rho={fmtF (c.l1 / (-c.l2))}: {endName n cr maxIdx e1} -- " ++
          s!"{endName n cr maxIdx e2}")
    -- map end code to max index (Option) or site index
    let asMax (e : Int) : Option Nat :=
      if e >= Int.ofNat n then maxIdx.findIdx? (· == (e.toNat - n)) else none
    let asSite (e : Int) : Option Nat :=
      if e >= 0 && e < Int.ofNat n then some e.toNat else none
    let M' := maxIdx.size
    -- direct adjacency
    let mut adjAll : Array (Array Nat) := Array.replicate M' #[]
    let mut adjLight : Array (Array Nat) := Array.replicate M' #[]
    let mut par : Array Nat := (List.range M').toArray
    let mut mm := 0
    let mut ss := 0
    for (e1, e2, si) in edges do
      let light := cr[si]!.kind == 1
      match asMax e1, asMax e2, asSite e1, asSite e2 with
      | some a, some b, _, _ =>
        mm := mm + 1
        let ra := find par a
        let rb := find par b
        if ra != rb then par := par.set! ra rb
      | some a, none, _, some k =>
        adjAll := adjAll.modify a (·.push (k - 2))
        if light then adjLight := adjLight.modify a (·.push (k - 2))
      | none, some b, some k, _ =>
        adjAll := adjAll.modify b (·.push (k - 2))
        if light then adjLight := adjLight.modify b (·.push (k - 2))
      | none, none, some _, some _ => ss := ss + 1
      | _, _, _, _ => pure ()
    -- cluster adjacency
    let mut cadj : Array (Array Nat) := Array.replicate M' #[]
    for a in [0:M'] do
      let ra := find par a
      for b in [0:M'] do
        if find par b == ra then
          for k in adjAll[b]! do
            if !(cadj[a]!.contains k) then cadj := cadj.modify a (·.push k)
    let mut clus : Array String := #[]
    for a in [0:M'] do
      if find par a == a then
        let mem := (List.range M').filter (fun b => find par b == a)
        let mut sites : Array Nat := #[]
        for b in mem do
          for k in adjAll[b]! do
            if !sites.contains k then sites := sites.push k
        clus := clus.push s!"[{mem.length}:{sites.size}]"
    for a in [0:M'] do
      IO.println s!"   X{a}: siteNbrs={adjAll[a]!.map (· + 2)} light={adjLight[a]!.map (· + 2)}"
    let ma := matchSize adjAll m
    let ml := matchSize adjLight m
    let mc := matchSize cadj m
    let nE := edges.size
    let V := M' + m
    IO.println (s!"  GRAPH matchAll={ma}/{M'} matchLight={ml}/{M'} matchCluster={mc}/{M'} " ++
      s!"clusters={clus} maxmax={mm} sitesite={ss} edges={nE} V={V} " ++
      s!"E-V={Int.ofNat nE - Int.ofNat V} (expect mu+1={mu+1}) flowFails={fails}")


end Max.Hypotheses.PolyMax.Scratch.Maxima.Lobes.CensusCheck

open Max.Hypotheses.PolyMax.Scratch.Maxima.Lobes.CensusCheck in
def main (args : List String) : IO Unit := do
  let dense := (args.head!).toNat!
  let flags := args[1]!
  let doF3 := flags.contains '3'
  let doG := flags.contains 'g'
  for path in args.drop 2 do
    let cfgs ← readConfigs path
    let mut idx := 0
    for c in cfgs do
      analyse s!"{path}#{idx}" c dense doF3 doG
      idx := idx + 1
