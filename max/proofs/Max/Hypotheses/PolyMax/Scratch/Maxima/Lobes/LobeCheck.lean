/-! # Independent charge map, lobes of K, multiplicity and rays (Lean `Float`, evidence only)

The verifier's check of the scout (`ChargeMap.lean`), written from scratch in the fifteenth
session (`max.dnofoxjV`, its `K.lean` = `CenLib.lean` + `KPart2.lean`, the build `kmap2`); see
`README.md` in this directory and `reports/ScoutCheck.txt`. The census library here is the one
of `CensusCheck.lean` before its separatrix fix; the charge-map modes do not use the planar
separatrices.

At a point x: F(x) = (α, β) by Cramer from α v_a + β v_b = Σ q_k v_k, the planar Hessian H for
charges F(x), K = {top eigenvalue of H < 0}, z = (H11 - H22) + 2i H12. On an N × N grid:
4-connected labelling, Euler characteristic of each component (1 = disc), marching-squares loops
refined by 40 bisections; per loop the kernel turning (1/2) Σ arg(z_{i+1}/z_i), tangent turning,
cusps, the winding of the image loop F(fold) about a value, the image box in log F, umbilic
cells.

Arguments (FILE: the first configuration, `CFG` line or rows `x y z q`):
- `max FILE N`: the lobe of each maximum (window centred on it, N even, doubled until the
  component closes).
- `win FILE CX CY W N [MINNODES]`: all components in a window.
- `mult FILE N NCEN`: lobes from 2 global windows, 6 windows (0.7 .. 0.008 d_k) around every site
  and 7 doubling windows around every maximum; dedup by image box; pairwise image overlaps; the
  largest sum of |winding| over sampled interior values; a direct planar census at NCEN of the
  values attaining it and at one interior value of every lobe; ray arcs per lobe.

Claims backed (verifier): its checks of C5 (numerics), C6, C7, C8, C9 and its new observation
(total turning = (2m - 1)π in 8 beds).
Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/x.c <this file>` and
`$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin/leanc -O2 $TMPDIR/x.c -o $TMPDIR/x`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Lobes.LobeCheck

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

def flow2 (s : Array Site) (cr : Array Crit) (x0 y0 : Float) (fac : Float) (maxSteps : Nat) :
    Int × Nat := Id.run do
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
    -- near a critical point?
    if g / j.hs < 1.0e-9 * j.dmin then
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
        let (e1, _) := flow2 s cr (c.x + del*c.ex) (c.y + del*c.ey) 0.02 3000000
        let (e2, _) := flow2 s cr (c.x - del*c.ex) (c.y - del*c.ey) 0.02 3000000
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


-- ===================== charge map F, region K, fold loops ======================
structure KP where
  ok : Bool
  al : Float
  be : Float
  t1 : Float
  t2 : Float
  zr : Float
  zi : Float
  sn : Float
deriving Inhabited

def kpt (s : Array Site) (x y : Float) : KP := Id.run do
  let a := s[0]!
  let b := s[1]!
  let dax := x - a.x
  let day := y - a.y
  let ra2 := dax*dax + day*day
  let ra := Float.sqrt ra2
  let ra3 := ra*ra2
  let dbx := x - b.x
  let dby := y - b.y
  let rb2 := dbx*dbx + dby*dby
  let rb := Float.sqrt rb2
  let rb3 := rb*rb2
  let vax := dax/ra3
  let vay := day/ra3
  let vbx := dbx/rb3
  let vby := dby/rb3
  let mut tx := 0.0
  let mut ty := 0.0
  let mut hxx := 0.0
  let mut hxy := 0.0
  let mut hyy := 0.0
  let mut hs := 0.0
  for k in [2:s.size] do
    let p := s[k]!
    let dx := x - p.x
    let dy := y - p.y
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let r3 := r*r2
    let r5 := r3*r2
    tx := tx + p.q*dx/r3
    ty := ty + p.q*dy/r3
    hxx := hxx + p.q*(3.0*dx*dx - r2)/r5
    hxy := hxy + p.q*3.0*dx*dy/r5
    hyy := hyy + p.q*(3.0*dy*dy - r2)/r5
    hs := hs + p.q.abs/r3
  let det := vax*vby - vay*vbx
  let sn := det.abs / (Float.sqrt (vax*vax+vay*vay) * Float.sqrt (vbx*vbx+vby*vby))
  if sn < 1.0e-9 || det.isNaN then
    return { ok := false, al := 0.0, be := 0.0, t1 := 0.0, t2 := 0.0, zr := 0.0, zi := 0.0, sn }
  let al := (tx*vby - ty*vbx)/det
  let be := (vax*ty - tx*vay)/det
  let ra5 := ra3*ra2
  let rb5 := rb3*rb2
  hxx := hxx - al*(3.0*dax*dax - ra2)/ra5 - be*(3.0*dbx*dbx - rb2)/rb5
  hxy := hxy - al*3.0*dax*day/ra5 - be*3.0*dbx*dby/rb5
  hyy := hyy - al*(3.0*day*day - ra2)/ra5 - be*(3.0*dby*dby - rb2)/rb5
  hs := hs + al.abs/ra3 + be.abs/rb3
  let (l1, l2, _, _) := eig2 hxx hxy hyy
  return { ok := true, al, be, t1 := l1/hs, t2 := l2/hs, zr := (hxx - hyy)/hs,
           zi := 2.0*hxy/hs, sn }

def isIn (p : KP) : Bool := p.ok && p.t1 < 0.0

def angDiff (ax ay bx by_ : Float) : Float :=
  -- arg(b / a)
  Float.atan2 (ax*by_ - ay*bx) (ax*bx + ay*by_)

structure Loop where
  comp : Int
  closed : Bool
  pts : Array (Float × Float)
deriving Inhabited

structure Grid where
  n : Nat
  x0 : Float
  y0 : Float
  h : Float
  v : Array KP
  lab : Array Int
  ncomp : Nat

def gx (g : Grid) (i : Nat) : Float := g.x0 + g.h * Float.ofNat i
def gy (g : Grid) (j : Nat) : Float := g.y0 + g.h * Float.ofNat j

def mkGrid (s : Array Site) (cx cy w : Float) (n : Nat) : Grid := Id.run do
  let h := 2.0*w/Float.ofNat (n-1)
  let x0 := cx - w
  let y0 := cy - w
  let mut v : Array KP := Array.mkEmpty (n*n)
  for i in [0:n] do
    for j in [0:n] do
      v := v.push (kpt s (x0 + h*Float.ofNat i) (y0 + h*Float.ofNat j))
  -- label (4-connectivity)
  let mut lab : Array Int := Array.replicate (n*n) (-1)
  let mut nc := 0
  for st in [0:n*n] do
    if isIn v[st]! && lab[st]! < 0 then
      let mut stack : Array Nat := #[st]
      lab := lab.set! st (Int.ofNat nc)
      while stack.size > 0 do
        let c := stack.back!
        stack := stack.pop
        let i := c / n
        let j := c % n
        let nbs : List (Nat × Nat) :=
          (if i > 0 then [(i-1, j)] else []) ++ (if i + 1 < n then [(i+1, j)] else []) ++
          (if j > 0 then [(i, j-1)] else []) ++ (if j + 1 < n then [(i, j+1)] else [])
        for (a, b) in nbs do
          let d := a*n + b
          if isIn v[d]! && lab[d]! < 0 then
            lab := lab.set! d (Int.ofNat nc)
            stack := stack.push d
      nc := nc + 1
  return { n, x0, y0, h, v, lab, ncomp := nc }

-- bisection for t1 = 0 on a segment between an inside point and an outside point
def refine (s : Array Site) (xi yi xo yo : Float) : Float × Float := Id.run do
  let mut ax := xi
  let mut ay := yi
  let mut bx := xo
  let mut by_ := yo
  for _ in [0:40] do
    let mx := (ax + bx)/2.0
    let my := (ay + by_)/2.0
    if isIn (kpt s mx my) then
      ax := mx
      ay := my
    else
      bx := mx
      by_ := my
  return ((ax+bx)/2.0, (ay+by_)/2.0)

-- marching squares loops
def loops (s : Array Site) (g : Grid) : Array Loop := Id.run do
  let n := g.n
  let inn (i j : Nat) : Bool := isIn g.v[i*n + j]!
  let hId (i j : Nat) : Nat := 2*(i*n + j)
  let vId (i j : Nat) : Nat := 2*(i*n + j) + 1
  let mut nb : Array (Array Nat) := Array.replicate (2*n*n) #[]
  for i in [0:n-1] do
    for j in [0:n-1] do
      let c00 := inn i j
      let c10 := inn (i+1) j
      let c11 := inn (i+1) (j+1)
      let c01 := inn i (j+1)
      let eB := hId i j
      let eR := vId (i+1) j
      let eT := hId i (j+1)
      let eL := vId i j
      let mut cr : Array Nat := #[]
      if c00 != c10 then cr := cr.push eB
      if c10 != c11 then cr := cr.push eR
      if c11 != c01 then cr := cr.push eT
      if c01 != c00 then cr := cr.push eL
      if cr.size == 2 then
        nb := nb.modify cr[0]! (·.push cr[1]!)
        nb := nb.modify cr[1]! (·.push cr[0]!)
      else if cr.size == 4 then
        let cen := isIn (kpt s (gx g i + g.h/2.0) (gy g j + g.h/2.0))
        let pairs := if cen == c00 then [(eB, eR), (eT, eL)] else [(eL, eB), (eR, eT)]
        for (p, q) in pairs do
          nb := nb.modify p (·.push q)
          nb := nb.modify q (·.push p)
  -- edge endpoints
  let ends (e : Nat) : (Nat × Nat) × (Nat × Nat) :=
    let c := e / 2
    let i := c / n
    let j := c % n
    if e % 2 == 0 then ((i, j), (i+1, j)) else ((i, j), (i, j+1))
  let mut vis : Array Bool := Array.replicate (2*n*n) false
  let mut out : Array Loop := #[]
  for e0 in [0:2*n*n] do
    if nb[e0]!.size > 0 && !vis[e0]! then
      -- walk; if open, first go to one end
      let mut start := e0
      -- find an end if open curve
      let mut prev := e0
      let mut cur := e0
      let mut open_ := false
      if nb[e0]!.size == 1 then open_ := true
      else
        -- walk backwards to find an end
        let mut p := e0
        let mut c := nb[e0]![0]!
        let mut steps := 0
        while c != e0 && steps < 4*n*n do
          if nb[c]!.size < 2 then
            open_ := true
            break
          let nx := if nb[c]![0]! == p then nb[c]![1]! else nb[c]![0]!
          p := c
          c := nx
          steps := steps + 1
        if open_ then start := c
      let _ := prev
      -- forward walk from start
      let mut seq : Array Nat := #[start]
      vis := vis.set! start true
      prev := start
      cur := if nb[start]!.size > 0 then nb[start]![0]! else start
      let mut guard := 0
      while cur != start && guard < 4*n*n do
        seq := seq.push cur
        vis := vis.set! cur true
        if nb[cur]!.size < 2 then break
        let nx := if nb[cur]![0]! == prev then nb[cur]![1]! else nb[cur]![0]!
        prev := cur
        cur := nx
        guard := guard + 1
      -- points
      let mut pts : Array (Float × Float) := #[]
      let mut comp : Int := -1
      for e in seq do
        let ((i1, j1), (i2, j2)) := ends e
        let in1 := inn i1 j1
        let (ii, ji, io, jo) := if in1 then (i1, j1, i2, j2) else (i2, j2, i1, j1)
        if comp < 0 then comp := g.lab[ii*n + ji]!
        pts := pts.push (refine s (gx g ii) (gy g ji) (gx g io) (gy g jo))
      out := out.push { comp, closed := !open_, pts }
  return out

structure LoopStat where
  npts : Nat
  kturn : Float
  tturn : Float
  cusps : Nat
  minAl : Float
  minBe : Float
  lamin : Float
  lamax : Float
  lbmin : Float
  lbmax : Float
  minSn : Float
deriving Inhabited

def loopStat (s : Array Site) (lp : Loop) : LoopStat × Array (Float × Float) := Id.run do
  let p := lp.pts
  let m := p.size
  let mut kp : Array KP := #[]
  for (x, y) in p do kp := kp.push (kpt s x y)
  let mut kturn := 0.0
  let mut tturn := 0.0
  let mut cusps := 0
  let mut minAl := 1.0e300
  let mut minBe := 1.0e300
  let mut lamin := 1.0e300
  let mut lamax := -1.0e300
  let mut lbmin := 1.0e300
  let mut lbmax := -1.0e300
  let mut minSn := 1.0e300
  let mut img : Array (Float × Float) := #[]
  let tan (i : Nat) : Float × Float :=
    let (xa, ya) := p[(i + m - 1) % m]!
    let (xb, yb) := p[(i + 1) % m]!
    (xb - xa, yb - ya)
  let wOf (i : Nat) : Float × Float :=
    let (tx, ty) := tan i
    let t2r := tx*tx - ty*ty
    let t2i := 2.0*tx*ty
    let z := kp[i]!
    -- z * conj(t^2)
    let wr := z.zr*t2r + z.zi*t2i
    let wi := z.zi*t2r - z.zr*t2i
    (wr, wi)
  for i in [0:m] do
    let a := kp[i]!
    let b := kp[(i+1) % m]!
    if lp.closed || i + 1 < m then
      kturn := kturn + angDiff a.zr a.zi b.zr b.zi / 2.0
      let (t1x, t1y) := tan i
      let (t2x, t2y) := tan ((i+1) % m)
      tturn := tturn + angDiff t1x t1y t2x t2y
      let (w1r, w1i) := wOf i
      let (w2r, w2i) := wOf ((i+1) % m)
      if (w1i < 0.0) != (w2i < 0.0) && (w1r + w2r) > 0.0 then cusps := cusps + 1
    if a.al < minAl then minAl := a.al
    if a.be < minBe then minBe := a.be
    if a.al > 0.0 then
      let la := Float.log a.al
      if la < lamin then lamin := la
      if la > lamax then lamax := la
    if a.be > 0.0 then
      let lb := Float.log a.be
      if lb < lbmin then lbmin := lb
      if lb > lbmax then lbmax := lb
    if a.sn < minSn then minSn := a.sn
    img := img.push (a.al, a.be)
  return ({ npts := m, kturn := kturn / 3.141592653589793,
            tturn := tturn / 6.283185307179586, cusps,
            minAl, minBe, lamin, lamax, lbmin, lbmax, minSn }, img)

def winding (img : Array (Float × Float)) (tx ty : Float) : Float := Id.run do
  let m := img.size
  let mut w := 0.0
  for i in [0:m] do
    let (ax, ay) := img[i]!
    let (bx, by_) := img[(i+1) % m]!
    w := w + angDiff (ax - tx) (ay - ty) (bx - tx) (by_ - ty)
  return w / 6.283185307179586

structure CompStat where
  nodes : Nat
  border : Bool
  euler : Int
  minAl : Float
  minBe : Float
  posNodes : Nat
  minSn : Float
  umb : Int
  umbCells : Nat
  cx : Float
  cy : Float
deriving Inhabited

def compStats (g : Grid) : Array CompStat := Id.run do
  let n := g.n
  let mut st : Array CompStat := Array.replicate g.ncomp
    { nodes := 0, border := false, euler := 0, minAl := 1.0e300, minBe := 1.0e300, posNodes := 0,
      minSn := 1.0e300, umb := 0, umbCells := 0, cx := 0.0, cy := 0.0 }
  for i in [0:n] do
    for j in [0:n] do
      let l := g.lab[i*n+j]!
      if l >= 0 then
        let c := l.toNat
        let v := g.v[i*n+j]!
        let bd := i == 0 || j == 0 || i + 1 == n || j + 1 == n
        let mut e : Int := 1
        if i + 1 < n && g.lab[(i+1)*n+j]! == l then e := e - 1
        if j + 1 < n && g.lab[i*n+j+1]! == l then e := e - 1
        let mut uw : Int := 0
        let mut uc := 0
        if i + 1 < n && j + 1 < n && g.lab[(i+1)*n+j]! == l && g.lab[(i+1)*n+j+1]! == l &&
            g.lab[i*n+j+1]! == l then
          e := e + 1
          let z0 := v
          let z1 := g.v[(i+1)*n+j]!
          let z2 := g.v[(i+1)*n+j+1]!
          let z3 := g.v[i*n+j+1]!
          let w := angDiff z0.zr z0.zi z1.zr z1.zi + angDiff z1.zr z1.zi z2.zr z2.zi +
                   angDiff z2.zr z2.zi z3.zr z3.zi + angDiff z3.zr z3.zi z0.zr z0.zi
          let wi := (Float.round (w / 6.283185307179586)).toInt64.toInt
          if wi != 0 then
            uw := wi
            uc := 1
        st := st.modify c (fun s0 =>
          { s0 with nodes := s0.nodes + 1, border := s0.border || bd, euler := s0.euler + e,
                    minAl := if v.al < s0.minAl then v.al else s0.minAl,
                    minBe := if v.be < s0.minBe then v.be else s0.minBe,
                    posNodes := s0.posNodes + (if v.al > 0.0 && v.be > 0.0 then 1 else 0),
                    minSn := if v.sn < s0.minSn then v.sn else s0.minSn,
                    umb := s0.umb + uw, umbCells := s0.umbCells + uc,
                    cx := s0.cx + gx g i, cy := s0.cy + gy g j })
  return st

-- report all components in a window (with >= minNodes nodes and some node in the open
-- quadrant)
def reportWindow (s : Array Site) (tag : String) (cx cy w : Float) (n : Nat) (tA tB : Float)
    (minNodes : Nat)
    (nSamp : Nat) : IO (Array (CompStat × LoopStat × Array (Float × Float))) := do
  let g := mkGrid s cx cy w n
  let cs := compStats g
  let ls := loops s g
  let mut out := #[]
  IO.println (s!"  [{tag}] window c=({fmtF cx},{fmtF cy}) w={fmtF w} N={n} h={fmtE g.h 3} " ++
    s!"comps={g.ncomp} loops={ls.size}")
  for ci in [0:g.ncomp] do
    let c := cs[ci]!
    if c.nodes >= minNodes && c.posNodes > 0 then
      let myLoops := ls.filter (fun l => l.comp == Int.ofNat ci)
      let mut lstr : Array String := #[]
      for l in myLoops do
        let (st, img) := loopStat s l
        let wT := winding img tA tB
        -- sheets: sample inside nodes, max |winding|
        let mut maxW := 0.0
        let mut cnt := 0
        let stepN := if c.nodes > nSamp then c.nodes / nSamp else 1
        let mut k := 0
        for idx in [0:g.n*g.n] do
          if g.lab[idx]! == Int.ofNat ci then
            if k % stepN == 0 && cnt < nSamp then
              let v := g.v[idx]!
              let wv := (winding img v.al v.be).abs
              if wv > maxW then maxW := wv
              cnt := cnt + 1
            k := k + 1
        lstr := lstr.push (s!"loop(closed={l.closed} pts={st.npts} kturn/pi={fmtE st.kturn 4} " ++
          s!"tturn/2pi={fmtE st.tturn 3} cusps={st.cusps} " ++
          s!"minF=({fmtE st.minAl 3},{fmtE st.minBe 3}) " ++
          s!"logA[{fmtE st.lamin 5},{fmtE st.lamax 5}] " ++
          s!"logB[{fmtE st.lbmin 5},{fmtE st.lbmax 5}] " ++
          s!"wind@target={fmtE wT 3} maxSheets~{fmtE maxW 3} minSin={fmtE st.minSn 2})")
        out := out.push (c, st, img)
      IO.println (s!"   comp{ci}: nodes={c.nodes} " ++
        s!"centroid=({fmtF (c.cx / Float.ofNat c.nodes)},{fmtF (c.cy / Float.ofNat c.nodes)}) " ++
        s!"border={c.border} euler={c.euler} minNodeF=({fmtE c.minAl 3},{fmtE c.minBe 3}) " ++
        s!"posNodes={c.posNodes} minSin={fmtE c.minSn 2} umbDeg={c.umb} " ++
        s!"umbCells={c.umbCells} nloops={myLoops.size}")
      for x in lstr do IO.println s!"      {x}"
  return out


structure Lobe where
  cx : Float
  cy : Float
  nodes : Nat
  h : Float
  st : LoopStat
  img : Array (Float × Float)
  samp : Array (Float × Float)
  turn : Float
  cusps : Nat
  umb : Int
  euler : Int
  wT : Float
deriving Inhabited

def collectWin (s : Array Site) (cx cy w : Float) (n : Nat) (tA tB : Float) :
    Array Lobe := Id.run do
  let g := mkGrid s cx cy w n
  let cs := compStats g
  let ls := loops s g
  let mut out : Array Lobe := #[]
  for ci in [0:g.ncomp] do
    let c := cs[ci]!
    if c.nodes >= 6 && c.posNodes > 0 && !c.border then
      let myLoops := ls.filter (fun l => l.comp == Int.ofNat ci)
      if myLoops.size == 1 then
        let (st, img) := loopStat s myLoops[0]!
        let mut samp : Array (Float × Float) := #[]
        let stepN := if c.nodes > 200 then c.nodes / 200 else 1
        let mut k := 0
        for idx in [0:n*n] do
          if g.lab[idx]! == Int.ofNat ci then
            if k % stepN == 0 then samp := samp.push (g.v[idx]!.al, g.v[idx]!.be)
            k := k + 1
        out := out.push
          { cx := c.cx / Float.ofNat c.nodes, cy := c.cy / Float.ofNat c.nodes, nodes := c.nodes,
            h := g.h, st, img, samp, turn := st.kturn, cusps := st.cusps, umb := c.umb,
            euler := c.euler, wT := winding img tA tB }
  return out

def sameLobe (a b : Lobe) : Bool :=
  let wa := (a.st.lamax - a.st.lamin) + (a.st.lbmax - a.st.lbmin)
  let wb := (b.st.lamax - b.st.lamin) + (b.st.lbmax - b.st.lbmin)
  let d := (a.st.lamin - b.st.lamin).abs + (a.st.lamax - b.st.lamax).abs +
    (a.st.lbmin - b.st.lbmin).abs + (a.st.lbmax - b.st.lbmax).abs
  let dc := Float.sqrt ((a.cx - b.cx)^2 + (a.cy - b.cy)^2)
  let hh := if a.h > b.h then a.h else b.h
  d < 0.1 * (if wa > wb then wa else wb) && dc < 20.0 * hh

def countM (s : Array Site) (al be : Float) : Nat × Nat × Nat := Id.run do
  let s2 := (s.set! 0 { s[0]! with q := -al }).set! 1 { s[1]! with q := -be }
  let cr := census s2 1 777
  let M := (cr.filter (·.kind == 0)).size
  let dg := (cr.filter (·.kind == 4)).size
  let S := (cr.filter (fun c => c.kind == 1 || c.kind == 2)).size
  return (M, S, dg)

def multMode (path : String) (s : Array Site) (n : Nat) (nCen : Nat) : IO Unit := do
  let tA := -s[0]!.q
  let tB := -s[1]!.q
  let m := s.size - 2
  let cr := census s 1 4242
  let mx := cr.filter (·.kind == 0)
  let dk := siteDists s
  let mut wins : Array (Float × Float × Float) := #[]
  -- global
  let mut cx := 0.0
  let mut cy := 0.0
  let mut diam := 0.0
  for p in s do
    cx := cx + p.x / Float.ofNat s.size
    cy := cy + p.y / Float.ofNat s.size
  for p in s do
    for q in s do
      let d := Float.sqrt ((p.x-q.x)^2 + (p.y-q.y)^2)
      if d > diam then diam := d
  wins := wins.push (cx, cy, 1.5*diam)
  wins := wins.push (cx, cy, 0.8*diam)
  for k in [0:s.size] do
    for f in [0.7, 0.3, 0.12, 0.05, 0.02, 0.008] do
      wins := wins.push (s[k]!.x, s[k]!.y, f * dk[k]!)
  for c in mx do
    let mut w := 0.25 * c.dmin
    for _ in [0:7] do
      wins := wins.push (c.x, c.y, w)
      w := 2.0 * w
  let mut lobes : Array Lobe := #[]
  for (x, y, w) in wins do
    for l in collectWin s x y w n tA tB do
      match lobes.findIdx? (fun o => sameLobe o l) with
      | some i => if l.nodes > lobes[i]!.nodes then lobes := lobes.set! i l
      | none => lobes := lobes.push l
  IO.println s!"== MULT {path} m={m} M={mx.size} windows={wins.size} lobes={lobes.size}"
  let mut tot := 0.0
  for i in [0:lobes.size] do
    let l := lobes[i]!
    tot := tot + l.turn.abs
    IO.println (s!"  L{i} centroid=({fmtF l.cx},{fmtF l.cy}) nodes={l.nodes} h={fmtE l.h 3} " ++
      s!"euler={l.euler} kturn/pi={fmtE l.turn 4} cusps={l.cusps} umbDeg={l.umb} " ++
      s!"wind@target={fmtE l.wT 3} logA[{fmtE l.st.lamin 5},{fmtE l.st.lamax 5}] " ++
      s!"logB[{fmtE l.st.lbmin 5},{fmtE l.st.lbmax 5}] " ++
      s!"minF=({fmtE l.st.minAl 3},{fmtE l.st.minBe 3})")
  IO.println s!"  total |turning|/pi = {fmtE tot 4}"
  for i in [0:lobes.size] do
    let l := lobes[i]!
    let (a, b) := l.samp[l.samp.size / 2]!
    let mut tw := 0.0
    for o in lobes do tw := tw + (winding o.img a b).abs
    let (M, _, dg) := countM s a b
    IO.println (s!"   lobe-check L{i}: value F(interior node)=({fmtE a 6},{fmtE b 6}) " ++
      s!"windings {fmtE tw 3} census M={M} degen={dg}")
  -- pairwise image overlap: does lobe j's boundary image wind about some interior sample of lobe i?
  for i in [0:lobes.size] do
    let mut ov : Array Nat := #[]
    for j in [0:lobes.size] do
      if j != i then
        let mut hit := false
        for (a, b) in lobes[i]!.samp do
          if !hit && (winding lobes[j]!.img a b).abs > 0.5 then hit := true
        if hit then ov := ov.push j
    IO.println s!"  overlaps of L{i}: {ov}"
  -- rays: level sets of g = log alpha - log beta in each lobe; arcs = crossings / 2
  let mut gs : Array Float := #[]
  let mut gl : Array (Array Float) := #[]
  for l in lobes do
    let mut a : Array Float := #[]
    for (al, be) in l.img do
      let g := if al > 0.0 && be > 0.0 then Float.log al - Float.log be else 0.0/0.0
      a := a.push g
      gs := gs.push g
    gl := gl.push a
  let arcsAt (c : Float) : Nat := Id.run do
    let mut tot := 0
    for a in gl do
      let mut cr := 0
      for i in [0:a.size] do
        let u := a[i]! - c
        let v := a[(i+1) % a.size]! - c
        if (u < 0.0) != (v < 0.0) then cr := cr + 1
      tot := tot + cr / 2
    return tot
  let gsS := gs.qsort (· < ·)
  let mut bestArcs := 0
  let mut bestC := 0.0
  for i in [0:gsS.size - 1] do
    let c := (gsS[i]! + gsS[i+1]!) / 2.0
    let ac := arcsAt c
    if ac > bestArcs then
      bestArcs := ac
      bestC := c
  IO.println (s!"  RAYS: arcs on actual ray (c={fmtE (Float.log tA - Float.log tB) 6}) = " ++
    s!"{arcsAt (Float.log tA - Float.log tB)}; max over rays = {bestArcs} at c={fmtE bestC 6}")
  -- multiplicity over all sampled values
  let mut best : Array (Float × Float × Float) := #[]
  let mut maxMult := 0.0
  for l in lobes do
    for (a, b) in l.samp do
      let mut tw := 0.0
      for o in lobes do tw := tw + (winding o.img a b).abs
      if tw > maxMult + 0.5 then
        maxMult := tw
        best := #[(a, b, tw)]
      else if (tw - maxMult).abs < 0.5 then
        best := best.push (a, b, tw)
  IO.println (s!"  max multiplicity over sampled values = {fmtE maxMult 3} " ++
    s!"({best.size} samples attain it); " ++
    s!"at target = {fmtE (lobes.foldl (fun acc o => acc + o.wT.abs) 0.0) 3}")
  -- direct census at some of the best values
  let stp := if best.size > nCen then best.size / nCen else 1
  let mut k := 0
  for (a, b, tw) in best do
    if k % stp == 0 then
      let (M, S, dg) := countM s a b
      IO.println (s!"   census at alpha={fmtE a 8} beta={fmtE b 8}: windings say {fmtE tw 3}, " ++
        s!"census M={M} saddles={S} degen={dg}")
    k := k + 1


end Max.Hypotheses.PolyMax.Scratch.Maxima.Lobes.LobeCheck

open Max.Hypotheses.PolyMax.Scratch.Maxima.Lobes.LobeCheck in
def main (args : List String) : IO Unit := do
  let mode := args[0]!
  let path := args[1]!
  let cfgs ← readConfigs path
  let s := cfgs[0]!
  let tA := -s[0]!.q
  let tB := -s[1]!.q
  if mode == "win" then
    let cx := (parseFloat args[2]!).get!
    let cy := (parseFloat args[3]!).get!
    let w := (parseFloat args[4]!).get!
    let n := args[5]!.toNat!
    let mn := if args.length > 6 then args[6]!.toNat! else 4
    let _ ← reportWindow s "win" cx cy w n tA tB mn 300
  else if mode == "mult" then
    multMode path s (args[2]!.toNat!) (args[3]!.toNat!)
  else if mode == "max" then
    -- lobe of every maximum: window doubling until the component containing the maximum closes
    let n := args[2]!.toNat!
    let cr := census s 1 4242
    let mx := cr.filter (·.kind == 0)
    IO.println s!"== {path} maxima {mx.size}"
    for c in mx do
      let mut w := 0.25 * c.dmin
      let mut done := false
      let mut it := 0
      while !done && it < 8 do
        let g := mkGrid s c.x c.y w n
        -- component containing the maximum: nodes of the central cell (n even)
        let i0 := n/2 - 1
        let mut lab : Int := -1
        for (a, b) in [(i0, i0), (i0+1, i0), (i0, i0+1), (i0+1, i0+1)] do
          if g.lab[a*n+b]! >= 0 && lab < 0 then lab := g.lab[a*n+b]!
        let cs := compStats g
        if lab >= 0 && !(cs[lab.toNat]!.border) then
          done := true
          IO.println s!" max ({fmtE c.x 9},{fmtE c.y 9}) dmin={fmtF c.dmin}: closed at w={fmtF w}"
          let cst := cs[lab.toNat]!
          let ls := (loops s g).filter (fun l => l.comp == lab)
          IO.println (s!"   comp: nodes={cst.nodes} euler={cst.euler} " ++
            s!"minNodeF=({fmtE cst.minAl 3},{fmtE cst.minBe 3}) posNodes={cst.posNodes} " ++
            s!"minSin={fmtE cst.minSn 2} umbDeg={cst.umb} umbCells={cst.umbCells} " ++
            s!"nloops={ls.size}")
          for l in ls do
            let (st, img) := loopStat s l
            let wT := winding img tA tB
            let mut maxW := 0.0
            let mut cnt := 0
            let stepN := if cst.nodes > 400 then cst.nodes / 400 else 1
            let mut k := 0
            for idx in [0:n*n] do
              if g.lab[idx]! == lab then
                if k % stepN == 0 then
                  let v := g.v[idx]!
                  let wv := (winding img v.al v.be).abs
                  if wv > maxW then maxW := wv
                  cnt := cnt + 1
                k := k + 1
            IO.println (s!"   loop(closed={l.closed} pts={st.npts} kturn/pi={fmtE st.kturn 4} " ++
              s!"tturn/2pi={fmtE st.tturn 3} cusps={st.cusps} " ++
              s!"minF=({fmtE st.minAl 3},{fmtE st.minBe 3}) " ++
              s!"logA[{fmtE st.lamin 5},{fmtE st.lamax 5}] " ++
              s!"logB[{fmtE st.lbmin 5},{fmtE st.lbmax 5}] " ++
              s!"wind@target={fmtE wT 3} maxSheets~{fmtE maxW 3} minSin={fmtE st.minSn 2})")
        else
          w := 2.0 * w
          it := it + 1
      if !done then IO.println s!" max ({fmtF c.x},{fmtF c.y}): NOT CLOSED (lab found={done})"
