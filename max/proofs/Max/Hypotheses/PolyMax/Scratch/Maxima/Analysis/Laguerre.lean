/-! # P7: Laguerre rule on arcs orthogonal to the plane (Lean `Float`, evidence)

`laguerre NSITES NTRIALS SEED`: for random sites with signed charges and random x₁, x₂ in the
plane, φ(t) = Σ_j c_j ((1-t) d₁ⱼ² + t d₂ⱼ²)^(-1/2) - h on the maximal interval around [0,1]
where all the affine functions are positive. It checks that the number of sign changes of φ
is at most the number of sign changes of the charges listed by increasing ratio d₁ⱼ/d₂ⱼ, with
-h inserted at ratio 1, and prints the number of violations.

Backs the Float line of claim P7 (Laguerre rule on geodesics, Paper) of `reports/Analysis.txt`,
section 2. Written by the prover of round one (fifteenth session) as `X1.lean` (parts
`Lib.lean`, `X1Main.lean`). Compile from `proofs/` to a binary under `$TMPDIR`. The verifier
found its commands too slow on the loaded machine (Float literals in hot loops).
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.Laguerre

-- Planar census of the critical points of f = V restricted to the plane z = 0.
-- Sites (x_j, y_j) with signed charges q_j.  V = sum q_j / |x - p_j| (3-D Coulomb potential).

@[noinline] def k0 : Float := 0.0
@[noinline] def k1 : Float := 1.0
@[noinline] def k3 : Float := 3.0
@[noinline] def kHalf : Float := 0.5
@[noinline] def k03 : Float := 0.3
@[noinline] def kTol : Float := 1e-14
@[noinline] def kTol2 : Float := 1e-11
@[noinline] def kBig : Float := 1e300
@[noinline] def kE12 : Float := 1e-12
@[noinline] def kEdge : Float := 0.05
@[noinline] def kTiny : Float := 1e-300
@[noinline] def kOffX : Float := 1.2345678e-7
@[noinline] def kOffY : Float := 7.654321e-8

structure Cfg where
  xs : Array Float
  ys : Array Float
  qs : Array Float
  qneg : Bool := false   -- raster: keep only (alpha, beta) with total charge Q < 0
  deriving Inhabited

def Cfg.n (c : Cfg) : Nat := c.qs.size

-- ---------------------------------------------------------------- parsing
def parseNat (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else
  cs.foldl (fun acc c => acc.bind fun n =>
    if c.isDigit then some (10 * n + (c.toNat - '0'.toNat)) else none) (some 0)

def parseFloat (s : String) : Option Float := Id.run do
  let cs := s.toList.filter (fun c => !c.isWhitespace)
  let (neg, cs) := match cs with
    | '-' :: t => (true, t)
    | '+' :: t => (false, t)
    | t => (false, t)
  let (m, e) := cs.span (fun c => c != 'e' && c != 'E')
  let (ip, fp) := m.span (fun c => c != '.')
  let fp := fp.drop 1
  let some M := parseNat (ip ++ fp) | return none
  let ex : Option Int := match e with
    | [] => some 0
    | _ :: t =>
      match t with
      | '-' :: d => (parseNat d).map fun n => -(n : Int)
      | '+' :: d => (parseNat d).map fun n => (n : Int)
      | d => (parseNat d).map fun n => (n : Int)
  let some ex := ex | return none
  let k : Int := ex - fp.length
  let v := if k < 0 then Float.ofScientific M true k.natAbs else Float.ofScientific M false k.natAbs
  return some (if neg then -v else v)

def stripComment (l : String) : String := String.ofList (l.toList.takeWhile (· != '#'))

def splitWs : List Char → List Char → List String
  | [], cur => if cur.isEmpty then [] else [String.ofList cur.reverse]
  | c :: t, cur =>
    if c.isWhitespace then
      (if cur.isEmpty then splitWs t [] else String.ofList cur.reverse :: splitWs t [])
    else splitWs t (c :: cur)

def tokens (l : String) : List String := splitWs (stripComment l).toList []

-- reads "CFG x y z q ..." line number idx, or rows "x y z q"; z must be 0 (coplanar)
def readCfg (path : String) (idx : Nat) : IO Cfg := do
  let ls ← IO.FS.lines path
  let cfgLines := ls.filter (fun l => (tokens l).head? == some "CFG")
  let toks : List String :=
    if cfgLines.size > 0 then (tokens cfgLines[idx]!).drop 1
    else ls.toList.flatMap tokens
  let nums := toks.filterMap parseFloat
  if nums.length != toks.length then throw (IO.userError s!"unparsed token in {toks}")
  if nums.length % 4 != 0 then
    throw (IO.userError s!"token count {nums.length} not a multiple of 4")
  let a := nums.toArray
  let n := a.size / 4
  let mut xs : Array Float := #[]
  let mut ys : Array Float := #[]
  let mut qs : Array Float := #[]
  for k in [0:n] do
    if a[4*k+2]! != 0.0 then throw (IO.userError s!"site {k} not coplanar: z = {a[4*k+2]!}")
    xs := xs.push a[4*k]!
    ys := ys.push a[4*k+1]!
    qs := qs.push a[4*k+3]!
  return { xs, ys, qs }

-- ---------------------------------------------------------------- 15-digit output
def fmt (x : Float) : String := Id.run do
  if x.isNaN then return "nan"
  if x == 0.0 then return "0.00000000000000e0"
  let neg := x < 0.0
  let a := Float.abs x
  let mut ee : Int := (Float.floor (Float.log a / Float.log 10.0)).toInt64.toInt
  let mut m := a / Float.pow 10.0 (Float.ofInt ee)
  if m >= 10.0 then m := m / 10.0; ee := ee + 1
  if m < 1.0 then m := m * 10.0; ee := ee - 1
  let mi := (Float.round (m * 1e14)).toUInt64.toNat
  let (mi, e) := if mi >= 1000000000000000 then (mi / 10, ee + 1) else (mi, ee)
  let s := toString mi
  let body := s!"{s.take 1}.{s.drop 1}e{e}"
  return (if neg then "-" else "") ++ body

def cfgLine (c : Cfg) : String := Id.run do
  let mut s := "CFG"
  for k in [0:c.n] do
    s := s ++ s!" {fmt c.xs[k]!} {fmt c.ys[k]!} 0 {fmt c.qs[k]!}"
  return s

-- ---------------------------------------------------------------- jets
structure Jet where
  f : Float
  gx : Float
  gy : Float
  hxx : Float
  hxy : Float
  hyy : Float
  w : Float
  wa : Float
  ga : Float
  dmin : Float
  deriving Inhabited

@[inline] def jet (c : Cfg) (x y : Float) : Jet := Id.run do
  let mut f := k0
  let mut gx := k0
  let mut gy := k0
  let mut hxx := k0
  let mut hxy := k0
  let mut hyy := k0
  let mut w := k0
  let mut wa := k0
  let mut ga := k0
  let mut dm := kBig
  for k in [0:c.n] do
    let q := c.qs[k]!
    let dx := x - c.xs[k]!
    let dy := y - c.ys[k]!
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let r3 := r2 * r
    let r5 := r3 * r2
    f := f + q / r
    gx := gx - q * dx / r3
    gy := gy - q * dy / r3
    hxx := hxx + q * (k3*dx*dx/r5 - k1/r3)
    hxy := hxy + q * k3*dx*dy/r5
    hyy := hyy + q * (k3*dy*dy/r5 - k1/r3)
    w := w + q / r3
    wa := wa + Float.abs q / r3
    ga := ga + Float.abs q / r2
    dm := min dm r
  return { f, gx, gy, hxx, hxy, hyy, w, wa, ga, dmin := dm }

def fin (x : Float) : Bool := !(x.isNaN || x.isInf)

-- damped Newton on grad f = 0 in the plane
def newton (c : Cfg) (x0 y0 R cx cy : Float) : Option (Float × Float) := Id.run do
  let mut x := x0
  let mut y := y0
  let mut polish := 0
  for _ in [0:200] do
    let j := jet c x y
    if Float.sqrt (j.gx*j.gx + j.gy*j.gy) / j.ga < kTol then
      polish := polish + 1
      if polish ≥ 3 then break
    let det := j.hxx * j.hyy - j.hxy * j.hxy
    let mut sx := ( j.hyy * j.gx - j.hxy * j.gy) / det
    let mut sy := (-j.hxy * j.gx + j.hxx * j.gy) / det
    if !(fin sx && fin sy) then return none
    let sl := Float.sqrt (sx*sx + sy*sy)
    let lim := k03 * j.dmin
    if sl > lim then
      sx := sx * lim / sl
      sy := sy * lim / sl
    x := x - sx
    y := y - sy
    if !(fin x && fin y) then return none
    if (x-cx)*(x-cx) + (y-cy)*(y-cy) > R*R then return none
  let j := jet c x y
  if Float.sqrt (j.gx*j.gx + j.gy*j.gy) / j.ga < kTol2 && j.dmin > kTiny then return some (x, y)
  else return none

-- ---------------------------------------------------------------- rng
structure Rng where
  s : UInt64
  deriving Inhabited

def Rng.next (g : Rng) : Float × Rng :=
  let s := g.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 11).toFloat / 9007199254740992.0, ⟨s⟩)

def Rng.mk' (seed : Nat) : Rng := Id.run do
  let mut g : Rng := ⟨UInt64.ofNat (seed * 7919 + 17)⟩
  for _ in [0:5] do g := (g.next).2
  return g

def Rng.gauss (g : Rng) : Float × Rng :=
  let (a, g1) := g.next
  let (b, g2) := g1.next
  (Float.sqrt (-2.0 * Float.log (a + 1e-300)) * Float.cos (6.283185307179586 * b), g2)

-- ---------------------------------------------------------------- census
structure Crit where
  x : Float
  y : Float
  hits : Nat
  deriving Inhabited

-- kind: 0 max, 1 light saddle, 2 heavy saddle, 3 min, 4 degenerate
structure Census where
  pts : Array Crit
  kinds : Array Nat
  M : Nat
  S : Nat
  Sh : Nat
  mu : Nat
  deg : Nat
  phOK : Bool
  minRatio : Float
  minWrel : Float
  deriving Inhabited

def classify (c : Cfg) (p : Crit) : Nat × Float := Id.run do
  let j := jet c p.x p.y
  let tr := j.hxx + j.hyy
  let det := j.hxx * j.hyy - j.hxy * j.hxy
  let disc := Float.sqrt ((j.hxx - j.hyy)*(j.hxx - j.hyy) + 4.0*j.hxy*j.hxy)
  let e1 := (tr + disc) / 2.0
  let e2 := (tr - disc) / 2.0
  let ratio := min (Float.abs e1) (Float.abs e2) / max (Float.abs e1) (Float.abs e2)
  if ratio < 1e-9 then return (4, ratio)
  if det > 0.0 then
    return (if tr < 0.0 then 0 else 3, ratio)
  else
    return (if j.w < 0.0 then 1 else 2, ratio)

def insertPt (c : Cfg) (es : Array Crit) (x y : Float) : Array Crit × Bool := Id.run do
  let dx := (jet c x y).dmin
  for i in [0:es.size] do
    let e := es[i]!
    let d := Float.sqrt ((e.x-x)*(e.x-x) + (e.y-y)*(e.y-y))
    if d < 1e-8 * dx then
      return (es.set! i { e with hits := e.hits + 1 }, false)
  return (es.push { x, y, hits := 1 }, true)

def census (c : Cfg) (nStarts seed : Nat) : Census := Id.run do
  let n := c.n
  let mut cx := 0.0
  let mut cy := 0.0
  for k in [0:n] do
    cx := cx + c.xs[k]! / n.toFloat
    cy := cy + c.ys[k]! / n.toFloat
  let mut diam := 0.0
  for i in [0:n] do
    for j in [0:n] do
      diam := max diam (Float.sqrt ((c.xs[i]!-c.xs[j]!)^2 + (c.ys[i]!-c.ys[j]!)^2))
  let near : Array Float := (Array.range n).map fun i => Id.run do
    let mut m := 1e300
    for j in [0:n] do
      if j != i then m := min m (Float.sqrt ((c.xs[i]!-c.xs[j]!)^2 + (c.ys[i]!-c.ys[j]!)^2))
    return m
  let R := 1e4 * diam
  let mut g := Rng.mk' seed
  let mut es : Array Crit := #[]
  for t in [0:nStarts] do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    let (th, g3) := g2.next
    g := g3
    let ang := 6.283185307179586 * th
    let mut x0 := 0.0
    let mut y0 := 0.0
    let r6 := t % 6
    if r6 == 0 then
      x0 := cx + diam * (4.0 * a - 2.0)
      y0 := cy + diam * (4.0 * b - 2.0)
    else if r6 == 1 then
      -- far shells around the centre: diam * 10^(-0.5 .. 3)
      let r := diam * Float.exp (Float.log 10.0 * (-0.5 + 3.5 * a))
      x0 := cx + r * Float.cos ang
      y0 := cy + r * Float.sin ang
    else if r6 == 2 then
      -- points near the segment between two sites
      let i := (a * n.toFloat).toUInt64.toNat % n
      let (u, g4) := g.next
      let (v, g5) := g4.next
      g := g5
      let j := (u * n.toFloat).toUInt64.toNat % n
      let off := 0.3 * (2.0 * v - 1.0)
      let dx := c.xs[j]! - c.xs[i]!
      let dy := c.ys[j]! - c.ys[i]!
      x0 := c.xs[i]! + b * dx - off * dy
      y0 := c.ys[i]! + b * dy + off * dx
    else
      let k := (a * n.toFloat).toUInt64.toNat % n
      let r := near[k]! * Float.exp (Float.log 10.0 * (-9.0 + 9.3 * b))
      x0 := c.xs[k]! + r * Float.cos ang
      y0 := c.ys[k]! + r * Float.sin ang
    match newton c x0 y0 R cx cy with
    | some (x, y) =>
      let (es', _) := insertPt c es x y
      es := es'
    | none => pure ()
  -- reseed around each critical point found
  for _ in [0:3] do
    let cur := es
    for e in cur do
      let de := (jet c e.x e.y).dmin
      for _ in [0:60] do
        let (b, g1) := g.next
        let (th, g2) := g1.next
        g := g2
        let r := de * Float.exp (Float.log 10.0 * (-7.0 + 7.0 * b))
        let ang := 6.283185307179586 * th
        match newton c (e.x + r * Float.cos ang) (e.y + r * Float.sin ang) R cx cy with
        | some (x, y) =>
          let (es', _) := insertPt c es x y
          es := es'
        | none => pure ()
  let sorted := es.qsort (fun a b => (jet c a.x a.y).f < (jet c b.x b.y).f)
  let mut kinds : Array Nat := #[]
  let mut M := 0
  let mut S := 0
  let mut Sh := 0
  let mut mu := 0
  let mut deg := 0
  let mut minRatio := 1.0
  let mut minWrel := 1e300
  for e in sorted do
    let (k, r) := classify c e
    kinds := kinds.push k
    minRatio := min minRatio r
    let j := jet c e.x e.y
    minWrel := min minWrel (Float.abs j.w / j.wa)
    if k == 0 then M := M + 1
    if k == 1 then S := S + 1
    if k == 2 then Sh := Sh + 1
    if k == 3 then mu := mu + 1
    if k == 4 then deg := deg + 1
  let kneg := (c.qs.filter (· < 0.0)).size
  let mpos := (c.qs.filter (· > 0.0)).size
  let phOK := S + Sh == M + mu + mpos + kneg - 1 && deg == 0
  return { pts := sorted, kinds, M, S, Sh, mu, deg, phOK, minRatio, minWrel }

def kindName (k : Nat) : String :=
  if k == 0 then "MAX" else if k == 1 then "lightSad" else if k == 2 then "heavySad"
  else if k == 3 then "min" else "DEGEN"

def Census.summary (cs : Census) : String :=
  s!"M={cs.M} S={cs.S} Sh={cs.Sh} mu={cs.mu} deg={cs.deg} PH(S+Sh=M+mu+m+k-1)={cs.phOK} " ++
    s!"N={cs.pts.size} minEigRatio={fmt cs.minRatio} min|W|/Wabs={fmt cs.minWrel}"

def Census.detail (c : Cfg) (cs : Census) : String := Id.run do
  let mut s := ""
  for i in [0:cs.pts.size] do
    let p := cs.pts[i]!
    let j := jet c p.x p.y
    s := s ++ (s!"   {kindName cs.kinds[i]!} x={fmt p.x} y={fmt p.y} f={fmt j.f} " ++
      s!"W/Wabs={fmt (j.w / j.wa)} hits={p.hits}\n")
  return s
def signChanges (xs : Array Float) : Nat := Id.run do
  let mut n := 0
  let mut prev := 0.0
  for v in xs do
    if v != 0.0 then
      if prev != 0.0 && (prev > 0.0) != (v > 0.0) then n := n + 1
      prev := v
  return n

end Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.Laguerre

open Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.Laguerre in
def main (args : List String) : IO Unit := do
  let ns := (args[0]? >>= String.toNat?).getD 5
  let ntr := (args[1]? >>= String.toNat?).getD 10000
  let seed := (args[2]? >>= String.toNat?).getD 1
  let mut g := Rng.mk' seed
  let mut viol := 0
  let mut hist : Array Nat := Array.replicate 64 0
  for _ in [0:ntr] do
    -- random sites and charges (any signs), random endpoints, random level
    let mut px : Array Float := #[]
    let mut py : Array Float := #[]
    let mut cq : Array Float := #[]
    for _ in [0:ns] do
      let (a, g1) := g.gauss
      let (b, g2) := g1.gauss
      let (c, g3) := g2.gauss
      g := g3
      px := px.push a
      py := py.push b
      cq := cq.push c
    let (x1, g1) := g.gauss
    let (y1, g2) := g1.gauss
    let (x2, g3) := g2.gauss
    let (y2, g4) := g3.gauss
    let (hh, g5) := g4.gauss
    g := g5
    let h := 2.0 * hh
    let mut d1 : Array Float := #[]
    let mut d2 : Array Float := #[]
    for j in [0:ns] do
      d1 := d1.push ((x1-px[j]!)^2 + (y1-py[j]!)^2)
      d2 := d2.push ((x2-px[j]!)^2 + (y2-py[j]!)^2)
    -- interval I
    let mut tL := -1e6
    let mut tR := 1e6
    for j in [0:ns] do
      let b := d2[j]! - d1[j]!
      if b != 0.0 then
        let tau := -d1[j]! / b
        if tau < 0.0 then tL := max tL tau else tR := min tR tau
    -- sample phi on I (denser near the ends)
    let nS := 4000
    let mut vals : Array Float := #[]
    for s in [1:nS] do
      let u := s.toFloat / nS.toFloat
      -- map (0,1) -> (tL, tR) with tails if infinite
      let t := if tL < -1e5 && tR > 1e5 then Float.tan (3.14159265358979 * (u - 0.5))
               else if tL < -1e5 then tR - (1.0 - u) / u
               else if tR > 1e5 then tL + u / (1.0 - u)
               else tL + (tR - tL) * (0.5 - 0.5 * Float.cos (3.14159265358979 * u))
      let mut v := -h
      let mut ok := true
      for j in [0:ns] do
        let l := (1.0 - t) * d1[j]! + t * d2[j]!
        if l <= 0.0 then ok := false
        v := v + cq[j]! / Float.sqrt l
      if ok then vals := vals.push v
    let zc := signChanges vals
    -- sequence ordered by ratio d1/d2, level at ratio 1
    let mut items : Array (Float × Float) := #[(1.0, -h)]
    for j in [0:ns] do
      items := items.push (d1[j]! / d2[j]!, cq[j]!)
    let sorted := items.qsort (fun a b => a.1 < b.1)
    let sv := signChanges (sorted.map (·.2))
    hist := hist.modify (min zc 7 * 8 + min sv 7) (· + 1)
    if zc > sv then viol := viol + 1
  IO.println s!"sites={ns} trials={ntr}: violations (zeros > sign changes) = {viol}"
  for i in [0:64] do
    if hist[i]! > 0 then IO.println s!"  zeros={i / 8} signchanges={i % 8}: {hist[i]!}"
