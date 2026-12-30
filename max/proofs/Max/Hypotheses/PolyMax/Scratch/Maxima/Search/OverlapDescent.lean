/-! # Descent on the distance to a T-fold overlap of component images (Lean `Float`, evidence only)

`gw FILE T STEPS SEED N P [FROZEN]` minimises delta_T, the distance in (log alpha, log beta)
to a point covered by T images of components of the crest region K under the charge map (chamfer
distance transforms of the rasterised images, two zoom levels), over the positions and
log-charges of the sites FROZEN.. (default 2), moves scaled by each site's nearest-neighbour
distance. A pixel count of at least T is checked by the census on a jitter grid. It prints
delta_T every 20 steps.

Backs, in `reports/Search.txt`: the delta_3 descents of C5 (stalled at 0.004 to 0.017).

Written in the fifteenth session (round one of the attack on M ≤ m); see `README.md` in this
directory for the claims, the records and the commands. Compile from `proofs/` to a binary under
`$TMPDIR`, never in the tree.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Search.OverlapDescent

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
  if Float.sqrt (j.gx*j.gx + j.gy*j.gy) / j.ga < kTol2 && j.dmin > kTiny then
    return some (x, y)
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
    s := s ++ s!"   {kindName cs.kinds[i]!} x={fmt p.x} y={fmt p.y} f={fmt j.f} " ++
      s!"W/Wabs={fmt (j.w / j.wa)} hits={p.hits}\n"
  return s
-- Charge-map multiplicity by rasterisation.
-- Free pair (i0, i1): their charges are replaced by -alpha, -beta; every other charge is fixed.
-- F(x) = (alpha, beta) solving alpha v_a + beta v_b = sum_fixed q_k v_k, v_j = (x - p_j)/|x -
-- p_j|^3.
-- K = {alpha > 0, beta > 0, planar Hessian of f (charges F(x)) negative definite}.
-- The number of local maxima of f for charges (alpha, beta) equals #(K n F^-1(alpha, beta)).
-- Images of grid triangles with all corners in K are rasterised in (log alpha, log beta);
-- the largest pixel count is the largest number of maxima over all (alpha, beta) > 0 (up to grid
-- error).

structure Node where
  la : Float
  lb : Float
  inK : Bool
  side : Bool
  deriving Inhabited

def nodeAt (c : Cfg) (i0 i1 : Nat) (x y : Float) : Node := Id.run do
  let mut sx := k0
  let mut sy := k0
  let mut hxx := k0
  let mut hxy := k0
  let mut hyy := k0
  let mut dm := 1e300
  for k in [0:c.n] do
    if k != i0 && k != i1 then
      let q := c.qs[k]!
      let dx := x - c.xs[k]!
      let dy := y - c.ys[k]!
      let r2 := dx*dx + dy*dy
      let r := Float.sqrt r2
      let r3 := r2 * r
      let r5 := r3 * r2
      sx := sx + q * dx / r3
      sy := sy + q * dy / r3
      hxx := hxx + q * (k3*dx*dx/r5 - k1/r3)
      hxy := hxy + q * k3*dx*dy/r5
      hyy := hyy + q * (k3*dy*dy/r5 - k1/r3)
      dm := min dm r
  let ax := x - c.xs[i0]!
  let ay := y - c.ys[i0]!
  let bx := x - c.xs[i1]!
  let by_ := y - c.ys[i1]!
  let ra2 := ax*ax + ay*ay
  let rb2 := bx*bx + by_*by_
  let ra := Float.sqrt ra2
  let rb := Float.sqrt rb2
  let ra3 := ra2*ra
  let rb3 := rb2*rb
  let vax := ax / ra3
  let vay := ay / ra3
  let vbx := bx / rb3
  let vby := by_ / rb3
  let det := vax*vby - vay*vbx
  let al := (sx*vby - sy*vbx) / det
  let be := (vax*sy - vay*sx) / det
  let side := (c.xs[i1]! - c.xs[i0]!) * ay - (c.ys[i1]! - c.ys[i0]!) * ax > k0
  if !(al > k0 && be > k0) || !fin al || !fin be then
    return { la := k0, lb := k0, inK := false, side }
  let ra5 := ra3*ra2
  let rb5 := rb3*rb2
  hxx := hxx - al * (k3*ax*ax/ra5 - k1/ra3) - be * (k3*bx*bx/rb5 - k1/rb3)
  hxy := hxy - al * k3*ax*ay/ra5 - be * k3*bx*by_/rb5
  hyy := hyy - al * (k3*ay*ay/ra5 - k1/ra3) - be * (k3*by_*by_/rb5 - k1/rb3)
  let inK := hxx < k0 && hxx*hyy - hxy*hxy > k0 && min dm (min ra rb) > kE12
  return { la := Float.log al, lb := Float.log be, inK, side }

def rastTri (acc0 : ByteArray) (P : Nat) (px py qx qy rx ry ar : Float) : ByteArray := Id.run do
  let mut acc := acc0
  let ixa := (Float.floor (min px (min qx rx))).toUInt64.toNat
  let ixb := min (P - 1) (Float.ceil (max px (max qx rx))).toUInt64.toNat
  let iya := (Float.floor (min py (min qy ry))).toUInt64.toNat
  let iyb := min (P - 1) (Float.ceil (max py (max qy ry))).toUInt64.toNat
  for ix in [ixa:ixb+1] do
    let zx := ix.toFloat + kHalf + kOffX
    for iy in [iya:iyb+1] do
      let zy := iy.toFloat + kHalf + kOffY
      let l1 := ((qx - zx) * (ry - zy) - (qy - zy) * (rx - zx)) / ar
      let l2 := ((rx - zx) * (py - zy) - (ry - zy) * (px - zx)) / ar
      let l3 := k1 - l1 - l2
      if l1 >= k0 && l2 >= k0 && l3 >= k0 then
        let id := ix * P + iy
        acc := acc.set! id (acc.get! id + 1)
  return acc

structure RastRes where
  mult : Nat
  al : Float
  be : Float
  npix : Nat
  nK : Nat
  bad : Nat
  area : Float := 0.0
  deriving Inhabited

-- box [x0,x1] x [y0,y1], N x N nodes, P x P pixels
def raster (c : Cfg) (i0 i1 : Nat) (x0 x1 y0 y1 : Float) (N P : Nat) : RastRes := Id.run do
  let mut nodes : Array Node := Array.mkEmpty (N*N)
  for i in [0:N] do
    for j in [0:N] do
      let x := x0 + (x1 - x0) * i.toFloat / (N - 1).toFloat
      let y := y0 + (y1 - y0) * j.toFloat / (N - 1).toFloat
      nodes := nodes.push (nodeAt c i0 i1 x y)
  let mut laMin := 1e300
  let mut laMax := -1e300
  let mut lbMin := 1e300
  let mut lbMax := -1e300
  let mut nK := 0
  for nd in nodes do
    if nd.inK then
      nK := nK + 1
      laMin := min laMin nd.la
      laMax := max laMax nd.la
      lbMin := min lbMin nd.lb
      lbMax := max lbMax nd.lb
  if nK == 0 then return { mult := 0, al := 0, be := 0, npix := 0, nK := 0, bad := 0 }
  let pad := 1e-6 + 1e-3 * (laMax - laMin + lbMax - lbMin)
  laMin := laMin - pad
  laMax := laMax + pad
  lbMin := lbMin - pad
  lbMax := lbMax + pad
  let sa := P.toFloat / (laMax - laMin)
  let sb := P.toFloat / (lbMax - lbMin)
  let mut acc : ByteArray := ByteArray.emptyWithCapacity (P*P)
  for _ in [0:P*P] do acc := acc.push 0
  let mut bad := 0
  for i in [0:N-1] do
    for j in [0:N-1] do
      let n00 := nodes[i*N + j]!
      let n10 := nodes[(i+1)*N + j]!
      let n01 := nodes[i*N + j + 1]!
      let n11 := nodes[(i+1)*N + j + 1]!
      if n00.inK && n10.inK && n01.inK && n11.inK && n00.side == n11.side &&
          n00.side == n10.side && n00.side == n01.side then
        for tri in [(n00, n10, n11), (n00, n11, n01)] do
          let (p, q, r) := tri
          let px := (p.la - laMin) * sa
          let py := (p.lb - lbMin) * sb
          let qx := (q.la - laMin) * sa
          let qy := (q.lb - lbMin) * sb
          let rx := (r.la - laMin) * sa
          let ry := (r.lb - lbMin) * sb
          let ed := max (max (Float.abs (p.la - q.la)) (Float.abs (p.la - r.la)))
            (max (Float.abs (p.lb - q.lb)) (Float.abs (p.lb - r.lb)))
          if ed > kEdge then continue
          let ar := (qx - px) * (ry - py) - (qy - py) * (rx - px)
          if ar == 0.0 then continue
          -- orientation: on K the map is orientation preserving in u, so the sign is fixed per side
          let want := if p.side then 1.0 else -1.0
          if ar * want < 0.0 then
            bad := bad + 1
            continue
          acc := rastTri acc P px py qx qy rx ry ar
  let mut best := 0
  let mut bi := 0
  let mut npix := 0
  for id in [0:P*P] do
    let v := (acc.get! id).toNat
    if v > best then
      best := v
      bi := id
      npix := 1
    else if v == best then npix := npix + 1
  -- choose the max-level pixel deepest inside its region (largest axis run in all 4 directions,
  -- capped at 12)
  let mut bestDepth := 0
  for id in [0:P*P] do
    if (acc.get! id).toNat == best then
      let jx := id / P
      let jy := id % P
      let mut dmn := 12
      for (ddx, ddy) in [((1:Int),(0:Int)), (-1,0), (0,1), (0,-1)] do
        let mut run := 0
        for s in [1:13] do
          let ux : Int := jx + ddx * s
          let uy : Int := jy + ddy * s
          if ux < 0 || uy < 0 || ux >= P || uy >= P then break
          if (acc.get! (ux.toNat * P + uy.toNat)).toNat != best then break
          run := s
        dmn := min dmn run
      if dmn > bestDepth then
        bestDepth := dmn
        bi := id
  let ix := bi / P
  let iy := bi % P
  let al := Float.exp (laMin + (ix.toFloat + 0.5) / sa)
  let be := Float.exp (lbMin + (iy.toFloat + 0.5) / sb)
  return { mult := best, al, be, npix, nK, bad, area := npix.toFloat / (sa * sb) }

def bbox (c : Cfg) (fac : Float) : Float × Float × Float × Float := Id.run do
  let mut x0 := 1e300
  let mut x1 := -1e300
  let mut y0 := 1e300
  let mut y1 := -1e300
  for k in [0:c.n] do
    x0 := min x0 c.xs[k]!
    x1 := max x1 c.xs[k]!
    y0 := min y0 c.ys[k]!
    y1 := max y1 c.ys[k]!
  let d := max (x1 - x0) (y1 - y0)
  let mx := (x0 + x1) / 2.0
  let my := (y0 + y1) / 2.0
  let h := d * (0.5 + fac)
  return (mx - h, mx + h, my - h, my + h)

def withPair (c : Cfg) (i0 i1 : Nat) (al be : Float) : Cfg :=
  { c with qs := (c.qs.set! i0 (-al)).set! i1 (-be) }

-- Components of K (4-connectivity on the node grid, same side of line ab) and per-component
-- multiplicity.
structure CompRes where
  ncomp : Nat          -- components with at least minSize nodes
  sizes : Array Nat
  compMult : Array Nat -- largest number of preimages inside one component (injectivity test)
  total : RastRes
  deriving Inhabited

def nodesGrid (c : Cfg) (i0 i1 : Nat) (x0 x1 y0 y1 : Float) (N : Nat) : Array Node := Id.run do
  let mut nodes : Array Node := Array.mkEmpty (N*N)
  for i in [0:N] do
    for j in [0:N] do
      let x := x0 + (x1 - x0) * i.toFloat / (N - 1).toFloat
      let y := y0 + (y1 - y0) * j.toFloat / (N - 1).toFloat
      nodes := nodes.push (nodeAt c i0 i1 x y)
  return nodes

def labelComps (nodes : Array Node) (N : Nat) : Array Nat × Nat := Id.run do
  -- label 0 = not in K; labels 1..
  let mut lab : Array Nat := Array.replicate (N*N) 0
  let mut nl := 0
  for s in [0:N*N] do
    if nodes[s]!.inK && lab[s]! == 0 then
      nl := nl + 1
      lab := lab.set! s nl
      let mut stack : Array Nat := #[s]
      while stack.size > 0 do
        let v := stack.back!
        stack := stack.pop
        let i := v / N
        let j := v % N
        let side := nodes[v]!.side
        let mut nbrs : Array Nat := #[]
        if i > 0 then nbrs := nbrs.push (v - N)
        if i + 1 < N then nbrs := nbrs.push (v + N)
        if j > 0 then nbrs := nbrs.push (v - 1)
        if j + 1 < N then nbrs := nbrs.push (v + 1)
        for w in nbrs do
          if nodes[w]!.inK && lab[w]! == 0 && nodes[w]!.side == side then
            lab := lab.set! w nl
            stack := stack.push w
  return (lab, nl)

-- rasterise the triangles of the cells whose four corners carry label l (l = 0: all K cells)
def rasterLab (nodes : Array Node) (lab : Array Nat) (l : Nat) (N P : Nat)
    (laMin lbMin sa sb : Float) : Nat := Id.run do
  let mut acc : ByteArray := ByteArray.emptyWithCapacity (P*P)
  for _ in [0:P*P] do acc := acc.push 0
  for i in [0:N-1] do
    for j in [0:N-1] do
      let a := i*N + j
      let b := (i+1)*N + j
      let c := i*N + j + 1
      let d := (i+1)*N + j + 1
      let ok := if l == 0 then
          (lab[a]! != 0 && lab[a]! == lab[b]! && lab[a]! == lab[c]! && lab[a]! == lab[d]!)
                else (lab[a]! == l && lab[b]! == l && lab[c]! == l && lab[d]! == l)
      if ok then
        let n00 := nodes[a]!
        let n10 := nodes[b]!
        let n01 := nodes[c]!
        let n11 := nodes[d]!
        for tri in [(n00, n10, n11), (n00, n11, n01)] do
          let (p, q, r) := tri
          let px := (p.la - laMin) * sa
          let py := (p.lb - lbMin) * sb
          let qx := (q.la - laMin) * sa
          let qy := (q.lb - lbMin) * sb
          let rx := (r.la - laMin) * sa
          let ry := (r.lb - lbMin) * sb
          let ed := max (max (Float.abs (p.la - q.la)) (Float.abs (p.la - r.la)))
            (max (Float.abs (p.lb - q.lb)) (Float.abs (p.lb - r.lb)))
          if ed > kEdge then continue
          let ar := (qx - px) * (ry - py) - (qy - py) * (rx - px)
          let want := if p.side then k1 else -k1
          if ar * want > k0 then
            acc := rastTri acc P px py qx qy rx ry ar
  let mut best := 0
  for id in [0:P*P] do
    best := max best (acc.get! id).toNat
  return best

def comps (c : Cfg) (N P minSize : Nat) (fac : Float) : CompRes := Id.run do
  let (x0, x1, y0, y1) := bbox c fac
  let total := raster c 0 1 x0 x1 y0 y1 N P
  let nodes := nodesGrid c 0 1 x0 x1 y0 y1 N
  let (lab, nl) := labelComps nodes N
  let mut sizes : Array Nat := Array.replicate (nl + 1) 0
  for v in lab do
    if v > 0 then sizes := sizes.modify v (· + 1)
  let mut laMin := kBig
  let mut laMax := -kBig
  let mut lbMin := kBig
  let mut lbMax := -kBig
  for nd in nodes do
    if nd.inK then
      laMin := min laMin nd.la
      laMax := max laMax nd.la
      lbMin := min lbMin nd.lb
      lbMax := max lbMax nd.lb
  let pad := 1e-6 + 1e-3 * (laMax - laMin + lbMax - lbMin)
  let sa := P.toFloat / (laMax - laMin + 2.0 * pad)
  let sb := P.toFloat / (lbMax - lbMin + 2.0 * pad)
  let mut ncomp := 0
  let mut szs : Array Nat := #[]
  let mut cm : Array Nat := #[]
  for l in [1:nl+1] do
    if sizes[l]! >= minSize then
      ncomp := ncomp + 1
      szs := szs.push sizes[l]!
      cm := cm.push (rasterLab nodes lab l N P (laMin - pad) (lbMin - pad) sa sb)
  return { ncomp, sizes := szs, compMult := cm, total }
-- Distance to a T-fold overlap of component images.
-- For each component l of K (labelled on the node grid), mark the pixels of the (log alpha, log
-- beta) window
-- hit by its image (node splats + triangle raster), take the chamfer distance transform D_l, and
-- delta_T = min over pixels of the T-th smallest D_l (in log units).  delta_T = 0 means T
-- components
-- have images through one pixel (a candidate for T maxima at one (alpha, beta)).

structure DRes where
  mult : Nat
  delta : Float
  al : Float
  be : Float
  ncomp : Nat
  hw : Float
  deriving Inhabited

@[noinline] def kInf : Float := 1e30
@[noinline] def kSq2 : Float := 1.4142135623730951

def chamfer (mask : ByteArray) (P : Nat) : FloatArray := Id.run do
  let mut d : FloatArray := FloatArray.emptyWithCapacity (P*P)
  for id in [0:P*P] do
    d := d.push (if mask.get! id != 0 then k0 else kInf)
  -- forward
  for i in [0:P] do
    for j in [0:P] do
      let id := i*P + j
      let mut v := d.get! id
      if i > 0 then
        v := min v (d.get! (id - P) + k1)
        if j > 0 then v := min v (d.get! (id - P - 1) + kSq2)
        if j + 1 < P then v := min v (d.get! (id - P + 1) + kSq2)
      if j > 0 then v := min v (d.get! (id - 1) + k1)
      d := d.set! id v
  -- backward
  for ii in [0:P] do
    let i := P - 1 - ii
    for jj in [0:P] do
      let j := P - 1 - jj
      let id := i*P + j
      let mut v := d.get! id
      if i + 1 < P then
        v := min v (d.get! (id + P) + k1)
        if j + 1 < P then v := min v (d.get! (id + P + 1) + kSq2)
        if j > 0 then v := min v (d.get! (id + P - 1) + kSq2)
      if j + 1 < P then v := min v (d.get! (id + 1) + k1)
      d := d.set! id v
  return d

def maskLab (nodes : Array Node) (lab : Array Nat) (l : Nat) (N P : Nat)
    (laMin lbMin s : Float) : ByteArray := Id.run do
  let mut acc : ByteArray := ByteArray.emptyWithCapacity (P*P)
  for _ in [0:P*P] do acc := acc.push 0
  let Pf := P.toFloat
  for v in [0:N*N] do
    if lab[v]! == l then
      let nd := nodes[v]!
      let px := (nd.la - laMin) * s
      let py := (nd.lb - lbMin) * s
      if px >= k0 && py >= k0 && px < Pf && py < Pf then
        let id := px.toUInt64.toNat * P + py.toUInt64.toNat
        acc := acc.set! id 1
  for i in [0:N-1] do
    for j in [0:N-1] do
      let a := i*N + j
      let b := (i+1)*N + j
      let c := i*N + j + 1
      let d := (i+1)*N + j + 1
      if lab[a]! == l && lab[b]! == l && lab[c]! == l && lab[d]! == l then
        let n00 := nodes[a]!
        let n10 := nodes[b]!
        let n01 := nodes[c]!
        let n11 := nodes[d]!
        for tri in [(n00, n10, n11), (n00, n11, n01)] do
          let (p, q, r) := tri
          let ed := max (max (Float.abs (p.la - q.la)) (Float.abs (p.la - r.la)))
            (max (Float.abs (p.lb - q.lb)) (Float.abs (p.lb - r.lb)))
          if ed > kEdge then continue
          let px := (p.la - laMin) * s
          let py := (p.lb - lbMin) * s
          let qx := (q.la - laMin) * s
          let qy := (q.lb - lbMin) * s
          let rx := (r.la - laMin) * s
          let ry := (r.lb - lbMin) * s
          -- skip triangles entirely outside the window
          if max px (max qx rx) < k0 || max py (max qy ry) < k0 ||
              min px (min qx rx) > Pf || min py (min qy ry) > Pf then continue
          let ar := (qx - px) * (ry - py) - (qy - py) * (rx - px)
          let want := if p.side then k1 else -k1
          if ar * want > k0 then
            acc := rastTri acc P px py qx qy rx ry ar
  -- binarise
  for id in [0:P*P] do
    if acc.get! id > 1 then acc := acc.set! id 1
  return acc

-- one level: window [ca - hw, ca + hw] x [cb - hw, cb + hw] in log units
def deltaWin (nodes : Array Node) (lab : Array Nat) (labs : Array Nat) (N P T : Nat)
    (ca cb hw : Float) : DRes := Id.run do
  let laMin := ca - hw
  let lbMin := cb - hw
  let s := P.toFloat / (2.0 * hw)
  let mut ds : Array FloatArray := #[]
  for l in labs do
    ds := ds.push (chamfer (maskLab nodes lab l N P laMin lbMin s) P)
  let nc := ds.size
  if nc < T then return { mult := 0, delta := kInf, al := 0, be := 0, ncomp := nc, hw }
  let mut bestD := kInf
  let mut bestId := 0
  let mut mult := 0
  for id in [0:P*P] do
    -- T-th smallest of ds[l][id]
    let mut vals : Array Float := #[]
    let mut z := 0
    for l in [0:nc] do
      let v := ds[l]!.get! id
      vals := vals.push v
      if v == k0 then z := z + 1
    mult := max mult z
    let sorted := vals.qsort (· < ·)
    let v := sorted[T-1]!
    if v < bestD then
      bestD := v
      bestId := id
  let ix := bestId / P
  let iy := bestId % P
  return { mult, delta := bestD / s, al := Float.exp (laMin + (ix.toFloat + 0.5) / s),
           be := Float.exp (lbMin + (iy.toFloat + 0.5) / s), ncomp := nc, hw }

def deltaT (c : Cfg) (N P T : Nat) (box : Float × Float × Float × Float) : DRes := Id.run do
  let (x0, x1, y0, y1) := box
  let nodes := nodesGrid c 0 1 x0 x1 y0 y1 N
  let (lab, nl) := labelComps nodes N
  let mut sizes : Array Nat := Array.replicate (nl + 1) 0
  for v in lab do
    if v > 0 then sizes := sizes.modify v (· + 1)
  let mut labs : Array Nat := #[]
  for l in [1:nl+1] do
    if sizes[l]! >= 2 then labs := labs.push l
  let mut laMin := kBig
  let mut laMax := -kBig
  let mut lbMin := kBig
  let mut lbMax := -kBig
  for v in [0:N*N] do
    if lab[v]! > 0 then
      let nd := nodes[v]!
      laMin := min laMin nd.la
      laMax := max laMax nd.la
      lbMin := min lbMin nd.lb
      lbMax := max lbMax nd.lb
  if labs.size < T then
    return { mult := 0, delta := kInf, al := 0, be := 0, ncomp := labs.size, hw := 0 }
  let hw0 := 0.51 * max (laMax - laMin) (lbMax - lbMin) + 1e-9
  let r0 := deltaWin nodes lab labs N P T ((laMin + laMax) / 2.0) ((lbMin + lbMax) / 2.0) hw0
  -- zoom twice around the best pixel
  let mut r := r0
  for _ in [0:2] do
    let hw := max (4.0 * r.delta) (12.0 * r.hw / P.toFloat)
    let r' := deltaWin nodes lab labs N P T (Float.log r.al) (Float.log r.be) hw
    if r'.delta <= r.delta + 2.0 * r.hw / P.toFloat then r := r'
  return { r with mult := max r.mult r0.mult }
-- census on a 3x3 jitter grid of (alpha, beta) around (al, be); returns the largest M
def verifyJ (c : Cfg) (al be : Float) (ns : Nat) : Nat := Id.run do
  let mut best := 0
  for i in [0:3] do
    for j in [0:3] do
      let fa := Float.exp (0.003 * (i.toFloat - 1.0))
      let fb := Float.exp (0.003 * (j.toFloat - 1.0))
      let cs := census (withPair c 0 1 (al * fa) (be * fb)) ns (1 + i + 3*j)
      best := max best cs.M
  return best
-- gw FILE T STEPS SEED N P [frozen-count]
-- Walk minimising delta_T (distance to a T-fold overlap of component images) over positions and
-- charges of
-- the sites 2.., moves scaled by each site's nearest-neighbour distance; charges move in log scale.
-- Sites with index < frozen (default 2) are not moved.  Verified by census (jitter grid) when pixel
-- mult >= T.
def nearest (c : Cfg) (s : Nat) : Float := Id.run do
  let mut m := kBig
  for j in [0:c.n] do
    if j != s then
      m := min m (Float.sqrt ((c.xs[s]! - c.xs[j]!)^2 + (c.ys[s]! - c.ys[j]!)^2))
  return m

end Max.Hypotheses.PolyMax.Scratch.Maxima.Search.OverlapDescent

open Max.Hypotheses.PolyMax.Scratch.Maxima.Search.OverlapDescent in
def main (args : List String) : IO Unit := do
  let path := args[0]!
  let T := args[1]!.toNat!
  let steps := args[2]!.toNat!
  let seed := args[3]!.toNat!
  let N := args[4]!.toNat!
  let P := args[5]!.toNat!
  let frozen := (args[6]? >>= String.toNat?).getD 2
  let mut c ← readCfg path 0
  let box := bbox c 1.0
  let mut r := deltaT c N P T box
  IO.println s!"start: ncomp={r.ncomp} mult={r.mult} delta={fmt r.delta}"
  let mut g := Rng.mk' seed
  let mut step := 0.05
  let mut acc := 0
  for s in [0:steps] do
    let (a, g1) := g.next
    let (z1, g2) := g1.gauss
    let (z2, g3) := g2.gauss
    let (z3, g4) := g3.gauss
    g := g4
    let nm := c.n - frozen
    let site := frozen + (a * nm.toFloat).toUInt64.toNat % nm
    let d := nearest c site
    let c' : Cfg := { c with
      xs := c.xs.modify site (· + step * d * z1),
      ys := c.ys.modify site (· + step * d * z2),
      qs := c.qs.modify site (fun q => q * Float.exp (3.0 * step * z3)) }
    let r' := deltaT c' N P T box
    let better := r'.mult > r.mult || (r'.mult == r.mult && r'.delta <= r.delta)
    if better then
      c := c'
      r := r'
      acc := acc + 1
      if r.mult >= T then
        let vj := verifyJ c r.al r.be 3000
        IO.println s!"  step {s}: pixel mult {r.mult} >= T, jitter-verified census M = {vj}"
        IO.println (cfgLine (withPair c 0 1 r.al r.be))
    if s % 20 == 19 then
      IO.println (s!"  step {s+1}: ncomp={r.ncomp} mult={r.mult} delta={fmt r.delta} " ++
        s!"step={fmt step} acc={acc}")
      (← IO.getStdout).flush
      step := if acc > 5 then min 0.3 (step * 1.5) else max 1e-4 (step * 0.6)
      acc := 0
  IO.println s!"final: ncomp={r.ncomp} mult={r.mult} delta={fmt r.delta}"
  IO.println (cfgLine (withPair c 0 1 r.al r.be))
