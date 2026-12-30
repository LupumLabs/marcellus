/-! # RIM-far control: the lobes of K for a configuration read from a file (Lean `Float`)

`bedLobes FILE IDX X0 X1 Y0 Y1 N`: FILE has rows `x y z q` or lines `CFG ...` (IDX picks the
`CFG` line); sites 0 and 1 must be a = (-1,0), b = (1,0). On an N × N grid of the box
[X0,X1] × [Y0,Y1] of H+ it splits K into lobes (4-connected components) and for each lobe
prints its size and box, the frontier points, the big jumps in the order of the kernel angle
(0 iff one loop with turning π), the cusps, and the counts of Δ, T, G₋ ≤ 0 (`Moment.Anti`) at
the fold points, as in `FrontierLoop` and `FoldPolynomials`.

Backs the `bdfile` control of claim RIM-far (two-sided bed gadB_m2 and its rescalings) in
`reports/Analysis.txt`, section 4. Written by the prover of round one (fifteenth session) as
`BdFile.lean` (parts `Lib.lean`, `BdHead.lean`, `Bd2Part.lean`, `XiHead.lean`,
`BdFileMain.lean`). Compile from `proofs/` to a binary under `$TMPDIR`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.BedLobes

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
-- Bd: the frontier of K in H+ and the hypotheses of Rim.injOn (turns, cusps) for positives in the
-- far half-plane. a = (-1,0), b = (1,0); m positives with y < 0 (mode 0) or anywhere (mode 2,
-- control). Frontier points are found by bisection of det Hess_x f (charges F(x)) on grid edges
-- with F > 0 at both ends. At a frontier point the kernel v of Hess_x f is the kernel of DF; kappa
-- = (du/dx) v is the kernel of Hess_u P and the image of DF is the line orthogonal to kappa (u =
-- (1/r_a, 1/r_b)).  theta = angle of kappa mod pi. "turns" (Rim.injOn, first hypothesis) <=> theta
-- is injective on the frontier loop <=> the frontier points sorted by theta form one continuous
-- closed path.  We report the number of large jumps in that order (0 expected when the frontier is
-- one loop with turning pi) and the number of cusps = sign changes of d(det)/dv along the order.
-- usage: bd M NCFG SEED N MODE
structure HRes where
  al : Float
  be : Float
  hxx : Float
  hxy : Float
  hyy : Float
  ok : Bool
  deriving Inhabited

def hres (c : Cfg) (x y : Float) : HRes := Id.run do
  let mut sx := 0.0
  let mut sy := 0.0
  let mut hxx := 0.0
  let mut hxy := 0.0
  let mut hyy := 0.0
  for k in [2:c.n] do
    let q := c.qs[k]!
    let dx := x - c.xs[k]!
    let dy := y - c.ys[k]!
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let r3 := r2 * r
    let r5 := r3 * r2
    sx := sx + q * dx / r3
    sy := sy + q * dy / r3
    hxx := hxx + q * (3.0*dx*dx/r5 - 1.0/r3)
    hxy := hxy + q * 3.0*dx*dy/r5
    hyy := hyy + q * (3.0*dy*dy/r5 - 1.0/r3)
  let ax := x + 1.0
  let bx := x - 1.0
  let ra2 := ax*ax + y*y
  let rb2 := bx*bx + y*y
  let ra := Float.sqrt ra2
  let rb := Float.sqrt rb2
  let ra3 := ra2*ra
  let rb3 := rb2*rb
  let det := (ax*y - y*bx) / (ra3*rb3)
  let al := (sx*y/rb3 - sy*bx/rb3) / det
  let be := (ax/ra3*sy - y/ra3*sx) / det
  if !(al > 0.0 && be > 0.0) || !fin al || !fin be then
    return { al := 0.0, be := 0.0, hxx := 0.0, hxy := 0.0, hyy := 0.0, ok := false }
  let ra5 := ra3*ra2
  let rb5 := rb3*rb2
  hxx := hxx - al * (3.0*ax*ax/ra5 - 1.0/ra3) - be * (3.0*bx*bx/rb5 - 1.0/rb3)
  hxy := hxy - al * 3.0*ax*y/ra5 - be * 3.0*bx*y/rb5
  hyy := hyy - al * (3.0*y*y/ra5 - 1.0/ra3) - be * (3.0*y*y/rb5 - 1.0/rb3)
  return { al, be, hxx, hxy, hyy, ok := true }

def HRes.inK (h : HRes) : Bool := h.ok && h.hxx + h.hyy < 0.0 && h.hxx*h.hyy - h.hxy*h.hxy > 0.0
def HRes.det (h : HRes) : Float := h.hxx*h.hyy - h.hxy*h.hxy

structure BPt where
  th : Float
  x : Float
  y : Float
  g : Float
  deriving Inhabited

-- frontier point on the segment (x1,y1)-(x2,y2), first end in K, second end not in K but with F > 0
-- and trace < 0
def bisect (c : Cfg) (x1 y1 x2 y2 : Float) : Option (Float × Float) := Id.run do
  let mut ax := x1
  let mut ay := y1
  let mut bx := x2
  let mut by_ := y2
  for _ in [0:50] do
    let mx := 0.5*(ax+bx)
    let my := 0.5*(ay+by_)
    let h := hres c mx my
    if !h.ok then return none
    if h.inK then
      ax := mx
      ay := my
    else
      bx := mx
      by_ := my
  return some (0.5*(ax+bx), 0.5*(ay+by_))

def bpt (c : Cfg) (x y : Float) : Option BPt := Id.run do
  let h := hres c x y
  if !h.ok then return none
  -- kernel of the (nearly singular) Hessian
  let v1x := h.hxy
  let v1y := -h.hxx
  let v2x := h.hyy
  let v2y := -h.hxy
  let n1 := v1x*v1x + v1y*v1y
  let n2 := v2x*v2x + v2y*v2y
  let vx := if n1 >= n2 then v1x else v2x
  let vy := if n1 >= n2 then v1y else v2y
  -- kappa = (du/dx) v, u_a = 1/r_a, u_b = 1/r_b
  let ax := x + 1.0
  let bx := x - 1.0
  let ra3 := (ax*ax + y*y) * Float.sqrt (ax*ax + y*y)
  let rb3 := (bx*bx + y*y) * Float.sqrt (bx*bx + y*y)
  let mut ka := -(ax*vx + y*vy) / ra3
  let mut kb := -(bx*vx + y*vy) / rb3
  let mut wx := vx
  let mut wy := vy
  -- orient kappa into the upper half-plane of the u-chart: theta in [0, pi)
  if kb < 0.0 || (kb == 0.0 && ka < 0.0) then
    ka := -ka
    kb := -kb
    wx := -wx
    wy := -wy
  let th := Float.atan2 kb ka
  let nv := Float.sqrt (wx*wx + wy*wy)
  let d := 1e-5 * (1.0 + Float.abs x + Float.abs y)
  let hp := hres c (x + d*wx/nv) (y + d*wy/nv)
  let hm := hres c (x - d*wx/nv) (y - d*wy/nv)
  if !hp.ok || !hm.ok then return none
  return some { th, x, y, g := (hp.det - hm.det) / (2.0*d) }

-- Bd2: the three moment polynomials of Moment.Anti (Delta, T, G_-) for the law of a far-side sum at
-- a fold point. Law: weights l_j = (c_j / r_j) / h on all m+2 sites (h = f(x) for the charges
-- F(x)), frame   c_j = sqrt(-Pi) e^{i psi/2} / (x - p_j),  Pi = h / W,  Xi = sum_j w_j e^{2 i
-- phi_j} / W = e^{i psi}/3 at the fold. Then E c = 0, E c^2 = -1/3, E |c|^2 = -1.  m_jk = E X^j
-- Y^k, X = Re c, Y = Im c.
structure Anti3 where
  delta : Float
  turn : Float
  cusp : Float
  h : Float
  e1 : Float   -- |E c|
  e2 : Float   -- |E c^2 + 1/3|
  ok : Bool
  deriving Inhabited

def anti3 (c : Cfg) (x y : Float) : Anti3 := Id.run do
  let hr := hres c x y
  if !hr.ok then
    return { delta := 0.0, turn := 0.0, cusp := 0.0, h := 0.0, e1 := 0.0, e2 := 0.0, ok := false }
  -- charges at all sites
  let n := c.n
  let mut ch : Array Float := #[-hr.al, -hr.be]
  for k in [2:n] do ch := ch.push c.qs[k]!
  let mut h := 0.0
  let mut w := 0.0
  let mut xr := 0.0
  let mut xi := 0.0
  for j in [0:n] do
    let dx := x - c.xs[j]!
    let dy := y - c.ys[j]!
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    h := h + ch[j]! / r
    let wj := ch[j]! / (r2*r)
    w := w + wj
    -- e^{2 i phi} = (dx + i dy)^2 / r2
    xr := xr + wj * (dx*dx - dy*dy) / r2
    xi := xi + wj * (2.0*dx*dy) / r2
  let psi := Float.atan2 (xi / w) (xr / w)
  let pi_ := h / w
  if !(pi_ < 0.0) then
    return { delta := 0.0, turn := 0.0, cusp := 0.0, h, e1 := 0.0, e2 := 0.0, ok := false }
  let sc := Float.sqrt (-pi_)
  let cr := Float.cos (psi/2.0)
  let sr := Float.sin (psi/2.0)
  let mut m30 := 0.0
  let mut m21 := 0.0
  let mut m12 := 0.0
  let mut m03 := 0.0
  let mut m40 := 0.0
  let mut m22 := 0.0
  let mut m10 := 0.0
  let mut m01 := 0.0
  let mut m20 := 0.0
  let mut m02 := 0.0
  let mut m11 := 0.0
  for j in [0:n] do
    let dx := x - c.xs[j]!
    let dy := y - c.ys[j]!
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let l := ch[j]! / r / h
    -- 1/(dx + i dy) = (dx - i dy)/r2 ; times sc e^{i psi/2}
    let ur := dx / r2
    let ui := -dy / r2
    let X := sc * (ur*cr - ui*sr)
    let Y := sc * (ur*sr + ui*cr)
    m10 := m10 + l*X
    m01 := m01 + l*Y
    m20 := m20 + l*X*X
    m02 := m02 + l*Y*Y
    m11 := m11 + l*X*Y
    m30 := m30 + l*X*X*X
    m21 := m21 + l*X*X*Y
    m12 := m12 + l*X*Y*Y
    m03 := m03 + l*Y*Y*Y
    m40 := m40 + l*X*X*X*X
    m22 := m22 + l*X*X*Y*Y
  let delta := (5.0*m21 - 2.0*m03)*(6.0*m21 - 4.0*m03) - (6.0*m12 - m30)*(2.0*m30 - 8.0*m12)
  let turn := (m30 - 6.0*m12)^2 + 4.0*(3.0*m21 - 2.0*m03)*(m21 - m03)
  let cusp := 2.0*(6.0*m21 - 4.0*m03)^2 + 2.0*(2.0*m30 - 8.0*m12)^2 -
    (2.0/3.0)*(-4.0*m40 + 36.0*m22)
              - 16.0*(m21 + m03)*m21 + (m30 - 6.0*m12)*(2.0*m30 - 8.0*m12)
  let e1 := Float.sqrt (m10*m10 + m01*m01)
  let e2 := Float.sqrt ((m20 - m02 + 1.0/3.0)^2 + (2.0*m11)^2) + Float.abs (m20 + m02 + 1.0)
  return { delta, turn, cusp, h, e1, e2, ok := true }
-- Xi: is Xi(x) = sum_j w_j e^{2 i phi_j} / W (charges F(x)) a chart of the far region onto the unit
-- disc for far-side sums, as it is for one charge (Disc.map)?   Far region R = {x in H+ : F(x) > 0,
-- h(x) = f_{F(x)}(x) > 0}. Tests on a grid: (1) |Xi| < 1 on R; (2) the Jacobian determinant of Xi
-- has one sign on R; (3) number of 4-connected components of R on the grid; (4) number of
-- components of K = {|Xi| < 1/3}. usage: xi M NCFG SEED N MODE
def xiAt (c : Cfg) (x y : Float) : Option (Float × Float × Float) := Id.run do
  let hr := hres c x y
  if !hr.ok then return none
  let n := c.n
  let mut h := 0.0
  let mut w := 0.0
  let mut xr := 0.0
  let mut xi := 0.0
  for j in [0:n] do
    let q := if j == 0 then -hr.al else if j == 1 then -hr.be else c.qs[j]!
    let dx := x - c.xs[j]!
    let dy := y - c.ys[j]!
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    h := h + q / r
    let wj := q / (r2*r)
    w := w + wj
    xr := xr + wj * (dx*dx - dy*dy) / r2
    xi := xi + wj * (2.0*dx*dy) / r2
  return some (xr / w, xi / w, h)

partial def flood (lab : Array Nat) (ok : Array Bool) (N : Nat) (start l : Nat) :
    Array Nat := Id.run do
  let mut lab := lab
  let mut stack : Array Nat := #[start]
  lab := lab.set! start l
  while stack.size > 0 do
    let cur := stack.back!
    stack := stack.pop
    let i := cur / N
    let j := cur % N
    let nbrs := #[(if i > 0 then some (cur - N) else none),
                  (if i + 1 < N then some (cur + N) else none),
                  (if j > 0 then some (cur - 1) else none),
                  (if j + 1 < N then some (cur + 1) else none)]
    for o in nbrs do
      match o with
      | some k => if ok[k]! && lab[k]! == 0 then
                    lab := lab.set! k l
                    stack := stack.push k
      | none => pure ()
  return lab

def countComps (ok : Array Bool) (N : Nat) : Nat := Id.run do
  let mut lab : Array Nat := Array.replicate (N*N) 0
  let mut l := 0
  for k in [0:N*N] do
    if ok[k]! && lab[k]! == 0 then
      l := l + 1
      lab := flood lab ok N k l
  return l

def labelAll (ok : Array Bool) (N : Nat) : Array Nat × Nat := Id.run do
  let mut lab : Array Nat := Array.replicate (N*N) 0
  let mut l := 0
  for k in [0:N*N] do
    if ok[k]! && lab[k]! == 0 then
      l := l + 1
      lab := flood lab ok N k l
  return (lab, l)

end Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.BedLobes

open Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.BedLobes in
def main (args : List String) : IO Unit := do
  let path := args[0]!
  let idx := (args[1]? >>= String.toNat?).getD 0
  let fl := (args.drop 2).filterMap parseFloat
  let bx0 := fl[0]!
  let bx1 := fl[1]!
  let by0 := fl[2]!
  let by1 := fl[3]!
  let N := (args[6]? >>= String.toNat?).getD 300
  let cfg ← readCfg path idx
  IO.println (cfgLine cfg)
  let mut inside : Array Bool := Array.mkEmpty (N*N)
  for i in [0:N] do
    for j in [0:N] do
      let x := bx0 + (bx1 - bx0) * i.toFloat / (N.toFloat - 1.0)
      let y := by0 + (by1 - by0) * j.toFloat / (N.toFloat - 1.0)
      inside := inside.push (hres cfg x y).inK
  let (lab, nl) := labelAll inside N
  IO.println s!"lobes on the grid: {nl}"
  for l in [1:nl+1] do
    let mut pts : Array BPt := #[]
    let mut size := 0
    let mut negD := 0
    let mut negT := 0
    let mut negC := 0
    let mut na := 0
    let mut x0 := 1e300
    let mut x1 := -1e300
    let mut y0 := 1e300
    let mut y1 := -1e300
    let mut lost := 0
    let mut edge := false
    for i in [0:N] do
      for j in [0:N] do
        if lab[i*N+j]! != l then continue
        size := size + 1
        let x := bx0 + (bx1 - bx0) * i.toFloat / (N.toFloat - 1.0)
        let y := by0 + (by1 - by0) * j.toFloat / (N.toFloat - 1.0)
        x0 := min x0 x
        x1 := max x1 x
        y0 := min y0 y
        y1 := max y1 y
        if i == 0 || j == 0 || i + 1 == N || j + 1 == N then edge := true
        let nb := #[(if i > 0 then some (i-1, j) else none),
                    (if i + 1 < N then some (i+1, j) else none),
                    (if j > 0 then some (i, j-1) else none),
                    (if j + 1 < N then some (i, j+1) else none)]
        for o in nb do
          match o with
          | some (i2, j2) =>
            if !inside[i2*N+j2]! then
              let x2 := bx0 + (bx1 - bx0) * i2.toFloat / (N.toFloat - 1.0)
              let y2 := by0 + (by1 - by0) * j2.toFloat / (N.toFloat - 1.0)
              match bisect cfg x y x2 y2 with
              | some (px, py) =>
                match bpt cfg px py with
                | some p => pts := pts.push p
                | none => lost := lost + 1
                let a3 := anti3 cfg px py
                if a3.ok then
                  na := na + 1
                  if a3.delta <= 0.0 then negD := negD + 1
                  if a3.turn <= 0.0 then negT := negT + 1
                  if a3.cusp <= 0.0 then negC := negC + 1
              | none => lost := lost + 1
          | none => pure ()
    if size < 20 then
      IO.println s!"lobe {l}: {size} nodes (too small)"
      continue
    let wx := max (x1 - x0) 1e-9
    let wy := max (y1 - y0) 1e-9
    let sorted := pts.qsort (fun p q => p.th < q.th)
    let n := sorted.size
    let mut big := 0
    let mut cusps := 0
    if n >= 3 then
      for i in [0:n] do
        let p := sorted[i]!
        let q := sorted[(i+1) % n]!
        if Float.sqrt (((p.x-q.x)/wx)^2 + ((p.y-q.y)/wy)^2) > 0.2 then big := big + 1
        let gq := if i + 1 == n then -q.g else q.g
        if (p.g > 0.0) != (gq > 0.0) then cusps := cusps + 1
    IO.println (s!"lobe {l}: {size} nodes, box x [{x0},{x1}] y [{y0},{y1}], touches box edge " ++
      s!"{edge}, frontier pts {n} (lost {lost}), big jumps {big}, cusps {cusps}; " ++
      s!"Anti at {na} pts: Delta<=0 {negD}, T<=0 {negT}, G-<=0 {negC}")
