/-! # RIM-far (i): the degree of Ξ on the lobe K (Lean `Float`, evidence)

`xiDegree M NCFG SEED N MODE`: configurations as in `FrontierLoop` (MODE 0: positives below
the line ab). With Ξ(x) = Σ_j w_j e^{2iφ_j} / W at the charges F(x) and K = {far region,
|Ξ| < 1/3}, it checks on an N × N grid that the Jacobian of Ξ has one sign on {|Ξ| ≤ 0.34},
counts the components of K, and estimates the degree ∫_K |det DΞ| / (π/9) (1 if Ξ maps K one
to one onto the disc of radius 1/3, as `Disc.injOn_far` proves for one charge). The last line
gives the configurations with both signs, with K disconnected, and the range of the degree.

Backs claim RIM-far (i) in `reports/Analysis.txt`, section 4. Written by the prover of round
one (fifteenth session) as `Xi2.lean` (parts `Lib.lean`, `BdHead.lean`, `XiHead.lean`,
`Xi2Main.lean`). Compile from `proofs/` to a binary under `$TMPDIR`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.XiDegree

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

end Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.XiDegree

open Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.XiDegree in
def main (args : List String) : IO Unit := do
  let m := (args[0]? >>= String.toNat?).getD 2
  let ncfg := (args[1]? >>= String.toNat?).getD 10
  let seed := (args[2]? >>= String.toNat?).getD 1
  let N := (args[3]? >>= String.toNat?).getD 300
  let mode := (args[4]? >>= String.toNat?).getD 0
  let mut g := Rng.mk' seed
  let mut used := 0
  let mut bothSigns := 0
  let mut multiK := 0
  let mut dmin := 1e300
  let mut dmax := -1e300
  for t in [0:ncfg] do
    let mut xs : Array Float := #[-1.0, 1.0]
    let mut ys : Array Float := #[0.0, 0.0]
    let mut qs : Array Float := #[-1.0, -1.0]
    for _ in [0:m] do
      let (a, g1) := g.next
      let (b, g2) := g1.next
      let (c, g3) := g2.next
      g := g3
      xs := xs.push (6.0 * a - 3.0)
      ys := ys.push (if mode == 2 then 6.0 * b - 3.0 else -(0.3 + 3.0 * b))
      qs := qs.push (Float.exp (Float.log 10.0 * (-1.0 + 2.0 * c)))
    let cfg : Cfg := { xs, ys, qs }
    let mut x0 := 1e300
    let mut x1 := -1e300
    let mut y0 := 1e300
    let mut y1 := -1e300
    let mut nk := 0
    for i in [0:200] do
      for j in [0:200] do
        let x := -10.0 + 20.0 * (i.toFloat + 0.5) / 200.0
        let y := 16.0 * (j.toFloat + 0.5) / 200.0
        if (hres cfg x y).inK then
          nk := nk + 1
          x0 := min x0 x
          x1 := max x1 x
          y0 := min y0 y
          y1 := max y1 y
    if nk < 30 || y1 > 15.5 || x0 < -9.5 || x1 > 9.5 then continue
    let wx := x1 - x0
    let wy := y1 - y0
    let bx0 := x0 - 0.15*wx - 0.21
    let bx1 := x1 + 0.15*wx + 0.21
    let by0 := max (y0 - 0.15*wy - 0.17) 1e-4
    let by1 := y1 + 0.15*wy + 0.17
    let cell := (bx1 - bx0) * (by1 - by0) / (N.toFloat * N.toFloat)
    let mut okK : Array Bool := Array.mkEmpty (N*N)
    let mut nPos := 0
    let mut nNeg := 0
    let mut integral := 0.0
    for i in [0:N] do
      for j in [0:N] do
        let x := bx0 + (bx1 - bx0) * (i.toFloat + 0.5) / N.toFloat
        let y := by0 + (by1 - by0) * (j.toFloat + 0.5) / N.toFloat
        match xiAt cfg x y with
        | some (a, b, h) =>
          let r2 := a*a + b*b
          let inK := h > 0.0 && r2 < 1.0/9.0
          okK := okK.push inK
          if h > 0.0 && r2 <= 0.1156 then
            let d := 1e-5 * (1.0 + Float.abs x + y)
            match xiAt cfg (x+d) y, xiAt cfg (x-d) y, xiAt cfg x (y+d), xiAt cfg x (y-d) with
            | some (a1,b1,_), some (a2,b2,_), some (a3,b3,_), some (a4,b4,_) =>
              let jac := ((a1-a2)*(b3-b4) - (a3-a4)*(b1-b2)) / (4.0*d*d)
              if jac > 0.0 then nPos := nPos + 1 else nNeg := nNeg + 1
              if inK then integral := integral + Float.abs jac * cell
            | _, _, _, _ => pure ()
        | none => okK := okK.push false
    let cK := countComps okK N
    let deg := integral / (3.14159265358979 / 9.0)
    used := used + 1
    if nPos > 0 && nNeg > 0 then bothSigns := bothSigns + 1
    if cK > 1 then multiK := multiK + 1
    dmin := min dmin deg
    dmax := max dmax deg
    IO.println (s!"cfg {t}: K comps {cK}, Jacobian on closed lobe + {nPos} - {nNeg}, degree " ++
      s!"estimate {deg}")
  IO.println (s!"m={m} mode={mode}: used {used}/{ncfg}; configs with both Jacobian signs " ++
    s!"{bothSigns}; with K disconnected {multiK}; degree estimates in [{dmin}, " ++
    s!"{dmax}]")
