/-! # Sheets of the charge map (Lean `Float`, evidence only)

Two negative sites a = (0,0), b = (d,0) and positive sites p_k = (ξ_k, η_k) with charges q_k > 0
in the plane PI; P = Σ q_k / r_k, f = P - α/r_a - β/r_b. The charge map F(x) = (α, β) makes x an
equilibrium; K is the set where the Hessian of f at the charges F(x) is negative definite; u =
(1/r_a, 1/r_b), t = (r_a², r_b²). A "sheet" over (α, β) is a maximum of f with those charges.
The program is the prover's library (parts A to I, the last version, which adds heights `pz` for
sites off PI in mode `off`) with one `main` that dispatches every mode of the eight builds
s1 to s8 of the source directory. Usage `chargemap MODE ARGS`:

- `id FILE IDX STARTS SEED`: planar census of the configuration on line IDX of FILE (`CFG`
  lines or `x y z q` rows, negative sites first), maxima by side of ab, the errors of
  η W = Y and of F(x) = charges, the smallest f at a maximum and the t-Hessian check of P2.
  Backs F1 and the float checks of P1, P2.
- `p2 N SEED M`: N random configurations with M sites, check η Y ≤ 0 ⇒ Hess_t P - (3/P) g gᵀ ≥ 0.
  Backs P2.
- `loc N SEED`: the local model of L1 (one small charge on a quadratic background), counts of
  maxima and the check of the reduction against the 2-D Hessian. Backs L1.
- `side MODE M N SEED NX NY`, `ovf FILE IDX X0 X1 Y0 Y1 NX NY`: random sheet search and overlap
  on one file; kept as modes of the library, they back no claim.
- `ovc NX NY BOX FILES..`: sheets confirmed by census over a raster of K, for files in the frame
  of their sites 0, 1. Backs F2.
- `fam MODE NX NY`: the two-site family (MODE 0 one-sided, 1 one site on each side). Backs F3.
- `ucx KIND M N SEED`: midpoint test of u-convexity of K (KIND 0: m = 1; 1: one-sided; 2:
  two-sided). Backs F4 (coarse runs), F6 and R4.
- `mcx KIND M N SEED`: convexity in u of e·Hess_u P e and of λ_max(Hess_u P). Backs R2, R3.
- `pcx KIND M N SEED`: convexity of K in (r_a^p, r_b^p) for nine exponents p. Backs F5.
- `geo KIND M N SEED`: local maxima of f on the semicircles centred on ab. Backs F7, R6.
- `ucz M N SEED`: u-convexity of K in one-sided configurations, zoomed raster. Backs F4, C1.
- `edge M N SEED`: the edge-weight form E1 of Hess_u P and its criterion for K. Backs E1.
- `off KIND M N SEED`: positive charges in the plane PI' through ab perpendicular to PI (KIND 0
  anywhere, 1 in the lunes, 2 over the segment outside the sphere). Backs A1 (KIND 2), F8.

Written in the fifteenth session (round one of the attack on M ≤ m, angle "sheets of the charge
map"); see `README.md` in this directory. Compile from `proofs/` to a binary under `$TMPDIR`,
never in the tree:
`lake env lean -c $TMPDIR/chargemap.c Max/Hypotheses/PolyMax/Scratch/Maxima/Sheets/ChargeMap.lean`
and `leanc -O2 $TMPDIR/chargemap.c -o $TMPDIR/chargemap` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Sheets.ChargeMap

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
  s!"M={cs.M} S={cs.S} Sh={cs.Sh} mu={cs.mu} deg={cs.deg} PH(S+Sh=M+mu+m+k-1)={cs.phOK}" ++
    s!" N={cs.pts.size} minEigRatio={fmt cs.minRatio} min|W|/Wabs={fmt cs.minWrel}"

def Census.detail (c : Cfg) (cs : Census) : String := Id.run do
  let mut s := ""
  for i in [0:cs.pts.size] do
    let p := cs.pts[i]!
    let j := jet c p.x p.y
    s := s ++ s!"   {kindName cs.kinds[i]!} x={fmt p.x} y={fmt p.y} f={fmt j.f}" ++
      s!" W/Wabs={fmt (j.w / j.wa)} hits={p.hits}\n"
  return s

-- =====================================================================================
-- Part A: the frame of the two negative sites.  a = (0,0), b = (d,0); positive sites (px,py).
-- Charge map F(x) = (alpha, beta), Hessian at the charges F(x), the region K, the weight
-- identity eta W = Y, and the Hessian of P in t = (r_a^2, r_b^2).
-- =====================================================================================

structure LC where
  d : Float
  px : Array Float
  py : Array Float
  q : Array Float
  pz : Array Float := #[]
  deriving Inhabited

def LC.m (c : LC) : Nat := c.q.size

def toLC (c : Cfg) : LC := Id.run do
  let dx := c.xs[1]! - c.xs[0]!
  let dy := c.ys[1]! - c.ys[0]!
  let d := Float.sqrt (dx*dx + dy*dy)
  let ex := dx/d
  let ey := dy/d
  let mut px : Array Float := #[]
  let mut py : Array Float := #[]
  let mut q : Array Float := #[]
  for k in [2:c.n] do
    let ux := c.xs[k]! - c.xs[0]!
    let uy := c.ys[k]! - c.ys[0]!
    px := px.push (ux*ex + uy*ey)
    py := py.push (-ux*ey + uy*ex)
    q := q.push c.qs[k]!
  return { d, px, py, q }

-- local coordinates of a global point
def locOf (c : Cfg) (x y : Float) : Float × Float :=
  let dx := c.xs[1]! - c.xs[0]!
  let dy := c.ys[1]! - c.ys[0]!
  let d := Float.sqrt (dx*dx + dy*dy)
  let ex := dx/d
  let ey := dy/d
  let ux := x - c.xs[0]!
  let uy := y - c.ys[0]!
  (ux*ex + uy*ey, -ux*ey + uy*ex)

def LC.toCfg (c : LC) (al be : Float) : Cfg :=
  { xs := #[0.0, c.d] ++ c.px, ys := #[0.0, 0.0] ++ c.py, qs := #[-al, -be] ++ c.q }

-- jet of the positive potential P = sum q_k / r_k
structure PJ where
  p : Float
  gx : Float
  gy : Float
  hxx : Float
  hxy : Float
  hyy : Float
  wp : Float
  yy : Float
  ga : Float
  dmin : Float
  deriving Inhabited

def pjet (c : LC) (x y : Float) : PJ := Id.run do
  let mut p := 0.0
  let mut gx := 0.0
  let mut gy := 0.0
  let mut hxx := 0.0
  let mut hxy := 0.0
  let mut hyy := 0.0
  let mut wp := 0.0
  let mut yy := 0.0
  let mut ga := 0.0
  let mut dm := 1e300
  for k in [0:c.m] do
    let q := c.q[k]!
    let dx := x - c.px[k]!
    let dy := y - c.py[k]!
    let dz := if k < c.pz.size then c.pz[k]! else 0.0
    let r2 := dx*dx + dy*dy + dz*dz
    let r := Float.sqrt r2
    let r3 := r2 * r
    let r5 := r3 * r2
    p := p + q / r
    gx := gx - q * dx / r3
    gy := gy - q * dy / r3
    hxx := hxx + q * (3.0*dx*dx/r5 - 1.0/r3)
    hxy := hxy + q * 3.0*dx*dy/r5
    hyy := hyy + q * (3.0*dy*dy/r5 - 1.0/r3)
    wp := wp + q / r3
    yy := yy + q * c.py[k]! / r3
    ga := ga + q / r2
    dm := min dm r
  return { p, gx, gy, hxx, hxy, hyy, wp, yy, ga, dmin := dm }

-- state at a point for the charges F(x)
structure St where
  al : Float
  be : Float
  w : Float
  tr : Float
  det : Float
  f : Float
  yy : Float
  hxx : Float
  hxy : Float
  hyy : Float
  deriving Inhabited

def stAt (c : LC) (x y : Float) : St :=
  let j := pjet c x y
  let e1 := -j.gx
  let e2 := -j.gy
  let s := e2 / y
  let b := (s * x - e1) / c.d
  let a := s - b
  let ra2 := x*x + y*y
  let ra := Float.sqrt ra2
  let xb := x - c.d
  let rb2 := xb*xb + y*y
  let rb := Float.sqrt rb2
  let hxx := j.hxx - a * (3.0*x*x/ra2 - 1.0) - b * (3.0*xb*xb/rb2 - 1.0)
  let hxy := j.hxy - a * (3.0*x*y/ra2) - b * (3.0*xb*y/rb2)
  let hyy := j.hyy - a * (3.0*y*y/ra2 - 1.0) - b * (3.0*y*y/rb2 - 1.0)
  let al := a * ra2 * ra
  let be := b * rb2 * rb
  { al, be, w := j.wp - a - b, tr := hxx + hyy, det := hxx*hyy - hxy*hxy,
    f := j.p - al/ra - be/rb, yy := j.yy, hxx, hxy, hyy }

def inK (s : St) : Bool := s.al > 0.0 && s.be > 0.0 && s.tr < 0.0 && s.det > 0.0

-- Hessian of P in t = (r_a^2, r_b^2) on the half-plane of (x,y); returns
-- (min eig of T, max eig of T, min eig of T - (3/P) g g^T, scale)
def tHess (c : LC) (x y : Float) : Float × Float × Float × Float :=
  let j := pjet c x y
  let d := c.d
  let xa := 1.0/(2.0*d)
  let xb := -1.0/(2.0*d)
  let ya := (1.0 - x/d)/(2.0*y)
  let yb := (x/d)/(2.0*y)
  let y3 := y*y*y
  let yaa := -1.0/(4.0*d*d*y) - (1.0 - x/d)*(1.0 - x/d)/(4.0*y3)
  let yab := 1.0/(4.0*d*d*y) - (1.0 - x/d)*(x/d)/(4.0*y3)
  let ybb := -1.0/(4.0*d*d*y) - (x/d)*(x/d)/(4.0*y3)
  let taa := j.hxx*xa*xa + 2.0*j.hxy*xa*ya + j.hyy*ya*ya + j.gy*yaa
  let tab := j.hxx*xa*xb + j.hxy*(xa*yb + xb*ya) + j.hyy*ya*yb + j.gy*yab
  let tbb := j.hxx*xb*xb + 2.0*j.hxy*xb*yb + j.hyy*yb*yb + j.gy*ybb
  let g1 := j.gx*xa + j.gy*ya
  let g2 := j.gx*xb + j.gy*yb
  let eig := fun (a b cc : Float) =>
    let tr := a + cc
    let di := Float.sqrt ((a - cc)*(a - cc) + 4.0*b*b)
    ((tr - di)/2.0, (tr + di)/2.0)
  let (l1, l2) := eig taa tab tbb
  let k := 3.0 / j.p
  let (m1, _) := eig (taa - k*g1*g1) (tab - k*g1*g2) (tbb - k*g2*g2)
  (l1, l2, m1, Float.abs taa + Float.abs tbb + Float.abs tab)

-- Newton for a maximum of f with fixed charges, in local coordinates
def newtonMax (c : LC) (al be x0 y0 : Float) : Option (Float × Float) := Id.run do
  let mut x := x0
  let mut y := y0
  let mut ok := false
  for _ in [0:80] do
    let j := pjet c x y
    let ra2 := x*x + y*y
    let ra := Float.sqrt ra2
    let xb := x - c.d
    let rb2 := xb*xb + y*y
    let rb := Float.sqrt rb2
    let a := al / (ra2*ra)
    let b := be / (rb2*rb)
    let gx := j.gx + a*x + b*xb
    let gy := j.gy + a*y + b*y
    let hxx := j.hxx - a * (3.0*x*x/ra2 - 1.0) - b * (3.0*xb*xb/rb2 - 1.0)
    let hxy := j.hxy - a * (3.0*x*y/ra2) - b * (3.0*xb*y/rb2)
    let hyy := j.hyy - a * (3.0*y*y/ra2 - 1.0) - b * (3.0*y*y/rb2 - 1.0)
    let sc := j.ga + al/ra2 + be/rb2
    let det := hxx*hyy - hxy*hxy
    if Float.sqrt (gx*gx + gy*gy) / sc < 1e-13 then
      ok := (hxx + hyy < 0.0 && det > 0.0)
      break
    let mut sx := ( hyy * gx - hxy * gy) / det
    let mut sy := (-hxy * gx + hxx * gy) / det
    if !(fin sx && fin sy) then return none
    let dm := min j.dmin (min ra rb)
    let sl := Float.sqrt (sx*sx + sy*sy)
    let lim := 0.3 * dm
    if sl > lim then
      sx := sx * lim / sl
      sy := sy * lim / sl
    x := x - sx
    y := y - sy
    if !(fin x && fin y) then return none
    if Float.abs x + Float.abs y > 1e6 then return none
  if ok then return some (x, y) else return none

-- ------------------------------------------------------------------ mode "id"
def runId (path : String) (idx ns seed : Nat) : IO Unit := do
  let c ← readCfg path idx
  let lc := toLC c
  let al0 := -c.qs[0]!
  let be0 := -c.qs[1]!
  let cs := census c ns seed
  let mut mp := 0
  let mut mm := 0
  for k in [0:lc.m] do
    if lc.py[k]! > 0.0 then mp := mp + 1
    if lc.py[k]! < 0.0 then mm := mm + 1
  let mut bigP := 0
  for k in [0:lc.m] do
    if lc.q[k]! > lc.q[bigP]! then bigP := k
  let mut maxP := 0
  let mut maxM := 0
  let mut worstId := 0.0
  let mut worstCh := 0.0
  let mut minF := 1e300
  let mut minT := 1e300
  let mut minR := 1e300
  let mut det := ""
  for i in [0:cs.pts.size] do
    if cs.kinds[i]! == 0 then
      let p := cs.pts[i]!
      let (x, y) := locOf c p.x p.y
      let s := stAt lc x y
      if y > 0.0 then maxP := maxP + 1 else maxM := maxM + 1
      let e := Float.abs (y * s.w - s.yy) / (Float.abs (y * s.w) + Float.abs s.yy)
      worstId := max worstId e
      worstCh := max worstCh (max (Float.abs (s.al - al0) / al0) (Float.abs (s.be - be0) / be0))
      minF := min minF s.f
      let (l1, l2, m1, _) := tHess lc x y
      minT := min minT (l1 / l2)
      minR := min minR (m1 / l2)
      det := det ++ s!"   MAX loc=({fmt x},{fmt y}) f={fmt s.f} W={fmt s.w}" ++
        s!" etaW={fmt (y*s.w)} Y={fmt s.yy} eigT={fmt l1},{fmt l2}" ++
        s!" eig(T-3gg/P)min={fmt m1}\n"
  IO.println (s!"{path}[{idx}] m={lc.m} (m+,m-)=({mp},{mm})" ++
    s!" sideOfBig={if lc.py[bigP]! > 0.0 then "+" else "-"} {cs.summary}")
  IO.println (s!"   maxima by side (M+,M-)=({maxP},{maxM}) relErr(etaW=Y)={fmt worstId}" ++
    s!" relErr(F(x)=charges)={fmt worstCh} min f={fmt minF} min eigT/max={fmt minT}" ++
    s!" min eig(T-3gg/P)/max={fmt minR}")
  IO.print det

-- ------------------------------------------------------------------ mode "p2"
-- random points: check  y*Y <= 0  ==>  T - (3/P) g g^T >= 0   (hence T >= 0)
def randLC (g : Rng) (m : Nat) (oneSided : Bool) : LC × Rng := Id.run do
  let mut g := g
  let mut px : Array Float := #[]
  let mut py : Array Float := #[]
  let mut q : Array Float := #[]
  for _ in [0:m] do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    let (s, g3) := g2.next
    let (t, g4) := g3.next
    g := g4
    let h := Float.exp (Float.log 0.05 + b * (Float.log 4.0 - Float.log 0.05))
    px := px.push (-3.0 + 8.0 * a)
    py := py.push (if oneSided then h else (if s < 0.5 then h else -h))
    q := q.push (Float.exp (-3.0 + 6.0 * t))
  return ({ d := 2.0, px, py, q }, g)

def runP2 (n seed m : Nat) : IO Unit := do
  let mut g := Rng.mk' seed
  let mut tested := 0
  let mut inI := 0
  let mut worst := 1e300
  let mut worstOut := 1e300
  for _ in [0:n] do
    let (lc, g1) := randLC g m false
    g := g1
    for _ in [0:200] do
      let (a, g2) := g.next
      let (b, g3) := g2.next
      g := g3
      let x := -8.0 + 18.0 * a
      let y := -8.0 + 16.0 * b
      if Float.abs y > 1e-3 then
        let j := pjet lc x y
        let (_, l2, m1, _) := tHess lc x y
        tested := tested + 1
        if y * j.yy <= 0.0 then
          inI := inI + 1
          worst := min worst (m1 / l2)
        else
          worstOut := min worstOut (m1 / l2)
  IO.println (s!"p2: m={m} configs={n} points={tested} in I+-: {inI};" ++
    s!" min over I+- of eigmin(T-3gg/P)/eigmax(T) = {fmt worst};" ++
    s!" same outside I+- = {fmt worstOut}")

-- ------------------------------------------------------------------ mode "loc"
-- local model h(w) = w^T diag(mu1,mu2) w / 2 + L.w + 1/|w|;  maxima <-> upcrossings of
-- B(t) = t^(2/3) (L1^2/(t-mu1)^2 + L2^2/(t-mu2)^2) through 1 on (max(mu2,0), -(mu1+mu2)).
def locB (mu1 mu2 l1 l2 t : Float) : Float :=
  Float.exp ((2.0/3.0) * Float.log t) * (l1*l1/((t-mu1)*(t-mu1)) + l2*l2/((t-mu2)*(t-mu2)))

def locCount (mu1 mu2 l1 l2 : Float) (ng : Nat) : Nat × Nat := Id.run do
  -- returns (number of maxima by the reduction, number confirmed by the 2-D Hessian)
  let lo := max mu2 0.0
  let hi := -(mu1 + mu2)
  if hi <= lo then return (0, 0)
  let mut cnt := 0
  let mut conf := 0
  let mut prevT := 0.0
  let mut prevV := 0.0
  for i in [0:ng+1] do
    -- grid: geometric from both ends
    let s := (i.toFloat + 0.5) / (ng.toFloat + 1.0)
    let u := if s < 0.5 then 0.5 * Float.exp (30.0 * (2.0*s - 1.0))
      else 1.0 - 0.5 * Float.exp (30.0 * (1.0 - 2.0*s))
    let t := lo + (hi - lo) * u
    let v := locB mu1 mu2 l1 l2 t - 1.0
    if i > 0 && prevV < 0.0 && v >= 0.0 && t > prevT then
      cnt := cnt + 1
      -- bisection
      let mut a := prevT
      let mut b := t
      for _ in [0:80] do
        let mid := 0.5 * (a + b)
        if locB mu1 mu2 l1 l2 mid - 1.0 < 0.0 then a := mid else b := mid
      let tt := 0.5 * (a + b)
      let w1 := l1 / (tt - mu1)
      let w2 := l2 / (tt - mu2)
      let r2 := w1*w1 + w2*w2
      let hxx := mu1 - tt + 3.0*tt*w1*w1/r2
      let hxy := 3.0*tt*w1*w2/r2
      let hyy := mu2 - tt + 3.0*tt*w2*w2/r2
      -- gradient check: M w + L - w/|w|^3
      let r3 := r2 * Float.sqrt r2
      let gx := mu1*w1 - l1 * 0.0 - w1/r3
      let gy := mu2*w2 - w2/r3
      -- with the sign convention grad h = M w + Lv - w/|w|^3 and w = Lv/(t - mu) reversed: Lv = -L
      let ex := Float.abs (gx + l1) / (Float.abs l1 + Float.abs (w1/r3) + 1e-300)
      let ey := Float.abs (gy + l2) / (Float.abs l2 + Float.abs (w2/r3) + 1e-300)
      if hxx + hyy < 0.0 && hxx*hyy - hxy*hxy > 0.0 && ex < 1e-6 && ey < 1e-6 then conf := conf + 1
    prevT := t
    prevV := v
  return (cnt, conf)

def runLoc (n seed : Nat) : IO Unit := do
  let mut g := Rng.mk' seed
  let mut hs : Array Nat := #[0, 0, 0, 0]   -- mu2 >= 0
  let mut hn : Array Nat := #[0, 0, 0, 0]   -- mu2 < 0
  let mut bad := 0
  for _ in [0:n] do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    let (cc, g3) := g2.next
    g := g3
    let mu1 := -1.0
    -- mu2 in (-1, 0.5): half of the samples close to 0 on a log scale
    let (dd, g4) := g.next
    g := g4
    let mu2 := if dd < 0.25 then -1.0 + 1.5 * a
               else if dd < 0.5 then -Float.exp (-12.0 * a)
               else if dd < 0.75 then 0.5 * Float.exp (-12.0 * a)
               else -1.0 + Float.exp (-8.0 * a)
    let l1 := Float.exp (-9.0 + 12.0 * b)
    let l2 := Float.exp (-9.0 + 12.0 * cc)
    let (cnt, conf) := locCount mu1 mu2 l1 l2 6000
    if conf != cnt then bad := bad + 1
    let k := min cnt 3
    if mu2 >= 0.0 then hs := hs.set! k (hs[k]! + 1) else hn := hn.set! k (hn[k]! + 1)
  IO.println (s!"loc: samples={n} seed={seed}; background not a maximum (mu2>=0):" ++
    s!" counts of 0,1,2,3+ maxima = {hs}; background maximum (mu2<0): {hn};" ++
    s!" reduction/2-D mismatches={bad}")
  -- the verifier's two-maxima example (trace -1):
  -- mu = (-0.984189, -0.015811), L = (1.926851, 0.121819)
  let (c1, c2) := locCount (-0.984189) (-0.015811) 1.926851 0.121819 20000
  IO.println (s!"loc: verifier example mu=(-0.984189,-0.015811) L=(1.926851,0.121819):" ++
    s!" maxima={c1} confirmed={c2}")

-- =====================================================================================
-- Part B: overlap search.  For a configuration in the frame of a, b: raster K, then for
-- sampled target cells (alpha,beta) = F(cell) run Newton for maxima of f_(alpha,beta)
-- from the other K cells; the number of distinct maxima is the number of sheets over F(cell).
-- =====================================================================================

structure KCell where
  x : Float
  y : Float
  al : Float
  be : Float
  deriving Inhabited

def rasterK (c : LC) (x0 x1 y0 y1 : Float) (nx ny : Nat) : Array KCell := Id.run do
  let mut out : Array KCell := #[]
  for i in [0:nx] do
    for j in [0:ny] do
      let x := x0 + (x1 - x0) * (i.toFloat + 0.5) / nx.toFloat
      let y := y0 + (y1 - y0) * (j.toFloat + 0.5) / ny.toFloat
      if Float.abs y > 1e-6 then
        let s := stAt c x y
        if inK s then out := out.push { x, y, al := s.al, be := s.be }
  return out

structure Ov where
  best : Nat
  bp : Nat          -- maxima with y > 0 at the best target
  bm : Nat
  al : Float
  be : Float
  nK : Nat
  deriving Inhabited

def overlap (c : LC) (cells : Array KCell) (nT nS : Nat) : Ov := Id.run do
  let n := cells.size
  if n == 0 then return { best := 0, bp := 0, bm := 0, al := 0.0, be := 0.0, nK := 0 }
  let stT := max 1 (n / nT)
  let stS := max 1 (n / nS)
  let mut best := 0
  let mut bp := 0
  let mut bm := 0
  let mut bal := 0.0
  let mut bbe := 0.0
  let mut it := 0
  while it < n do
    let t := cells[it]!
    let mut found : Array (Float × Float) := #[]
    let mut is := 0
    -- always start from the target cell itself
    let mut starts : Array (Float × Float) := #[(t.x, t.y)]
    while is < n do
      starts := starts.push (cells[is]!.x, cells[is]!.y)
      is := is + stS
    for (sx, sy) in starts do
      match newtonMax c t.al t.be sx sy with
      | some (x, y) =>
        let mut isNew := true
        for (fx, fy) in found do
          if Float.abs (fx - x) + Float.abs (fy - y) < 1e-7 * (1.0 + Float.abs x + Float.abs y) then
            isNew := false
        if isNew then found := found.push (x, y)
      | none => pure ()
    if found.size > best then
      best := found.size
      bal := t.al
      bbe := t.be
      bp := (found.filter (fun (p : Float × Float) => p.2 > 0.0)).size
      bm := found.size - bp
    it := it + stT
  return { best, bp, bm, al := bal, be := bbe, nK := n }

def lcLine (c : LC) (al be : Float) : String := cfgLine (c.toCfg al be)

-- mode "side": random configurations; oneSided = all positive sites in eta > 0
def runSide (oneSided : Bool) (m n seed : Nat) (nx ny : Nat) : IO Unit := do
  let mut g := Rng.mk' seed
  let mut hist : Array Nat := Array.replicate 8 0
  let mut withK := 0
  let mut shown := 0
  for it in [0:n] do
    let (lc, g1) := randLC g m oneSided
    g := g1
    let cells := rasterK lc (-10.0) 12.0 (-12.0) 12.0 nx ny
    let ov := overlap lc cells 80 250
    if ov.nK > 0 then withK := withK + 1
    let k := min ov.best 7
    hist := hist.set! k (hist[k]! + 1)
    if ov.best >= 2 && shown < 400 then
      shown := shown + 1
      -- confirm with the full planar census
      let cs := census (lc.toCfg ov.al ov.be) 4000 1
      let mut mp := 0
      for k in [0:lc.m] do
        if lc.py[k]! > 0.0 then mp := mp + 1
      IO.println (s!"#{it} sheets={ov.best} (M+,M-)=({ov.bp},{ov.bm}) (m+,m-)=({mp},{lc.m - mp})" ++
        s!" census: {cs.summary}")
      IO.println s!"   {lcLine lc ov.al ov.be}"
  IO.println (s!"side: oneSided={oneSided} m={m} configs={n} seed={seed} grid={nx}x{ny}" ++
    s!" withK={withK}; histogram of max sheets 0..7 = {hist}")

-- mode "ovf": overlap search on one file (frame of its sites 0,1), box given in local coordinates
def runOvf (path : String) (idx : Nat) (x0 x1 y0 y1 : Float) (nx ny : Nat) : IO Unit := do
  let c ← readCfg path idx
  let lc := toLC c
  let cells := rasterK lc x0 x1 y0 y1 nx ny
  let ov := overlap lc cells 200 400
  IO.println (s!"{path}[{idx}] m={lc.m} K cells={ov.nK} max sheets={ov.best}" ++
    s!" (M+,M-)=({ov.bp},{ov.bm}) at alpha={fmt ov.al} beta={fmt ov.be}")


-- =====================================================================================
-- Part C: overlap search with census confirmation; a two-charge family scan.
-- =====================================================================================

-- like overlap, but merges Newton endpoints within 1e-5 (relative) and confirms every
-- count >= 2 by the planar census at the target charges; returns the confirmed count.
def overlapC (c : LC) (cells : Array KCell) (nT nS ns : Nat) : Ov := Id.run do
  let n := cells.size
  if n == 0 then return { best := 0, bp := 0, bm := 0, al := 0.0, be := 0.0, nK := 0 }
  let stT := max 1 (n / nT)
  let stS := max 1 (n / nS)
  let mut best := 1
  let mut bp := 0
  let mut bm := 0
  let mut bal := cells[0]!.al
  let mut bbe := cells[0]!.be
  let mut it := 0
  while it < n do
    let t := cells[it]!
    let mut found : Array (Float × Float) := #[]
    let mut starts : Array (Float × Float) := #[(t.x, t.y)]
    let mut is := 0
    while is < n do
      starts := starts.push (cells[is]!.x, cells[is]!.y)
      is := is + stS
    for (sx, sy) in starts do
      match newtonMax c t.al t.be sx sy with
      | some (x, y) =>
        let mut isNew := true
        for (fx, fy) in found do
          if Float.abs (fx - x) + Float.abs (fy - y) < 1e-5 * (1.0 + Float.abs x + Float.abs y) then
            isNew := false
        if isNew then found := found.push (x, y)
      | none => pure ()
    if found.size > best then
      let cfg := c.toCfg t.al t.be
      let cs := census cfg ns 1
      if cs.M > best then
        best := cs.M
        bal := t.al
        bbe := t.be
        let mut p := 0
        for i in [0:cs.pts.size] do
          if cs.kinds[i]! == 0 && cs.pts[i]!.y > 0.0 then p := p + 1
        bp := p
        bm := cs.M - p
    it := it + stT
  return { best, bp, bm, al := bal, be := bbe, nK := n }

def sidesOf (c : LC) : Nat × Nat := Id.run do
  let mut mp := 0
  for k in [0:c.m] do
    if c.py[k]! > 0.0 then mp := mp + 1
  return (mp, c.m - mp)

-- mode "ovc": files in the frame of their sites 0,1
def runOvc (paths : List String) (nx ny : Nat) (box : Float) : IO Unit := do
  for path in paths do
    let c ← readCfg path 0
    let lc := toLC c
    let cells := rasterK lc (-box) (lc.d + box) (-box) box nx ny
    let ov := overlapC lc cells 150 400 6000
    let (mp, mm) := sidesOf lc
    IO.println (s!"{path} m={lc.m} (m+,m-)=({mp},{mm}) K cells={ov.nK}" ++
      s!" confirmed max sheets={ov.best} (M+,M-)=({ov.bp},{ov.bm})" ++
      s!" at alpha={fmt ov.al} beta={fmt ov.be}")

-- mode "fam": two positive charges, p1 = (x1,h1), p2 = (x2, s*h2), q1 = 1, q2 = rho; d = 2.
-- s = +1: both on the side eta > 0 (one-sided); s = -1: opposite sides.
def runFam (s : Float) (nx ny : Nat) : IO Unit := do
  let x1s : Array Float := #[-3.0, -2.0, -1.0, 0.0, 1.0]
  let hs : Array Float := #[0.2, 0.5, 1.0, 2.0]
  let x2s : Array Float := #[1.0, 2.0, 3.0, 4.0, 5.0]
  let rhos : Array Float := #[1.0, 0.3, 0.1, 0.03]
  let mut hist : Array Nat := Array.replicate 6 0
  let mut tot := 0
  for x1 in x1s do
    for h1 in hs do
      for x2 in x2s do
        for h2 in hs do
          for rho in rhos do
            let lc : LC := { d := 2.0, px := #[x1, x2], py := #[h1, s*h2], q := #[1.0, rho] }
            let cells :=
              if s > 0.0 then rasterK lc (-8.0) 10.0 (-10.0) (-0.004) nx ny
              else rasterK lc (-8.0) 10.0 (-8.0) 8.0 nx (2*ny)
            let ov := overlapC lc cells 100 300 6000
            let k := min (if ov.nK == 0 then 0 else ov.best) 5
            hist := hist.set! k (hist[k]! + 1)
            tot := tot + 1
            if ov.best >= 2 then
              IO.println (s!"HIT p1=({x1},{h1}) p2=({x2},{s*h2}) rho={rho}:" ++
                s!" M={ov.best} (M+,M-)=({ov.bp},{ov.bm})  {lcLine lc ov.al ov.be}")
  IO.println (s!"fam: s={s} configs={tot} grid={nx}x{ny};" ++
    s!" histogram of confirmed max sheets 0..5 = {hist}")

-- =====================================================================================
-- Part D: is K convex in the bipolar coordinates u = (1/r_a, 1/r_b)?  (If K is u-convex,
-- the strictly concave P - c.u has at most one critical point in K.)
-- =====================================================================================

-- point of the half-plane sgn (eta = sgn * ...) with given u; none if outside the u-domain
def ofU (d ua ub sgn : Float) : Option (Float × Float) :=
  if ua <= 0.0 || ub <= 0.0 then none else
  let ra := 1.0/ua
  let rb := 1.0/ub
  let xi := (ra*ra - rb*rb + d*d) / (2.0*d)
  let e2 := ra*ra - xi*xi
  if e2 <= 0.0 then none else some (xi, sgn * Float.sqrt e2)

-- returns (pairs tested, pairs whose u-midpoint is not in K, worst margin)
def ucxTest (c : LC) (cells : Array KCell) (g : Rng) (np : Nat) : Nat × Nat × Rng := Id.run do
  let n := cells.size
  let mut g := g
  let mut bad := 0
  let mut tested := 0
  for _ in [0:np] do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    g := g2
    let i := (a * n.toFloat).toUInt64.toNat % n
    let j := (b * n.toFloat).toUInt64.toNat % n
    let p := cells[i]!
    let q := cells[j]!
    if i != j && p.y * q.y > 0.0 then
      tested := tested + 1
      let ua := 0.5 * (1.0/Float.sqrt (p.x*p.x + p.y*p.y) + 1.0/Float.sqrt (q.x*q.x + q.y*q.y))
      let ub := 0.5 * (1.0/Float.sqrt ((p.x-c.d)*(p.x-c.d) + p.y*p.y)
        + 1.0/Float.sqrt ((q.x-c.d)*(q.x-c.d) + q.y*q.y))
      match ofU c.d ua ub (if p.y > 0.0 then 1.0 else -1.0) with
      | some (x, y) => if !(inK (stAt c x y)) then bad := bad + 1
      | none => bad := bad + 1
  return (tested, bad, g)

-- mode "ucx": kind 0: m = 1 triangles; kind 1: one-sided random m; kind 2: two-sided random m
def runUcx (kind m n seed : Nat) : IO Unit := do
  let mut g := Rng.mk' seed
  let mut cfgs := 0
  let mut convex := 0
  let mut totT := 0
  let mut totB := 0
  let mut worst := 0.0
  for it in [0:n] do
    let (lc, g1) := randLC g (if kind == 0 then 1 else m) (kind != 2)
    g := g1
    let cells := if kind == 2 then rasterK lc (-10.0) 12.0 (-12.0) 12.0 220 240
                 else rasterK lc (-10.0) 12.0 (-14.0) (-0.004) 260 200
    if cells.size >= 40 then
      cfgs := cfgs + 1
      let (t, b, g2) := ucxTest lc cells g 3000
      g := g2
      totT := totT + t
      totB := totB + b
      if b == 0 then convex := convex + 1
      let fr := b.toFloat / (max t 1).toFloat
      if fr > worst then
        worst := fr
        IO.println (s!"  #{it} K cells={cells.size} pairs={t} midpoint outside K: {b}" ++
          s!"  {lcLine lc 1.0 1.0}")
  IO.println (s!"ucx: kind={kind} m={if kind == 0 then 1 else m}" ++
    s!" configs with K>=40 cells: {cfgs}; with no failing pair: {convex};" ++
    s!" pairs={totT} failing={totB}; worst fraction={fmt worst}")

-- =====================================================================================
-- Part E: Hess_u P = J^{-T} H J^{-1} (H = Hessian of f at the charges F(x), J = du/dx).
-- Tests: (a) for fixed e, is u -> e^T Hess_u P e convex along u-segments?
--        (b) is u -> lambda_max(Hess_u P) convex along u-segments?
-- =====================================================================================

def uQuad (c : LC) (x y e1 e2 : Float) : Float :=
  let s := stAt c x y
  let ra2 := x*x + y*y
  let ra3 := ra2 * Float.sqrt ra2
  let xb := x - c.d
  let rb2 := xb*xb + y*y
  let rb3 := rb2 * Float.sqrt rb2
  let j11 := -x/ra3
  let j12 := -y/ra3
  let j21 := -xb/rb3
  let j22 := -y/rb3
  let det := j11*j22 - j12*j21
  let v1 := ( j22*e1 - j12*e2)/det
  let v2 := (-j21*e1 + j11*e2)/det
  s.hxx*v1*v1 + 2.0*s.hxy*v1*v2 + s.hyy*v2*v2

def uLmax (c : LC) (x y : Float) : Float :=
  let b11 := uQuad c x y 1.0 0.0
  let b22 := uQuad c x y 0.0 1.0
  let b12 := (uQuad c x y 1.0 1.0 - b11 - b22) / 2.0
  (b11 + b22 + Float.sqrt ((b11 - b22)*(b11 - b22) + 4.0*b12*b12)) / 2.0

def uOf (c : LC) (x y : Float) : Float × Float :=
  (1.0/Float.sqrt (x*x + y*y), 1.0/Float.sqrt ((x - c.d)*(x - c.d) + y*y))

-- kind 0: m = 1 far side; kind 1: one-sided m; kind 2: two-sided m (points on the side eta < 0)
def runMcx (kind m n seed : Nat) : IO Unit := do
  let mut g := Rng.mk' seed
  let mut tA := 0
  let mut badA := 0
  let mut tAK := 0
  let mut badAK := 0
  let mut tB := 0
  let mut badB := 0
  let mut tBK := 0
  let mut badBK := 0
  let mut tBn := 0
  let mut badBn := 0
  for _ in [0:n] do
    let (lc, g1) := randLC g (if kind == 0 then 1 else m) (kind != 2)
    g := g1
    for _ in [0:400] do
      let (a1, g2) := g.next
      let (b1, g3) := g2.next
      let (a2, g4) := g3.next
      let (b2, g5) := g4.next
      let (th, g6) := g5.next
      g := g6
      let x1 := -8.0 + 18.0 * a1
      let y1 := -(0.01 + 10.0 * b1)
      -- second point near the first half of the time
      let x2 := if th < 0.5 then -8.0 + 18.0 * a2 else x1 + 0.6 * (a2 - 0.5)
      let y2 := if th < 0.5 then -(0.01 + 10.0 * b2) else min (-0.005) (y1 + 0.6 * (b2 - 0.5))
      let (u1a, u1b) := uOf lc x1 y1
      let (u2a, u2b) := uOf lc x2 y2
      match ofU lc.d (0.5*(u1a+u2a)) (0.5*(u1b+u2b)) (-1.0) with
      | none => pure ()
      | some (xm, ym) =>
        let ang := 3.141592653589793 * th * 2.0
        let e1 := Float.cos ang
        let e2 := Float.sin ang
        let q1 := uQuad lc x1 y1 e1 e2
        let q2 := uQuad lc x2 y2 e1 e2
        let qm := uQuad lc xm ym e1 e2
        let sc := Float.abs q1 + Float.abs q2 + Float.abs qm
        let k1 := inK (stAt lc x1 y1)
        let k2 := inK (stAt lc x2 y2)
        tA := tA + 1
        if qm > 0.5*(q1+q2) + 1e-9*sc then badA := badA + 1
        if k1 && k2 then
          tAK := tAK + 1
          if qm > 0.5*(q1+q2) + 1e-9*sc then badAK := badAK + 1
        let l1 := uLmax lc x1 y1
        let l2 := uLmax lc x2 y2
        let lm := uLmax lc xm ym
        let sl := Float.abs l1 + Float.abs l2 + Float.abs lm
        tB := tB + 1
        if lm > 0.5*(l1+l2) + 1e-9*sl then badB := badB + 1
        if k1 && k2 then
          tBK := tBK + 1
          if lm > 0.5*(l1+l2) + 1e-9*sl then badBK := badBK + 1
          -- the consequence used: midpoint of two K points has lambda_max < 0
          tBn := tBn + 1
          if lm >= 0.0 then badBn := badBn + 1
  IO.println (s!"mcx kind={kind} m={if kind == 0 then 1 else m} configs={n}:" ++
    s!" (a) e.He midpoint-convex in u: all segments {badA}/{tA} fail," ++
    s!" segments with ends in K {badAK}/{tAK} fail;" ++
    s!" (b) lambda_max midpoint-convex: all {badB}/{tB} fail, ends in K {badBK}/{tBK} fail;" ++
    s!" midpoint of two K points outside K: {badBn}/{tBn}")

-- =====================================================================================
-- Part F: convexity of K in the coordinates (r_a^p, r_b^p) (p = 0: logarithms).
-- =====================================================================================
def powc (p r : Float) : Float := if p == 0.0 then Float.log r else Float.exp (p * Float.log r)
def ipowc (p v : Float) : Float :=
  if p == 0.0 then Float.exp v else (if v <= 0.0 then -1.0 else Float.exp (Float.log v / p))

def pcxTest (c : LC) (cells : Array KCell) (g : Rng) (np : Nat) (p : Float) :
    Nat × Nat × Rng := Id.run do
  let n := cells.size
  let mut g := g
  let mut bad := 0
  let mut tested := 0
  for _ in [0:np] do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    g := g2
    let i := (a * n.toFloat).toUInt64.toNat % n
    let j := (b * n.toFloat).toUInt64.toNat % n
    let s := cells[i]!
    let q := cells[j]!
    if i != j && s.y * q.y > 0.0 then
      tested := tested + 1
      let va := 0.5 * (powc p (Float.sqrt (s.x*s.x + s.y*s.y))
        + powc p (Float.sqrt (q.x*q.x + q.y*q.y)))
      let vb := 0.5 * (powc p (Float.sqrt ((s.x-c.d)*(s.x-c.d) + s.y*s.y))
        + powc p (Float.sqrt ((q.x-c.d)*(q.x-c.d) + q.y*q.y)))
      let ra := ipowc p va
      let rb := ipowc p vb
      if ra <= 0.0 || rb <= 0.0 then bad := bad + 1
      else
        match ofU c.d (1.0/ra) (1.0/rb) (if s.y > 0.0 then 1.0 else -1.0) with
        | some (x, y) => if !(inK (stAt c x y)) then bad := bad + 1
        | none => bad := bad + 1
  return (tested, bad, g)

def runPcx (kind m n seed : Nat) : IO Unit := do
  let ps : Array Float := #[-3.0, -2.0, -1.0, -0.5, 0.0, 0.5, 1.0, 2.0, 3.0]
  let mut g := Rng.mk' seed
  let mut cfgs := 0
  let mut tot : Array Nat := Array.replicate ps.size 0
  let mut bad : Array Nat := Array.replicate ps.size 0
  let mut cfgBad : Array Nat := Array.replicate ps.size 0
  for _ in [0:n] do
    let (lc, g1) := randLC g (if kind == 0 then 1 else m) (kind != 2)
    g := g1
    let cells := if kind == 2 then rasterK lc (-10.0) 12.0 (-12.0) 12.0 220 240
                 else rasterK lc (-10.0) 12.0 (-14.0) (-0.004) 260 200
    if cells.size >= 40 then
      cfgs := cfgs + 1
      for k in [0:ps.size] do
        let (t, b, g2) := pcxTest lc cells g 2000 ps[k]!
        g := g2
        tot := tot.set! k (tot[k]! + t)
        bad := bad.set! k (bad[k]! + b)
        if b > 0 then cfgBad := cfgBad.set! k (cfgBad[k]! + 1)
  IO.println (s!"pcx kind={kind} m={if kind == 0 then 1 else m}" ++
    s!" configs with K>=40 cells: {cfgs}; exponents p = {ps}")
  IO.println s!"   pairs = {tot}"
  IO.println s!"   failing pairs = {bad}"
  IO.println s!"   configs with a failing pair = {cfgBad}"

-- =====================================================================================
-- Part G: f restricted to the semicircles centred on the line ab (the geodesics of the
-- half-plane; straight lines in t = (r_a^2, r_b^2)).  Count local maxima along them.
-- =====================================================================================
def fAt (c : LC) (al be x y : Float) : Float :=
  let j := pjet c x y
  j.p - al / Float.sqrt (x*x + y*y) - be / Float.sqrt ((x - c.d)*(x - c.d) + y*y)

-- number of interior local maxima of f on the semicircle centre (o,0), radius rho, side sgn
def geoMax (c : LC) (al be o rho sgn : Float) (ns : Nat) : Nat := Id.run do
  let mut cnt := 0
  let mut f0 := 0.0
  let mut f1 := 0.0
  for i in [0:ns] do
    let th := 3.141592653589793 * (i.toFloat + 0.5) / ns.toFloat
    let v := fAt c al be (o + rho * Float.cos th) (sgn * rho * Float.sin th)
    if i >= 2 && f1 > f0 && f1 > v then cnt := cnt + 1
    f0 := f1
    f1 := v
  return cnt

-- kind 1: one-sided (all positive sites in eta > 0, semicircles in eta < 0); kind 2: two-sided
def runGeo (kind m n seed : Nat) : IO Unit := do
  let mut g := Rng.mk' seed
  let mut histK : Array Nat := Array.replicate 6 0
  let mut histR : Array Nat := Array.replicate 6 0
  let mut shown := 0
  for it in [0:n] do
    let (lc, g1) := randLC g m (kind == 1)
    g := g1
    let cells := rasterK lc (-10.0) 12.0 (-14.0) (-0.004) 130 100
    for tt in [0:6] do
      let (a, g2) := g.next
      let (b, g3) := g2.next
      g := g3
      -- targets: three from K cells (if any), three random
      let fromK := tt < 3 && cells.size > 0
      let (al, be) :=
        if fromK then
          let cl := cells[(a * cells.size.toFloat).toUInt64.toNat % cells.size]!
          (cl.al, cl.be)
        else (Float.exp (-4.0 + 6.0 * a), Float.exp (-4.0 + 6.0 * b))
      for _ in [0:120] do
        let (u, g4) := g.next
        let (v, g5) := g4.next
        g := g5
        let o := -6.0 + 14.0 * u
        let rho := Float.exp (Float.log 0.05 + v * (Float.log 12.0 - Float.log 0.05))
        let k := min (geoMax lc al be o rho (-1.0) 1200) 5
        if fromK then histK := histK.set! k (histK[k]! + 1)
        else histR := histR.set! k (histR[k]! + 1)
        if k >= 2 && shown < 12 then
          shown := shown + 1
          IO.println (s!"  #{it} {k} local maxima on the semicircle centre {fmt o}" ++
            s!" radius {fmt rho}; fromK={fromK}  {lcLine lc al be}")
  IO.println (s!"geo kind={kind} m={m} configs={n}: local maxima of f on lower semicircles" ++
    s!" centred on ab; targets F(K cell): counts 0..5 = {histK}; random targets: {histR}")

-- =====================================================================================
-- Part H: u-convexity of K with a zoom on the bounding box of K (one-sided configurations).
-- =====================================================================================
def bboxOf (cells : Array KCell) : Float × Float × Float × Float := Id.run do
  let mut x0 := 1e300
  let mut x1 := -1e300
  let mut y0 := 1e300
  let mut y1 := -1e300
  for c in cells do
    x0 := min x0 c.x
    x1 := max x1 c.x
    y0 := min y0 c.y
    y1 := max y1 c.y
  return (x0, x1, y0, y1)

-- kind 0: m = 1; kind 1: one-sided m.  Sites: xi in [-3,5], eta = exp(U(log 0.02, log 6)).
def randLC2 (g : Rng) (m : Nat) : LC × Rng := Id.run do
  let mut g := g
  let mut px : Array Float := #[]
  let mut py : Array Float := #[]
  let mut q : Array Float := #[]
  for _ in [0:m] do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    let (t, g3) := g2.next
    g := g3
    px := px.push (-4.0 + 10.0 * a)
    py := py.push (Float.exp (Float.log 0.02 + b * (Float.log 6.0 - Float.log 0.02)))
    q := q.push (Float.exp (-3.0 + 6.0 * t))
  return ({ d := 2.0, px, py, q }, g)

def runUcz (m n seed : Nat) : IO Unit := do
  let mut g := Rng.mk' seed
  let mut cfgs := 0
  let mut noK := 0
  let mut convex := 0
  let mut totT := 0
  let mut totB := 0
  let mut minCells := 1000000
  for it in [0:n] do
    let (lc, g1) := randLC2 g m
    g := g1
    let coarse := rasterK lc (-14.0) 16.0 (-24.0) (-0.0005) 300 300
    if coarse.size == 0 then noK := noK + 1
    else
      let (x0, x1, y0, y1) := bboxOf coarse
      let hx := 30.0 / 300.0
      let hy := 24.0 / 300.0
      let cells :=
        rasterK lc (x0 - 2.0*hx) (x1 + 2.0*hx) (y0 - 2.0*hy) (min (-1e-6) (y1 + 2.0*hy)) 240 240
      if cells.size >= 100 then
        cfgs := cfgs + 1
        minCells := min minCells cells.size
        let (t, b, g2) := ucxTest lc cells g 4000
        g := g2
        totT := totT + t
        totB := totB + b
        if b == 0 then convex := convex + 1
        else IO.println s!"  #{it} K cells={cells.size} pairs={t} failing={b}  {lcLine lc 1.0 1.0}"
  IO.println (s!"ucz: one-sided m={m} configs={n} seed={seed}:" ++
    s!" no K cell in the coarse raster: {noK}; tested (>=100 fine cells): {cfgs};" ++
    s!" u-convex (no failing pair): {convex}; pairs={totT} failing={totB};" ++
    s!" smallest K = {minCells} cells")

-- =====================================================================================
-- Part I: (1) check of the edge-weight form of the u-Hessian; (2) positive charges in the
-- plane PI' (through the line ab, perpendicular to PI): sheets and u-convexity on eta < 0.
-- =====================================================================================

-- second derivatives of G in t = (r_a^2, r_b^2) on eta < 0, in-plane sites; returns
-- (Ga, Gb, Gab, Gac, Gbc) with Gac, Gbc from Euler's relation (y_c = 1)
def gT (c : LC) (x y : Float) : Float × Float × Float × Float × Float := Id.run do
  let d := c.d
  let r := Float.abs y
  let sg := if y < 0.0 then 1.0 else -1.0     -- |x-p|^2 = S + 2 sg eta_k r
  let ta := x*x + y*y
  let tb := (x-d)*(x-d) + y*y
  let ra := (1.0 - x/d) / (2.0*r)
  let rb := (x/d) / (2.0*r)
  let raa := (-1.0/(2.0*d*d) - 2.0*ra*ra) / (2.0*r)
  let rab := ( 1.0/(2.0*d*d) - 2.0*ra*rb) / (2.0*r)
  let rbb := (-1.0/(2.0*d*d) - 2.0*rb*rb) / (2.0*r)
  let mut ga := 0.0
  let mut gb := 0.0
  let mut gaa := 0.0
  let mut gab := 0.0
  let mut gbb := 0.0
  for k in [0:c.m] do
    let q := c.q[k]!
    let th := c.px[k]! / d
    let e := sg * c.py[k]!
    let dx := x - c.px[k]!
    let dy := y - c.py[k]!
    let l := dx*dx + dy*dy
    let la := (1.0 - th) + 2.0*e*ra
    let lb := th + 2.0*e*rb
    let l32 := l * Float.sqrt l
    let l52 := l32 * l
    ga := ga - 0.5*q*la/l32
    gb := gb - 0.5*q*lb/l32
    gaa := gaa + q*(0.75*la*la/l52 - 0.5*(2.0*e*raa)/l32)
    gab := gab + q*(0.75*la*lb/l52 - 0.5*(2.0*e*rab)/l32)
    gbb := gbb + q*(0.75*lb*lb/l52 - 0.5*(2.0*e*rbb)/l32)
  let gac := -1.5*ga - ta*gaa - tb*gab
  let gbc := -1.5*gb - ta*gab - tb*gbb
  return (ga, gb, gab, gac, gbc)

def runEdge (m n seed : Nat) : IO Unit := do
  let mut g := Rng.mk' seed
  let mut pts := 0
  let mut inKn := 0
  let mut mism := 0
  let mut orth := 0      -- points with all three mixed derivatives positive
  let mut orthOut := 0   -- ... that are not in K (must be 0)
  let mut maxCh := 0.0
  for _ in [0:n] do
    let (lc, g1) := randLC g m false
    g := g1
    for _ in [0:400] do
      let (a, g2) := g.next
      let (b, g3) := g2.next
      let (s, g4) := g3.next
      g := g4
      let x := -6.0 + 14.0 * a
      let y := (if s < 0.5 then -1.0 else 1.0)
        * Float.exp (Float.log 0.02 + b * (Float.log 9.0 - Float.log 0.02))
      let st := stAt lc x y
      let (ga, gb, gab, gac, gbc) := gT lc x y
      let ta := x*x + y*y
      let tb := (x-lc.d)*(x-lc.d) + y*y
      let ea := tb * gbc
      let eb := ta * gac
      let ec := ta * tb * gab
      let e2 := ea*eb + eb*ec + ec*ea
      let e1 := ea + eb + ec
      let crit := e2 > 0.0 && e1 > 0.0
      let hk := st.tr < 0.0 && st.det > 0.0
      pts := pts + 1
      if hk then inKn := inKn + 1
      -- ignore razor-edge cases
      let margin := Float.abs st.det / (st.tr*st.tr + 1e-300)
      if crit != hk && margin > 1e-9 then mism := mism + 1
      if gab > 0.0 && gac > 0.0 && gbc > 0.0 then
        orth := orth + 1
        if !hk then orthOut := orthOut + 1
      let al2 := -2.0 * ta * Float.sqrt ta * ga
      let be2 := -2.0 * tb * Float.sqrt tb * gb
      maxCh := max maxCh (Float.abs (al2 - st.al) / (Float.abs st.al + Float.abs st.be + 1e-300))
      maxCh := max maxCh (Float.abs (be2 - st.be) / (Float.abs st.al + Float.abs st.be + 1e-300))
  IO.println (s!"edge: m={m} configs={n} points={pts} (both half-planes);" ++
    s!" Hessian negative definite at {inKn};" ++
    s!" mismatches between [e2(E)>0 and e1(E)>0] and [tr<0 and det>0]: {mism};" ++
    s!" points with G_ab,G_ac,G_bc>0: {orth}, of which not negative definite: {orthOut};" ++
    s!" max rel. error of (alpha,beta) = -2 t^(3/2) grad_t G: {maxCh}")

-- sheets by Newton only (no census): distinct converged maxima for the charges of a K cell
def overlapN (c : LC) (cells : Array KCell) (nT nS : Nat) :
    Nat × Float × Float × Array (Float × Float) := Id.run do
  let n := cells.size
  if n == 0 then return (0, 0.0, 0.0, #[])
  let stT := max 1 (n / nT)
  let stS := max 1 (n / nS)
  let mut best := 1
  let mut bal := cells[0]!.al
  let mut bbe := cells[0]!.be
  let mut bpts : Array (Float × Float) := #[]
  let mut it := 0
  while it < n do
    let t := cells[it]!
    let mut found : Array (Float × Float) := #[]
    let mut starts : Array (Float × Float) := #[(t.x, t.y)]
    let mut is := 0
    while is < n do
      starts := starts.push (cells[is]!.x, cells[is]!.y)
      is := is + stS
    for (sx, sy) in starts do
      match newtonMax c t.al t.be sx sy with
      | some (x, y) =>
        if y < 0.0 then
          let s := stAt c x y
          -- keep only clearly nondegenerate maxima
          if s.det > 1e-7 * s.tr * s.tr then
            let mut isNew := true
            for (fx, fy) in found do
              if Float.abs (fx - x) + Float.abs (fy - y) < 1e-3 * (1.0 + Float.abs x + Float.abs y)
                  then isNew := false
            if isNew then found := found.push (x, y)
      | none => pure ()
    if found.size > best then
      best := found.size
      bal := t.al
      bbe := t.be
      bpts := found
    it := it + stT
  return (best, bal, bbe, bpts)

-- kind 0: charges anywhere in PI' (xi in [-3,5], height in [0.05,4]);
-- kind 1: only in the three "lunes" (outside the region over the segment and outside the sphere);
-- kind 2: only in the region over the segment and outside the sphere (P concave in u everywhere)
def randOff (g : Rng) (m kind : Nat) : LC × Rng := Id.run do
  let mut g := g
  let mut px : Array Float := #[]
  let mut py : Array Float := #[]
  let mut pz : Array Float := #[]
  let mut q : Array Float := #[]
  let mut cnt := 0
  let mut guard := 0
  while cnt < m && guard < 10000 do
    guard := guard + 1
    let (a, g1) := g.next
    let (b, g2) := g1.next
    let (t, g3) := g2.next
    g := g3
    let x := -3.0 + 8.0 * a
    let h := Float.exp (Float.log 0.05 + b * (Float.log 4.0 - Float.log 0.05))
    let good := x > 0.0 && x < 2.0 && h*h > x*(2.0 - x)
    if kind == 0 || (kind == 1 && !good) || (kind == 2 && good) then
      px := px.push x
      py := py.push 0.0
      pz := pz.push h
      q := q.push (Float.exp (-3.0 + 6.0 * t))
      cnt := cnt + 1
  return ({ d := 2.0, px, py, q, pz }, g)

def offLine (c : LC) : String := Id.run do
  let mut s := ""
  for k in [0:c.m] do
    s := s ++ s!" [xi={fmt c.px[k]!} height={fmt c.pz[k]!} q={fmt c.q[k]!}]"
  return s

def runOff (kind m n seed : Nat) : IO Unit := do
  let mut g := Rng.mk' seed
  let mut hist : Array Nat := Array.replicate 6 0
  let mut noK := 0
  let mut cvx := 0
  let mut tested := 0
  let mut totT := 0
  let mut totB := 0
  for it in [0:n] do
    let (lc, g1) := randOff g m kind
    g := g1
    let coarse := rasterK lc (-14.0) 16.0 (-24.0) (-0.0005) 240 240
    if coarse.size == 0 then
      noK := noK + 1
      hist := hist.set! 0 (hist[0]! + 1)
    else
      let (x0, x1, y0, y1) := bboxOf coarse
      let hx := 30.0 / 240.0
      let hy := 24.0 / 240.0
      let cells :=
        rasterK lc (x0 - 2.0*hx) (x1 + 2.0*hx) (y0 - 2.0*hy) (min (-1e-6) (y1 + 2.0*hy)) 150 150
      let (best, al, be, pts) := overlapN lc cells 50 40
      let k := min best 5
      hist := hist.set! k (hist[k]! + 1)
      if best >= 2 then
        IO.println (s!"  HIT #{it}: {best} maxima in eta<0 for alpha={fmt al} beta={fmt be}" ++
          s!" at {pts.map (fun (p : Float × Float) => (fmt p.1, fmt p.2))}; charges{offLine lc}")
      if cells.size >= 100 then
        tested := tested + 1
        let (t, b, g2) := ucxTest lc cells g 3000
        g := g2
        totT := totT + t
        totB := totB + b
        if b == 0 then cvx := cvx + 1
  IO.println (s!"off: kind={kind} m={m} configs={n} seed={seed}:" ++
    s!" histogram of max sheets in eta<0 (0..5) = {hist}; no K: {noK};" ++
    s!" K u-convex (midpoint test) in {cvx} of {tested}; pairs={totT} failing={totB}")

def getF (args : List String) (i : Nat) (dflt : Float) : Float :=
  match args[i]? with
  | some s => (parseFloat s).getD dflt
  | none => dflt

def getN (args : List String) (i : Nat) (dflt : Nat) : Nat :=
  (args[i]? >>= String.toNat?).getD dflt

end Max.Hypotheses.PolyMax.Scratch.Maxima.Sheets.ChargeMap

open Max.Hypotheses.PolyMax.Scratch.Maxima.Sheets.ChargeMap in
def main (args : List String) : IO Unit := do
  match args[0]? with
  | some "id" => runId args[1]! (getN args 2 0) (getN args 3 20000) (getN args 4 1)
  | some "p2" => runP2 (getN args 1 200) (getN args 2 1) (getN args 3 3)
  | some "loc" => runLoc (getN args 1 20000) (getN args 2 1)
  | some "side" =>
    runSide (getN args 1 0 == 0) (getN args 2 2) (getN args 3 200) (getN args 4 1)
      (getN args 5 220) (getN args 6 240)
  | some "ovf" =>
    runOvf args[1]! (getN args 2 0) (getF args 3 (-10.0)) (getF args 4 12.0)
      (getF args 5 (-12.0)) (getF args 6 12.0) (getN args 7 400) (getN args 8 400)
  | some "ovc" => runOvc (args.drop 4) (getN args 1 300) (getN args 2 300) (getF args 3 8.0)
  | some "fam" =>
    runFam (if getN args 1 0 == 0 then 1.0 else -1.0) (getN args 2 200) (getN args 3 140)
  | some "ucx" => runUcx (getN args 1 0) (getN args 2 2) (getN args 3 100) (getN args 4 1)
  | some "mcx" => runMcx (getN args 1 0) (getN args 2 2) (getN args 3 100) (getN args 4 1)
  | some "pcx" => runPcx (getN args 1 0) (getN args 2 2) (getN args 3 100) (getN args 4 1)
  | some "geo" => runGeo (getN args 1 1) (getN args 2 2) (getN args 3 40) (getN args 4 1)
  | some "ucz" => runUcz (getN args 1 1) (getN args 2 50) (getN args 3 1)
  | some "edge" => runEdge (getN args 1 2) (getN args 2 50) (getN args 3 1)
  | some "off" => runOff (getN args 1 0) (getN args 2 2) (getN args 3 50) (getN args 4 1)
  | _ =>
    IO.println ("modes: id FILE idx starts seed | p2 N seed m | loc N seed" ++
      " | side MODE m N seed nx ny | ovf FILE idx x0 x1 y0 y1 nx ny | ovc nx ny box FILES.." ++
      " | fam MODE nx ny | ucx KIND m N seed | mcx KIND m N seed | pcx KIND m N seed" ++
      " | geo KIND m N seed | ucz m N seed | edge m N seed | off KIND m N seed")
