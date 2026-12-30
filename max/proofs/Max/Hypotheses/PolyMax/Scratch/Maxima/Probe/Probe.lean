/-! # Probe: a structural hunt for counterexamples to M ≤ m, (S1) and (S2)

Lean `Float` program, evidence only. Sites in the plane: `a = (-1, 0)` carries `-α`, `b = (1, 0)`
carries `-β`, the other sites are positive; `f = Σ c_j / |x - p_j|`. Records are read as rows
`x y z q` or as `CFG` lines (negative sites first) and normalised by a similarity so that the
two negative sites go to `(-1, 0)` and `(1, 0)`.

Two independent tools:

- the planar census (`cen`): damped Newton from log-polar rings at every site, random starts in
  a disc, far rings, and a second pass of small rings around every point found; polished Newton
  (8 consecutive iterates with `|grad f| ≤ 1e-13 Σ|c|/r²`); every point gets a Kantorovich
  certificate (ball of radius `2η` with `η = |H⁻¹ g| + |H⁻¹| 1e-14 Σ|c|/r²`, Lipschitz constant of
  the Hessian `Σ |c| 6 / (d - 2η)⁴`, `h = β L η < 1/4`, and the sign pattern of the Hessian kept
  on the ball; `rad = -1` when it fails); counts by side of the line ab; planar Poincaré-Hopf
  `S = M + N + m + 1`; for every pair of maxima the dip of `f` along the segment between them,
  relative to `Σ|c|/r`.
- the pole scan: for a background and a pole `p`, the maxima of `f_q = f + q / |x - p|` for all
  `q > 0` at once, as the max-arcs of the ridge set of `f` on the circles about `p` (claims P1 to
  P4 of the round-two report `max.uQiZQVNJ`): on each circle the sign changes `+` to `-` of
  `∂_θ f`, refined by bisection, kept when `Q = r² ∂_r f > 0` and
  `Hess f + (Q / r³)(3 e eᵀ - I) < 0`; points are linked across radii by nearest angle (at most
  0.3). Radii: geometric with ratio `RATIO` from `10⁻³` times the distance to the nearest site,
  plus 51 radii about the distance of every critical point of the background (offsets `10⁻³ l` to
  `2 l`, `l` half the distance to the nearest other critical point or site); angles: `NTH`
  uniform, plus 121 in a window of half-width `4 l / r` about every critical point the circle
  passes within `3 l` of. `N±(q)` is the number of arcs with at least three points whose
  `Q`-range contains `q` and whose point at `q` lies in `H±`. The scan can only undercount.

Objectives (in `log q`, positive exactly when the target is met by the scanned arcs; `-100 - 10 k`
when `k` arcs are missing): `s2 K`: K arcs in `H+` over one `q`; `s1`: an arc in `H+` and one in
`H-` over one `q`; `tot K`: K arcs over one `q`.

Subcommands (`FILE` a record, `IDX` the index of its `CFG` line, 0 for rows):

- `cen FILE IDX S SEED`: census, `S` random starts.
- `arcs FILE IDX PX PY NTH RATIO`: the arcs of the pole `(PX, PY)` and `max N±(q)`.
- `grid FILE IDX X0 X1 Y0 Y1 NX NY NTH RATIO TARGET K`: objective over a grid of poles.
- `axis FILE IDX NTH RATIO S`: poles on both descending half-axes of every planar saddle at 40
  distances (`0.02` to `30` times the distance to the nearest site); s2 with
  `K = m₊ + [p ∈ H+] + 2` (a violation of (S2)), s1, and tot with `K = m + 2`; histogram of
  `max N₊ - K + 4` (3: the bound stays tight, 4: violation).
- `cross FILE IDX NTH RATIO`: poles on a 5 × 5 grid (step 3% of the distance) about every
  crossing in `H+` of the descending lines of two planar saddles with `l₂ < |l₁| / 2`; s2 with
  `K = m₊ + 3`.
- `crossrand N SEED NFAR NTH RATIO`: the same on `N` random far backgrounds (`NFAR` positive
  sites in `H-`, `α = 1`, a maximum planted in `H+` by the charge map), `K = 3`.
- `symrand N SEED NFAR NTH RATIO`: symmetric far backgrounds (`α = β`, a site on the axis
  `x = 0` and mirror pairs, a maximum planted on the axis); poles on the axis where the
  descending line of an off-axis saddle meets it (15 positions within 30%); counts the arcs that
  leave the axis; s2 with `K = 3`.
- `s1rand N SEED NTH RATIO`: two-sided configurations (one or two positive sites on each side),
  a maximum planted in `H+`, poles on both descending half-axes of every saddle in `H-`; s1.
- `climb FILE IDX PX PY TARGET K STEPS SEED NTH RATIO FIX`: random climb of the objective over
  the positive sites (positions and log charges, sides kept), `log α`, `log β` and the pole;
  `FIX = 1` keeps the background and moves only the pole. Every configuration with a positive
  objective is printed as a `CFG` line with the pole charged at the middle of its window and
  checked by two censuses.
- `casc FILE IDX ROUNDS S NTH RATIO OUT`: the bump-gadget cascade on the side `H+`: each round
  takes the pole on a descending saddle axis in `H+` with the widest window keeping the bound
  tight (`N₊ = m₊ + 1` after the step) and writes the new bed `OUT_r<round>.txt`; it reports
  the best excess objective (`K = m₊ + 3`) of every round.
- `pit N SEED SCALE W`: local models `P(ξ) - W / |ξ|` with `P` a random cubic polynomial
  (cubic coefficients in `[-1, 1]`, quadratic `SCALE`, linear `SCALE²`) without a local maximum;
  `W = 1` a weak negative charge, `W = -1` a weak positive one; histogram of the number of
  maxima.
- `corner N SEED SCALE S0 QUART`: the corner model of claim C of the report, `P - 1/|ξ|` with
  `P` the collinear cubic `c₁ (x³ - (3/2) x y²)` (or, `QUART = 1`, the collinear quartic
  `±(x⁴/24 - x² y²/8 + y⁴/64)` with a small collinear cubic), a quadratic part with
  `h₁ + 2 h₃ = s₀ ∈ [0, S0 · scale]` and free `h₂`, `l`; maxima on each side of `y = 0`.
- `mirror FILE IDX OUT`: writes the normalised record reflected in the line ab.

Compile from `proofs/`, binary under `$TMPDIR`:
`lake env lean -c $TMPDIR/probe.c Max/Hypotheses/PolyMax/Scratch/Maxima/Probe/Probe.lean` and
`$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin/leanc -O2 $TMPDIR/probe.c -o
$TMPDIR/probe`.
-/


namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Probe.Probe

@[noinline] def z0 : Float := 0.0
@[noinline] def z1 : Float := 1.0
@[noinline] def z2 : Float := 2.0
@[noinline] def z3 : Float := 3.0
@[noinline] def z6 : Float := 6.0
@[noinline] def zH : Float := 0.5
@[noinline] def zTwoPi : Float := 6.283185307179586
@[noinline] def zPi : Float := 3.141592653589793
@[noinline] def zTol : Float := 1e-13
@[noinline] def zEpsG : Float := 1e-14
@[noinline] def zBig : Float := 1e300
@[noinline] def zNeg : Float := -100.0

/-- Decimal form with 17 significant digits (`Float.toString` keeps only six decimals). -/
def fs (x : Float) : String := Id.run do
  if x.isNaN then return "nan"
  if x.isInf then return (if x > 0.0 then "inf" else "-inf")
  if x == 0.0 then return "0"
  let a := x.abs
  let mut e := (Float.log10 a).floor
  let mut m := a / Float.pow 10.0 e
  if m >= 10.0 then m := m / 10.0; e := e + 1.0
  if m < 1.0 then m := m * 10.0; e := e - 1.0
  let mut d := (m * 1e16).round.toUInt64
  if d >= 100000000000000000 then d := d / 10; e := e + 1.0
  let s := toString d
  let body := String.ofList (s.toList.take 1) ++ "." ++ String.ofList (s.toList.drop 1)
  let ei : Int := if e < 0.0 then -((-e).toUInt64.toNat : Int) else (e.toUInt64.toNat : Int)
  return (if x < 0.0 then "-" else "") ++ body ++ "e" ++ toString ei

instance (priority := high) floatToString17 : ToString Float := ⟨fs⟩

/-- Print a line and flush, so that logs of long runs can be read while they run. -/
def say (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

structure Site where
  x : Float
  y : Float
  q : Float
deriving Inhabited

/-! ## Parsing -/

def digitsNat (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else
  cs.foldl (fun a c => a.bind fun n => if c.isDigit then some (10*n + (c.toNat - 48)) else none)
    (some 0)

def numOf (cs : List Char) : Option Float := Id.run do
  let (ng, cs) := match cs with
    | '-' :: t => (true, t) | '+' :: t => (false, t) | t => (false, t)
  let mant := cs.takeWhile (fun c => c != 'e' && c != 'E')
  let ex := cs.dropWhile (fun c => c != 'e' && c != 'E')
  let ip := mant.takeWhile (· != '.')
  let fp := (mant.dropWhile (· != '.')).drop 1
  let some M := digitsNat (ip ++ fp) | return none
  let e : Option Int := match ex with
    | [] => some 0
    | _ :: '-' :: d => (digitsNat d).map (fun n => -(Int.ofNat n))
    | _ :: '+' :: d => (digitsNat d).map Int.ofNat
    | _ :: d => (digitsNat d).map Int.ofNat
  let some e := e | return none
  let k : Int := e - Int.ofNat fp.length
  let v := if k < 0 then Float.ofScientific M true k.natAbs
    else Float.ofScientific M false k.natAbs
  return some (if ng then -v else v)

def pf (s : String) : Float := (numOf s.toList).getD 0.0

def wordsOf (s : String) : List String :=
  (s.split (fun c => c == ' ' || c == '\t' || c == '\r')).toList.map (·.toString)
    |>.filter (· != "")

def groups4 : List Float → Array Site → Array Site
  | x :: y :: _ :: q :: t, acc => groups4 t (acc.push {x := x, y := y, q := q})
  | _, acc => acc

/-- The `IDX`-th `CFG` line of the text, or its rows `x y z q` when `IDX` is out of range. -/
def parseCfg (txt : String) (idx : Nat) : Array Site := Id.run do
  let mut rows : Array Site := #[]
  let mut cfgs : Array (Array Site) := #[]
  for l in (txt.splitOn "\n") do
    let l := (l.splitOn "#").headD ""
    let ws := wordsOf l
    match ws with
    | [] => pure ()
    | w :: t =>
      if w == "CFG" then
        cfgs := cfgs.push (groups4 (t.filterMap (fun s => numOf s.toList)) #[])
      else
        let nums := ws.filterMap (fun s => numOf s.toList)
        if nums.length == 4 then rows := rows.push {x := nums[0]!, y := nums[1]!, q := nums[3]!}
  if cfgs.size > idx then return cfgs[idx]! else return rows

/-- Similarity sending site 0 to `(-1, 0)` and site 1 to `(1, 0)`; charges unchanged. -/
def normalise (ss : Array Site) : Array Site :=
  let a := ss[0]!; let b := ss[1]!
  let mx := (a.x + b.x) / 2.0; let my := (a.y + b.y) / 2.0
  let dx := (b.x - a.x) / 2.0; let dy := (b.y - a.y) / 2.0
  let n2 := dx*dx + dy*dy
  ss.map fun s =>
    let ux := s.x - mx; let uy := s.y - my
    { x := (ux*dx + uy*dy) / n2, y := (uy*dx - ux*dy) / n2, q := s.q }

def cfgLine (ss : Array Site) : String := Id.run do
  let mut l := "CFG"
  for s in ss do l := l ++ s!" {s.x} {s.y} 0 {s.q}"
  return l

def rowsText (ss : Array Site) (comment : String) : String := Id.run do
  let mut l := s!"# {comment}\n"
  for s in ss do l := l ++ s!"{s.x} {s.y} 0 {s.q}\n"
  return l

/-! ## Random numbers -/

structure Rng where
  s : UInt64

def Rng.next (g : Rng) : Rng × Float :=
  let s := g.s * 6364136223846793005 + 1442695040888963407
  (⟨s⟩, (s >>> 11).toFloat / 9007199254740992.0)

def Rng.mk' (seed : Nat) : Rng := Id.run do
  let mut g : Rng := ⟨seed.toUInt64 * 2654435761 + 12345⟩
  for _ in [0:10] do g := (g.next).1
  return g

/-! ## Jets -/

structure Jet where
  f : Float
  gx : Float
  gy : Float
  hxx : Float
  hxy : Float
  hyy : Float
  w : Float
  wabs : Float
  sc : Float
  fabs : Float
  dn : Float
deriving Inhabited

def jet (ss : Array Site) (x y : Float) : Jet := Id.run do
  let mut f := z0; let mut gx := z0; let mut gy := z0
  let mut hxx := z0; let mut hxy := z0; let mut hyy := z0
  let mut w := z0; let mut wa := z0; let mut sc := z0; let mut fa := z0
  let mut dn := zBig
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
    w := w + s.q*ir3
    wa := wa + s.q.abs*ir3
    sc := sc + s.q.abs*ir*ir
    fa := fa + s.q.abs*ir
    if r < dn then dn := r
  return {f, gx, gy, hxx, hxy, hyy, w, wabs := wa, sc, fabs := fa, dn}

/-- Eigenvalues `(small, large)` of `[[a, b], [b, c]]`, the one of smaller modulus stably. -/
def eig2 (a b c : Float) : Float × Float :=
  let m := (a + c) * zH
  let d := Float.sqrt (((a - c) * zH)^2 + b*b)
  let det := a*c - b*b
  if m >= z0 then
    let l2 := m + d
    (if l2 == z0 then z0 else det / l2, l2)
  else
    let l1 := m - d
    (l1, det / l1)

/-- Unit eigenvector for the eigenvalue `l` of `[[a, b], [b, c]]`. -/
def evec (a b c l : Float) : Float × Float :=
  let (u, v) := if (a - l).abs > (c - l).abs then (-b, a - l) else (c - l, -b)
  let n := Float.sqrt (u*u + v*v)
  if n == z0 then (z1, z0) else (u / n, v / n)

/-! ## Census -/

def newton (ss : Array Site) (x0 y0 : Float) : Option (Float × Float) := Id.run do
  let mut x := x0; let mut y := y0
  let mut good := 0
  for _ in [0:400] do
    let j := jet ss x y
    if j.dn < 1e-12 then return none
    let gn := Float.sqrt (j.gx*j.gx + j.gy*j.gy)
    if gn <= zTol * j.sc then good := good + 1 else good := 0
    if good >= 8 then return some (x, y)
    let det := j.hxx*j.hyy - j.hxy*j.hxy
    let (dx, dy) :=
      if det.abs > 1e-300 then ((-j.hyy*j.gx + j.hxy*j.gy) / det, (j.hxy*j.gx - j.hxx*j.gy) / det)
      else (-j.gx / j.wabs, -j.gy / j.wabs)
    let st := Float.sqrt (dx*dx + dy*dy)
    let cap := 0.3 * j.dn + 0.1 * (Float.sqrt (x*x + y*y)) * (if j.dn > 1.0 then 1.0 else 0.0)
    let fac := if st > cap then cap / st else z1
    x := x + fac*dx; y := y + fac*dy
    if x.abs + y.abs > 1e7 then return none
  return none

structure Crit where
  x : Float
  y : Float
  kind : Nat      -- 0 max, 1 min, 2 saddle, 3 degenerate
  f : Float
  w : Float
  l1 : Float
  l2 : Float
  rad : Float     -- certified radius (2 η), or -1 if the certificate failed
  dn : Float
  fabs : Float
deriving Inhabited

def certify (ss : Array Site) (x y : Float) : Crit := Id.run do
  let j := jet ss x y
  let (l1, l2) := eig2 j.hxx j.hxy j.hyy
  let tolH := 1e-10 * j.wabs
  let kind := if l2 < -tolH then 0 else if l1 > tolH then 1
    else if l1 < -tolH && l2 > tolH then 2 else 3
  let det := j.hxx*j.hyy - j.hxy*j.hxy
  let lmin := if l1.abs < l2.abs then l1.abs else l2.abs
  let mut rad := -1.0
  if det != z0 && lmin > z0 then
    let dx := (-j.hyy*j.gx + j.hxy*j.gy) / det
    let dy := (j.hxy*j.gx - j.hxx*j.gy) / det
    let beta := z1 / lmin
    let eta := Float.sqrt (dx*dx + dy*dy) + beta * zEpsG * j.sc
    let t := z2 * eta
    let mut L := z0
    let mut ok := true
    for s in ss do
      let d := Float.sqrt ((x - s.x)^2 + (y - s.y)^2) - t
      if d <= z0 then ok := false
      else L := L + s.q.abs * z6 / (d*d*d*d)
    if ok && beta * L * eta < 0.25 then
      let e := L * t
      let keep : Bool := match kind with
        | 0 => l2 + e < z0
        | 1 => l1 - e > z0
        | 2 => l1 + e < z0 && l2 - e > z0
        | _ => false
      if keep then rad := t
  return {x, y, kind, f := j.f, w := j.w, l1, l2, rad, dn := j.dn, fabs := j.fabs}

def addCrit (cs : Array Crit) (c : Crit) : Array Crit := Id.run do
  for d in cs do
    let dist := Float.sqrt ((c.x - d.x)^2 + (c.y - d.y)^2)
    let tol := (if c.rad > z0 then c.rad else z0) + (if d.rad > z0 then d.rad else z0)
      + 1e-9 * c.dn
    if dist <= tol then return cs
  return cs.push c

def startsOf (ss : Array Site) (nS : Nat) (seed : Nat) : Array (Float × Float) := Id.run do
  let mut g := Rng.mk' seed
  let mut out : Array (Float × Float) := #[]
  let mut cx := z0; let mut cy := z0
  for s in ss do cx := cx + s.x; cy := cy + s.y
  cx := cx / ss.size.toFloat; cy := cy / ss.size.toFloat
  let mut D := z1
  for s in ss do
    let d := Float.sqrt ((s.x - cx)^2 + (s.y - cy)^2)
    if d > D then D := d
  for i in [0:ss.size] do
    let s := ss[i]!
    let mut dmin := zBig
    for k in [0:ss.size] do
      if k != i then
        let d := Float.sqrt ((s.x - ss[k]!.x)^2 + (s.y - ss[k]!.y)^2)
        if d < dmin then dmin := d
    let (g1, ph) := g.next; g := g1
    let nr := 16
    for k in [0:nr] do
      let r := dmin * Float.exp (Float.log 1e-3 + (Float.log (4.0 * D / dmin) - Float.log 1e-3)
        * k.toFloat / (nr - 1).toFloat)
      for a in [0:12] do
        let t := zTwoPi * (a.toFloat + ph) / 12.0
        out := out.push (s.x + r * Float.cos t, s.y + r * Float.sin t)
  for _ in [0:nS] do
    let (g1, u) := g.next; let (g2, v) := g1.next; g := g2
    let r := 4.0 * D * Float.sqrt u
    let t := zTwoPi * v
    out := out.push (cx + r * Float.cos t, cy + r * Float.sin t)
  for k in [0:3] do
    let r := D * (10.0 : Float) ^ (k.toFloat + 1.0)
    for a in [0:16] do
      let t := zTwoPi * a.toFloat / 16.0
      out := out.push (cx + r * Float.cos t, cy + r * Float.sin t)
  return out

def census (ss : Array Site) (nS : Nat) (seed : Nat) : Array Crit := Id.run do
  let mut cs : Array Crit := #[]
  for (x, y) in startsOf ss nS seed do
    match newton ss x y with
    | some (u, v) => cs := addCrit cs (certify ss u v)
    | none => pure ()
  -- second pass: small rings around every point found
  let first := cs
  for c in first do
    for k in [0:5] do
      let r := c.dn * (10.0 : Float) ^ (-(k.toFloat) - 1.0)
      for a in [0:8] do
        let t := zTwoPi * (a.toFloat + 0.37) / 8.0
        match newton ss (c.x + r * Float.cos t) (c.y + r * Float.sin t) with
        | some (u, v) => cs := addCrit cs (certify ss u v)
        | none => pure ()
  return cs

structure Summary where
  mP : Nat
  mM : Nat
  sP : Nat
  sM : Nat
  nMin : Nat
  nDeg : Nat
  nUncert : Nat
  ph : Bool
  posP : Nat
  posM : Nat
  posL : Nat
deriving Inhabited

def summarize (ss : Array Site) (cs : Array Crit) : Summary := Id.run do
  let mut s : Summary := default
  for c in cs do
    match c.kind with
    | 0 => if c.y > z0 then s := {s with mP := s.mP + 1} else s := {s with mM := s.mM + 1}
    | 1 => s := {s with nMin := s.nMin + 1}
    | 2 => if c.y > z0 then s := {s with sP := s.sP + 1} else s := {s with sM := s.sM + 1}
    | _ => s := {s with nDeg := s.nDeg + 1}
    if c.rad < z0 then s := {s with nUncert := s.nUncert + 1}
  for i in [2:ss.size] do
    let t := ss[i]!
    if t.y > z0 then s := {s with posP := s.posP + 1}
    else if t.y < z0 then s := {s with posM := s.posM + 1}
    else s := {s with posL := s.posL + 1}
  let m := ss.size - 2
  s := {s with ph := s.sP + s.sM == s.mP + s.mM + s.nMin + m + 1}
  return s

def sumLine (s : Summary) : String :=
  s!"m+={s.posP} m-={s.posM} m0={s.posL} M+={s.mP} M-={s.mM} S+={s.sP} S-={s.sM} " ++
  s!"min={s.nMin} deg={s.nDeg} uncert={s.nUncert} PH={s.ph}"

/-- Relative dip of `f` along the segment between two points (positive: a resolvable valley). -/
def dip (ss : Array Site) (a b : Crit) : Float := Id.run do
  let mut fmin := zBig
  for k in [1:400] do
    let t := k.toFloat / 400.0
    let j := jet ss (a.x + t*(b.x - a.x)) (a.y + t*(b.y - a.y))
    if j.f < fmin then fmin := j.f
  let lo := if a.f < b.f then a.f else b.f
  return (lo - fmin) / a.fabs

def printCensus (ss : Array Site) (cs : Array Crit) (tag : String) (verbose : Bool) : IO Summary :=
  do
  let s := summarize ss cs
  say s!"[{tag}] {sumLine s}"
  if verbose then
    for c in cs do
      let k := match c.kind with | 0 => "MAX" | 1 => "min" | 2 => "sad" | _ => "DEG"
      say s!"  {k} x={c.x} y={c.y} f={c.f} eig=({c.l1}, {c.l2}) W={c.w} rad={c.rad}"
    let mx := cs.filter (·.kind == 0)
    for i in [0:mx.size] do
      for k in [i+1:mx.size] do
        say s!"  dip(max {i}, max {k}) = {dip ss mx[i]! mx[k]!}"
  return s

/-! ## Pole scan -/

structure Arc where
  qs : Array Float
  xs : Array Float
  ys : Array Float
  ths : Array Float
  rlo : Float
  rhi : Float
deriving Inhabited

def Arc.qlo (a : Arc) : Float := a.qs.foldl (fun m q => if q < m then q else m) zBig
def Arc.qhi (a : Arc) : Float := a.qs.foldl (fun m q => if q > m then q else m) z0

structure Flat where
  xs : FloatArray
  ys : FloatArray
  qs : FloatArray

def flatOf (ss : Array Site) : Flat := Id.run do
  let mut xs : FloatArray := FloatArray.empty
  let mut ys : FloatArray := FloatArray.empty
  let mut qs : FloatArray := FloatArray.empty
  for s in ss do
    xs := xs.push s.x; ys := ys.push s.y; qs := qs.push s.q
  return {xs, ys, qs}

/-- `(1/r) ∂_θ f` at `p + r (c, s)`. -/
def thetaD (F : Flat) (x y c s : Float) : Float := Id.run do
  let mut g := z0
  for i in [0:F.xs.size] do
    let dx := x - F.xs[i]!
    let dy := y - F.ys[i]!
    let r2 := dx*dx + dy*dy
    let ir := z1 / Float.sqrt r2
    g := g + F.qs[i]! * (s*dx - c*dy) * (ir*ir*ir)
  return g

structure GPt where
  th : Float
  x : Float
  y : Float
  q : Float
deriving Inhabited

/-- A refinement window: a feature at distance `r` and angle `th` from the pole, of size `l`. -/
structure Win where
  r : Float
  th : Float
  l : Float
deriving Inhabited

def wrapAngle (t : Float) : Float := t - zTwoPi * (t / zTwoPi).floor

/-- Sample angles on the circle of radius `r`: the uniform grid and 121 angles in every window
the circle meets; sorted, closed by the first angle plus `2π`. -/
def anglesFor (r : Float) (wins : Array Win) (nth : Nat) : Array Float := Id.run do
  let mut out : Array Float := #[]
  for i in [0:nth] do out := out.push (zTwoPi * i.toFloat / nth.toFloat)
  let mut extra := false
  for w in wins do
    if (r - w.r).abs < 3.0 * w.l then
      extra := true
      let hw0 := 4.0 * w.l / r
      let hw := if hw0 > 0.8 then 0.8 else if hw0 < 1e-6 then 1e-6 else hw0
      for k in [0:121] do
        out := out.push (wrapAngle (w.th - hw + z2 * hw * k.toFloat / 120.0))
  if extra then out := out.qsort (· < ·)
  out := out.push (out[0]! + zTwoPi)
  return out

def angDist (a b : Float) : Float :=
  let d := (a - b).abs
  if d > zPi then zTwoPi - d else d

def circleMax (ss : Array Site) (F : Flat) (px py r : Float) (ths : Array Float) :
    Array GPt := Id.run do
  let mut out : Array GPt := #[]
  let mut prevG := z0
  for i in [0:ths.size] do
    let c := Float.cos ths[i]!
    let s := Float.sin ths[i]!
    let g := thetaD F (px + r*c) (py + r*s) c s
    if i > 0 && prevG > z0 && g <= z0 then
      let mut lo := ths[i-1]!; let mut hi := ths[i]!
      for _ in [0:46] do
        let mid := (lo + hi) * zH
        let cm := Float.cos mid; let sm := Float.sin mid
        if thetaD F (px + r*cm) (py + r*sm) cm sm > z0 then lo := mid else hi := mid
      let t := wrapAngle ((lo + hi) * zH)
      let c := Float.cos t; let s := Float.sin t
      let x := px + r*c; let yy := py + r*s
      let j := jet ss x yy
      let q := r*r*(c*j.gx + s*j.gy)
      if q > z0 then
        let w := q / (r*r*r)
        let hxx := j.hxx + w*(z3*c*c - z1)
        let hxy := j.hxy + w*z3*c*s
        let hyy := j.hyy + w*(z3*s*s - z1)
        let dup := out.size > 0 && angDist out[out.size - 1]!.th t < 1e-8
        if hxx + hyy < z0 && hxx*hyy - hxy*hxy > z0 && !dup then
          out := out.push {th := t, x, y := yy, q}
    prevG := g
  return out

/-- Radii: the geometric grid and, about every window, 25 offsets on each side from `10⁻³ l`
to `2 l`. -/
def radiiFor (rmin rmax ratio : Float) (wins : Array Win) : Array Float := Id.run do
  let mut out : Array Float := #[]
  let mut r := rmin
  while r <= rmax do
    out := out.push r; r := r * ratio
  for w in wins do
    out := out.push w.r
    for i in [0:25] do
      let d := w.l * Float.exp (Float.log 1e-3 + Float.log 2e3 * i.toFloat / 24.0)
      out := out.push (w.r + d)
      if w.r - d > rmin then out := out.push (w.r - d)
  out := out.qsort (· < ·)
  let mut res : Array Float := #[]
  for x in out do
    if res.isEmpty || x > res[res.size - 1]! * (z1 + 1e-12) then res := res.push x
  return res

def gammaArcs (ss : Array Site) (px py : Float) (radii : Array Float) (wins : Array Win)
    (nth : Nat) (dthMax : Float) : Array Arc := Id.run do
  let F := flatOf ss
  let mut arcs : Array Arc := #[]
  let mut prev : Array (GPt × Nat) := #[]
  for r in radii do
    let cur0 := circleMax ss F px py r (anglesFor r wins nth)
    let mut cur : Array (GPt × Nat) := #[]
    let mut used : Array Bool := Array.replicate prev.size false
    for pt in cur0 do
      let mut best := prev.size
      let mut bd := dthMax
      for k in [0:prev.size] do
        if !used[k]! then
          let d := angDist prev[k]!.1.th pt.th
          if d < bd then bd := d; best := k
      if best < prev.size then
        used := used.set! best true
        let a := prev[best]!.2
        let A := arcs[a]!
        let A2 : Arc :=
          { qs := A.qs.push pt.q, xs := A.xs.push pt.x, ys := A.ys.push pt.y,
            ths := A.ths.push pt.th, rlo := A.rlo, rhi := r }
        arcs := arcs.set! a A2
        cur := cur.push (pt, a)
      else
        cur := cur.push (pt, arcs.size)
        arcs := arcs.push
          { qs := #[pt.q], xs := #[pt.x], ys := #[pt.y], ths := #[pt.th], rlo := r, rhi := r }
    prev := cur
  return arcs

/-- Side (+1 or -1) of the arc at `q`: the side of its point with the nearest `log q`. -/
def arcSide (a : Arc) (q : Float) : Float := Id.run do
  let lq := Float.log q
  let mut bd := zBig; let mut y := z0
  for i in [0:a.qs.size] do
    let d := (Float.log a.qs[i]! - lq).abs
    if d < bd then bd := d; y := a.ys[i]!
  return if y > z0 then z1 else -z1

/-- Signed margin of `q` in the arc's range, in `log q`. -/
def margin (a : Arc) (q : Float) : Float :=
  let lq := Float.log q
  let u := lq - Float.log a.qlo
  let v := Float.log a.qhi - lq
  if u < v then u else v

def testQs (arcs : Array Arc) : Array Float := Id.run do
  let mut ends : Array Float := #[]
  for a in arcs do
    ends := ends.push (Float.log a.qlo); ends := ends.push (Float.log a.qhi)
  let mut out : Array Float := #[]
  for i in [0:ends.size] do
    out := out.push (Float.exp ends[i]! * (if i % 2 == 0 then z1 + 1e-9 else z1 - 1e-9))
    for k in [i+1:ends.size] do
      out := out.push (Float.exp ((ends[i]! + ends[k]!) * zH))
  for a in arcs do
    for q in a.qs do out := out.push q
  return out

/-- k-th largest of an array (k ≥ 1), or `zNeg` if it has fewer than k entries. -/
def kth (xs : Array Float) (k : Nat) : Float :=
  if k == 0 then zNeg else
  if xs.size < k then zNeg - 10.0 * (k - xs.size).toFloat else
  let ys := xs.qsort (fun a b => a > b)
  ys[k-1]!

/-- Objective for a target: `0` s2 (K arcs in H+), `1` s1, `2` tot (K arcs), `3` K arcs in H-.
Returns the objective and the best `q`. -/
def objective (arcs0 : Array Arc) (target k : Nat) : Float × Float := Id.run do
  let arcs := arcs0.filter (·.qs.size >= 3)
  if arcs.isEmpty then return (zNeg, z0)
  let mut best := zNeg - z1; let mut bq := z0
  for q in testQs arcs do
    let mut plus : Array Float := #[]
    let mut minus : Array Float := #[]
    for a in arcs do
      let m := margin a q
      if arcSide a q > z0 then plus := plus.push m else minus := minus.push m
    let v := match target with
      | 0 => kth plus k
      | 1 => let u := kth plus 1; let w := kth minus 1; if u < w then u else w
      | 2 => kth (plus ++ minus) k
      | _ => kth minus k
    if v > best then best := v; bq := q
  return (best, bq)

/-- `max_q N+(q)`, `max_q N-(q)`, `max_q N(q)` over the arcs with at least three points. -/
def depths (arcs0 : Array Arc) : Nat × Nat × Nat := Id.run do
  let arcs := arcs0.filter (·.qs.size >= 3)
  let mut bp := 0; let mut bm := 0; let mut bt := 0
  for q in testQs arcs do
    let mut np := 0; let mut nm := 0
    for a in arcs do
      if a.qlo < q && q < a.qhi then
        if arcSide a q > z0 then np := np + 1 else nm := nm + 1
    if np > bp then bp := np
    if nm > bm then bm := nm
    if np + nm > bt then bt := np + nm
  return (bp, bm, bt)

/-- Windows about the critical points of the background, of size half the distance to the
nearest other critical point or site. -/
def windowsOf (cs : Array Crit) (px py : Float) : Array Win := Id.run do
  let mut out : Array Win := #[]
  for c in cs do
    let mut l := c.dn
    for d in cs do
      let e := Float.sqrt ((c.x - d.x)^2 + (c.y - d.y)^2)
      if e > z0 && e < l then l := e
    let r := Float.sqrt ((c.x - px)^2 + (c.y - py)^2)
    if r > 1e-12 then
      out := out.push {r, th := wrapAngle (Float.atan2 (c.y - py) (c.x - px)), l := zH * l}
  return out

/-- Critical points of a perturbed background, by Newton from the old ones. -/
def track (ss : Array Site) (cs : Array Crit) : Array Crit := Id.run do
  let mut out : Array Crit := #[]
  for c in cs do
    match newton ss c.x c.y with
    | some (u, v) => out := addCrit out (certify ss u v)
    | none => pure ()
  return out

def scanPole (ss : Array Site) (cs : Array Crit) (px py : Float) (nth : Nat) (ratio : Float) :
    Array Arc :=
  let d0 := ss.foldl (fun m s =>
    let d := Float.sqrt ((s.x - px)^2 + (s.y - py)^2)
    if d < m then d else m) zBig
  let wins := windowsOf cs px py
  let radii := radiiFor (d0 * 1e-3) (d0 * 1e-3 + 60.0 + 4.0 * (Float.sqrt (px*px + py*py)))
    ratio wins
  gammaArcs ss px py radii wins nth 0.3

def printArcs (arcs : Array Arc) : IO Unit := do
  for a in arcs do
    if a.qs.size >= 3 then
      let n := a.qs.size
      say (s!"  arc n={n} q=[{a.qlo}, {a.qhi}] r=[{a.rlo}, {a.rhi}] " ++
        s!"start=({a.xs[0]!}, {a.ys[0]!}) end=({a.xs[n-1]!}, {a.ys[n-1]!})")

/-! ## Drivers -/

def readCfg (file : String) (idx : Nat) : IO (Array Site) := do
  let txt ← IO.FS.readFile file
  return normalise (parseCfg txt idx)

def withPole (ss : Array Site) (px py q : Float) : Array Site := ss.push {x := px, y := py, q}

def runCen (ss : Array Site) (nS seed : Nat) (tag : String) (verbose : Bool) : IO Summary := do
  let cs := census ss nS seed
  printCensus ss cs tag verbose

def targetOf (s : String) : Nat :=
  match s with | "s2" => 0 | "s1" => 1 | "tot" => 2 | _ => 3

/-- Census of the background with the pole at `q`, two seeds. -/
def confirm (ss : Array Site) (px py q : Float) (nS : Nat) : IO Unit := do
  let s := withPole ss px py q
  say (cfgLine s)
  let _ ← runCen s nS 1 "seed1" true
  let _ ← runCen s (2*nS) 2 "seed2" false

def cmdArcs (ss : Array Site) (px py : Float) (nth : Nat) (ratio : Float) : IO Unit := do
  let cs := census ss 1500 1
  let arcs := scanPole ss cs px py nth ratio
  printArcs arcs
  let (bp, bm, bt) := depths arcs
  say s!"pole ({px}, {py}): max N+ = {bp}, max N- = {bm}, max N = {bt}"
  for t in [0, 1, 2] do
    let k := if t == 1 then 1 else if t == 0 then bp else bt
    let (v, q) := objective arcs t k
    say s!"  target {t} K={k}: objective {v} at q = {q}"

def cmdGrid (ss : Array Site) (x0 x1 y0 y1 : Float) (nx ny nth : Nat) (ratio : Float)
    (target k : Nat) : IO Unit := do
  let cs := census ss 1500 1
  let mut best := zNeg - z1
  let mut hist : Array Nat := Array.replicate 8 0
  for i in [0:nx] do
    for l in [0:ny] do
      let px := x0 + (x1 - x0) * i.toFloat / (if nx > 1 then (nx - 1).toFloat else z1)
      let py := y0 + (y1 - y0) * l.toFloat / (if ny > 1 then (ny - 1).toFloat else z1)
      let arcs := scanPole ss cs px py nth ratio
      let (v, q) := objective arcs target k
      let (bp, _, _) := depths arcs
      hist := hist.modify (if bp < 7 then bp else 7) (· + 1)
      if v > best then
        best := v
        say s!"grid best {v} pole ({px}, {py}) q={q} N+max={bp}"
        if v > z0 then confirm ss px py q 3000
  say s!"histogram of max N+ over poles: {hist}"

/-- Poles on the descending half-axes of every planar saddle (both sides of the plane). -/
def cmdAxis (ss : Array Site) (nth : Nat) (ratio : Float) (nS : Nat) : IO Unit := do
  let cs := census ss nS 1
  let s ← printCensus ss cs "bed" false
  let mut bestS2 := zNeg - z1; let mut bestS1 := zNeg - z1; let mut bestT := zNeg - z1
  let mut hist : Array Nat := Array.replicate 8 0
  let mut maxDm := 0; let mut maxDt := 0
  for c in cs do
    if c.kind == 2 then
      let j := jet ss c.x c.y
      let (vx, vy) := evec j.hxx j.hxy j.hyy c.l1
      say s!"saddle ({c.x}, {c.y}) eig ({c.l1}, {c.l2}) rho={c.l2 / c.l1.abs} axis ({vx}, {vy})"
      for sgn in [z1, -z1] do
        for k in [0:40] do
          let d := c.dn * Float.exp (Float.log 0.02 + (Float.log 30.0 - Float.log 0.02)
            * k.toFloat / 39.0)
          let px := c.x + sgn * d * vx; let py := c.y + sgn * d * vy
          let ppos := if py > z0 then 1 else 0
          let arcs := scanPole ss cs px py nth ratio
          let kS2 := s.posP + ppos + 2
          let (v2, q2) := objective arcs 0 kS2
          let (v1, q1) := objective arcs 1 1
          let (vt, qt) := objective arcs 2 (ss.size - 2 + 2)
          let (dp, dm, dt) := depths arcs
          hist := hist.modify (if dp + 4 >= kS2 then dp + 4 - kS2 else 0) (· + 1)
          if dm > maxDm then maxDm := dm
          if dt > maxDt then maxDt := dt
          if v2 > bestS2 then
            bestS2 := v2
            say s!"  s2 best {v2} pole ({px}, {py}) q={q2} K={kS2}"
            if v2 > z0 then confirm ss px py q2 3000
          if v1 > bestS1 then
            bestS1 := v1
            say s!"  s1 best {v1} pole ({px}, {py}) q={q1}"
            if v1 > z0 then confirm ss px py q1 3000
          if vt > bestT then
            bestT := vt
            say s!"  tot best {vt} pole ({px}, {py}) q={qt}"
            if vt > z0 then confirm ss px py qt 3000
  say s!"axis scan: best s2 {bestS2}, s1 {bestS1}, tot {bestT}"
  say (s!"histogram of max N+ - K + 4 (3 = tight, 4 = violation): {hist}; " ++
    s!"max N- {maxDm}, max N {maxDt}")

/-- Random climb of the objective. -/
def cmdClimb (ss0 : Array Site) (px0 py0 : Float) (target k steps seed nth : Nat) (ratio : Float)
    (fix : Bool) : IO Unit := do
  let mut g := Rng.mk' seed
  let mut ss := ss0
  let mut px := px0; let mut py := py0
  let mut cs := census ss0 1500 1
  let r0 := objective (scanPole ss cs px py nth ratio) target k
  let mut cur := r0.1
  let mut cq := r0.2
  say s!"start objective {cur} q={cq}"
  let mut sig := 0.05
  let mut found := 0
  for st in [0:steps] do
    let (g1, u) := g.next; let (g2, v) := g1.next; let (g3, w) := g2.next; g := g3
    let scale := sig * Float.exp (Float.log 0.01 * u)
    let mut ss2 := ss
    let mut px2 := px; let mut py2 := py
    let n := ss.size
    let choice := (v * (if fix then 1.0 else (n + 1).toFloat)).floor.toUInt64.toNat
    let (g4, e1) := g.next; let (g5, e2) := g4.next; g := g5
    let n1 := (e1 - zH) * z2 * scale; let n2 := (e2 - zH) * z2 * scale
    if choice == 0 || fix then
      px2 := px + n1; py2 := py + n2
      if (py2 > z0) != (py > z0) then py2 := py
    else
      let i := choice - 1
      let s := ss[i]!
      if i < 2 then
        ss2 := ss.set! i {s with q := s.q * Float.exp (n1 * 4.0)}
      else if w < 0.5 then
        let ny := s.y + n2
        ss2 := ss.set! i {s with x := s.x + n1, y := if (ny > z0) == (s.y > z0) then ny else s.y}
      else
        ss2 := ss.set! i {s with q := s.q * Float.exp (n1 * 4.0)}
    let cs2 := track ss2 cs
    let (val, q) := objective (scanPole ss2 cs2 px2 py2 nth ratio) target k
    if val >= cur then
      cs := cs2
      if val > cur then sig := sig * 1.3
      ss := ss2; px := px2; py := py2; cur := val; cq := q
      if val > z0 && found < 3 then
        found := found + 1
        say s!"step {st}: POSITIVE objective {val} pole ({px}, {py}) q={q}"
        confirm ss px py q 3000
    else
      sig := sig * 0.97
      if sig < 1e-6 then sig := 1e-6
    if st % 50 == 0 then
      say s!"step {st} objective {cur} q={cq} pole ({px}, {py}) sig={sig}"
      say s!"  {cfgLine ss}"
  say s!"final objective {cur} q={cq} pole ({px}, {py})"
  say s!"  {cfgLine ss}"

/-- Planar saddles in `H+` with `l2 / |l1| < 1/2` and their descending unit vectors. -/
def anisoSaddles (ss : Array Site) (cs : Array Crit) : Array (Crit × Float × Float) := Id.run do
  let mut out : Array (Crit × Float × Float) := #[]
  for c in cs do
    if c.kind == 2 && c.y > z0 && c.l2 < zH * c.l1.abs then
      let j := jet ss c.x c.y
      let (vx, vy) := evec j.hxx j.hxy j.hyy c.l1
      out := out.push (c, vx, vy)
  return out

/-- Crossing `σ1 + t1 v1 = σ2 + t2 v2` of two descending lines: `(px, py, t1, t2)`. -/
def crossing (a b : Crit × Float × Float) : Option (Float × Float × Float × Float) :=
  let (c1, v1x, v1y) := a
  let (c2, v2x, v2y) := b
  let det := -v1x*v2y + v2x*v1y
  if det.abs < 1e-9 then none else
  let dx := c2.x - c1.x; let dy := c2.y - c1.y
  let t1 := (-dx*v2y + v2x*dy) / det
  let t2 := (v1x*dy - v1y*dx) / det
  some (c1.x + t1*v1x, c1.y + t1*v1y, t1, t2)

/-- Poles on a 5 x 5 grid about every crossing of two descending lines in `H+`. -/
def crossScan (ss : Array Site) (cs : Array Crit) (K nth : Nat) (ratio : Float) (tag : String) :
    IO (Float × Nat) := do
  let sad := anisoSaddles ss cs
  let mut best := zNeg - z1; let mut bestN := 0
  for i in [0:sad.size] do
    for k in [i+1:sad.size] do
      match crossing sad[i]! sad[k]! with
      | none => pure ()
      | some (px, py, t1, t2) =>
        if py > z0 then
          let d := if t1.abs < t2.abs then t1.abs else t2.abs
          let mut pb := zNeg - z1; let mut nb := 0
          let mut atP : Float × Float × Float := (px, py, z0)
          for a in [0:5] do
            for b in [0:5] do
              let x := px + 0.03 * d * (a.toFloat - 2.0)
              let y := py + 0.03 * d * (b.toFloat - 2.0)
              if y > z0 then
                let arcs := scanPole ss cs x y nth ratio
                let (v, q) := objective arcs 0 K
                let (np, _, _) := depths arcs
                if np > nb then nb := np
                if v > pb then pb := v; atP := (x, y, q)
          let (x, y, q) := atP
          let ci := sad[i]!.1; let ck := sad[k]!.1
          say (s!"{tag} pair ({i},{k}) rho=({ci.l2 / ci.l1.abs}, {ck.l2 / ck.l1.abs}) " ++
            s!"d/dn=({t1.abs / ci.dn}, {t2.abs / ck.dn}) maxN+={nb} obj={pb} pole ({x}, {y}) q={q}")
          if pb > z0 then confirm ss x y q 3000
          if pb > best then best := pb
          if nb > bestN then bestN := nb
  return (best, bestN)

def randFar (g0 : Rng) (nfar : Nat) (sym : Bool) : Rng × Array Site := Id.run do
  let mut g := g0
  let (g1, u) := g.next; g := g1
  let beta := if sym then z1 else Float.exp (3.0 * (u - zH))
  let mut ss : Array Site := #[{x := -z1, y := z0, q := -z1}, {x := z1, y := z0, q := -beta}]
  for i in [0:nfar] do
    let (g1, a) := g.next; let (g2, b) := g1.next; let (g3, c) := g2.next; g := g3
    let y := -(Float.exp (Float.log 10.0 * (2.0 * b - 1.5)))
    let q := Float.exp (Float.log 10.0 * (3.0 * c - 1.5))
    if sym then
      if i == 0 then ss := ss.push {x := z0, y, q}
      else
        let x := 3.0 * a
        ss := ss.push {x, y, q}; ss := ss.push {x := -x, y, q}
    else
      ss := ss.push {x := 6.0 * a - 3.0, y, q}
  return (g, ss)

/-- Charges `(α, β)` making `x` critical (the charge map), if the system is regular. -/
def chargeMap (ss : Array Site) (x y : Float) : Option (Float × Float) := Id.run do
  let mut gx := z0; let mut gy := z0
  for i in [2:ss.size] do
    let s := ss[i]!
    let dx := x - s.x; let dy := y - s.y
    let r := Float.sqrt (dx*dx + dy*dy)
    gx := gx - s.q*dx/(r*r*r); gy := gy - s.q*dy/(r*r*r)
  let ua := fun (px : Float) =>
    let dx := x - px; let r := Float.sqrt (dx*dx + y*y)
    (-dx/(r*r*r), -y/(r*r*r))
  let (ax, ay) := ua (-z1); let (bx, by_) := ua z1
  let det := ax*by_ - ay*bx
  if det.abs < 1e-300 then return none
  -- α a + β b = g, where the negative charges contribute -α ∇(1/r_a) - β ∇(1/r_b)
  let al := (gx*by_ - gy*bx) / det
  let be := (ax*gy - ay*gx) / det
  return some (al, be)

/-- Plant a maximum: random points `x` in `[-3, 3] × (0, 3]` until the charge map gives
positive charges and a negative definite Hessian (at most 400 tries). -/
def plant (g0 : Rng) (ss : Array Site) : Rng × Option (Array Site) := Id.run do
  let mut g := g0
  for _ in [0:400] do
    let (g1, a) := g.next; let (g2, b) := g1.next; g := g2
    let x := 6.0 * a - 3.0; let y := 3.0 * b + 1e-3
    match chargeMap ss x y with
    | none => pure ()
    | some (al, be) =>
      if al > z0 && be > z0 then
        let s2 := (ss.set! 0 {ss[0]! with q := -al}).set! 1 {ss[1]! with q := -be}
        let j := jet s2 x y
        if j.hxx + j.hyy < z0 && j.hxx*j.hyy - j.hxy*j.hxy > z0 then return (g, some s2)
  return (g, none)

/-- Plant a maximum on the axis `x = 0` of a symmetric background (`α = β`): the charge map at
`(0, y)` gives `α = β` by symmetry. -/
def plantSym (g0 : Rng) (ss : Array Site) : Rng × Option (Array Site) := Id.run do
  let mut g := g0
  for _ in [0:200] do
    let (g1, b) := g.next; g := g1
    let y := 3.0 * b + 1e-3
    match chargeMap ss z0 y with
    | none => pure ()
    | some (al, _) =>
      if al > z0 then
        let s2 := (ss.set! 0 {ss[0]! with q := -al}).set! 1 {ss[1]! with q := -al}
        let j := jet s2 z0 y
        if j.hxx + j.hyy < z0 && j.hxx*j.hyy - j.hxy*j.hxy > z0 then return (g, some s2)
  return (g, none)

def cmdCrossRand (n seed nfar nth : Nat) (ratio : Float) : IO Unit := do
  let mut g := Rng.mk' seed
  let mut best := zNeg - z1; let mut hist : Array Nat := Array.replicate 6 0
  for t in [0:n] do
    let (g1, ss0) := randFar g nfar false
    let (g2, ps) := plant g1 ss0; g := g2
    let ss := ps.getD ss0
    let cs := census ss 600 (t + 1)
    let sm := summarize ss cs
    say s!"cfg {t}: {sumLine sm} aniso saddles in H+: {(anisoSaddles ss cs).size}"
    let (v, nb) ← crossScan ss cs 3 nth ratio s!"cfg {t}"
    hist := hist.modify (if nb < 5 then nb else 5) (· + 1)
    if v > best then
      best := v
      say s!"cfg {t} best so far {v}: {cfgLine ss}"
  say s!"crossrand: best objective {best}; histogram of max N+ per configuration {hist}"

/-- Symmetric far backgrounds; poles on the axis `x = 0` where the descending line of an
off-axis saddle meets it. -/
def cmdSymRand (n seed nfar nth : Nat) (ratio : Float) : IO Unit := do
  let mut g := Rng.mk' seed
  let mut best := zNeg - z1; let mut hist : Array Nat := Array.replicate 6 0
  let mut offArcs := 0
  for t in [0:n] do
    let (g1, ss0) := randFar g nfar true
    let (g2, ps) := plantSym g1 ss0; g := g2
    let ss := ps.getD ss0
    let cs := census ss 600 (t + 1)
    let mut nb := 0
    say s!"cfg {t}: {sumLine (summarize ss cs)} aniso: {(anisoSaddles ss cs).size}"
    for (c, vx, vy) in anisoSaddles ss cs do
      if c.x > 1e-6 && vx.abs > 1e-9 then
        let py0 := c.y - c.x / vx * vy
        if py0 > z0 then
          for k in [0:15] do
            let py := py0 * (z1 + 0.3 * (k.toFloat - 7.0) / 7.0)
            let arcs := scanPole ss cs z0 py nth ratio
            let (v, q) := objective arcs 0 3
            let (np, _, _) := depths arcs
            for a in arcs do
              if a.qs.size >= 3 && (a.xs[0]!.abs > 1e-3 || a.xs[a.xs.size - 1]!.abs > 1e-3) then
                offArcs := offArcs + 1
            if np > nb then nb := np
            if v > best then
              best := v
              say s!"cfg {t} saddle ({c.x}, {c.y}) pole (0, {py}) obj {v} q={q} N+={np}"
              say s!"  {cfgLine ss}"
              if v > z0 then confirm ss z0 py q 3000
    hist := hist.modify (if nb < 5 then nb else 5) (· + 1)
  say s!"symrand: best {best}; histogram of max N+ {hist}; off-axis arcs seen {offArcs}"

/-! ## The pit model: `g = P(ξ) - 1/|ξ|`, `P` a cubic polynomial with no local maximum -/

/-- Coefficients: cubic `c1 x³ + c2 x² y + c3 x y² + c4 y³`, quadratic `(h1 x² + 2 h2 x y +
h3 y²)/2`, linear `l1 x + l2 y`. -/
structure Pit where
  c : Array Float
  h : Array Float
  l : Array Float
  a4 : Float := 0.0
deriving Inhabited

/-- Gradient and Hessian of `P - w / |ξ|` (`w = 0` or `1`). -/
def pitJet (p : Pit) (w x y : Float) : Float × Float × Float × Float × Float := Id.run do
  let c1 := p.c[0]!; let c2 := p.c[1]!; let c3 := p.c[2]!; let c4 := p.c[3]!
  let mut gx := z3*c1*x*x + z2*c2*x*y + c3*y*y + p.h[0]!*x + p.h[1]!*y + p.l[0]!
  let mut gy := c2*x*x + z2*c3*x*y + z3*c4*y*y + p.h[1]!*x + p.h[2]!*y + p.l[1]!
  let mut hxx := 6.0*c1*x + z2*c2*y + p.h[0]!
  let mut hxy := z2*c2*x + z2*c3*y + p.h[1]!
  let mut hyy := z2*c3*x + 6.0*c4*y + p.h[2]!
  if p.a4 != z0 then
    -- collinear quartic a4 (x⁴/24 - x² y²/8 + y⁴/64)
    gx := gx + p.a4 * (x*x*x / 6.0 - x*y*y / 4.0)
    gy := gy + p.a4 * (-x*x*y / 4.0 + y*y*y / 16.0)
    hxx := hxx + p.a4 * (x*x * zH - y*y / 4.0)
    hxy := hxy - p.a4 * x*y * zH
    hyy := hyy + p.a4 * (-x*x / 4.0 + 3.0 * y*y / 16.0)
  if w != z0 then
    let r2 := x*x + y*y; let r := Float.sqrt r2
    let ir3 := z1 / (r2 * r); let ir5 := ir3 / r2
    -- -w/r: gradient w ξ / r³, Hessian w (I - 3 ξ ξᵀ / r²) / r³
    gx := gx + w*x*ir3; gy := gy + w*y*ir3
    hxx := hxx + w*(ir3 - z3*x*x*ir5)
    hxy := hxy - w*z3*x*y*ir5
    hyy := hyy + w*(ir3 - z3*y*y*ir5)
  return (gx, gy, hxx, hxy, hyy)

/-- Nondegenerate local maxima of `P - w/|ξ|` found by Newton from a polar grid of starts. -/
def pitMaxima (p : Pit) (w : Float) (R : Float) : Array (Float × Float) := Id.run do
  let mut out : Array (Float × Float) := #[]
  for i in [0:24] do
    for k in [0:24] do
      let rr := R * Float.exp (Float.log 1e-3 * (z1 - i.toFloat / 23.0))
      let t := zTwoPi * (k.toFloat + 0.31) / 24.0
      let mut x := rr * Float.cos t; let mut y := rr * Float.sin t
      let mut ok := false
      for _ in [0:120] do
        let (gx, gy, hxx, hxy, hyy) := pitJet p w x y
        let det := hxx*hyy - hxy*hxy
        if det == z0 then break
        let dx := (-hyy*gx + hxy*gy) / det
        let dy := (hxy*gx - hxx*gy) / det
        let st := Float.sqrt (dx*dx + dy*dy)
        let cap := 0.3 * (Float.sqrt (x*x + y*y)) + (if w == z0 then z1 else z0)
        let f := if st > cap then cap / st else z1
        x := x + f*dx; y := y + f*dy
        if st < 1e-13 * (z1 + Float.sqrt (x*x + y*y)) then ok := true; break
        if x.abs + y.abs > 1e4 then break
      if ok then
        let (_, _, hxx, hxy, hyy) := pitJet p w x y
        if hxx + hyy < z0 && hxx*hyy - hxy*hxy > 1e-12 * (hxx*hxx + hyy*hyy) then
          if out.all (fun (u, v) => (u - x).abs + (v - y).abs > 1e-7) then
            out := out.push (x, y)
  return out

def cmdPit (n seed : Nat) (scale w : Float) : IO Unit := do
  let mut g := Rng.mk' seed
  let mut hist : Array Nat := Array.replicate 5 0
  let mut rejected := 0
  for t in [0:n] do
    let mut v : Array Float := #[]
    for _ in [0:9] do
      let (g1, u) := g.next; g := g1
      v := v.push (z2 * u - z1)
    let p : Pit :=
      { c := #[v[0]!, v[1]!, v[2]!, v[3]!], h := #[scale * v[4]!, scale * v[5]!, scale * v[6]!],
        l := #[scale * scale * v[7]!, scale * scale * v[8]!] }
    if (pitMaxima p z0 50.0).size > 0 then
      rejected := rejected + 1
    else
      let mx := pitMaxima p w 20.0
      hist := hist.modify (if mx.size < 4 then mx.size else 4) (· + 1)
      if mx.size >= 2 then
        say s!"model {t}: {mx.size} maxima {mx} c={p.c} h={p.h} l={p.l}"
  say s!"pit model: {rejected} rejected (P has a maximum); histogram of maxima {hist}"

/-- The corner model at a point `b` of the line `ab` in the limit of a vanishing charge at `b`:
`P = c₁ (x³ - (3/2) x y²) + (h₁ x² + 2 h₂ x y + h₃ y²) / 2 + l₁ x + l₂ y` with
`h₁ + 2 h₃ = s₀ ≥ 0` (the collinear cubic, and the planar Hessian of claim A, `s₀ = 3 S`), or
with the collinear quartic in place of the cubic; `g = P - 1/|ξ|`. Counts the maxima of `g` on
each side of the line `y = 0`. -/
def cmdCorner (n seed : Nat) (scale s0max quart : Float) : IO Unit := do
  let mut g := Rng.mk' seed
  let mut hist : Array Nat := Array.replicate 5 0
  let mut both := 0; let mut rejected := 0
  for t in [0:n] do
    let mut v : Array Float := #[]
    for _ in [0:7] do
      let (g1, u) := g.next; g := g1
      v := v.push (z2 * u - z1)
    let s0 := s0max * (if quart != z0 then scale * scale else scale) * zH * (v[6]! + z1)
    let sg := if v[0]! > z0 then z1 else -z1
    -- quartic case: a4 = ±1, cubic c1 = scale v, H ~ scale², l ~ scale³
    let c1 := if quart != z0 then scale * v[5]! else sg
    let a4 := if quart != z0 then sg else z0
    let hs := if quart != z0 then scale * scale else scale
    let ls := if quart != z0 then scale * scale * scale else scale * scale
    let p : Pit :=
      { c := #[c1, z0, -1.5 * c1, z0], h := #[hs * v[1]!, hs * v[2]!, zH * (s0 - hs * v[1]!)],
        l := #[ls * v[3]!, ls * v[4]!], a4 }
    if (pitMaxima p z0 50.0).size > 0 then
      rejected := rejected + 1
    else
      let mx := pitMaxima p z1 20.0
      hist := hist.modify (if mx.size < 4 then mx.size else 4) (· + 1)
      let up := (mx.filter (·.2 > z0)).size
      let dn := (mx.filter (·.2 < z0)).size
      if up > 0 && dn > 0 then
        both := both + 1
        say s!"model {t}: maxima {mx} c1={c1} h={p.h} l={p.l}"
  say s!"corner model: {rejected} rejected; histogram of maxima {hist}; both sides {both}"

/-- (S1) by the cross gadget: random two-sided configurations (one or two positive sites on each
side) with a maximum planted in `H+`; poles on both descending half-axes of every planar saddle
in `H-`, at 30 distances; objective `s1`. -/
def cmdS1Rand (n seed nth : Nat) (ratio : Float) : IO Unit := do
  let mut g := Rng.mk' seed
  let mut best := zNeg - z1
  let mut nSad := 0; let mut nPoles := 0; let mut maxNm := 0
  for t in [0:n] do
    let (g1, u) := g.next; let (g2, v) := g1.next; g := g2
    let nm := if u < zH then 1 else 2
    let np := if v < zH then 1 else 2
    let mut ss : Array Site := #[{x := -z1, y := z0, q := -z1}, {x := z1, y := z0, q := -z1}]
    for i in [0:nm + np] do
      let (g1, a) := g.next; let (g2, b) := g1.next; let (g3, c) := g2.next; g := g3
      let y := Float.exp (Float.log 10.0 * (2.0 * b - 1.5))
      let q := Float.exp (Float.log 10.0 * (3.0 * c - 1.5))
      ss := ss.push {x := 6.0 * a - 3.0, y := if i < nm then -y else y, q}
    let (g1, ps) := plant g ss; g := g1
    match ps with
    | none => pure ()
    | some s2 =>
      let cs := census s2 600 (t + 1)
      let sm := summarize s2 cs
      let nH := (cs.filter (fun c => c.kind == 2 && c.y < z0)).size
      say (s!"cfg {t}: {sumLine sm}; saddles in H-: {nH}; best s1 so far {best}; " ++
        s!"max N- so far {maxNm}")
      for c in cs do
        if c.kind == 2 && c.y < z0 then
          nSad := nSad + 1
          let j := jet s2 c.x c.y
          let (vx, vy) := evec j.hxx j.hxy j.hyy c.l1
          for sgn in [z1, -z1] do
            for k in [0:30] do
              let d := c.dn * Float.exp (Float.log 0.02 + (Float.log 20.0 - Float.log 0.02)
                * k.toFloat / 29.0)
              let px := c.x + sgn * d * vx; let py := c.y + sgn * d * vy
              let arcs := scanPole s2 cs px py nth ratio
              nPoles := nPoles + 1
              let (_, dm, _) := depths arcs
              if dm > maxNm then maxNm := dm
              let (v1, q1) := objective arcs 1 1
              if v1 > best then
                best := v1
                say (s!"cfg {t} ({sumLine sm}) saddle ({c.x}, {c.y}) " ++
                  s!"pole ({px}, {py}) s1 {v1} q={q1}")
                say s!"  {cfgLine s2}"
                if v1 > z0 then confirm s2 px py q1 3000
  say s!"s1rand: saddles in H- {nSad}, poles {nPoles}, max N- {maxNm}, best s1 objective {best}"

/-- The bump-gadget cascade on `H+`. -/
def cmdCasc (ss0 : Array Site) (rounds nS nth : Nat) (ratio : Float) (out : String) : IO Unit := do
  let mut ss := ss0
  for rd in [0:rounds] do
    let cs := census ss nS (rd + 1)
    let s ← printCensus ss cs s!"round {rd}" false
    let tight := s.posP + 2
    let mut bestW := zNeg; let mut bestP : Float × Float × Float := (z0, z0, z0)
    let mut bestEx := zNeg - z1
    for c in cs do
      if c.kind == 2 && c.y > z0 then
        let j := jet ss c.x c.y
        let (vx, vy) := evec j.hxx j.hxy j.hyy c.l1
        for sgn in [z1, -z1] do
          for k in [0:30] do
            let d := c.dn * Float.exp (Float.log 0.02 + (Float.log 20.0 - Float.log 0.02)
              * k.toFloat / 29.0)
            let px := c.x + sgn * d * vx; let py := c.y + sgn * d * vy
            if py > z0 then
              let arcs := scanPole ss cs px py nth ratio
              let (vt, qt) := objective arcs 0 tight
              let (ve, qe) := objective arcs 0 (tight + 1)
              if ve > bestEx then
                bestEx := ve
                say s!"  excess objective {ve} pole ({px}, {py}) q={qe}"
                if ve > z0 then confirm ss px py qe 3000
              if vt > bestW then
                bestW := vt; bestP := (px, py, qt)
    say s!"round {rd}: best tight window {bestW}, best excess objective {bestEx}"
    if bestW <= z0 then
      say "no tight gadget step found; stop"
      return
    let (px, py, q) := bestP
    ss := withPole ss px py q
    say s!"gadget pole ({px}, {py}) q={q}"
    say (cfgLine ss)
    IO.FS.writeFile s!"{out}_r{rd}.txt" (rowsText ss s!"cascade round {rd}")

def run (args : List String) : IO Unit := do
  match args with
  | ["cen", f, i, n, sd] =>
    let ss ← readCfg f i.toNat!
    let _ ← runCen ss n.toNat! sd.toNat! "census" true
  | ["arcs", f, i, x, y, nth, ra] =>
    let ss ← readCfg f i.toNat!
    cmdArcs ss (pf x) (pf y) nth.toNat! (pf ra)
  | ["grid", f, i, x0, x1, y0, y1, nx, ny, nth, ra, t, k] =>
    let ss ← readCfg f i.toNat!
    cmdGrid ss (pf x0) (pf x1) (pf y0) (pf y1) nx.toNat! ny.toNat! nth.toNat! (pf ra)
      (targetOf t) k.toNat!
  | ["axis", f, i, nth, ra, n] =>
    let ss ← readCfg f i.toNat!
    cmdAxis ss nth.toNat! (pf ra) n.toNat!
  | ["climb", f, i, x, y, t, k, st, sd, nth, ra, fx] =>
    let ss ← readCfg f i.toNat!
    cmdClimb ss (pf x) (pf y) (targetOf t) k.toNat! st.toNat! sd.toNat! nth.toNat! (pf ra)
      (fx == "1")
  | ["casc", f, i, r, n, nth, ra, o] =>
    let ss ← readCfg f i.toNat!
    cmdCasc ss r.toNat! n.toNat! nth.toNat! (pf ra) o
  | ["cross", f, i, nth, ra] =>
    let ss ← readCfg f i.toNat!
    let cs := census ss 1500 1
    let s ← printCensus ss cs "bed" false
    let _ ← crossScan ss cs (s.posP + 3) nth.toNat! (pf ra) "bed"
  | ["crossrand", n, sd, nf, nth, ra] =>
    cmdCrossRand n.toNat! sd.toNat! nf.toNat! nth.toNat! (pf ra)
  | ["symrand", n, sd, nf, nth, ra] =>
    cmdSymRand n.toNat! sd.toNat! nf.toNat! nth.toNat! (pf ra)
  | ["pit", n, sd, sc, w] => cmdPit n.toNat! sd.toNat! (pf sc) (pf w)
  | ["corner", n, sd, sc, s0, qu] => cmdCorner n.toNat! sd.toNat! (pf sc) (pf s0) (pf qu)
  | ["s1rand", n, sd, nth, ra] => cmdS1Rand n.toNat! sd.toNat! nth.toNat! (pf ra)
  | ["mirror", f, i, o] =>
    let ss ← readCfg f i.toNat!
    IO.FS.writeFile o (rowsText (ss.map fun s => {s with y := -s.y}) s!"mirror of {f}")
  | _ => say "usage: see the module docstring"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Probe.Probe

open Max.Hypotheses.PolyMax.Scratch.Maxima.Probe.Probe in
/-- Entry point: `Probe.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
