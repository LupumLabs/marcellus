/-! # CheckPole: the verifier's census and pole checks for claims S1x, S2a, S2c, S2d, Casc

Lean `Float` program, evidence only, written by the verifier of `reports/Probe.txt`; it shares
no code with `Probe.lean` and does not use the max-arc scan: every count is a direct census of
`f_q = f + q / |x - p|` at the given `q`. Sites in the plane, `f = Σ c_j / |x - p_j|`; records
as rows `x y z q` or `CFG` lines (negative sites first), normalised by a similarity so that
the negative sites go to `(-1, 0)` and `(1, 0)`.

Census: damped Newton (step at most 0.3 of the distance to the nearest site) from rings about
every site (radii `d 10^(-k/2)`, `k = 0..14`, and `1.6 d, 2.5 d, 4 d`, `d` the distance to the
nearest other site, 12 angles with a random phase), 300 random starts in a box, far rings, and
up to three passes of small rings (`l 10^-k`, `k = 1..4`, 8 angles) about every point found;
a point is kept when `|step| < 1e-12 d + 2e-15 |x|₁` and `|∇f| ≤ 1e-8 Σ |c_j| / r_j²`; duplicates within
`1e-8 d` merged; classified by the planar Hessian; planar Poincaré-Hopf `S = M + N + n - 1`
(`n` sites, total charge nonzero).

Arguments (`FILE` a record, `IDX` the index of its `CFG` line, 0 for rows):

- `cen FILE IDX SEED`: the census, every critical point listed.
- `qscan FILE IDX PX PY Q0 Q1 NQ SEED`: censuses of `f + q/|x - p|` for `NQ` values of `q`,
  log-uniform in `[Q0, Q1]`; prints `M₊`, `M₋`, the bound `m₊ + 1` and Poincaré-Hopf.
- `axis FILE IDX ND NQ SEED`: for every planar saddle of the bed, poles on both descending
  half-axes at `ND` distances `t` (log-uniform, `0.02` to `30` times the distance from the
  saddle to the nearest site), and `NQ` values of `q`, log-uniform in `[10⁻³, 10³] |λ₋| t³`
  (`λ₋` the negative eigenvalue of the saddle); the histogram of `max_q (M₊ - m₊(p))`
  (`m₊(p)` counts the pole when it lies in `H₊`; (S2) fails iff the value is `≥ 2`), the same
  for `H₋`, and the largest `M - m(p)` (`M ≤ m` fails iff it is `≥ 1`).
- `sym N SEED ND NQ`: symmetric backgrounds (`α = β`, one positive site on the axis `x = 0` and
  one or two mirror pairs, all in `H₋`), `α` chosen to put a critical point on the axis at a
  random height in `H₊`, kept when it is a maximum; poles on the axis between that maximum and
  the saddles of `H₊`, `ND` heights per saddle within 30 % of the saddle height, `NQ` values of
  `q` as in `axis`; counts the poles and `q` with a maximum off the axis (`|x| > 10⁻⁶`) and the
  violations of (S2).
- `s1 N SEED ND NQ`: two-sided configurations (one or two positive sites in each half-plane), a
  maximum planted in `H₊` (α and β solved from `∇f = 0` at a random point, kept when both are
  positive and the point is a maximum); poles on both descending half-axes of every saddle in
  `H₋`, `ND` distances, `NQ` values of `q`; counts the pairs with a maximum in `H₋`.

Backs claims VS2d, VCasc, VS2a, VS2c, VS1 of `reports/ProbeCheck.txt`. Compile from `proofs/`
to a binary under `$TMPDIR`, never in the tree.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Probe.CheckPole

@[noinline] def f0 : Float := 0.0
@[noinline] def f1 : Float := 1.0
@[noinline] def f2 : Float := 2.0
@[noinline] def f3 : Float := 3.0
@[noinline] def fH : Float := 0.5
@[noinline] def fTwoPi : Float := 6.283185307179586

structure Site where
  x : Float
  y : Float
  q : Float
deriving Inhabited

/-- A critical point: position, kind (2 maximum, 1 saddle, 0 minimum, -1 degenerate), the
negative eigenvalue and its eigenvector (for saddles). -/
structure Crit where
  x : Float
  y : Float
  kind : Int
  lam : Float
  vx : Float
  vy : Float
deriving Inhabited

-- ------------------------------------------------------------------ random numbers
structure Rng where
  s : UInt64

def Rng.next (g : Rng) : Rng × Float :=
  let a := g.s ^^^ (g.s >>> 12)
  let b := a ^^^ (a <<< 25)
  let c := b ^^^ (b >>> 27)
  let o := c * 2685821657736338717
  ({ s := c }, (o >>> 11).toFloat / 9007199254740992.0)

def Rng.ofSeed (n : Nat) : Rng := { s := (n.toUInt64 + 7) * 0x9E3779B97F4A7C15 }

-- ------------------------------------------------------------------ parsing
def parseChars (cs : List Char) : Float := Id.run do
  let (neg, cs) := match cs with
    | '-' :: t => (true, t) | '+' :: t => (false, t) | t => (false, t)
  let mant := cs.takeWhile (fun c => c != 'e' && c != 'E')
  let ex := (cs.dropWhile (fun c => c != 'e' && c != 'E')).drop 1
  let ip := mant.takeWhile (· != '.')
  let fp := (mant.dropWhile (· != '.')).drop 1
  let n := (ip ++ fp).foldl (fun a c => 10*a + (c.toNat - 48)) 0
  let (eneg, ed) := match ex with
    | '-' :: t => (true, t) | '+' :: t => (false, t) | t => (false, t)
  let e := ed.foldl (fun a c => 10*a + (c.toNat - 48)) 0
  let v : Float :=
    if eneg then Float.ofScientific n true (e + fp.length)
    else if e ≥ fp.length then Float.ofScientific n false (e - fp.length)
    else Float.ofScientific n true (fp.length - e)
  return if neg then -v else v

def parseFloat (s : String) : Float := parseChars s.toList

/-- Whitespace-separated words of a line, as character lists. -/
def words (cs : List Char) : List (List Char) := Id.run do
  let mut out : List (List Char) := []
  let mut cur : List Char := []
  for c in cs do
    if c == ' ' || c == '\t' || c == '\r' then
      if !cur.isEmpty then out := cur.reverse :: out; cur := []
    else cur := c :: cur
  if !cur.isEmpty then out := cur.reverse :: out
  return out.reverse

/-- Sites in groups `x y z q`. -/
def groups (ws : List (List Char)) : Array Site := Id.run do
  let a := ws.toArray
  let mut out : Array Site := #[]
  for i in [0:a.size / 4] do
    out := out.push { x := parseChars a[4*i]!, y := parseChars a[4*i+1]!,
                      q := parseChars a[4*i+3]! }
  return out

/-- The lines of a text, as character lists. -/
def splitLines (cs : List Char) : List (List Char) := Id.run do
  let mut out : List (List Char) := []
  let mut cur : List Char := []
  for c in cs do
    if c == '\n' then out := cur.reverse :: out; cur := []
    else cur := c :: cur
  return (cur.reverse :: out).reverse

def readConfig (path : String) (idx : Nat) : IO (Array Site) := do
  let txt ← IO.FS.readFile path
  let mut rows : Array Site := #[]
  let mut cfgs : Array (Array Site) := #[]
  for line in splitLines txt.toList do
    let body := line.takeWhile (· != '#')
    let ws := words body
    match ws with
    | [] => pure ()
    | w :: rest =>
      if w == "CFG".toList then cfgs := cfgs.push (groups rest)
      else rows := rows ++ groups ws
  let s := if cfgs.size > 0 then cfgs[idx]! else rows
  -- similarity sending the two negative sites to (-1, 0), (1, 0)
  let a := s[0]!; let b := s[1]!
  let dx := b.x - a.x; let dy := b.y - a.y
  let n2 := dx*dx + dy*dy
  let mx := fH*(a.x + b.x); let my := fH*(a.y + b.y)
  return s.map fun p =>
    let ux := p.x - mx; let uy := p.y - my
    { x := f2*(ux*dx + uy*dy)/n2, y := f2*(-ux*dy + uy*dx)/n2, q := p.q }

-- ------------------------------------------------------------------ the potential
/-- `(gx, gy, hxx, hxy, hyy, dmin, gscale)` at `(x, y)`. -/
def jet (s : Array Site) (x y : Float) :
    Float × Float × Float × Float × Float × Float × Float := Id.run do
  let mut gx := f0; let mut gy := f0; let mut hxx := f0; let mut hxy := f0; let mut hyy := f0
  let mut dmin := 1e300; let mut gs := f0
  for p in s do
    let dx := x - p.x; let dy := y - p.y
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let i3 := f1/(r2*r); let i5 := i3/r2
    gx := gx - p.q*dx*i3; gy := gy - p.q*dy*i3
    hxx := hxx + p.q*(f3*dx*dx*i5 - i3)
    hxy := hxy + p.q*f3*dx*dy*i5
    hyy := hyy + p.q*(f3*dy*dy*i5 - i3)
    dmin := min dmin r
    gs := gs + p.q.abs/r2
  return (gx, gy, hxx, hxy, hyy, dmin, gs)

def newton (s : Array Site) (x0 y0 : Float) : Option (Float × Float) := Id.run do
  let mut x := x0; let mut y := y0
  for _ in [0:200] do
    let (gx, gy, hxx, hxy, hyy, dmin, gs) := jet s x y
    let det := hxx*hyy - hxy*hxy
    if det == f0 || det.isNaN then return none
    let dx := (-hyy*gx + hxy*gy)/det
    let dy := (hxy*gx - hxx*gy)/det
    let st := Float.sqrt (dx*dx + dy*dy)
    let cap := 0.3*dmin
    let sc := if st > cap then cap/st else f1
    x := x + sc*dx; y := y + sc*dy
    if x.isNaN || y.isNaN || x.abs + y.abs > 1e7 then return none
    if st < 1e-12*dmin + 2e-15*(x.abs + y.abs) then
      let (gx, gy, _, _, _, _, gs2) := jet s x y
      if Float.sqrt (gx*gx + gy*gy) ≤ 1e-8*gs2 then return some (x, y) else return none
    let _ := gs
  return none

def classify (s : Array Site) (x y : Float) : Crit := Id.run do
  let (_, _, hxx, hxy, hyy, _, _) := jet s x y
  let tr := hxx + hyy
  let d := Float.sqrt ((hxx - hyy)*(hxx - hyy)/4.0 + hxy*hxy)
  let l1 := tr/f2 - d; let l2 := tr/f2 + d
  let big := max l1.abs l2.abs
  -- eigenvector of l1
  let (vx, vy) :=
    if hxy.abs > 1e-300 then
      let n := Float.sqrt (hxy*hxy + (l1 - hxx)*(l1 - hxx)); (hxy/n, (l1 - hxx)/n)
    else if hxx ≤ hyy then (f1, f0) else (f0, f1)
  let kind : Int :=
    if l1.abs < 1e-9*big || l2.abs < 1e-9*big then -1
    else if l2 < f0 then 2 else if l1 > f0 then 0 else 1
  return { x, y, kind, lam := l1, vx, vy }

/-- The census: all critical points found. -/
def census (s : Array Site) (seed : Nat) : Array Crit := Id.run do
  let mut g := Rng.ofSeed seed
  let mut starts : Array (Float × Float) := #[]
  let mut span := f1
  for p in s do span := max span (max p.x.abs p.y.abs)
  for i in [0:s.size] do
    let p := s[i]!
    let mut d := 1e300
    for j in [0:s.size] do
      if j != i then
        let q := s[j]!
        d := min d (Float.sqrt ((p.x - q.x)*(p.x - q.x) + (p.y - q.y)*(p.y - q.y)))
    let mut radii : Array Float := #[1.6*d, 2.5*d, 4.0*d]
    for k in [0:15] do radii := radii.push (d*Float.exp (-(k.toFloat)*fH*Float.log 10.0))
    for r in radii do
      let (g1, ph) := g.next; g := g1
      for a in [0:12] do
        let t := fTwoPi*(a.toFloat + ph)/12.0
        starts := starts.push (p.x + r*Float.cos t, p.y + r*Float.sin t)
  for _ in [0:300] do
    let (g1, u) := g.next; let (g2, v) := g1.next; g := g2
    starts := starts.push (3.0*span*(f2*u - f1), 3.0*span*(f2*v - f1))
  for R in [10.0, 100.0, 1000.0] do
    for a in [0:12] do
      let t := fTwoPi*(a.toFloat + 0.21)/12.0
      starts := starts.push (R*span*Float.cos t, R*span*Float.sin t)
  let mut found : Array Crit := #[]
  for pass in [0:4] do
    let mut fresh : Array Crit := #[]
    for (x0, y0) in starts do
      match newton s x0 y0 with
      | none => pure ()
      | some (x, y) =>
        let (_, _, _, _, _, dmin, _) := jet s x y
        let dup := (found ++ fresh).any fun c =>
          (c.x - x).abs + (c.y - y).abs < 1e-8*dmin
        if !dup then fresh := fresh.push (classify s x y)
    if fresh.isEmpty then break
    found := found ++ fresh
    if pass == 3 then break
    -- small rings about the new points
    starts := #[]
    for c in fresh do
      let mut l := 1e300
      for p in s do l := min l (Float.sqrt ((p.x - c.x)*(p.x - c.x) + (p.y - c.y)*(p.y - c.y)))
      for e in found do
        let d := Float.sqrt ((e.x - c.x)*(e.x - c.x) + (e.y - c.y)*(e.y - c.y))
        if d > f0 then l := min l d
      for k in [1:5] do
        let r := l*Float.exp (-(k.toFloat)*Float.log 10.0)
        for a in [0:8] do
          let t := fTwoPi*(a.toFloat + 0.43)/8.0
          starts := starts.push (c.x + r*Float.cos t, c.y + r*Float.sin t)
  return found

structure Counts where
  mp : Nat := 0
  mm : Nat := 0
  m0 : Nat := 0
  sp : Nat := 0
  sm : Nat := 0
  mins : Nat := 0
  degen : Nat := 0
  ph : Bool := true
deriving Inhabited

def counts (s : Array Site) (cs : Array Crit) : Counts := Id.run do
  let mut c : Counts := {}
  for p in cs do
    match p.kind with
    | 2 => if p.y > f0 then c := { c with mp := c.mp + 1 }
           else if p.y < f0 then c := { c with mm := c.mm + 1 }
           else c := { c with m0 := c.m0 + 1 }
    | 1 => if p.y > f0 then c := { c with sp := c.sp + 1 } else c := { c with sm := c.sm + 1 }
    | 0 => c := { c with mins := c.mins + 1 }
    | _ => c := { c with degen := c.degen + 1 }
  let tot := c.mp + c.mm + c.m0 + c.mins + s.size
  return { c with ph := c.degen == 0 && c.sp + c.sm + 1 == tot }

def sidePos (s : Array Site) : Nat × Nat := Id.run do
  let mut p := 0; let mut m := 0
  for t in s do
    if t.q > f0 then
      if t.y > f0 then p := p + 1 else if t.y < f0 then m := m + 1
  return (p, m)

def kindName (k : Int) : String :=
  match k with | 2 => "max" | 1 => "saddle" | 0 => "min" | _ => "degenerate"

def cmdCen (path : String) (idx seed : Nat) : IO Unit := do
  let s ← readConfig path idx
  let cs := census s seed
  let c := counts s cs
  let (pp, pm) := sidePos s
  IO.println s!"{path} [{idx}]: {s.size} sites, m+ {pp}, m- {pm}; M+ {c.mp}, M- {c.mm}, \
    M on line {c.m0}, S+ {c.sp}, S- {c.sm}, minima {c.mins}, degenerate {c.degen}, PH {c.ph}"
  for p in cs do
    IO.println s!"  {kindName p.kind} ({p.x}, {p.y}) lambda- {p.lam}"

def withPole (s : Array Site) (px py q : Float) : Array Site := s.push { x := px, y := py, q }

def cmdQscan (path : String) (idx : Nat) (px py q0 q1 : Float) (nq seed : Nat) : IO Unit := do
  let s ← readConfig path idx
  let (pp, _) := sidePos (withPole s px py f1)
  IO.println s!"{path} [{idx}] pole ({px}, {py}): m+ with pole {pp}, (S2) bound M+ <= {pp + 1}"
  let mut best := 0
  for i in [0:nq] do
    let q := q0*Float.exp (Float.log (q1/q0)*i.toFloat/(max 1 (nq - 1)).toFloat)
    let t := withPole s px py q
    let c := counts t (census t seed)
    best := max best c.mp
    IO.println s!"  q {q}: M+ {c.mp}, M- {c.mm}, S+ {c.sp}, PH {c.ph}"
  IO.println s!"max M+ over the scan {best}"

/-- Scan `q` for one pole; returns `(max M+, max M-, max M, all PH)`. -/
def scanPole (s : Array Site) (px py qc : Float) (nq seed : Nat) : Nat × Nat × Nat × Bool :=
  Id.run do
  let mut a := 0; let mut b := 0; let mut t := 0; let mut ok := true
  for i in [0:nq] do
    let q := qc*Float.exp (Float.log 10.0*(6.0*i.toFloat/(max 1 (nq - 1)).toFloat - f3))
    let w := withPole s px py q
    let c := counts w (census w seed)
    a := max a c.mp; b := max b c.mm; t := max t (c.mp + c.mm + c.m0)
    ok := ok && c.ph
  return (a, b, t, ok)

def cmdAxis (path : String) (idx nd nq seed : Nat) : IO Unit := do
  let s ← readConfig path idx
  let cs := census s seed
  let c0 := counts s cs
  let (bp, bm) := sidePos s
  IO.println s!"{path}: bed m+ {bp}, m- {bm}, M+ {c0.mp}, M- {c0.mm}, PH {c0.ph}"
  let mut histP : Array Nat := Array.replicate 5 0
  let mut histM : Array Nat := Array.replicate 5 0
  let mut worstTot : Int := -100
  let mut poles := 0; let mut badPH := 0
  for c in cs do
    if c.kind != 1 then continue
    let mut d := 1e300
    for p in s do d := min d (Float.sqrt ((p.x - c.x)*(p.x - c.x) + (p.y - c.y)*(p.y - c.y)))
    for sg in [f1, -f1] do
      for i in [0:nd] do
        let t := d*0.02*Float.exp (Float.log 1500.0*i.toFloat/(max 1 (nd - 1)).toFloat)
        let px := c.x + sg*t*c.vx; let py := c.y + sg*t*c.vy
        if py.abs < 1e-12 then continue
        let (pp, pm) := sidePos (withPole s px py f1)
        let (a, b, tt, ok) := scanPole s px py (c.lam.abs*t*t*t) nq seed
        poles := poles + 1
        if !ok then badPH := badPH + 1
        let eP : Int := (a : Int) - (pp : Int)
        let eM : Int := (b : Int) - (pm : Int)
        histP := histP.modify (Int.toNat (max 0 (min 4 (eP + 2)))) (· + 1)
        histM := histM.modify (Int.toNat (max 0 (min 4 (eM + 2)))) (· + 1)
        worstTot := max worstTot ((tt : Int) - ((pp + pm) : Int))
        if eP ≥ 2 || eM ≥ 2 || (tt : Int) > ((pp + pm) : Int) then
          IO.println s!"  VIOLATION pole ({px}, {py}) saddle ({c.x}, {c.y}) max M+ {a} M- {b}"
  IO.println s!"{path}: {poles} poles; histogram of max(M+ - m+(p)) over -2..2: {histP}; \
    of max(M- - m-(p)): {histM}; max(M - m(p)) {worstTot}; scans with PH failing {badPH}"

def cmdSym (n seed nd nq : Nat) : IO Unit := do
  let mut g := Rng.ofSeed seed
  let mut kept := 0; let mut poles := 0; let mut offAxis := 0; let mut viol := 0
  let mut tightP := 0
  for t in [0:n] do
    let mut v : Array Float := #[]
    for _ in [0:9] do
      let (g1, u) := g.next; g := g1; v := v.push u
    let y0 := -(0.5 + 2.5*v[0]!)
    let mut bg : Array Site := #[{ x := f0, y := y0, q := f1 }]
    let x1 := 0.3 + 2.0*v[1]!; let y1 := -(0.3 + 2.5*v[2]!); let q1 := 0.1 + v[3]!
    bg := bg.push { x := x1, y := y1, q := q1 } |>.push { x := -x1, y := y1, q := q1 }
    if v[4]! > fH then
      let x2 := 0.3 + 3.0*v[5]!; let y2 := -(0.3 + 2.5*v[6]!); let q2 := 0.05 + fH*v[7]!
      bg := bg.push { x := x2, y := y2, q := q2 } |>.push { x := -x2, y := y2, q := q2 }
    let ys := 0.2 + 2.5*v[8]!
    -- α from f_y(0, ys) = 0 with α = β
    let (_, gyB, _, _, _, _, _) := jet bg f0 ys
    let al := -gyB*Float.pow (f1 + ys*ys) 1.5/(f2*ys)
    if al ≤ f0 then continue
    let s : Array Site :=
      #[{ x := -f1, y := f0, q := -al }, { x := f1, y := f0, q := -al }] ++ bg
    let cr := classify s f0 ys
    if cr.kind != 2 then continue
    kept := kept + 1
    let cs := census s seed
    for c in cs do
      if c.kind != 1 || c.y ≤ f0 then continue
      -- poles on the axis within 30 % of the saddle height (and of the maximum height)
      for hgt in [c.y, ys] do
        for i in [0:nd] do
          let py := hgt*(0.7 + 0.6*i.toFloat/(max 1 (nd - 1)).toFloat)
          let (pp, _) := sidePos (withPole s f0 py f1)
          poles := poles + 1
          let qc := c.lam.abs*Float.pow ((c.y - py).abs + 0.05*c.y) 3.0
          let mut bestP := 0
          for k in [0:nq] do
            let q := qc*Float.exp (Float.log 10.0*(6.0*k.toFloat/(max 1 (nq - 1)).toFloat - f3))
            let w := withPole s f0 py q
            let cw := census w seed
            let cc := counts w cw
            bestP := max bestP cc.mp
            if cw.any (fun e => e.kind == 2 && e.x.abs > 1e-6) then
              offAxis := offAxis + 1
              IO.println s!"  config {t}: pole (0, {py}) q {q}: off-axis maximum, M+ {cc.mp}"
          if bestP ≥ pp + 2 then
            viol := viol + 1
            IO.println s!"  config {t}: pole (0, {py}): VIOLATION M+ {bestP}"
          if bestP == pp + 1 then tightP := tightP + 1
  IO.println s!"sym {n} {seed}: kept {kept} configurations, {poles} poles; (pole, q) with an \
    off-axis maximum {offAxis}; poles keeping (S2) tight {tightP}; violations {viol}"

def cmdS1 (n seed nd nq : Nat) : IO Unit := do
  let mut g := Rng.ofSeed seed
  let mut kept := 0; let mut poles := 0; let mut hits := 0; let mut both := 0
  for t in [0:n] do
    let mut v : Array Float := #[]
    for _ in [0:16] do
      let (g1, u) := g.next; g := g1; v := v.push u
    let mut bg : Array Site := #[]
    bg := bg.push { x := 3.0*(v[0]! - fH), y := -(0.2 + 2.0*v[1]!), q := 0.2 + v[2]! }
    bg := bg.push { x := 3.0*(v[3]! - fH), y := 0.2 + 2.0*v[4]!, q := 0.05 + 0.3*v[5]! }
    if v[6]! > fH then
      bg := bg.push { x := 3.0*(v[7]! - fH), y := -(0.2 + 2.0*v[8]!), q := 0.1 + v[9]! }
    if v[10]! > 0.7 then
      bg := bg.push { x := 3.0*(v[11]! - fH), y := 0.2 + 2.0*v[12]!, q := 0.02 + 0.2*v[13]! }
    let xs := 2.0*(v[14]! - fH); let ys := 0.1 + 1.5*v[15]!
    -- solve ∇B + α ∇(-1/r_a) + β ∇(-1/r_b) = 0 at (xs, ys)
    let (bx, by_, _, _, _, _, _) := jet bg xs ys
    let ax := xs + f1; let ay := ys; let ra := Float.sqrt (ax*ax + ay*ay)
    let cx := xs - f1; let cy := ys; let rb := Float.sqrt (cx*cx + cy*cy)
    let ux := ax/(ra*ra*ra); let uy := ay/(ra*ra*ra)
    let wx := cx/(rb*rb*rb); let wy := cy/(rb*rb*rb)
    let det := ux*wy - uy*wx
    if det.abs < 1e-14 then continue
    let al := (-bx*wy + by_*wx)/det
    let be := (-ux*by_ + uy*bx)/det
    if al ≤ f0 || be ≤ f0 then continue
    let s : Array Site :=
      #[{ x := -f1, y := f0, q := -al }, { x := f1, y := f0, q := -be }] ++ bg
    if (classify s xs ys).kind != 2 then continue
    kept := kept + 1
    let cs := census s seed
    for c in cs do
      if c.kind != 1 || c.y ≥ f0 then continue
      let mut d := 1e300
      for p in s do d := min d (Float.sqrt ((p.x - c.x)*(p.x - c.x) + (p.y - c.y)*(p.y - c.y)))
      for sg in [f1, -f1] do
        for i in [0:nd] do
          let tt := d*0.02*Float.exp (Float.log 1500.0*i.toFloat/(max 1 (nd - 1)).toFloat)
          let px := c.x + sg*tt*c.vx; let py := c.y + sg*tt*c.vy
          poles := poles + 1
          for k in [0:nq] do
            let q := c.lam.abs*tt*tt*tt*
              Float.exp (Float.log 10.0*(6.0*k.toFloat/(max 1 (nq - 1)).toFloat - f3))
            let w := withPole s px py q
            let cc := counts w (census w seed)
            if cc.mm > 0 then
              hits := hits + 1
              if cc.mp > 0 then both := both + 1
              IO.println s!"  config {t}: pole ({px}, {py}) q {q}: M- {cc.mm}, M+ {cc.mp}"
  IO.println s!"s1 {n} {seed}: kept {kept} configurations, {poles} poles; (pole, q) with a \
    maximum in H- {hits}, with maxima on both sides {both}"

def run (args : List String) : IO Unit := do
  match args with
  | ["cen", f, i, sd] => cmdCen f i.toNat! sd.toNat!
  | ["qscan", f, i, px, py, q0, q1, nq, sd] =>
    cmdQscan f i.toNat! (parseFloat px) (parseFloat py) (parseFloat q0) (parseFloat q1)
      nq.toNat! sd.toNat!
  | ["axis", f, i, nd, nq, sd] => cmdAxis f i.toNat! nd.toNat! nq.toNat! sd.toNat!
  | ["sym", n, sd, nd, nq] => cmdSym n.toNat! sd.toNat! nd.toNat! nq.toNat!
  | ["s1", n, sd, nd, nq] => cmdS1 n.toNat! sd.toNat! nd.toNat! nq.toNat!
  | _ => IO.println "usage: see the module docstring"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Probe.CheckPole

/-- Entry point, see the module docstring. -/
def main (args : List String) : IO Unit :=
  Max.Hypotheses.PolyMax.Scratch.Maxima.Probe.CheckPole.run args
