/-! # Gamma scan of the pole family (Lean `Float`, evidence only)

The max-arcs of the pole family f_q = f_0 + q / r_p for all q > 0 at once. On each circle of
radius r = RMIN · RATIO^k about the pole p the program finds the local maxima of f_0 on the circle
(sign changes + to - of ∂f_0/∂θ on NTH angles, refined by bisection), keeps those with
Q = r² ∂f_0/∂r > 0 at which the Hessian of f_Q is negative definite, and links them across radii
into max-arcs. The depth max_q N(q) is the largest number of arcs with at least three radii whose
Q-intervals share a value (P4 of `reports/Sides.txt`). The scan can only undercount (F6).

Arguments:
- `gam file FILE IDX SITE [FLIP] [RMIN] [RMAX] [RATIO] [NTH]`: configuration IDX of FILE, the
  positive site SITE is the pole (its charge is ignored), the other sites are the background;
  FLIP = 1 mirrors first. Prints the arcs and the depth.
- `gam rand MLOW MBG NCFG SEED [NP] [NTH] [RATIO] [PLANT]`: NCFG random backgrounds with MLOW far
  and MBG near charges, (α, β) = F(x0) at a random point x0 (in K when PLANT = 1 and one is
  found), NP random poles each; prints the deep cases and the histograms of the depth and of the
  number of max-arcs.

Claims backed (`reports/Sides.txt`): F2 (`gam file records/beds/gadB_m2.txt 0 3 0 1e-5 40 1.01
1440`: depth 2), F3 (`gam rand 1 0 600 11 12 600 1.03 1`, `gam rand 2 0 600 12 12 600 1.03 1`,
`gam rand 3 0 400 13 12 600 1.03 1`: depth never above 2 in 19 044 poles), F6 (`gam rand 1 0 60
11 12 600 1.03 1` against `gam rand 1 0 60 11 12 2400 1.01 1`), F7 (`gam rand 1 1 200 41 8 600
1.03 1`). Written by the side-count prover (`max.uQiZQVNJ`, fifteenth session, round two) as the
concatenation of the parts `PLib`, `KCore`, `Tools`, `GamLib` and `GamMain`, inlined here in that
order; the header comments of the parts are kept.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Sides.Gam

-- Independent planar census (verifier).  f(x) = sum_j q_j / |x - p_j| on the plane z = 0.
-- Newton census + independent ascent counter for maxima.

@[noinline] def c0 : Float := 0.0
@[noinline] def c1 : Float := 1.0
@[noinline] def c2 : Float := 2.0
@[noinline] def c3 : Float := 3.0
@[noinline] def cH : Float := 0.5
@[noinline] def cCap : Float := 0.25
@[noinline] def cTol : Float := 1e-13
@[noinline] def cAcc : Float := 1e-10
@[noinline] def cDup : Float := 1e-8
@[noinline] def cTwoPi : Float := 6.283185307179586
@[noinline] def cTen : Float := 10.0

structure Site where
  x : Float
  y : Float
  q : Float
deriving Inhabited

-- ------------------------------------------------------------ parsing
def digitsNat (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else
  cs.foldl (fun a c => a.bind fun n =>
      if c.isDigit then some (10*n + (c.toNat - 48)) else none) (some 0)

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
  let v := if k < 0 then Float.ofScientific M true k.natAbs else Float.ofScientific M false k.natAbs
  return some (if ng then -v else v)

def wordsOf : List Char → List Char → List (List Char)
  | [], cur => if cur.isEmpty then [] else [cur.reverse]
  | c :: t, cur =>
    if c == ' ' || c == '\t' || c == '\r' then
      (if cur.isEmpty then wordsOf t [] else cur.reverse :: wordsOf t [])
    else wordsOf t (c :: cur)

def linesOf : List Char → List Char → List (List Char)
  | [], cur => [cur.reverse]
  | c :: t, cur => if c == '\n' then cur.reverse :: linesOf t [] else linesOf t (c :: cur)

def groups4 : List Float → Array Site → Array Site
  | x :: y :: _ :: q :: t, acc => groups4 t (acc.push {x := x, y := y, q := q})
  | _, acc => acc

-- first CFG line (index idx among CFG lines) or rows "x y z q"
def parseCfg (txt : String) (idx : Nat) : Array Site := Id.run do
  let ls := linesOf txt.toList []
  let mut rows : Array Site := #[]
  let mut cfgs : Array (Array Site) := #[]
  for l in ls do
    let l := l.takeWhile (· != '#')
    let ws := wordsOf l []
    match ws with
    | [] => pure ()
    | w :: t =>
      if w == ['C','F','G'] then
        let nums := t.filterMap numOf
        cfgs := cfgs.push (groups4 nums #[])
      else
        let nums := ws.filterMap numOf
        if nums.length == 4 then rows := rows.push {x := nums[0]!, y := nums[1]!, q := nums[3]!}
  if cfgs.size > idx then return cfgs[idx]! else return rows

-- ------------------------------------------------------------ jets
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
  dn : Float
  near : Nat
deriving Inhabited

def jet (ss : Array Site) (x y : Float) : Jet := Id.run do
  let mut f := c0; let mut gx := c0; let mut gy := c0
  let mut hxx := c0; let mut hxy := c0; let mut hyy := c0
  let mut w := c0; let mut wa := c0; let mut sc := c0
  let mut dn := 1e300; let mut nr := 0
  for i in [0:ss.size] do
    let s := ss[i]!
    let dx := x - s.x; let dy := y - s.y
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let ir := c1 / r
    let ir3 := ir*ir*ir
    let ir5 := ir3*ir*ir
    f := f + s.q*ir
    gx := gx - s.q*dx*ir3
    gy := gy - s.q*dy*ir3
    hxx := hxx + s.q*(c3*dx*dx*ir5 - ir3)
    hxy := hxy + s.q*c3*dx*dy*ir5
    hyy := hyy + s.q*(c3*dy*dy*ir5 - ir3)
    w := w + s.q*ir3
    wa := wa + s.q.abs*ir3
    sc := sc + s.q.abs*ir*ir
    if r < dn then dn := r; nr := i
  return {f, gx, gy, hxx, hxy, hyy, w, wabs := wa, sc, dn, near := nr}

-- eigenvalues (small, large) of [[a,b],[b,c]], small computed stably
def eig2 (a b c : Float) : Float × Float :=
  let m := (a + c) / c2
  let d := Float.sqrt (((a - c)/c2)^2 + b*b)
  let l1 := m - d
  let l2 := m + d
  let det := a*c - b*b
  if l1.abs > l2.abs then (l1, if l1 != c0 then det / l1 else l2)
  else (if l2 != c0 then det / l2 else l1, l2)

-- ------------------------------------------------------------ rng
structure Rng where
  s : UInt64

def Rng.next (r : Rng) : Rng × Float :=
  let x := r.s
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  let x := x ^^^ (x <<< 17)
  ({s := x}, (x >>> 11).toFloat / 9007199254740992.0)

-- ------------------------------------------------------------ Newton
def newton (ss : Array Site) (x0 y0 R : Float) (maxit : Nat) : Option (Float × Float) := Id.run do
  let mut x := x0; let mut y := y0; let mut good := 0
  for _ in [0:maxit] do
    let j := jet ss x y
    let gn := Float.sqrt (j.gx*j.gx + j.gy*j.gy) / j.sc
    if gn < cTol then
      good := good + 1
      if good >= 2 then return some (x, y)
    let det := j.hxx*j.hyy - j.hxy*j.hxy
    let mut px := c0; let mut py := c0
    if det.abs > 1e-280 then
      px := -(j.hyy*j.gx - j.hxy*j.gy)/det
      py := -(-j.hxy*j.gx + j.hxx*j.gy)/det
    else
      px := j.gx; py := j.gy
    let L := Float.sqrt (px*px + py*py)
    let cap := cCap * j.dn
    if L > cap then
      px := px*cap/L; py := py*cap/L
    x := x + px; y := y + py
    if !(x.isFinite && y.isFinite) then return none
    if (x*x + y*y) > R*R then return none
  let j := jet ss x y
  let gn := Float.sqrt (j.gx*j.gx + j.gy*j.gy) / j.sc
  if gn < cAcc then return some (x, y) else return none

-- ------------------------------------------------------------ classification
structure CP where
  x : Float
  y : Float
  kind : Nat     -- 0 max, 1 min, 2 light saddle, 3 heavy saddle, 4 degenerate
  ratio : Float  -- min|eig|/max|eig|
  wrel : Float   -- W / wabs
  f : Float
  dn : Float
  near : Nat
  hits : Nat
deriving Inhabited

def classify (ss : Array Site) (x y : Float) : CP :=
  let j := jet ss x y
  let (l1, l2) := eig2 j.hxx j.hxy j.hyy
  let a1 := l1.abs; let a2 := l2.abs
  let ratio := (if a1 < a2 then a1 else a2) / (if a1 < a2 then a2 else a1)
  let det := l1*l2
  let kind :=
    if ratio < 1e-9 then 4
    else if det > c0 then (if l1 + l2 < c0 then 0 else 1)
    else (if j.w < c0 then 2 else 3)
  {x, y, kind, ratio, wrel := j.w / j.wabs, f := j.f, dn := j.dn, near := j.near, hits := 1}

def findDup (cps : Array CP) (x y dn : Float) : Option Nat := Id.run do
  for i in [0:cps.size] do
    let c := cps[i]!
    let d := Float.sqrt ((c.x - x)^2 + (c.y - y)^2)
    let s := if c.dn < dn then c.dn else dn
    if d < cDup * s then return some i
  return none

def addCP (ss : Array Site) (cps : Array CP) (p : Float × Float) : Array CP × Bool :=
  let j := jet ss p.1 p.2
  match findDup cps p.1 p.2 j.dn with
  | some i => (cps.modify i (fun c => {c with hits := c.hits + 1}), false)
  | none => (cps.push (classify ss p.1 p.2), true)

-- geometry
def nearestOther (ss : Array Site) (i : Nat) : Float := Id.run do
  let mut d := 1e300
  for j in [0:ss.size] do
    if j != i then
      let e := Float.sqrt ((ss[i]!.x - ss[j]!.x)^2 + (ss[i]!.y - ss[j]!.y)^2)
      if e < d then d := e
  return d

def diamOf (ss : Array Site) : Float := Id.run do
  let mut d := c0
  for i in [0:ss.size] do
    for j in [0:ss.size] do
      let e := Float.sqrt ((ss[i]!.x - ss[j]!.x)^2 + (ss[i]!.y - ss[j]!.y)^2)
      if e > d then d := e
  return d

def centroid (ss : Array Site) : Float × Float := Id.run do
  let mut sx := c0; let mut sy := c0
  for s in ss do sx := sx + s.x; sy := sy + s.y
  let n := ss.size.toFloat
  return (sx/n, sy/n)

-- ------------------------------------------------------------ census
structure Census where
  cps : Array CP
  starts : Nat
  conv : Nat
  lastNew : Nat
  newReseed : Nat
deriving Inhabited

def census (ss : Array Site) (S : Nat) (seed : UInt64) (rounds : Nat) : Census := Id.run do
  let n := ss.size
  let diam := diamOf ss
  let (cx, cy) := centroid ss
  let R := diam * 1e7
  let mut rng : Rng := {s := seed * 0x9E3779B97F4A7C15 + 12345}
  let mut cps : Array CP := #[]
  let mut conv := 0; let mut lastNew := 0; let mut cnt := 0
  -- phase 1: site log-polar (45%), box (25%), far (15%), pairs (15%)
  let nSite := (S * 45) / 100 / n
  for i in [0:n] do
    let d := nearestOther ss i
    for _ in [0:nSite] do
      let (r1, u) := rng.next; rng := r1
      let (r2, t) := rng.next; rng := r2
      let rad := d * Float.pow cTen (-8.0 + 8.5*u)
      let th := cTwoPi * t
      cnt := cnt + 1
      match newton ss (ss[i]!.x + rad*Float.cos th) (ss[i]!.y + rad*Float.sin th) R 300 with
      | some p =>
        conv := conv + 1
        let (c', nw) := addCP ss cps p
        cps := c'
        if nw then lastNew := cnt
      | none => pure ()
  for _ in [0:(S*25)/100] do
    let (r1, u) := rng.next; rng := r1
    let (r2, v) := rng.next; rng := r2
    cnt := cnt + 1
    match newton ss (cx + 3.0*diam*(2.0*u - 1.0)) (cy + 3.0*diam*(2.0*v - 1.0)) R 300 with
    | some p =>
      conv := conv + 1
      let (c', nw) := addCP ss cps p
      cps := c'
      if nw then lastNew := cnt
    | none => pure ()
  for _ in [0:(S*15)/100] do
    let (r1, u) := rng.next; rng := r1
    let (r2, t) := rng.next; rng := r2
    let rad := diam * Float.pow cTen (5.0*u - 0.5)
    let th := cTwoPi * t
    cnt := cnt + 1
    match newton ss (cx + rad*Float.cos th) (cy + rad*Float.sin th) R 400 with
    | some p =>
      conv := conv + 1
      let (c', nw) := addCP ss cps p
      cps := c'
      if nw then lastNew := cnt
    | none => pure ()
  let nPair := if n > 1 then (S*15)/100 / (n*(n-1)/2) else 0
  for i in [0:n] do
    for k in [i+1:n] do
      let a := ss[i]!; let b := ss[k]!
      let dx := b.x - a.x; let dy := b.y - a.y
      for _ in [0:nPair] do
        let (r1, u) := rng.next; rng := r1
        let (r2, v) := rng.next; rng := r2
        let off := (2.0*v - 1.0) * Float.pow cTen (-6.0*v.abs) * 0.5
        let s := -0.5 + 2.0*u
        cnt := cnt + 1
        match newton ss (a.x + s*dx - off*dy) (a.y + s*dy + off*dx) R 300 with
        | some p =>
          conv := conv + 1
          let (c', nw) := addCP ss cps p
          cps := c'
          if nw then lastNew := cnt
        | none => pure ()
  -- reseeding around found points
  let mut newRe := 0
  for _ in [0:rounds] do
    let cur := cps
    let mut found := 0
    for c in cur do
      for _ in [0:80] do
        let (r1, u) := rng.next; rng := r1
        let (r2, t) := rng.next; rng := r2
        let rad := c.dn * Float.pow cTen (-8.0 + 8.0*u)
        let th := cTwoPi * t
        cnt := cnt + 1
        match newton ss (c.x + rad*Float.cos th) (c.y + rad*Float.sin th) R 300 with
        | some p => conv := conv + 1; let (c', nw) := addCP ss cps p; cps := c'; if nw then
            lastNew := cnt
            found := found + 1
        | none => pure ()
    newRe := newRe + found
    if found == 0 then break
  return {cps, starts := cnt, conv, lastNew, newReseed := newRe}

-- ------------------------------------------------------------ ascent counter (independent of
-- Newton)
-- returns 0: max found (point), 1: ran into positive site, 2: escaped, 3: not converged
def ascend (ss : Array Site) (x0 y0 R : Float) (maxit : Nat) : Nat × Float × Float := Id.run do
  let mut x := x0; let mut y := y0
  for _ in [0:maxit] do
    let j := jet ss x y
    if ss[j.near]!.q > c0 &&
        j.dn < 1e-9 * (Float.sqrt (ss[j.near]!.x^2 + ss[j.near]!.y^2) + 1.0) then
      return (1, x, y)
    let gn := Float.sqrt (j.gx*j.gx + j.gy*j.gy)
    let (l1, l2) := eig2 j.hxx j.hxy j.hyy
    if gn / j.sc < 1e-12 && l2 < c0 then return (0, x, y)
    let mut px := c0; let mut py := c0
    if l2 < c0 then
      -- Newton step toward the maximum (H negative definite)
      let det := j.hxx*j.hyy - j.hxy*j.hxy
      px := -(j.hyy*j.gx - j.hxy*j.gy)/det
      py := -(-j.hxy*j.gx + j.hxx*j.gy)/det
    else
      let lam := if l1.abs > l2.abs then l1.abs else l2.abs
      let s := c1 / lam
      px := j.gx * s; py := j.gy * s
    let L := Float.sqrt (px*px + py*py)
    let cap := 0.2 * j.dn
    if L > cap then px := px*cap/L; py := py*cap/L
    x := x + px; y := y + py
    if !(x.isFinite && y.isFinite) then return (3, x, y)
    if (x*x + y*y) > R*R then return (2, x, y)
  return (3, x, y)

def kindName (k : Nat) : String :=
  match k with
    | 0 => "MAX" | 1 => "min" | 2 => "light-saddle" | 3 => "heavy-saddle"
    | _ => "DEGENERATE"

def chargeMap (ss : Array Site) (x y : Float) : Option (Float × Float) := Id.run do
  let a := ss[0]!; let b := ss[1]!
  let vx (s : Site) : Float × Float :=
    let dx := x - s.x; let dy := y - s.y
    let r := Float.sqrt (dx*dx + dy*dy)
    let ir3 := 1.0/(r*r*r)
    (dx*ir3, dy*ir3)
  let (ax, ay) := vx a; let (bx, by_) := vx b
  let mut sx := 0.0; let mut sy := 0.0
  for i in [2:ss.size] do
    let (ux, uy) := vx ss[i]!
    sx := sx + ss[i]!.q*ux; sy := sy + ss[i]!.q*uy
  let det := ax*by_ - ay*bx
  if det == 0.0 then return none
  let al := (sx*by_ - sy*bx)/det
  let be := (ax*sy - ay*sx)/det
  return some (al, be)

def withCharges (ss : Array Site) (al be : Float) : Array Site :=
  (ss.set! 0 {ss[0]! with q := -al}).set! 1 {ss[1]! with q := -be}

def inK (ss : Array Site) (x y : Float) : Bool :=
  match chargeMap ss x y with
  | none => false
  | some (al, be) =>
    if al <= 0.0 || be <= 0.0 then false else
    let j := jet (withCharges ss al be) x y
    let det := j.hxx*j.hyy - j.hxy*j.hxy
    det > 0.0 && j.hxx + j.hyy < 0.0

-- Tools shared by the programs of max.uQiZQVNJ (side count S2).  Concatenate after PLib.lean and
-- KCore.lean.
-- Convention after `normalise`: site 0 = a = (-1,0), site 1 = b = (1,0), both negative; the others
-- positive.

@[noinline] def k0 : Float := 0.0
@[noinline] def k1 : Float := 1.0
@[noinline] def k2 : Float := 2.0
@[noinline] def k3 : Float := 3.0
@[noinline] def kHalf : Float := 0.5
@[noinline] def kTen : Float := 10.0
@[noinline] def kPi : Float := 3.141592653589793

def fmt (x : Float) : String :=
  -- 6 significant digits, scientific when needed
  if x == 0.0 then "0" else
  let a := x.abs
  if a >= 1e-3 && a < 1e5 then
    let s := (Float.round (x * 1e6) / 1e6).toString
    s
  else
    let e := Float.floor (Float.log10 a)
    let m := x / Float.pow 10.0 e
    let ms := (Float.round (m * 1e4) / 1e4).toString
    ms ++ "e" ++ (e.toInt64.toInt |> toString)

-- similarity sending site 0 to (-1,0) and site 1 to (1,0); charges unchanged (critical points and
-- types are invariant; the potential is divided by the scale factor, which is irrelevant here)
def normalise (ss : Array Site) : Array Site :=
  let a := ss[0]!; let b := ss[1]!
  let mx := (a.x + b.x) / 2.0; let my := (a.y + b.y) / 2.0
  let dx := (b.x - a.x) / 2.0; let dy := (b.y - a.y) / 2.0
  let n2 := dx*dx + dy*dy
  -- z -> (z - m) * conj(d) / |d|^2
  ss.map fun s =>
    let ux := s.x - mx; let uy := s.y - my
    { x := (ux*dx + uy*dy) / n2, y := (uy*dx - ux*dy) / n2, q := s.q }

-- reflect in the line ab (after normalisation: y -> -y)
def mirrorY (ss : Array Site) : Array Site := ss.map fun s => { s with y := -s.y }

def cfgLine (ss : Array Site) : String := Id.run do
  let mut l := "CFG"
  for s in ss do l := l ++ s!" {s.x} {s.y} 0 {s.q}"
  return l

-- moment Y(x) = sum over positive sites q_k eta_k / r_k^3  (sites 0,1 are on the line)
def momentY (ss : Array Site) (x y : Float) : Float := Id.run do
  let mut s := 0.0
  for i in [2:ss.size] do
    let t := ss[i]!
    let dx := x - t.x; let dy := y - t.y
    let r := Float.sqrt (dx*dx + dy*dy)
    s := s + t.q * t.y / (r*r*r)
  return s

structure Crit where
  x : Float
  y : Float
  kind : Nat      -- 0 max, 1 min, 2 light saddle, 3 heavy saddle, 4 degenerate
  f : Float
  w : Float
  l1 : Float
  l2 : Float
deriving Inhabited

def critOf (ss : Array Site) (c : CP) : Crit :=
  let j := jet ss c.x c.y
  let (l1, l2) := eig2 j.hxx j.hxy j.hyy
  { x := c.x, y := c.y, kind := c.kind, f := j.f, w := j.w, l1 := l1, l2 := l2 }

-- census of the whole plane, returned as Crit
def censusAll (ss : Array Site) (S : Nat) (seed : UInt64) : Array Crit :=
  let cen := census ss S seed 2
  cen.cps.map (critOf ss)

def countKind (cs : Array Crit) (kind : Nat) (side : Int) : Nat :=
  (cs.filter fun c => c.kind == kind &&
    (side == 0 || (side > 0 && c.y > 0.0) || (side < 0 && c.y < 0.0))).size

def kname (k : Nat) : String :=
  match k with | 0 => "MAX " | 1 => "min " | 2 => "sadL" | 3 => "sadH" | _ => "DEG "

def numPos (ss : Array Site) (side : Int) : Nat := Id.run do
  let mut n := 0
  for i in [2:ss.size] do
    let t := ss[i]!
    if (side > 0 && t.y > 0.0) || (side < 0 && t.y < 0.0) || (side == 0 && t.y == 0.0) then
      n := n + 1
  return n
-- Gamma scan: the Cerf diagram of the pole family f_0 + q / r_p, all q > 0 at once.
-- Background ss (sites 0,1 = a,b with charges -alpha, -beta; the rest positive, the pole NOT
-- included).
-- Gamma = {x : d/dtheta f_0 = 0 on the circle |x - p| = r} = critical points of f_0 + q/r_p over
-- all q, with q(x) = Q(x) = r^2 d/dr f_0.  A point of Gamma with Q > 0 is a maximum of f_0 + Q/r_p
-- iff the Hessian H_0 + (Q/r^3)(3 e e^T - I) is negative definite.  On such a "max-arc" r decreases
-- as Q grows, so an arc meets each circle once; arcs are linked across consecutive radii by
-- nearest angle.

structure GPt where
  r : Float
  th : Float
  x : Float
  y : Float
  q : Float
  arc : Nat
deriving Inhabited

structure Arc where
  qlo : Float
  qhi : Float
  rlo : Float
  rhi : Float
  x0 : Float   -- point with the smallest q (far end)
  y0 : Float
  x1 : Float   -- point with the largest q (near end)
  y1 : Float
  n : Nat
deriving Inhabited

@[noinline] def gTwoPi : Float := 6.283185307179586
@[noinline] def gPi : Float := 3.141592653589793
@[noinline] def gThree : Float := 3.0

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

-- (1/r) d/dtheta f_0 at the point p + r (c, s): sum_j q_j (s dx - c dy) / r_j^3
def gThetaFast (F : Flat) (x y c s : Float) : Float := Id.run do
  let mut g := k0
  let n := F.xs.size
  for i in [0:n] do
    let dx := x - F.xs[i]!
    let dy := y - F.ys[i]!
    let r2 := dx*dx + dy*dy
    let ir := k1 / Float.sqrt r2
    g := g + F.qs[i]! * (s*dx - c*dy) * (ir*ir*ir)
  return g

-- max-type points of Gamma on one circle (y > ymin only)
def circleMax (ss : Array Site) (F : Flat) (cosT sinT : FloatArray) (px py r : Float) (nth : Nat)
    (ymin : Float) : Array GPt := Id.run do
  let mut out : Array GPt := #[]
  let dth := gTwoPi / nth.toFloat
  let mut prevOk := false
  let mut prevG := k0
  for i in [0:nth+1] do
    let c := cosT[i]!
    let s := sinT[i]!
    let y := py + r * s
    if y > ymin then
      let g := gThetaFast F (px + r*c) y c s
      if prevOk && ((prevG > k0 && g <= k0)) then
        -- a local maximum of f_0 on the circle lies in (prevTh, th): bisection
        let mut lo := dth * (i.toFloat - k1); let mut hi := dth * i.toFloat
        for _ in [0:44] do
          let mid := (lo + hi) * kHalf
          let cm := Float.cos mid; let sm := Float.sin mid
          let gm := gThetaFast F (px + r*cm) (py + r*sm) cm sm
          if gm > k0 then lo := mid else hi := mid
        let t := (lo + hi) * kHalf
        let c := Float.cos t; let s := Float.sin t
        let x := px + r*c; let yy := py + r*s
        let j := jet ss x yy
        let fr := c*j.gx + s*j.gy
        let q := r*r*fr
        if q > k0 then
          let w := q / (r*r*r)
          let hxx := j.hxx + w*(gThree*c*c - k1)
          let hxy := j.hxy + w*gThree*c*s
          let hyy := j.hyy + w*(gThree*s*s - k1)
          if hxx + hyy < k0 && hxx*hyy - hxy*hxy > k0 then
            out := out.push {r := r, th := t, x := x, y := yy, q := q, arc := 0}
      prevOk := true; prevG := g
    else
      prevOk := false
  return out

def angDist (a b : Float) : Float :=
  let d := (a - b).abs
  if d > gPi then gTwoPi - d else d

-- scan radii r = rmin * ratio^k up to rmax; returns the arcs
def gammaArcs (ss : Array Site) (px py rmin rmax ratio : Float) (nth : Nat) (ymin dthMax : Float) :
    Array Arc := Id.run do
  let F := flatOf ss
  let mut cosT : FloatArray := FloatArray.empty
  let mut sinT : FloatArray := FloatArray.empty
  let dth := gTwoPi / nth.toFloat
  for i in [0:nth+1] do
    cosT := cosT.push (Float.cos (dth * i.toFloat))
    sinT := sinT.push (Float.sin (dth * i.toFloat))
  let mut arcs : Array Arc := #[]
  let mut prev : Array GPt := #[]
  let mut r := rmin
  while r <= rmax do
    let cur0 := circleMax ss F cosT sinT px py r nth ymin
    let mut cur : Array GPt := #[]
    let mut used : Array Bool := Array.replicate prev.size false
    for pt in cur0 do
      -- nearest unused previous point
      let mut best := prev.size
      let mut bd := dthMax
      for k in [0:prev.size] do
        if !used[k]! then
          let d := angDist prev[k]!.th pt.th
          if d < bd then bd := d; best := k
      if best < prev.size then
        used := used.set! best true
        let a := prev[best]!.arc
        let A := arcs[a]!
        let A := { A with n := A.n + 1, rhi := r }
        let A := if pt.q < A.qlo then { A with qlo := pt.q, x0 := pt.x, y0 := pt.y } else A
        let A := if pt.q > A.qhi then { A with qhi := pt.q, x1 := pt.x, y1 := pt.y } else A
        arcs := arcs.set! a A
        cur := cur.push { pt with arc := a }
      else
        let a := arcs.size
        arcs := arcs.push { qlo := pt.q, qhi := pt.q, rlo := r, rhi := r, x0 := pt.x, y0 := pt.y,
                            x1 := pt.x, y1 := pt.y, n := 1 }
        cur := cur.push { pt with arc := a }
    prev := cur
    r := r * ratio
  return arcs

-- largest number of arcs (with at least nmin points) whose q-intervals share a value
def arcDepth (arcs : Array Arc) (nmin : Nat) : Nat × Float := Id.run do
  let good := arcs.filter fun a => a.n >= nmin
  let mut best := 0
  let mut bq := 0.0
  for a in good do
    -- test just above each lower end and at geometric midpoints
    for t in [a.qlo * 1.0000001, Float.sqrt (a.qlo * a.qhi)] do
      let mut c := 0
      for b in good do
        if b.qlo <= t && t <= b.qhi then c := c + 1
      if c > best then best := c; bq := t
  return (best, bq)
-- gam file FILE IDX SITE [FLIP] [RMIN] [RMAX] [RATIO] [NTH]
--     max-arcs of the pole family for the bed FILE, pole = positive site SITE (its charge is
--     ignored), the other sites form the background.  FLIP = 1 mirrors first (pole must have
--     y > 0).
-- gam rand MLOW MBG NCFG SEED [NP] [NTH] [RATIO] [PLANT]
--     random backgrounds: MLOW far charges (y < 0), MBG near charges with fixed strengths (y > 0),
--     (alpha, beta) = F(x0) at a random point x0 of H+ (PLANT = 1: x0 in K when possible,
--     PLANT = 0: any point with F > 0), then NP random pole sites p in H+.  Histogram of the depth
--     max_q N(q) = largest number of max-arcs over one q.

def printArcs (arcs : Array Arc) (nmin : Nat) : IO Unit := do
  for a in arcs do
    if a.n >= nmin then
      IO.println (s!"   arc n={a.n} q in [{fmt a.qlo}, {fmt a.qhi}]" ++
        s!" r in [{fmt a.rlo}, {fmt a.rhi}]" ++
        s!" far end ({fmt a.x0},{fmt a.y0}) near end ({fmt a.x1},{fmt a.y1})")

def uni (rng : Rng) (lo hi : Float) : Rng × Float :=
  let (r, u) := rng.next
  (r, lo + (hi - lo)*u)

def run (args : List String) : IO Unit := do
  let mode := args[0]!
  if mode == "file" then
    let file := args[1]!
    let idx := (args.getD 2 "0").toNat!
    let site := (args.getD 3 "3").toNat!
    let flip := (args.getD 4 "0").toNat!
    let rmin := (numOf (args.getD 5 "1e-5").toList).getD 1e-5
    let rmax := (numOf (args.getD 6 "40").toList).getD 40.0
    let ratio := (numOf (args.getD 7 "1.01").toList).getD 1.01
    let nth := (args.getD 8 "1440").toNat!
    let txt ← IO.FS.readFile file
    let ss0 := normalise (parseCfg txt idx)
    let ss1 := if flip == 1 then mirrorY ss0 else ss0
    let p := ss1[site]!
    let mut bg : Array Site := #[]
    for i in [0:ss1.size] do
      if i != site then bg := bg.push ss1[i]!
    IO.println (cfgLine ss1)
    IO.println (s!"pole site {site} at ({fmt p.x}, {fmt p.y}) (bed charge {fmt p.q}); " ++
      s!"background has {numPos bg 1} near and {numPos bg (-1)} far positives")
    let arcs := gammaArcs bg p.x p.y rmin rmax ratio nth 1e-9 0.2
    printArcs arcs 3
    let (d, q) := arcDepth arcs 3
    IO.println s!"depth = {d} at q = {fmt q}"
  else
    let mlow := args[1]!.toNat!
    let mbg := args[2]!.toNat!
    let ncfg := args[3]!.toNat!
    let seed := args[4]!.toNat!
    let np := (args.getD 5 "10").toNat!
    let nth := (args.getD 6 "600").toNat!
    let ratio := (numOf (args.getD 7 "1.03").toList).getD 1.03
    let plant := (args.getD 8 "1").toNat!
    let mut rng : Rng := {s := seed.toUInt64 * 2654435761 + 97531}
    let mut hist : Array Nat := Array.replicate 10 0
    let mut histArcs : Array Nat := Array.replicate 10 0
    let mut nPlanted := 0
    let mut shown := 0
    for c in [0:ncfg] do
      let mut ss : Array Site :=
        #[{x := -1.0, y := 0.0, q := -1.0}, {x := 1.0, y := 0.0, q := -1.0}]
      for i in [0:mlow + mbg] do
        let (r1, x) := uni rng (-3.0) 3.0; rng := r1
        let (r2, ly) := uni rng (-1.7) 0.5; rng := r2
        let (r3, lq) := uni rng (-2.0) 1.0; rng := r3
        let yy := Float.pow 10.0 ly
        ss := ss.push {x := x, y := (if i < mlow then -yy else yy), q := Float.pow 10.0 lq}
      -- choose (alpha, beta)
      let mut found := false
      let mut al := 1.0; let mut be := 1.0
      let mut inKfound := false
      for _ in [0:400] do
        let (r1, x) := uni rng (-3.0) 3.0; rng := r1
        let (r2, y) := uni rng 0.02 4.0; rng := r2
        match chargeMap ss x y with
        | some (a1, b1) =>
          if a1 > 0.0 && b1 > 0.0 then
            let isK := inK ss x y
            if plant == 1 then
              if isK then
                al := a1; be := b1; found := true; inKfound := true
                break
              else if !found then
                al := a1; be := b1; found := true
            else
              al := a1; be := b1; found := true; inKfound := isK
              break
        | none => pure ()
      if found then
        if inKfound then nPlanted := nPlanted + 1
        let bg := withCharges ss al be
        for _ in [0:np] do
          let (r1, px) := uni rng (-3.0) 3.0; rng := r1
          let (r2, lpy) := uni rng (-1.5) 0.5; rng := r2
          let py := Float.pow 10.0 lpy
          let arcs := gammaArcs bg px py 1e-4 40.0 ratio nth 1e-9 0.2
          let (d, q) := arcDepth arcs 3
          hist := hist.modify (min d 9) (· + 1)
          let na := (arcs.filter fun a => a.n >= 3).size
          histArcs := histArcs.modify (min na 9) (· + 1)
          if d > mbg + 2 || (d == mbg + 2 && shown < 12) then
            shown := shown + 1
            IO.println (s!"#{c} depth={d} at q={q} arcs={na} planted={inKfound} " ++
              s!"pole=({px}, {py}) {cfgLine bg}")
            printArcs arcs 3
    IO.println (s!"gam rand mlow={mlow} mbg={mbg} ncfg={ncfg} seed={seed} np={np} nth={nth} " ++
      s!"ratio={ratio} plant={plant}: planted maxima in {nPlanted} configurations")
    IO.println s!"  hist of depth (max over q of the number of max-arcs over q): {hist}"
    IO.println s!"  hist of the number of max-arcs: {histArcs}"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Sides.Gam

open Max.Hypotheses.PolyMax.Scratch.Maxima.Sides.Gam in
/-- Entry point: `Gam.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
