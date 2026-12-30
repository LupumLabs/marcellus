/-! # Verifier: the local quadratic model by roots and a direct census (Lean `Float`, evidence only)

`locb one MU1 L1 L2` lists the critical points of h(w) = wᵀ M w / 2 + L·w + 1 / |w|,
M = diag(MU1, -1 - MU1), from the roots of phi and from a direct 2-D Newton census in the w-plane.
`locb sad|max nMu nL nA` scans mu1 in [10⁻⁴, 10] (saddle background) or in -[5·10⁻⁷, 0.5]
(maximum background) with angles concentrated near both axes, and prints the histograms of the
number of maxima, in all and within |w| < 10, and examples with two maxima.

Backs, in `reports/SearchCheck.txt`: C6 (two maxima for a soft background maximum; at most one
for a saddle background).

Written in the fifteenth session (round one of the attack on M ≤ m); see `README.md` in this
directory for the claims, the records and the commands. Compile from `proofs/` to a binary under
`$TMPDIR`, never in the tree.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Search.CheckLocalModel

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
        conv := conv + 1; let (c', nw) := addCP ss cps p; cps := c'; if nw then lastNew := cnt
      | none => pure ()
  for _ in [0:(S*25)/100] do
    let (r1, u) := rng.next; rng := r1
    let (r2, v) := rng.next; rng := r2
    cnt := cnt + 1
    match newton ss (cx + 3.0*diam*(2.0*u - 1.0)) (cy + 3.0*diam*(2.0*v - 1.0)) R 300 with
    | some p =>
      conv := conv + 1; let (c', nw) := addCP ss cps p; cps := c'; if nw then lastNew := cnt
    | none => pure ()
  for _ in [0:(S*15)/100] do
    let (r1, u) := rng.next; rng := r1
    let (r2, t) := rng.next; rng := r2
    let rad := diam * Float.pow cTen (5.0*u - 0.5)
    let th := cTwoPi * t
    cnt := cnt + 1
    match newton ss (cx + rad*Float.cos th) (cy + rad*Float.sin th) R 400 with
    | some p =>
      conv := conv + 1; let (c', nw) := addCP ss cps p; cps := c'; if nw then lastNew := cnt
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
          conv := conv + 1; let (c', nw) := addCP ss cps p; cps := c'; if nw then lastNew := cnt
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
        j.dn < 1e-9 * (Float.sqrt (ss[j.near]!.x^2 + ss[j.near]!.y^2) + 1.0) then return (1, x, y)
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
  | 0 => "MAX" | 1 => "min" | 2 => "light-saddle" | 3 => "heavy-saddle" | _ => "DEGENERATE"
def phiF (A B m1 m2 t : Float) : Float :=
  A/((t-m1)*(t-m1)) + B/((t-m2)*(t-m2)) - Float.pow t (-2.0/3.0)

def bisect (A B m1 m2 a b : Float) : Float := Id.run do
  let mut lo := a; let mut hi := b
  let flo := phiF A B m1 m2 lo
  for _ in [0:200] do
    let mid := (lo + hi)/2.0
    let fm := phiF A B m1 m2 mid
    if (fm < 0.0) == (flo < 0.0) then lo := mid else hi := mid
  return (lo + hi)/2.0

-- direct model: h(w) = mu1 w1^2/2 + mu2 w2^2/2 + L.w + 1/|w|
def mjet (m1 m2 L1 L2 x y : Float) : Float × Float × Float × Float × Float :=
  let r2 := x*x + y*y; let r := Float.sqrt r2
  let ir3 := 1.0/(r2*r); let ir5 := ir3/r2
  (m1*x + L1 - x*ir3, m2*y + L2 - y*ir3, m1 - ir3 + 3.0*x*x*ir5, 3.0*x*y*ir5,
    m2 - ir3 + 3.0*y*y*ir5)

def kindAt (m1 m2 L1 L2 x y : Float) : Nat :=
  let (_, _, a, b, c) := mjet m1 m2 L1 L2 x y
  let det := a*c - b*b
  if det > 0.0 then (if a + c < 0.0 then 0 else 1) else 2

def rootsT (m1 m2 L1 L2 : Float) (grid : Array Float) : Array (Float × Nat) := Id.run do
  let A := L1*L1; let B := L2*L2
  let mut out : Array (Float × Nat) := #[]
  let mut prev := phiF A B m1 m2 grid[0]!
  for j in [1:grid.size] do
    let t := grid[j]!
    let cur := phiF A B m1 m2 t
    if (cur < 0.0) != (prev < 0.0) && cur.isFinite && prev.isFinite then
      let tr := bisect A B m1 m2 grid[j-1]! t
      let x := L1/(tr - m1); let y := L2/(tr - m2)
      out := out.push (tr, kindAt m1 m2 L1 L2 x y)
    prev := cur
  return out

def mkGrid (m1 : Float) : Array Float := Id.run do
  let mut g : Array Float := #[]
  for i in [0:4001] do
    g := g.push (Float.pow 10.0 (-15.0 + 22.0 * i.toFloat / 4000.0))
  if m1 > 0.0 then
    for j in [0:800] do
      let d := m1 * Float.pow 10.0 (-15.0 + 15.0 * j.toFloat / 799.0)
      g := g.push (m1 - d * 0.999)
      g := g.push (m1 + d)
  return g.qsort (· < ·)

-- direct 2-D Newton census of the model (independent of the t-reduction)
def newtonM (m1 m2 L1 L2 x0 y0 : Float) : Option (Float × Float) := Id.run do
  let mut x := x0; let mut y := y0
  for _ in [0:300] do
    let (gx, gy, a, b, c) := mjet m1 m2 L1 L2 x y
    let r := Float.sqrt (x*x + y*y)
    let sc := 1.0/(r*r) + (m1.abs + m2.abs)*r + L1.abs + L2.abs
    if Float.sqrt (gx*gx + gy*gy) / sc < 1e-14 then return some (x, y)
    let det := a*c - b*b
    let mut px := -(c*gx - b*gy)/det; let mut py := -(-b*gx + a*gy)/det
    let Ls := Float.sqrt (px*px + py*py)
    if Ls > 0.3*r then px := px*0.3*r/Ls; py := py*0.3*r/Ls
    x := x + px; y := y + py
    if !(x.isFinite && y.isFinite) || r > 1e9 then return none
  return none

def directCensus (m1 m2 L1 L2 : Float) (S : Nat) : Array (Float × Float × Nat) := Id.run do
  let mut pts : Array (Float × Float × Nat) := #[]
  let mut s : UInt64 := 88172645463325252
  for _ in [0:S] do
    s := s ^^^ (s <<< 13); s := s ^^^ (s >>> 7); s := s ^^^ (s <<< 17)
    let u := (s >>> 11).toFloat / 9007199254740992.0
    s := s ^^^ (s <<< 13); s := s ^^^ (s >>> 7); s := s ^^^ (s <<< 17)
    let v := (s >>> 11).toFloat / 9007199254740992.0
    let rad := Float.pow 10.0 (-4.0 + 9.0*u)
    let th := 6.283185307179586*v
    match newtonM m1 m2 L1 L2 (rad*Float.cos th) (rad*Float.sin th) with
    | some (x, y) =>
      let r := Float.sqrt (x*x+y*y)
      if !(pts.any (fun (p : Float × Float × Nat) =>
          Float.sqrt ((p.1-x)^2 + (p.2.1-y)^2) < 1e-8*r)) then
        pts := pts.push (x, y, kindAt m1 m2 L1 L2 x y)
    | none => pure ()
  return pts

end Max.Hypotheses.PolyMax.Scratch.Maxima.Search.CheckLocalModel

open Max.Hypotheses.PolyMax.Scratch.Maxima.Search.CheckLocalModel in
def main (args : List String) : IO Unit := do
  let mode := args.getD 0 "one"
  if mode == "one" then
    let m1 := (args[1]!).toList |> numOf |>.getD 0.0
    let L1 := (args[2]!).toList |> numOf |>.getD 0.0
    let L2 := (args[3]!).toList |> numOf |>.getD 0.0
    let m2 := -1.0 - m1
    let rs := rootsT m1 m2 L1 L2 (mkGrid m1)
    IO.println s!"mu1={m1} mu2={m2} L=({L1},{L2})"
    for (t, k) in rs do
      IO.println s!"  root t={t} |w|={Float.pow t (-1.0/3.0)} w=({L1/(t-m1)},{L2/(t-m2)}) kind={k}"
    let pts := directCensus m1 m2 L1 L2 20000
    IO.println s!"  direct census: {pts.size} points"
    for (x, y, k) in pts do
      IO.println s!"    w=({x},{y}) |w|={Float.sqrt (x*x+y*y)} kind={k}"
  else
    -- targeted scan; mode "sad": mu1 in (0, muMax], angles cos = 10^-v; mode "max": mu1 in [-0.5,0)
    let nMu := args[1]!.toNat!; let nL := args[2]!.toNat!; let nA := args[3]!.toNat!
    let mut hist : Array Nat := Array.replicate 6 0
    let mut histNew : Array Nat := Array.replicate 6 0
    let mut ex : Array String := #[]
    for im in [0:nMu] do
      let u := (im.toFloat + 0.5) / nMu.toFloat
      let m1 := if mode == "sad" then Float.pow 10.0 (-4.0 + 5.0*u)
        else -0.5 * Float.pow 10.0 (-6.0 + 6.0*u)
      let m2 := -1.0 - m1
      let g := mkGrid m1
      for il in [0:nL] do
        let Lm := Float.pow 10.0 (-4.0 + 7.0 * il.toFloat / (nL - 1).toFloat)
        for ia in [0:nA] do
          -- half the angles near the e2 axis (cos small), half near the e1 axis
          let v := 9.0 * (ia / 2).toFloat / (nA / 2).toFloat
          let c := Float.pow 10.0 (-v)
          let sn := Float.sqrt (1.0 - c*c)
          let (L1, L2) := if ia % 2 == 0 then (Lm*c, Lm*sn) else (Lm*sn, Lm*c)
          let rs := rootsT m1 m2 L1 L2 g
          let nmx := (rs.filter (fun p => p.2 == 0)).size
          -- "new" maxima: those with |w| < 10 (near the charge, model units)
          let nnew := (rs.filter (fun p => p.2 == 0 && p.1 > 1e-3)).size
          hist := hist.modify (min nmx 5) (· + 1)
          histNew := histNew.modify (min nnew 5) (· + 1)
          if nmx >= 2 && ex.size < 12 then
            ex := ex.push s!"mu1={m1} L=({L1},{L2}) nmax={nmx} nnear={nnew}"
          if nnew >= 2 then ex := ex.push s!"TWO NEAR: mu1={m1} L=({L1},{L2})"
    IO.println (s!"scan {mode} nMu={nMu} nL={nL} nA={nA}: #max hist {hist}; " ++
      s!"#max with |w|<10 hist {histNew}")
    for e in ex do IO.println s!"  {e}"
