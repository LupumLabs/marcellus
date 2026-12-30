/-! # Verifier: components of the crest region and their multiplicity (Lean `Float`, evidence only)

`kc FILE N [MARGIN] [NSAMP] [S] [x0 x1 y0 y1]` (defaults 1, 0, 4000) computes the crest
region K on an N × N grid of the site box enlarged by MARGIN diameters (or the given window), its
4-connected components with their bounding boxes and whether they touch the box. With NSAMP > 0
it samples NSAMP points in each component, runs the census (S starts) at the charges F(x) and
locates each maximum in its component.

Backs, in `reports/SearchCheck.txt`: C7 (5 components for gadD_m3 and m3c5, at most one maximum
per component).

Written in the fifteenth session (round one of the attack on M ≤ m); see `README.md` in this
directory for the claims, the records and the commands. Compile from `proofs/` to a binary under
`$TMPDIR`, never in the tree.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Search.CheckComponents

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

-- In-plane crest region K for k = 2 (sites 0, 1 negative, rest positive with fixed charges).
-- F(x) = (alpha, beta): alpha v_a + beta v_b = sum_k q_k v_k, v_j = (x - p_j)/|x - p_j|^3.
-- K = {alpha > 0, beta > 0, planar Hessian of f at charges (-alpha, -beta, q) negative definite}.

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

partial def findRoot (par : Array Nat) (i : Nat) : Nat :=
  let p := par[i]!
  if p == i then i else findRoot par p

end Max.Hypotheses.PolyMax.Scratch.Maxima.Search.CheckComponents

open Max.Hypotheses.PolyMax.Scratch.Maxima.Search.CheckComponents in
def main (args : List String) : IO Unit := do
  let file := args[0]!
  let N := args[1]!.toNat!
  let marg := (numOf (args.getD 2 "1.0").toList).getD 1.0
  let nSamp := (args.getD 3 "0").toNat!
  let S := (args.getD 4 "4000").toNat!
  let txt ← IO.FS.readFile file
  let ss := parseCfg txt 0
  let mpos := ss.size - 2
  let diam := diamOf ss
  let mut x0 := 1e300; let mut x1 := -1e300; let mut y0 := 1e300; let mut y1 := -1e300
  for s in ss do
    if s.x < x0 then x0 := s.x
    if s.x > x1 then x1 := s.x
    if s.y < y0 then y0 := s.y
    if s.y > y1 then y1 := s.y
  x0 := x0 - marg*diam; x1 := x1 + marg*diam; y0 := y0 - marg*diam; y1 := y1 + marg*diam
  if args.length >= 9 then
    x0 := (numOf args[5]!.toList).getD x0; x1 := (numOf args[6]!.toList).getD x1
    y0 := (numOf args[7]!.toList).getD y0; y1 := (numOf args[8]!.toList).getD y1
  let hx := (x1 - x0)/N.toFloat; let hy := (y1 - y0)/N.toFloat
  let xs (i : Nat) := x0 + (i.toFloat + 0.5)*hx
  let ys (j : Nat) := y0 + (j.toFloat + 0.5)*hy
  let mut k : Array Bool := Array.replicate (N*N) false
  for j in [0:N] do
    for i in [0:N] do
      if inK ss (xs i) (ys j) then k := k.set! (j*N + i) true
  -- union-find, 4-connectivity
  let mut par : Array Nat := Array.range (N*N)
  for j in [0:N] do
    for i in [0:N] do
      let id := j*N + i
      if k[id]! then
        if i + 1 < N && k[id+1]! then
          let r1 := findRoot par id; let r2 := findRoot par (id+1)
          if r1 != r2 then par := par.set! (max r1 r2) (min r1 r2)
        if j + 1 < N && k[id+N]! then
          let r1 := findRoot par id; let r2 := findRoot par (id+N)
          if r1 != r2 then par := par.set! (max r1 r2) (min r1 r2)
  -- collect components
  let mut roots : Array Nat := #[]
  let mut sizes : Array Nat := #[]
  let mut bx : Array (Float × Float × Float × Float) := #[]
  let mut touch : Array Bool := #[]
  let mut lab : Array Nat := Array.replicate (N*N) 0  -- 0 = not in K, else component index + 1
  let mut members : Array (Array Nat) := #[]
  for id in [0:N*N] do
    if k[id]! then
      let r := findRoot par id
      let i := id % N; let j := id / N
      let edge := i == 0 || j == 0 || i + 1 == N || j + 1 == N
      match roots.findIdx? (· == r) with
      | some c =>
        sizes := sizes.modify c (· + 1)
        let (a, b, c', d) := bx[c]!
        bx := bx.set! c (min a (xs i), max b (xs i), min c' (ys j), max d (ys j))
        if edge then touch := touch.set! c true
        lab := lab.set! id (c+1)
        if members[c]!.size < 200000 then members := members.modify c (·.push id)
      | none =>
        roots := roots.push r; sizes := sizes.push 1
        bx := bx.push (xs i, xs i, ys j, ys j); touch := touch.push edge
        lab := lab.set! id roots.size
        members := members.push #[id]
  IO.println s!"{file}: N={N} box=[{x0},{x1}]x[{y0},{y1}] cell={hx} components={roots.size}"
  for c in [0:roots.size] do
    let (a, b, c', d) := bx[c]!
    IO.println s!"  comp {c}: cells={sizes[c]!} bbox x[{a},{b}] y[{c'},{d}] touchesBox={touch[c]!}"
  -- multiplicity sampling
  if nSamp > 0 then
    let mut rng : Rng := {s := 987654321}
    let mut worstTot := 0
    for c in [0:roots.size] do
      let mem := members[c]!
      let mut line := s!"  samples comp {c}:"
      for _ in [0:nSamp] do
        let (r1, u) := rng.next; rng := r1
        let id := mem[(u * mem.size.toFloat).toUInt64.toNat % mem.size]!
        let x := xs (id % N); let y := ys (id / N)
        match chargeMap ss x y with
        | none => pure ()
        | some (al, be) =>
          let s2 := withCharges ss al be
          let cen := census s2 S 3 4
          let mut perComp : Array Nat := Array.replicate (roots.size + 1) 0
          let mut tot := 0
          for cp in cen.cps do
            if cp.kind == 0 then
              tot := tot + 1
              -- locate in grid (3x3 neighbourhood)
              let fi := ((cp.x - x0)/hx - 0.5).round
              let fj := ((cp.y - y0)/hy - 0.5).round
              let mut l := 0
              if fi >= 0.0 && fj >= 0.0 && fi < N.toFloat && fj < N.toFloat then
                let i := fi.toUInt64.toNat; let j := fj.toUInt64.toNat
                for dj in [0:3] do
                  for di in [0:3] do
                    if l == 0 && i + di >= 1 && j + dj >= 1 && i + di - 1 < N && j + dj - 1 < N then
                      let q := lab[(j + dj - 1)*N + (i + di - 1)]!
                      if q != 0 then l := q
              perComp := perComp.modify l (· + 1)
          if tot > worstTot then worstTot := tot
          line := line ++ s!" [M={tot} byComp(0=offgrid)={perComp}]"
      IO.println line
    IO.println s!"  max total multiplicity over samples = {worstTot} (m = {mpos})"
