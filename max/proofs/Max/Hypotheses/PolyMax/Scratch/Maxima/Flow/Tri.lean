/-! # Optimiser for three prescribed maxima (Lean `Float`, evidence only)

`tri NLOW NRESTART NSTEP SEED`, see the header below.

Claims backed: the inconclusive runs of section 7 (`tri 3 250 30000 2`, `tri 4 250 30000 3`, `tri 2
250 30000 5`: no success; no weight). Written by the flow prover (fifteenth session).

The original header comment of the program:

tri NLOW NRESTART NSTEP SEED : search for charges with THREE prescribed planar maxima x1, x2, x3 in
  the
upper half-plane.  a = (-1,0), b = (1,0), five positive sites, NLOW of them below the line ab and
5 - NLOW above.  The 7 charges are the null vector of the 6 x 7 equilibrium system (Gaussian
  elimination
with full pivoting).  J = max(sign violation, top Hessian eigenvalue at x1, x2, x3 (normalised));
J < 0: right signs and three nondegenerate maxima on the upper side.  (S2) predicts: impossible when
5 - NLOW <= 1, i.e. NLOW >= 4.  Random-perturbation descent.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/tri.c Max/Hypotheses/PolyMax/Scratch/Maxima/Flow/Tri.lean` and
`leanc -O2 $TMPDIR/tri.c -o $TMPDIR/tri` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Flow.Tri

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

def nullVec (rows : Array (Array Float)) (n : Nat) : Array Float := Id.run do
  -- rows: (n-1) x n ; returns a null vector, normalised to max |c| = 1
  let mut a := rows
  let nr := n - 1
  let mut colPerm : Array Nat := Array.range n
  for i in [0:nr] do
    -- full pivot in the submatrix [i.., i..]
    let mut best := 0.0; let mut bi := i; let mut bj := i
    for r in [i:nr] do
      for c in [i:n] do
        let v := (a[r]![c]!).abs
        if v > best then best := v; bi := r; bj := c
    if best == 0.0 then return Array.replicate n 0.0
    let tmp := a[i]!; a := a.set! i a[bi]!; a := a.set! bi tmp
    if bj != i then
      for r in [0:nr] do
        let row := a[r]!
        let t := row[i]!
        a := a.set! r ((row.set! i row[bj]!).set! bj t)
      let t := colPerm[i]!
      colPerm := (colPerm.set! i colPerm[bj]!).set! bj t
    let piv := a[i]![i]!
    for r in [i+1:nr] do
      let fct := a[r]![i]!/piv
      if fct != 0.0 then
        let mut row := a[r]!
        for c in [i:n] do
          row := row.set! c (row[c]! - fct*a[i]![c]!)
        a := a.set! r row
  -- back substitution with free variable = last column (index n-1) set to 1
  let mut y : Array Float := Array.replicate n 0.0
  y := y.set! (n-1) 1.0
  for ii in [0:nr] do
    let i := nr - 1 - ii
    let mut s := 0.0
    for c in [i+1:n] do
      s := s + a[i]![c]!*y[c]!
    y := y.set! i (-s/a[i]![i]!)
  let mut c : Array Float := Array.replicate n 0.0
  for i in [0:n] do
    c := c.set! colPerm[i]! y[i]!
  let mut mx := 0.0
  for v in c do
    if v.abs > mx then mx := v.abs
  if mx == 0.0 then return c
  return c.map (· / mx)

-- p[0..9] five positive sites, p[10..15] three points
def sitesOf (p : Array Float) : Array Site := Id.run do
  let mut ss : Array Site := #[{x := -1.0, y := 0.0, q := -1.0}, {x := 1.0, y := 0.0, q := -1.0}]
  for k in [0:5] do
    ss := ss.push {x := p[2*k]!, y := p[2*k+1]!, q := 1.0}
  return ss

def chargesOf (p : Array Float) : Array Float := Id.run do
  let ss := sitesOf p
  let mut rows : Array (Array Float) := #[]
  for k in [0:3] do
    let x := p[10 + 2*k]!; let y := p[11 + 2*k]!
    let mut r1 : Array Float := #[]; let mut r2 : Array Float := #[]
    for s in ss do
      let dx := x - s.x; let dy := y - s.y
      let r := Float.sqrt (dx*dx + dy*dy)
      let ir3 := 1.0/(r*r*r)
      r1 := r1.push (dx*ir3); r2 := r2.push (dy*ir3)
    rows := rows.push r1; rows := rows.push r2
  let c := nullVec rows 7
  let mut tot := 0.0
  for k in [2:7] do tot := tot + c[k]!
  let sgn := if tot - c[0]! - c[1]! >= 0.0 then 1.0 else -1.0
  return c.map (· * sgn)

def topEig3 (ss : Array Site) (x y : Float) : Float :=
  let j := jet ss x y
  let (l1, l2) := eig2 j.hxx j.hxy j.hyy
  (if l1 > l2 then l1 else l2) / j.wabs

def objective3 (p : Array Float) (nlow : Nat) : Float := Id.run do
  for i in [0:16] do
    if p[i]!.abs > 5.0 then return 10.0
  for k in [0:5] do
    if k < nlow && p[2*k+1]! > -0.02 then return 10.0
    if k >= nlow && p[2*k+1]! < 0.02 then return 10.0
  for k in [0:3] do
    if p[11 + 2*k]! < 0.02 then return 10.0
  for i in [0:3] do
    for j in [i+1:3] do
      let dx := p[10+2*i]! - p[10+2*j]!; let dy := p[11+2*i]! - p[11+2*j]!
      if dx*dx + dy*dy < 0.0025 then return 10.0
  let c := chargesOf p
  let base := sitesOf p
  let mut ss : Array Site := #[]
  for i in [0:7] do ss := ss.push {base[i]! with q := c[i]!}
  let mut J := c[0]!
  if c[1]! > J then J := c[1]!
  for k in [2:7] do
    if -(c[k]!) > J then J := -(c[k]!)
  for k in [0:3] do
    let h := topEig3 ss p[10+2*k]! p[11+2*k]!
    if h > J then J := h
  return J

def gauss3 (rng : Rng) : Rng × Float :=
  let (r1, u) := rng.next
  let (r2, v) := r1.next
  (r2, Float.sqrt (-2.0 * Float.log (u + 1e-300)) * Float.cos (6.283185307179586 * v))

def run (args : List String) : IO Unit := do
  let nlow := args[0]!.toNat!
  let nrest := args[1]!.toNat!
  let nstep := args[2]!.toNat!
  let seed := args[3]!.toNat!
  let mut rng : Rng := {s := seed.toUInt64 * 2654435761 + 303030}
  let mut nSucc := 0
  let mut bestAll := 10.0
  for r in [0:nrest] do
    let mut p : Array Float := Array.replicate 16 0.0
    let mut J := 10.0
    for _ in [0:300] do
      if J >= 10.0 then
        let mut q : Array Float := #[]
        for i in [0:16] do
          let (r1, u) := rng.next; rng := r1
          let v := 6.0*u - 3.0
          let v := if i < 10 && i % 2 == 1 then
              (if i/2 < nlow then -(v.abs) - 0.03 else v.abs + 0.03)
                   else if i >= 10 && i % 2 == 1 then v.abs + 0.03 else v
          q := q.push v
        let Jq := objective3 q nlow
        if Jq < J then J := Jq; p := q
    let mut step := 0.3
    for _ in [0:nstep] do
      let mut q := p
      for i in [0:16] do
        let (r1, u) := rng.next; rng := r1
        if u < 0.3 then
          let (r2, g) := gauss3 rng; rng := r2
          q := q.set! i (p[i]! + step*g)
      let Jq := objective3 q nlow
      if Jq < J then
        J := Jq; p := q
        step := step * 1.15
        if step > 0.5 then step := 0.5
      else
        step := step * 0.97
        if step < 1e-5 then step := 1e-5
    if J < bestAll then bestAll := J
    if J < -1e-4 then
      nSucc := nSucc + 1
      let c := chargesOf p
      let base := sitesOf p
      let mut ss : Array Site := #[]
      for i in [0:7] do ss := ss.push {base[i]! with q := c[i]!}
      let cen := census ss 4000 (seed.toUInt64 + r.toUInt64) 3
      let mx := cen.cps.filter (fun q => q.kind == 0)
      let up := (mx.filter (fun q => q.y > 0.0)).size
      let mut line := s!"restart {r}: J={J} census M={mx.size} up={up} low={mx.size - up} CFG"
      for s in ss do line := line ++ s!" {s.x} {s.y} 0 {s.q}"
      IO.println line
  IO.println (s!"tri nlow={nlow} (positives above: {5 - nlow}) restarts={nrest} steps={nstep} " ++
      s!"seed={seed}: successes {nSucc}; best J {bestAll*1e6}e-6")

end Max.Hypotheses.PolyMax.Scratch.Maxima.Flow.Tri

open Max.Hypotheses.PolyMax.Scratch.Maxima.Flow.Tri in
/-- Entry point: `Tri.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
