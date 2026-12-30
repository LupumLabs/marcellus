/-! # Crest region of point masses on the plane Sigma (Lean `Float`, evidence only)

`ucy2 NPOS NCFG SEED NGRID NPAIR ZMIN [XIMAX]`, see the header below.

Claims backed: R4, (U) fails for general positive measures (`ucy2 2 200 2 120 300 0.02`: 37 of 99
configurations fail; `ucy2 3 200 3 120 300 0.02`: 55 of 116). Written by the flow prover (fifteenth
session).

The original header comment of the program:

ucy2 NPOS NCFG SEED NGRID NPAIR ZMIN [XIMAX]: general positive measures on the reduced disc D,
  homogeneous form.
Point masses Y_k = (xi_k, z_k): L_k = la*ell_a + lb*ell_b + linf with la = (1-xi_k)/2, lb =
  (1+xi_k)/2,
linf = xi_k^2 + z_k^2 - 1; P(u) = sum q_k L_k^(-1/2), ell = u^(-2) (u_a = 1/r_a, u_b = 1/r_b).
Variance formulas: dP/du_i = sum om_k t_i^k / u_i, Hess_u P = -3 sum om_k (diag t^k - t^k t^kT)/(u_i
  u_j),
om_k = q_k L_k^(-1/2), t_i^k = l_i^k ell_i / L_k.  K = {all L_k > 0, alpha, beta > 0, N = sum om
  (diag t - t tT) > 0}.
The function is used beyond the real domain (triangle inequality) wherever all L_k > 0.
Tests convexity of K in u over pairs of real grid points in the same component.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/ucy2.c Max/Hypotheses/PolyMax/Scratch/Maxima/Flow/Ucy2.lean` and
`leanc -O2 $TMPDIR/ucy2.c -o $TMPDIR/ucy2` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Flow.Ucy2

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

def labelComps (mask : Array Bool) (n : Nat) : Array Nat × Nat := Id.run do
  -- returns labels (0 = not in K) and number of components
  let mut lab : Array Nat := Array.replicate (n*n) 0
  let mut nc := 0
  let mut stack : Array Nat := #[]
  for i in [0:n*n] do
    if mask[i]! && lab[i]! == 0 then
      nc := nc + 1
      lab := lab.set! i nc
      stack := stack.push i
      while stack.size > 0 do
        let c := stack.back!
        stack := stack.pop
        let cx := c % n; let cy := c / n
        if cx + 1 < n then
          let d := c + 1
          if mask[d]! && lab[d]! == 0 then lab := lab.set! d nc; stack := stack.push d
        if cx > 0 then
          let d := c - 1
          if mask[d]! && lab[d]! == 0 then lab := lab.set! d nc; stack := stack.push d
        if cy + 1 < n then
          let d := c + n
          if mask[d]! && lab[d]! == 0 then lab := lab.set! d nc; stack := stack.push d
        if cy > 0 then
          let d := c - n
          if mask[d]! && lab[d]! == 0 then lab := lab.set! d nc; stack := stack.push d
  return (lab, nc)

structure YS where
  la : Float
  lb : Float
  li : Float
  q : Float
deriving Inhabited

-- 0: not in K, 1: in K, 2: some L_k <= 0
def kState (ys : Array YS) (ua ub : Float) : Nat := Id.run do
  let ea := 1.0/(ua*ua); let eb := 1.0/(ub*ub)
  let mut pa := 0.0; let mut pb := 0.0
  let mut naa := 0.0; let mut nab := 0.0; let mut nbb := 0.0
  for s in ys do
    let L := s.la*ea + s.lb*eb + s.li
    if L <= 0.0 then return 2
    let om := s.q/Float.sqrt L
    let ta := s.la*ea/L; let tb := s.lb*eb/L
    pa := pa + om*ta; pb := pb + om*tb
    naa := naa + om*(ta - ta*ta); nab := nab - om*ta*tb; nbb := nbb + om*(tb - tb*tb)
  if pa <= 0.0 || pb <= 0.0 then return 0
  if naa*nbb - nab*nab > 0.0 && naa + nbb > 0.0 then return 1
  return 0

def run (args : List String) : IO Unit := do
  let npos := args[0]!.toNat!
  let nc := args[1]!.toNat!
  let seed := args[2]!.toNat!
  let ng := (args.getD 3 "140").toNat!
  let npair := (args.getD 4 "400").toNat!
  let zmin := (numOf (args.getD 5 "0.02").toList).getD 0.02
  let ximax := (numOf (args.getD 6 "3.0").toList).getD 3.0
  let mut rng : Rng := {s := seed.toUInt64 * 2654435761 + 31337}
  let hx := 10.0 / ng.toFloat
  let mut nK := 0
  let mut nPairs := 0; let mut nSing := 0; let mut nOut := 0; let mut nImag := 0
  let mut cfgFail := 0; let mut shown := 0
  let mut histC : Array Nat := Array.replicate 8 0
  for c in [0:nc] do
    let mut ys : Array YS := #[]
    let mut desc := ""
    for _ in [0:npos] do
      let (r1, u) := rng.next; rng := r1
      let (r2, v) := rng.next; rng := r2
      let (r3, w) := rng.next; rng := r3
      let xi := ximax*(2.0*u - 1.0)
      let z := zmin + (3.0 - zmin)*v
      let q := Float.pow 10.0 (-3.0 + 4.0*w)
      ys := ys.push {la := (1.0 - xi)/2.0, lb := (1.0 + xi)/2.0, li := xi*xi + z*z - 1.0, q := q}
      desc := desc ++ s!" ({xi}, {z}; {q})"
    let mut mask : Array Bool := Array.replicate (ng*ng) false
    let mut cells : Array Nat := #[]
    for iy in [0:ng] do
      for ix in [0:ng] do
        let x := -5.0 + (ix.toFloat + 0.5)*hx
        let y := (iy.toFloat + 0.5)*hx
        let ua := 1.0/Float.sqrt ((x+1.0)*(x+1.0) + y*y)
        let ub := 1.0/Float.sqrt ((x-1.0)*(x-1.0) + y*y)
        if kState ys ua ub == 1 then
          mask := mask.set! (iy*ng + ix) true
          cells := cells.push (iy*ng + ix)
    if cells.size >= 6 then
      nK := nK + 1
      let (lab, ncomp) := labelComps mask ng
      histC := histC.modify (min ncomp 7) (· + 1)
      let mut fails := 0
      for _ in [0:npair] do
        let (r1, u) := rng.next; rng := r1
        let (r2, v) := rng.next; rng := r2
        let i1 := cells[(u * cells.size.toFloat).toUInt64.toNat % cells.size]!
        let i2 := cells[(v * cells.size.toFloat).toUInt64.toNat % cells.size]!
        if i1 != i2 && lab[i1]! == lab[i2]! then
          nPairs := nPairs + 1
          let x1 := -5.0 + ((i1 % ng).toFloat + 0.5)*hx; let y1 := ((i1 / ng).toFloat + 0.5)*hx
          let x2 := -5.0 + ((i2 % ng).toFloat + 0.5)*hx; let y2 := ((i2 / ng).toFloat + 0.5)*hx
          let ua1 := 1.0/Float.sqrt ((x1+1.0)*(x1+1.0) + y1*y1)
          let ub1 := 1.0/Float.sqrt ((x1-1.0)*(x1-1.0) + y1*y1)
          let ua2 := 1.0/Float.sqrt ((x2+1.0)*(x2+1.0) + y2*y2)
          let ub2 := 1.0/Float.sqrt ((x2-1.0)*(x2-1.0) + y2*y2)
          let mut bad := 0
          let mut imag := false
          for k in [1:8] do
            if bad == 0 then
              let t := k.toFloat/8.0
              let ua := (1.0 - t)*ua1 + t*ua2; let ub := (1.0 - t)*ub1 + t*ub2
              let ra := 1.0/ua; let rb := 1.0/ub
              if ra + rb <= 2.0 || ra - rb >= 2.0 || rb - ra >= 2.0 then imag := true
              let st := kState ys ua ub
              if st == 2 then bad := 1
              else if st == 0 then bad := 2
          if imag then nImag := nImag + 1
          if bad == 1 then nSing := nSing + 1; fails := fails + 1
          if bad == 2 then nOut := nOut + 1; fails := fails + 1
          if bad != 0 && shown < 6 then
            shown := shown + 1
            IO.println (s!"#{c} pair ({x1}, {y1}) - ({x2}, {y2}) fails " ++
                s!"({if bad == 1 then "hits L = 0" else "leaves K"}) YSITES{desc}")
      if fails > 0 then cfgFail := cfgFail + 1
  IO.println (s!"ucy2 npos={npos} ncfg={nc} zmin={zmin} ximax={ximax} grid={ng}: configs with K " ++
      s!"(>= 6 cells) {nK}; components hist {histC}; same-component pairs {nPairs}; segments " ++
      s!"through the non-real part {nImag}; hits L=0 {nSing}; leaves K {nOut}; configs with a " ++
      s!"failure {cfgFail}")

end Max.Hypotheses.PolyMax.Scratch.Maxima.Flow.Ucy2

open Max.Hypotheses.PolyMax.Scratch.Maxima.Flow.Ucy2 in
/-- Entry point: `Ucy2.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
