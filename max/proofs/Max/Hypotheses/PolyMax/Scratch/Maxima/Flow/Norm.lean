/-! # Search for a matrix-convex normalisation of the u-Hessian (Lean `Float`, evidence only)

`norm NCFG SEED NSAMP ONLYK`, see the header below.

Claims backed: no normalisation in the family works (`norm 6 1 600 0`: best 372 violations of 2798
samples; `norm 10 2 4000 1`: best 16 of 647); the verifier's R7 rerun. Written by the flow prover
(fifteenth session).

The original header comment of the program:

norm NCFG SEED NSAMP ONLYK : search for a normalisation making the u-Hessian of a single far charge
matrix-convex (or matrix-concave) along u-lines.  One positive charge at (px, -h) below the line ab.
M(u) = w(u) D Hess_u P D with D = diag(u_a^kap, u_b^kap), w = (u_a u_b)^e * eta^e2.
For random u-lines and steps, S = M(u+d) + M(u-d) - 2 M(u); convex iff S >= 0 always.
ONLYK = 1 restricts the centre point to Ktilde (Hessian negative definite).
Prints the normalisations with no violation of convexity or of concavity.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/norm.c Max/Hypotheses/PolyMax/Scratch/Maxima/Flow/Norm.lean` and
`leanc -O2 $TMPDIR/norm.c -o $TMPDIR/norm` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Flow.Norm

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

def hessU (ss : Array Site) (x y : Float) : Float × Float × Float :=
  match chargeMap ss x y with
  | none => (0.0, 0.0, 0.0)
  | some (al, be) =>
    let j := jet (withCharges ss al be) x y
    let ra2 := (x+1.0)*(x+1.0) + y*y; let rb2 := (x-1.0)*(x-1.0) + y*y
    let ra3 := ra2*Float.sqrt ra2; let rb3 := rb2*Float.sqrt rb2
    let j11 := -(x+1.0)/ra3; let j12 := -y/ra3
    let j21 := -(x-1.0)/rb3; let j22 := -y/rb3
    let det := j11*j22 - j12*j21
    -- Jinv columns: images of e_a, e_b
    let ax := j22/det; let ay := -j21/det
    let bx := -j12/det; let by_ := j11/det
    let haa := j.hxx*ax*ax + 2.0*j.hxy*ax*ay + j.hyy*ay*ay
    let hab := j.hxx*ax*bx + j.hxy*(ax*by_ + ay*bx) + j.hyy*ay*by_
    let hbb := j.hxx*bx*bx + 2.0*j.hxy*bx*by_ + j.hyy*by_*by_
    (haa, hab, hbb)

def toXY (ua ub : Float) : Option (Float × Float) :=
  if ua <= 0.0 || ub <= 0.0 then none else
  let ra := 1.0/ua; let rb := 1.0/ub
  if ra + rb <= 2.0 || ra - rb >= 2.0 || rb - ra >= 2.0 then none else
  let xi := (ra*ra - rb*rb)/4.0
  let e2 := ra*ra - (xi + 1.0)*(xi + 1.0)
  if e2 <= 1e-10 then none else some (xi, Float.sqrt e2)

def run (args : List String) : IO Unit := do
  let nc := args[0]!.toNat!
  let seed := args[1]!.toNat!
  let nsamp := (args.getD 2 "2000").toNat!
  let onlyK := (args.getD 3 "0").toNat!
  let kaps : Array Float := #[-1.0, 0.0, 1.0, 1.5, 2.0, 3.0]
  let ne := 13; let ne2 := 13
  let ncomb := kaps.size*ne*ne2
  let mut vConv : Array Nat := Array.replicate ncomb 0
  let mut vConc : Array Nat := Array.replicate ncomb 0
  let mut rng : Rng := {s := seed.toUInt64 * 2654435761 + 777}
  let mut tot := 0
  for _ in [0:nc] do
    let (r1, u) := rng.next; rng := r1
    let (r2, v) := rng.next; rng := r2
    let ss : Array Site := #[{x := -1.0, y := 0.0, q := -1.0}, {x := 1.0, y := 0.0, q := -1.0},
                             {x := 6.0*u - 3.0, y := -(0.05 + 2.95*v), q := 1.0}]
    for _ in [0:nsamp] do
      let (r1, a1) := rng.next; rng := r1
      let (r2, a2) := rng.next; rng := r2
      let (r3, a3) := rng.next; rng := r3
      let (r4, a4) := rng.next; rng := r4
      let x0 := 8.0*a1 - 4.0; let y0 := 0.02 + 5.0*a2*a2
      let ua0 := 1.0/Float.sqrt ((x0+1.0)*(x0+1.0) + y0*y0)
      let ub0 := 1.0/Float.sqrt ((x0-1.0)*(x0-1.0) + y0*y0)
      let ang := 6.283185307179586*a3
      let d := 0.02*(0.2 + a4)*(if ua0 < ub0 then ua0 else ub0)
      let dx := d*Float.cos ang; let dy := d*Float.sin ang
      match toXY ua0 ub0, toXY (ua0 + dx) (ub0 + dy), toXY (ua0 - dx) (ub0 - dy) with
      | some (xa, ya), some (xb, yb), some (xc, yc) =>
        let (h0aa, h0ab, h0bb) := hessU ss xa ya
        let inKt := h0aa*h0bb - h0ab*h0ab > 0.0 && h0aa + h0bb < 0.0
        if onlyK == 0 || inKt then
          tot := tot + 1
          let (h1aa, h1ab, h1bb) := hessU ss xb yb
          let (h2aa, h2ab, h2bb) := hessU ss xc yc
          let pts : Array (Float × Float × Float × Float × Float × Float) :=
            #[(ua0, ub0, ya, h0aa, h0ab, h0bb), (ua0 + dx, ub0 + dy, yb, h1aa, h1ab, h1bb),
              (ua0 - dx, ub0 - dy, yc, h2aa, h2ab, h2bb)]
          for ik in [0:kaps.size] do
            let kap := kaps[ik]!
            for ie in [0:ne] do
              let e := -2.0 + ie.toFloat/3.0
              for ie2 in [0:ne2] do
                let e2 := -3.0 + 0.5*ie2.toFloat
                let mut ms : Array (Float × Float × Float) := #[]
                for p in pts do
                  let (ua, ub, eta, haa, hab, hbb) := p
                  let w := Float.pow (ua*ub) e * Float.pow eta e2
                  let da := Float.pow ua kap; let db := Float.pow ub kap
                  ms := ms.push (w*da*da*haa, w*da*db*hab, w*db*db*hbb)
                let (m0a, m0b, m0c) := ms[0]!
                let (m1a, m1b, m1c) := ms[1]!
                let (m2a, m2b, m2c) := ms[2]!
                let sa := m1a + m2a - 2.0*m0a
                let sb := m1b + m2b - 2.0*m0b
                let sc := m1c + m2c - 2.0*m0c
                let (l1, l2) := eig2 sa sb sc
                let lo := if l1 < l2 then l1 else l2
                let hi := if l1 < l2 then l2 else l1
                let scale := m0a.abs + m0c.abs + m1a.abs + m1c.abs + 1e-300
                let idx := (ik*ne + ie)*ne2 + ie2
                if lo < -1e-7*scale then vConv := vConv.modify idx (· + 1)
                if hi > 1e-7*scale then vConc := vConc.modify idx (· + 1)
      | _, _, _ => pure ()
  IO.println s!"norm ncfg={nc} samples used {tot} onlyK={onlyK}"
  -- report best combos
  let mut bestConv := tot; let mut bestConc := tot
  for idx in [0:ncomb] do
    if vConv[idx]! < bestConv then bestConv := vConv[idx]!
    if vConc[idx]! < bestConc then bestConc := vConc[idx]!
  IO.println (s!"least number of convexity violations {bestConv}; least number of concavity " ++
      s!"violations {bestConc}")
  for idx in [0:ncomb] do
    if vConv[idx]! <= bestConv + tot/200 || vConc[idx]! <= bestConc + tot/200 then
      let ie2 := idx % ne2; let ie := (idx / ne2) % ne; let ik := idx / (ne*ne2)
      IO.println (s!"  kappa={kaps[ik]!} e={-2.0 + ie.toFloat/3.0} e2={-3.0 + 0.5*ie2.toFloat}: " ++
          s!"convexity violations {vConv[idx]!}, concavity violations {vConc[idx]!}")

end Max.Hypotheses.PolyMax.Scratch.Maxima.Flow.Norm

open Max.Hypotheses.PolyMax.Scratch.Maxima.Flow.Norm in
/-- Entry point: `Norm.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
