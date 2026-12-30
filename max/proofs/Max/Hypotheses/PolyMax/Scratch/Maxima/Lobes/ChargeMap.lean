/-! # Charge map, the region K and its lobes for coplanar charges (Lean `Float`, evidence only)

For charges in the plane z = 0 (sites 0 and 1 negative with charges -α, -β) the charge map
F(x) = (α, β) solves the planar equilibrium at x for the two negative charges (2 × 2 solve,
undefined near the line ab). K is the set where the planar Hessian with charges F(x) has a
negative top eigenvalue; its components carrying maxima are the lobes. Written by the scout of
round one of the attack on M ≤ m (fifteenth session, `max.Nkf0KpTI`, its `Lib.lean`,
`Kmap.lean` and drivers `Main2.lean`, `Main4.lean`, `Main6.lean`, merged here into one `main`);
see `README.md` in this directory and `reports/Scout.txt`.

On a grid: flood fill of K, marching-squares frontier loops; per loop the kernel turning (image
line of DF), cusps (dominant right singular vector parallel to the tangent), crossing counts over
180 directions (Λ_min), sheets by triangle rasterisation of log F, umbilics of
B = Hess_u P = J⁻ᵀ H J⁻¹ as cells where (B11 - B22) + 2i B12 winds, winding of the image loop
about the actual (α, β).

Arguments (FILE: first `CFG` line, or rows `x y z q`):
- `file N FILE...`: the component of each maximum (window doubled until it closes), N × N grid;
  `KSUM` line per file.
- `win FILE CX CY HALF N`: all components in the window of half-width HALF about (CX, CY).
- `scan FILE N`: a global window and windows around every site.
- `union N P FILE...`: lobes of the maxima, winding at the target, the largest sum of |winding|
  over P × P samples of every image box (`UNION` line).
- `union2 N P FILE...`: lobes of the maxima and all lobes in windows (0.5, 0.1, 0.02 of the
  distance to the nearest site) around every site and a global window; image boxes, pairwise
  overlaps, the largest multiplicity checked by a direct planar census (`UNION2` line), and the
  arcs of F⁻¹(ray) (`RAYS` line).

Claims backed (scout): C6, C7, C8, C9. The verifier's independent check is `LobeCheck.lean`.
Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/x.c <this file>` and
`$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin/leanc -O2 $TMPDIR/x.c -o $TMPDIR/x`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Lobes.ChargeMap

-- Planar critical points of f = V|_{z=0}, ascending flows, charge map. Float evidence only.
structure P2 where
  x : Float
  y : Float
  deriving Inhabited

instance : Add P2 := ⟨fun a b => ⟨a.x+b.x, a.y+b.y⟩⟩
instance : Sub P2 := ⟨fun a b => ⟨a.x-b.x, a.y-b.y⟩⟩
def P2.sc (t : Float) (a : P2) : P2 := ⟨t*a.x, t*a.y⟩
def P2.dot (a b : P2) : Float := a.x*b.x + a.y*b.y
def P2.nrm (a : P2) : Float := Float.sqrt (a.dot a)
def P2.fin (a : P2) : Bool := !(a.x.isNaN || a.y.isNaN || a.x.isInf || a.y.isInf)

structure Cfg where
  ps : Array P2
  qs : Array Float
  deriving Inhabited

def Cfg.n (c : Cfg) : Nat := c.ps.size

-- parsing (copied from max.PWmZR56p/Census.lean)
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
  let ex : Int ← match e with
    | [] => pure (some 0)
    | _ :: t =>
      match t with
      | '-' :: d => pure ((parseNat d).map fun n => -(n : Int))
      | '+' :: d => pure ((parseNat d).map fun n => (n : Int))
      | d => pure ((parseNat d).map fun n => (n : Int))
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
  let mut ps : Array P2 := #[]
  let mut qs : Array Float := #[]
  for k in [0:n] do
    if Float.abs a[4*k+2]! > 1e-14 then throw (IO.userError "site off the plane z = 0")
    ps := ps.push ⟨a[4*k]!, a[4*k+1]!⟩
    qs := qs.push a[4*k+3]!
  return { ps, qs }

def fmt (x : Float) : String := toString x

-- planar jets
def grad2 (c : Cfg) (x : P2) : P2 := Id.run do
  let mut gx := 0.0
  let mut gy := 0.0
  for k in [0:c.n] do
    let dx := x.x - c.ps[k]!.x
    let dy := x.y - c.ps[k]!.y
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let t := c.qs[k]! / (r2*r)
    gx := gx - t*dx
    gy := gy - t*dy
  return ⟨gx, gy⟩

-- (hxx, hxy, hyy)
def hess2 (c : Cfg) (x : P2) : Float × Float × Float := Id.run do
  let mut a := 0.0
  let mut b := 0.0
  let mut d := 0.0
  for k in [0:c.n] do
    let dx := x.x - c.ps[k]!.x
    let dy := x.y - c.ps[k]!.y
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let r3 := r2*r
    let r5 := r3*r2
    let q := c.qs[k]!
    a := a + q*(3*dx*dx/r5 - 1/r3)
    b := b + q*(3*dx*dy/r5)
    d := d + q*(3*dy*dy/r5 - 1/r3)
  return (a, b, d)

def wsum (c : Cfg) (x : P2) : Float := Id.run do
  let mut w := 0.0
  for k in [0:c.n] do
    let r := (x - c.ps[k]!).nrm
    w := w + c.qs[k]! / (r*r*r)
  return w

def hsc (c : Cfg) (x : P2) : Float := Id.run do
  let mut w := 0.0
  for k in [0:c.n] do
    let r := (x - c.ps[k]!).nrm
    w := w + Float.abs c.qs[k]! / (r*r*r)
  return w

def gsc (c : Cfg) (x : P2) : Float := Id.run do
  let mut s := 0.0
  for k in [0:c.n] do
    let r := (x - c.ps[k]!).nrm
    s := s + Float.abs c.qs[k]! / (r*r)
  return s

def dmin (c : Cfg) (x : P2) : Float := c.ps.foldl (fun m p => min m (x - p).nrm) 1e300
def nearest (c : Cfg) (x : P2) : Nat := Id.run do
  let mut best := 0
  let mut bd := 1e300
  for k in [0:c.n] do
    let d := (x - c.ps[k]!).nrm
    if d < bd then
      bd := d
      best := k
  return best

def diam (c : Cfg) : Float := Id.run do
  let mut d := 0.0
  for i in [0:c.n] do
    for j in [0:c.n] do
      d := max d (c.ps[i]! - c.ps[j]!).nrm
  return d

-- symmetric 2x2 eigen: (l1 <= l2, unit eigenvector of l2)
def eig2 (h : Float × Float × Float) : Float × Float × P2 :=
  let (a, b, d) := h
  let m := (a + d) / 2
  let r := Float.sqrt (((a - d)/2)^2 + b*b)
  let l2 := m + r
  let l1 := m - r
  let v1 : P2 := ⟨b, l2 - a⟩
  let v2 : P2 := ⟨l2 - d, b⟩
  let v := if v1.nrm >= v2.nrm then v1 else v2
  let n := v.nrm
  let e : P2 := if n > 0 then P2.sc (1/n) v else (if a >= d then ⟨1,0⟩ else ⟨0,1⟩)
  (l1, l2, e)

def relres (c : Cfg) (x : P2) : Float := (grad2 c x).nrm / gsc c x

def newton2 (c : Cfg) (x0 : P2) (R : Float) : Option P2 := Id.run do
  let mut x := x0
  let mut pol := 0
  for _ in [0:300] do
    let g := grad2 c x
    let (a, b, d) := hess2 c x
    let det := a*d - b*b
    let s : P2 := ⟨(d*g.x - b*g.y)/det, (-b*g.x + a*g.y)/det⟩
    if !s.fin then return none
    let sl := s.nrm
    let lim := 0.3 * dmin c x
    let t := if sl > lim then lim / sl else 1.0
    x := x - P2.sc t s
    if !x.fin || x.nrm > R then return none
    if relres c x < 1e-14 then
      pol := pol + 1
      if pol ≥ 2 then break
  if relres c x < 1e-11 && dmin c x > 1e-15 then return some x else return none

-- critical point record
structure Crit where
  x : P2
  l1 : Float
  l2 : Float
  e2 : P2     -- eigenvector of l2
  w : Float
  kind : Nat  -- 0 max, 1 saddle light (W<0), 2 saddle heavy (W>0), 3 min, 4 degenerate
  deriving Inhabited

def classify (c : Cfg) (x : P2) : Crit :=
  let (l1, l2, e) := eig2 (hess2 c x)
  let s := hsc c x
  let w := wsum c x
  let kind := if Float.abs l1 < 1e-10*s || Float.abs l2 < 1e-10*s then 4
    else if l2 < 0 then 0 else if l1 > 0 then 3 else if w < 0 then 1 else 2
  { x, l1, l2, e2 := e, w, kind }

structure Rng where
  s : UInt64
  deriving Inhabited

def Rng.next (g : Rng) : Float × Rng :=
  let s := g.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 11).toFloat / 9007199254740992.0, ⟨s⟩)

def critPoints (c : Cfg) (dense : Nat) : Array Crit := Id.run do
  let D := diam c
  let R := 1e4 * D
  let mut starts : Array P2 := #[]
  -- around each site, log radii
  for k in [0:c.n] do
    let p := c.ps[k]!
    let mut dk := 1e300
    for j in [0:c.n] do
      if j != k then dk := min dk (c.ps[j]! - p).nrm
    let nr := 20 * dense
    let na := 12 * dense
    for i in [0:nr] do
      let t := -18.0 + 19.5 * i.toFloat / nr.toFloat
      let rad := dk * Float.exp t
      for j in [0:na] do
        let th := 6.283185307179586 * (j.toFloat + 0.5*(i % 2).toFloat) / na.toFloat
        starts := starts.push ⟨p.x + rad*Float.cos th, p.y + rad*Float.sin th⟩
  -- box
  let mut cx := 0.0
  let mut cy := 0.0
  for p in c.ps do
    cx := cx + p.x
    cy := cy + p.y
  cx := cx / c.n.toFloat
  cy := cy / c.n.toFloat
  let nb := 30 * dense
  for i in [0:nb] do
    for j in [0:nb] do
      starts := starts.push ⟨cx + 3*D*(2*(i.toFloat+0.5)/nb.toFloat - 1),
        cy + 3*D*(2*(j.toFloat+0.5)/nb.toFloat - 1)⟩
  -- also pairwise midpoints neighbourhoods
  for i in [0:c.n] do
    for j in [i+1:c.n] do
      let p := c.ps[i]!
      let q := c.ps[j]!
      for t in [1:20] do
        let s := t.toFloat / 20
        starts := starts.push ⟨p.x + s*(q.x-p.x), p.y + s*(q.y-p.y)⟩
  let mut out : Array Crit := #[]
  for s in starts do
    match newton2 c s R with
    | none => pure ()
    | some x =>
      let mut dup := false
      for e in out do
        if (e.x - x).nrm < 1e-7 * min (dmin c x) (dmin c e.x) then dup := true
      if !dup then out := out.push (classify c x)
  return out

-- normalised ascending field, planar (z = 0) or 3-D (z > 0)
def field3 (c : Cfg) (x : P2) (z : Float) : P2 × Float := Id.run do
  let mut gx := 0.0
  let mut gy := 0.0
  let mut gz := 0.0
  for k in [0:c.n] do
    let dx := x.x - c.ps[k]!.x
    let dy := x.y - c.ps[k]!.y
    let r2 := dx*dx + dy*dy + z*z
    let r := Float.sqrt r2
    let t := c.qs[k]! / (r2*r)
    gx := gx - t*dx
    gy := gy - t*dy
    gz := gz - t*z
  return (⟨gx, gy⟩, gz)

def dmin3 (c : Cfg) (x : P2) (z : Float) : Float :=
  c.ps.foldl (fun m p => min m (Float.sqrt ((x-p).dot (x-p) + z*z))) 1e300

-- endpoint codes: k < n: site k; 1000 + j: maximum j; 9000 inf; 9001 stall
-- returns (code, steps, closest approach ratio |grad|/gsc along the way)
def flow (c : Cfg) (x0 : P2) (z0 : Float) (planar : Bool) (maxs : Array P2)
    (maxStop : Array Float) : Nat × Nat × Float := Id.run do
  let D := diam c
  let mut x := x0
  let mut z := z0
  let mut minr := 1e300
  let nrmf := fun (x : P2) (z : Float) =>
    let (g, gz) := field3 c x z
    let gz := if planar then 0.0 else gz
    let n := Float.sqrt (g.dot g + gz*gz)
    (P2.sc (1/n) g, gz / n, n)
  for it in [0:2000000] do
    -- termination tests
    let (g, gz) := field3 c x z
    let gn := Float.sqrt (g.dot g + gz*gz)
    let mut sc := 0.0
    for k in [0:c.n] do
      let r2 := (x - c.ps[k]!).dot (x - c.ps[k]!) + z*z
      sc := sc + Float.abs c.qs[k]! / r2
    minr := min minr (gn / sc)
    for k in [0:c.n] do
      if c.qs[k]! > 0 then
        let d := x - c.ps[k]!
        let r2 := d.dot d + z*z
        let r := Float.sqrt r2
        let t := c.qs[k]! / (r2*r)
        let ox := g.x + t*d.x
        let oy := g.y + t*d.y
        let oz := gz + t*z
        let rest := Float.sqrt (ox*ox + oy*oy + oz*oz)
        if c.qs[k]! / r2 > 20 * rest then return (k, it, minr)
    if planar then
      for j in [0:maxs.size] do
        if (x - maxs[j]!).nrm < maxStop[j]! then return (1000 + j, it, minr)
    if x.nrm + Float.abs z > 1e5 * D then return (9000, it, minr)
    let mut h := 0.02 * dmin3 c x z
    if planar then
      for j in [0:maxs.size] do
        h := min h (0.05 * (x - maxs[j]!).nrm + 0.5*maxStop[j]!)
    let (k1, k1z, _) := nrmf x z
    let (k2, k2z, _) := nrmf (x + P2.sc (h/2) k1) (z + h/2*k1z)
    let (k3, k3z, _) := nrmf (x + P2.sc (h/2) k2) (z + h/2*k2z)
    let (k4, k4z, _) := nrmf (x + P2.sc h k3) (z + h*k3z)
    x := x + P2.sc (h/6) (k1 + P2.sc 2 k2 + P2.sc 2 k3 + k4)
    z := z + h/6*(k1z + 2*k2z + 2*k3z + k4z)
    if planar then z := 0
    if !x.fin then return (9001, it, minr)
  return (9001, 2000000, minr)

def codeStr (c : Cfg) (code : Nat) : String :=
  if code < c.n then s!"p{code}" else if code < 9000 then s!"X{code - 1000}"
  else if code == 9000 then "inf" else "stall"

-- full-precision scientific format
def fmtE (x : Float) : String := Id.run do
  if x == 0 then return "0"
  if x.isNaN || x.isInf then return toString x
  let s := if x < 0 then "-" else ""
  let a := Float.abs x
  let mut e : Int := (Float.floor (Float.log10 a)).toInt64.toInt
  let mut mant := a / Float.pow 10 (Float.ofInt e)
  if mant >= 10 then
    mant := mant / 10
    e := e + 1
  if mant < 1 then
    mant := mant * 10
    e := e - 1
  let n := (Float.round (mant * 1e16)).toUInt64.toNat
  let ds := toString n
  let ds := if ds.length > 17 then ds.take 17 else ds
  return s ++ ds.take 1 ++ "." ++ ds.drop 1 ++ "e" ++ toString e
-- charge map F(x) = (alpha, beta): sites 0, 1 negative
def chargeF (c : Cfg) (x : P2) : Option (Float × Float) := Id.run do
  let mut px := 0.0
  let mut py := 0.0
  for k in [2:c.n] do
    let d := x - c.ps[k]!
    let r := d.nrm
    let t := c.qs[k]! / (r*r*r)
    px := px + t*d.x
    py := py + t*d.y
  let da := x - c.ps[0]!
  let db := x - c.ps[1]!
  let ra := da.nrm
  let rb := db.nrm
  let va : P2 := P2.sc (1/(ra*ra*ra)) da
  let vb : P2 := P2.sc (1/(rb*rb*rb)) db
  let det := va.x*vb.y - va.y*vb.x
  if Float.abs det < 1e-7 * va.nrm * vb.nrm then return none
  if ra < 1e-12 || rb < 1e-12 then return none
  for k in [2:c.n] do
    if (x - c.ps[k]!).nrm < 1e-12 then return none
  return some ((px*vb.y - py*vb.x)/det, (va.x*py - va.y*px)/det)

def withAB (c : Cfg) (ab : Float × Float) : Cfg :=
  { c with qs := (c.qs.set! 0 (-ab.1)).set! 1 (-ab.2) }

-- largest eigenvalue of the Hessian at x for the charges F(x), scaled by hsc; NaN if undefined
def gK (c : Cfg) (x : P2) : Float :=
  match chargeF c x with
  | none => 0.0/0.0
  | some ab =>
    let c2 := withAB c ab
    let (_, l2, _) := eig2 (hess2 c2 x)
    l2 / hsc c2 x

structure Grid where
  x0 : Float
  y0 : Float
  h : Float
  N : Nat
  g : Array Float
  F : Array (Float × Float)
  deriving Inhabited

def Grid.pt (G : Grid) (i j : Nat) : P2 := ⟨G.x0 + G.h * i.toFloat, G.y0 + G.h * j.toFloat⟩

def mkGrid (c : Cfg) (ctr : P2) (half : Float) (N : Nat) : Grid := Id.run do
  let h := 2*half / (N-1).toFloat
  let x0 := ctr.x - half
  let y0 := ctr.y - half
  let mut g : Array Float := Array.mkEmpty (N*N)
  let mut F : Array (Float × Float) := Array.mkEmpty (N*N)
  for j in [0:N] do
    for i in [0:N] do
      let x : P2 := ⟨x0 + h*i.toFloat, y0 + h*j.toFloat⟩
      match chargeF c x with
      | none =>
        g := g.push (0.0/0.0)
        F := F.push (0.0/0.0, 0.0/0.0)
      | some ab =>
        let c2 := withAB c ab
        let (_, l2, _) := eig2 (hess2 c2 x)
        g := g.push (l2 / hsc c2 x)
        F := F.push ab
  return { x0, y0, h, N, g, F }

def inK (v : Float) : Bool := !v.isNaN && v < 0

-- flood fill from node s over inK nodes; returns membership array and whether it touches the border
def flood (G : Grid) (s : Nat) : Array Bool × Bool := Id.run do
  let N := G.N
  let mut mem := Array.replicate (N*N) false
  let mut stack : Array Nat := #[s]
  mem := mem.set! s true
  let mut border := false
  while stack.size > 0 do
    let v := stack.back!
    stack := stack.pop
    let i := v % N
    let j := v / N
    if i == 0 || j == 0 || i == N-1 || j == N-1 then border := true
    let nb : List Nat := (if i > 0 then [v-1] else []) ++ (if i+1 < N then [v+1] else []) ++
      (if j > 0 then [v-N] else []) ++ (if j+1 < N then [v+N] else [])
    for w in nb do
      if !mem[w]! && inK G.g[w]! then
        mem := mem.set! w true
        stack := stack.push w
  return (mem, border)

def nearestNode (G : Grid) (x : P2) : Nat :=
  let i := (Float.round ((x.x - G.x0)/G.h)).toUInt64.toNat
  let j := (Float.round ((x.y - G.y0)/G.h)).toUInt64.toNat
  (min j (G.N-1)) * G.N + min i (G.N-1)

-- DF at x by central differences, returns (a b; c d) with columns d/dx, d/dy
def dF (c : Cfg) (x : P2) (h : Float) : Option (Float × Float × Float × Float) := do
  let (a1, b1) ← chargeF c (x + ⟨h, 0⟩)
  let (a0, b0) ← chargeF c (x - ⟨h, 0⟩)
  let (a3, b3) ← chargeF c (x + ⟨0, h⟩)
  let (a2, b2) ← chargeF c (x - ⟨0, h⟩)
  return ((a1-a0)/(2*h), (a3-a2)/(2*h), (b1-b0)/(2*h), (b3-b2)/(2*h))

-- dominant left (image) and right singular vectors of a 2x2 matrix (a b; c d)
def svd1 (m : Float × Float × Float × Float) : P2 × P2 :=
  let (a, b, c, d) := m
  -- M^T M = [[a^2+c^2, ab+cd],[ab+cd, b^2+d^2]]
  let (_, _, v) := eig2 (a*a + c*c, a*b + c*d, b*b + d*d)
  let u : P2 := ⟨a*v.x + b*v.y, c*v.x + d*v.y⟩
  let n := u.nrm
  (if n > 0 then P2.sc (1/n) u else ⟨1, 0⟩, v)

def wrapPi (t : Float) : Float := Id.run do
  -- reduce a line-angle increment to (-pi/2, pi/2]
  let pi := 3.141592653589793
  let mut d := t
  while d > pi/2 do d := d - pi
  while d <= -pi/2 do d := d + pi
  return d

structure LoopStat where
  len : Nat
  turn : Float     -- total turning of the image line, units of pi
  cusps : Nat
  lamCross : Nat   -- min over n of crossings of the image line through n-perp
  cross : Array Nat
  bad : Nat        -- frontier points where F undefined / not a fold
                   -- (ratio of singular values large)
  deriving Inhabited

-- marching squares on membership; returns loops of interpolated points
def loops (G : Grid) (mem : Array Bool) : Array (Array P2) := Id.run do
  let N := G.N
  -- edge points: horizontal edge id 2*v (v to v+1), vertical 2*v+1 (v to v+N)
  let ept := fun (e : Nat) =>
    let v := e / 2
    let w := if e % 2 == 0 then v + 1 else v + N
    let (vi, vo) := if mem[v]! then (v, w) else (w, v)
    let gi := G.g[vi]!
    let go := G.g[vo]!
    let t := if go.isNaN || go <= 0 then 0.5 else gi / (gi - go)
    let pi := G.pt (vi % N) (vi / N)
    let po := G.pt (vo % N) (vo / N)
    pi + P2.sc t (po - pi)
  -- adjacency: for each boundary edge, list of neighbouring boundary edges (2 per edge)
  let E := 2*N*N
  let mut nb0 : Array Nat := Array.replicate E E
  let mut nb1 : Array Nat := Array.replicate E E
  let mut bnd : Array Nat := #[]
  for j in [0:N-1] do
    for i in [0:N-1] do
      let v := j*N + i
      let c00 := mem[v]!
      let c10 := mem[v+1]!
      let c01 := mem[v+N]!
      let c11 := mem[v+N+1]!
      let eB := 2*v           -- bottom: v - v+1
      let eT := 2*(v+N)       -- top: v+N - v+N+1
      let eL := 2*v + 1       -- left: v - v+N
      let eR := 2*(v+1) + 1   -- right: v+1 - v+N+1
      let cut := fun (a b : Bool) => a != b
      let es : List Nat := (if cut c00 c10 then [eB] else []) ++
        (if cut c10 c11 then [eR] else []) ++ (if cut c11 c01 then [eT] else []) ++
        (if cut c01 c00 then [eL] else [])
      let pairs : List (Nat × Nat) :=
        match es with
        | [e1, e2] => [(e1, e2)]
        | [_, _, _, _] =>
          -- saddle: in-corners diagonal, not 4-connected: separate them
          -- (pair each in-corner's two edges)
          if c00 then [(eB, eL), (eR, eT)] else [(eB, eR), (eT, eL)]
        | _ => []
      for (e1, e2) in pairs do
        for (a, b) in [(e1, e2), (e2, e1)] do
          if nb0[a]! == E then
            nb0 := nb0.set! a b
            bnd := bnd.push a
          else nb1 := nb1.set! a b
  let mut used : Array Bool := Array.replicate E false
  let mut out : Array (Array P2) := #[]
  for e0 in bnd do
    if !used[e0]! then
      let mut lp : Array P2 := #[]
      let mut prev := e0
      let mut cur := e0
      let mut first := true
      while first || cur != e0 do
        first := false
        used := used.set! cur true
        lp := lp.push (ept cur)
        let a := nb0[cur]!
        let b := nb1[cur]!
        let nxt := if prev == cur then a else if a != prev then a else (if b == E then a else b)
        let nxt := if nxt == E then e0 else nxt
        prev := cur
        cur := nxt
        if lp.size > 4*N*N then cur := e0
      out := out.push lp
  return out

def loopStat (c : Cfg) (lp : Array P2) (h : Float) : LoopStat := Id.run do
  let n := lp.size
  let pi := 3.141592653589793
  let mut us : Array P2 := #[]
  let mut vs : Array P2 := #[]
  let mut bad := 0
  for t in [0:n] do
    match dF c lp[t]! (1e-3*h) with
    | none =>
      bad := bad + 1
      us := us.push ⟨1, 0⟩
      vs := vs.push ⟨1, 0⟩
    | some m =>
      let (u, v) := svd1 m
      us := us.push u
      vs := vs.push v
  -- turning of the image line
  let mut th : Array Float := #[]
  let mut acc := Float.atan2 us[0]!.y us[0]!.x
  th := th.push acc
  for t in [1:n+1] do
    let a0 := Float.atan2 us[t-1]!.y us[t-1]!.x
    let a1 := Float.atan2 us[t % n]!.y us[t % n]!.x
    acc := acc + wrapPi (a1 - a0)
    th := th.push acc
  let turn := (th[n]! - th[0]!) / pi
  -- cusps: sign changes of v1 . tangent with v1 continued
  let mut sgn : Array Float := #[]
  let mut vprev := vs[0]!
  for t in [0:n] do
    let mut v := vs[t]!
    if v.dot vprev < 0 then v := P2.sc (-1) v
    vprev := v
    let tg := lp[(t+1) % n]! - lp[(t+n-1) % n]!
    sgn := sgn.push (v.dot tg)
  let flip := if vprev.dot vs[0]! < 0 then -1.0 else 1.0
  let mut cusps := 0
  for t in [0:n] do
    let s0 := sgn[t]!
    let s1 := if t + 1 == n then flip * sgn[0]! else sgn[t+1]!
    if s0 * s1 < 0 then cusps := cusps + 1
  -- crossings of the image line through the direction perpendicular to n, minimised over n
  let mut best := 1000000000
  let mut crs : Array Nat := #[]
  for kk in [0:180] do
    let target := pi * kk.toFloat / 180 + 1e-7
    let mut cr := 0
    for t in [0:n] do
      let a := th[t]! - target
      let b := th[t+1]! - target
      if Float.floor (a/pi) != Float.floor (b/pi) then cr := cr + 1
    best := min best cr
    crs := crs.push cr
  return { len := n, turn, cusps, lamCross := best, cross := crs, bad }

-- triangle rasterisation of log F over the cells inside the component;
-- returns (max multiplicity, multiplicity at target)
def sheets (G : Grid) (mem : Array Bool) (target : Float × Float) (P : Nat) : Nat × Nat := Id.run do
  let N := G.N
  let lg := fun (v : Nat) => (Float.log G.F[v]!.1, Float.log G.F[v]!.2)
  let posv := fun (v : Nat) => G.F[v]!.1 > 0 && G.F[v]!.2 > 0
  let mut lo1 := 1e300
  let mut hi1 := -1e300
  let mut lo2 := 1e300
  let mut hi2 := -1e300
  for v in [0:N*N] do
    if mem[v]! && posv v then
      let (a, b) := lg v
      lo1 := min lo1 a
      hi1 := max hi1 a
      lo2 := min lo2 b
      hi2 := max hi2 b
  if lo1 > hi1 then return (0, 0)
  let ta := Float.log target.1
  let tb := Float.log target.2
  let d1 := (hi1 - lo1) / P.toFloat + 1e-300
  let d2 := (hi2 - lo2) / P.toFloat + 1e-300
  let mut cnt : Array Nat := Array.replicate (P*P) 0
  let mut atT := 0
  for j in [0:N-1] do
    for i in [0:N-1] do
      let v := j*N + i
      let cs := [v, v+1, v+N+1, v+N]
      if cs.all (fun w => mem[w]! && posv w) then
        for tri in [[v, v+1, v+N+1], [v, v+N+1, v+N]] do
          let p := tri.toArray.map lg
          let (x1, y1) := p[0]!
          let (x2, y2) := p[1]!
          let (x3, y3) := p[2]!
          let den := (y2 - y3)*(x1 - x3) + (x3 - x2)*(y1 - y3)
          if den != 0 then
            let inside := fun (x y : Float) =>
              let l1 := ((y2 - y3)*(x - x3) + (x3 - x2)*(y - y3)) / den
              let l2 := ((y3 - y1)*(x - x3) + (x1 - x3)*(y - y3)) / den
              l1 >= 0 && l2 >= 0 && l1 + l2 <= 1
            if inside ta tb then atT := atT + 1
            let ia := max 0 (Float.floor ((min x1 (min x2 x3) - lo1)/d1)).toInt64.toInt
            let ib := min (P-1 : Int) (Float.floor ((max x1 (max x2 x3) - lo1)/d1)).toInt64.toInt
            let ja := max 0 (Float.floor ((min y1 (min y2 y3) - lo2)/d2)).toInt64.toInt
            let jb := min (P-1 : Int) (Float.floor ((max y1 (max y2 y3) - lo2)/d2)).toInt64.toInt
            if ia <= ib && ja <= jb && (ib - ia + 1) * (jb - ja + 1) <= 2500 then
              for pj in [ja.toNat:jb.toNat+1] do
                for pi in [ia.toNat:ib.toNat+1] do
                  let cx := lo1 + (pi.toFloat + 0.5)*d1
                  let cy := lo2 + (pj.toFloat + 0.5)*d2
                  if inside cx cy then cnt := cnt.set! (pj*P + pi) (cnt[pj*P + pi]! + 1)
  return (cnt.foldl max 0, atT)

def compAnalyse (c : Cfg) (maxs : Array P2) (j : Nat) (N : Nat) (_verbose : Bool) :
    IO (Nat × Nat × Nat × Bool) := do
  let X := maxs[j]!
  let D := diam c
  let mut half := 1.0 * dmin c X
  let mut res : Option (Grid × Array Bool × Bool) := none
  repeat
    let G := mkGrid c (X + P2.sc (2*half/(N-1).toFloat) ⟨0.37, 0.23⟩) half N
    let s0 := nearestNode G X
    let mut s := s0
    if !inK G.g[s0]! then
      for dj in [0:5] do
        for di in [0:5] do
          let w := s0 + dj*N + di - 2*N - 2
          if w < N*N && inK G.g[w]! then s := w
    if !inK G.g[s]! then
      IO.println s!"   comp X{j}: start node not in K at half {fmt half}"
      half := half * 0.5
      if half < 1e-6 * dmin c X then break
      continue
    let (mem, border) := flood G s
    res := some (G, mem, border)
    if !border || half > 4*D then break
    half := half * 2
  match res with
  | none => return (0, 0, 0, false)
  | some (G, mem, border) =>
    let nodes := (mem.filter id).size
    let contains := (Array.range maxs.size).filter fun i =>
      let v := nearestNode G maxs[i]!
      (maxs[i]! - G.pt (v % N) (v / N)).nrm < G.h && mem[v]!
    let mut posN := 0
    let mut nanAdj := 0
    for v in [0:N*N] do
      if mem[v]! then
        if G.F[v]!.1 > 0 && G.F[v]!.2 > 0 then posN := posN + 1
        let i := v % N
        let nb : List Nat := (if i > 0 then [v-1] else []) ++ (if i+1 < N then [v+1] else []) ++
          (if v >= N then [v-N] else []) ++ (if v + N < N*N then [v+N] else [])
        if nb.any (fun w => G.g[w]!.isNaN) then nanAdj := nanAdj + 1
    let lps := loops G mem
    let sts := lps.map (fun lp => loopStat c lp G.h)
    let mut lam := 1000000000
    for kk in [0:180] do
      lam := min lam (sts.foldl (fun a s => a + s.cusps + s.cross[kk]!) 0)
    let target := (-c.qs[0]!, -c.qs[1]!)
    let (sh, atT) := sheets G mem target 300
    let lstr := (sts.map fun s =>
      s!"(len {s.len} turn {fmt s.turn}pi cusps {s.cusps} cross {s.lamCross} bad {s.bad})").toList
    IO.println (s!"   comp X{j}: half={fmt half} h={fmt G.h} nodes={nodes} border={border} " ++
      s!"nearUndef={nanAdj} posF={posN} maxima={contains.toList.map (fun i => s!"X{i}")} " ++
      s!"loops={lps.size} {lstr} Lambda_min={lam} sheets={sh} overTarget={atT}")
    return (contains.size, sh, lam, border)

-- label all components of K in a window; report those meeting F > 0 with at least minN nodes
def windowScan (c : Cfg) (maxs : Array P2) (ctr : P2) (half : Float) (N minN : Nat)
    (tag : String) : IO (Nat × Nat) := do
  let G := mkGrid c (ctr + P2.sc (2*half/(N-1).toFloat) ⟨0.37, 0.23⟩) half N
  let (lab, sizes, pos, seeds) := Id.run do
    let mut lab : Array Nat := Array.replicate (N*N) 0
    let mut sizes : Array Nat := #[0]
    let mut pos : Array Nat := #[0]
    let mut seeds : Array Nat := #[0]
    for s in [0:N*N] do
      if lab[s]! == 0 && inK G.g[s]! then
        let l := sizes.size
        let mut st : Array Nat := #[s]
        lab := lab.set! s l
        let mut sz := 0
        let mut ps := 0
        while st.size > 0 do
          let v := st.back!
          st := st.pop
          sz := sz + 1
          if G.F[v]!.1 > 0 && G.F[v]!.2 > 0 then ps := ps + 1
          let i := v % N
          let nb : List Nat := (if i > 0 then [v-1] else []) ++
            (if i+1 < N then [v+1] else []) ++ (if v >= N then [v-N] else []) ++
            (if v + N < N*N then [v+N] else [])
          for w in nb do
            if lab[w]! == 0 && inK G.g[w]! then
              lab := lab.set! w l
              st := st.push w
        sizes := sizes.push sz
        pos := pos.push ps
        seeds := seeds.push s
    return (lab, sizes, pos, seeds)
  let mut ncomp := 0
  let mut maxSh := 0
  for l in [1:sizes.size] do
    let s := seeds[l]!
    let nodes := sizes[l]!
    let posN := pos[l]!
    if posN > 0 && nodes >= minN then
      let mem := lab.map (· == l)
      let border := (Array.range N).any fun t => lab[t]! == l || lab[(N-1)*N + t]! == l ||
        lab[t*N]! == l || lab[t*N + N - 1]! == l
      ncomp := ncomp + 1
      let contains := (Array.range maxs.size).filter fun i =>
        let v := nearestNode G maxs[i]!
        (maxs[i]! - G.pt (v % N) (v / N)).nrm < G.h && mem[v]!
      let lps := loops G mem
      let sts := lps.map (fun lp => loopStat c lp G.h)
      let mut lam := 1000000000
      for kk in [0:180] do
        lam := min lam (sts.foldl (fun a s => a + s.cusps + s.cross[kk]!) 0)
      let (sh, atT) := sheets G mem (-c.qs[0]!, -c.qs[1]!) 300
      maxSh := max maxSh sh
      let p0 := G.pt (s % N) (s / N)
      let lstr := (sts.map fun s =>
        s!"(len {s.len} turn {fmt s.turn}pi cusps {s.cusps} cross {s.lamCross} bad {s.bad})"
        ).toList
      IO.println (s!"   {tag} comp@({fmtE p0.x},{fmtE p0.y}) nodes={nodes} posF={posN} " ++
        s!"border={border} maxima={contains.toList.map (fun i => s!"X{i}")} " ++
        s!"loops={lps.size} {lstr} Lambda_min={lam} sheets={sh} overTarget={atT}")
  return (ncomp, maxSh)

def findComp (c : Cfg) (X : P2) (N : Nat) : Option (Grid × Array Bool × Bool) := Id.run do
  let D := diam c
  let mut half := 1.0 * dmin c X
  let mut res : Option (Grid × Array Bool × Bool) := none
  for _ in [0:40] do
    let G := mkGrid c (X + P2.sc (2*half/(N-1).toFloat) ⟨0.37, 0.23⟩) half N
    let s0 := nearestNode G X
    let mut s := s0
    if !inK G.g[s0]! then
      for dj in [0:5] do
        for di in [0:5] do
          let w := s0 + dj*N + di - 2*N - 2
          if w < N*N && inK G.g[w]! then s := w
    if !inK G.g[s]! then
      half := half * 0.5
      if half < 1e-6 * dmin c X then break
      continue
    let (mem, border) := flood G s
    res := some (G, mem, border)
    if !border || half > 4*D then break
    half := half * 2
  return res

-- rasterise log F of a component into a common grid (lo1, lo2, d, P)
def rasterInto (G : Grid) (mem : Array Bool) (cnt : Array Nat) (lo1 lo2 d : Float) (P : Nat) :
    Array Nat := Id.run do
  let N := G.N
  let mut cnt := cnt
  let lg := fun (v : Nat) => (Float.log G.F[v]!.1, Float.log G.F[v]!.2)
  let posv := fun (v : Nat) => G.F[v]!.1 > 0 && G.F[v]!.2 > 0
  for j in [0:N-1] do
    for i in [0:N-1] do
      let v := j*N + i
      if [v, v+1, v+N+1, v+N].all (fun w => mem[w]! && posv w) then
        for tri in [[v, v+1, v+N+1], [v, v+N+1, v+N]] do
          let p := tri.toArray.map lg
          let (x1, y1) := p[0]!
          let (x2, y2) := p[1]!
          let (x3, y3) := p[2]!
          let den := (y2 - y3)*(x1 - x3) + (x3 - x2)*(y1 - y3)
          if den != 0 then
            let ia := max 0 (Float.floor ((min x1 (min x2 x3) - lo1)/d)).toInt64.toInt
            let ib := min (P-1 : Int) (Float.floor ((max x1 (max x2 x3) - lo1)/d)).toInt64.toInt
            let ja := max 0 (Float.floor ((min y1 (min y2 y3) - lo2)/d)).toInt64.toInt
            let jb := min (P-1 : Int) (Float.floor ((max y1 (max y2 y3) - lo2)/d)).toInt64.toInt
            if ia <= ib && ja <= jb && (ib - ia + 1) * (jb - ja + 1) <= 2500 then
              for pj in [ja.toNat:jb.toNat+1] do
                for pi in [ia.toNat:ib.toNat+1] do
                  let cx := lo1 + (pi.toFloat + 0.5)*d
                  let cy := lo2 + (pj.toFloat + 0.5)*d
                  let l1 := ((y2 - y3)*(cx - x3) + (x3 - x2)*(cy - y3)) / den
                  let l2 := ((y3 - y1)*(cx - x3) + (x1 - x3)*(cy - y3)) / den
                  if l1 >= 0 && l2 >= 0 && l1 + l2 <= 1 then
                    cnt := cnt.set! (pj*P + pi) (cnt[pj*P + pi]! + 1)
  return cnt

-- umbilics of B = Hess_u P = J^{-T} H J^{-1} (J rows -v_a, -v_b): winding of
-- z = (B11 - B22) + 2i B12 around grid cells inside mem
def umbB (c : Cfg) (x : P2) : Option P2 := do
  let ab ← chargeF c x
  let c2 := withAB c ab
  let (h11, h12, h22) := hess2 c2 x
  let da := x - c.ps[0]!
  let db := x - c.ps[1]!
  let ra := da.nrm
  let rb := db.nrm
  let va : P2 := P2.sc (1/(ra*ra*ra)) da
  let vb : P2 := P2.sc (1/(rb*rb*rb)) db
  -- J = -[va; vb]; Jinv
  let j11 := -va.x
  let j12 := -va.y
  let j21 := -vb.x
  let j22 := -vb.y
  let dt := j11*j22 - j12*j21
  let i11 := j22/dt
  let i12 := -j12/dt
  let i21 := -j21/dt
  let i22 := j11/dt
  -- B = Jinv^T H Jinv
  let m11 := h11*i11 + h12*i21
  let m12 := h11*i12 + h12*i22
  let m21 := h12*i11 + h22*i21
  let m22 := h12*i12 + h22*i22
  let b11 := i11*m11 + i21*m21
  let b12 := i11*m12 + i21*m22
  let b22 := i12*m12 + i22*m22
  return ⟨b11 - b22, 2*b12⟩

def umbilics (c : Cfg) (G : Grid) (mem : Array Bool) : Int × Int := Id.run do
  let N := G.N
  let mut pl : Int := 0
  let mut mi : Int := 0
  let pi := 3.141592653589793
  for j in [0:N-1] do
    for i in [0:N-1] do
      let v := j*N + i
      if mem[v]! && mem[v+1]! && mem[v+N]! && mem[v+N+1]! then
        let zs := [G.pt i j, G.pt (i+1) j, G.pt (i+1) (j+1), G.pt i (j+1)].filterMap (umbB c)
        if zs.length == 4 then
          let a := zs.toArray
          let mut w := 0.0
          for t in [0:4] do
            let z0 := a[t]!
            let z1 := a[(t+1) % 4]!
            let mut d := Float.atan2 z1.y z1.x - Float.atan2 z0.y z0.x
            while d > pi do d := d - 2*pi
            while d <= -pi do d := d + 2*pi
            w := w + d
          if w > pi then pl := pl + 1
          if w < -pi then mi := mi + 1
  return (pl, mi)

def windAt (poly : Array (Float × Float)) (v : Float × Float) : Int := Id.run do
  let pi := 3.141592653589793
  let n := poly.size
  let mut w := 0.0
  for t in [0:n] do
    let (x0, y0) := poly[t]!
    let (x1, y1) := poly[(t+1) % n]!
    let mut d := Float.atan2 (y1 - v.2) (x1 - v.1) - Float.atan2 (y0 - v.2) (x0 - v.1)
    while d > pi do d := d - 2*pi
    while d <= -pi do d := d + 2*pi
    w := w + d
  return (Float.round (w / (2*pi))).toInt64.toInt

-- all components (posF > 0, >= minN nodes, not touching the border) of K in a window
def scanComps (c : Cfg) (ctr : P2) (half : Float) (N minN : Nat) :
    Array (Grid × Array Bool × Nat) := Id.run do
  let G := mkGrid c (ctr + P2.sc (2*half/(N-1).toFloat) ⟨0.37, 0.23⟩) half N
  let mut lab : Array Nat := Array.replicate (N*N) 0
  let mut sizes : Array Nat := #[0]
  let mut pos : Array Nat := #[0]
  let mut seeds : Array Nat := #[0]
  for s in [0:N*N] do
    if lab[s]! == 0 && inK G.g[s]! then
      let l := sizes.size
      let mut st : Array Nat := #[s]
      lab := lab.set! s l
      let mut sz := 0
      let mut ps := 0
      while st.size > 0 do
        let v := st.back!
        st := st.pop
        sz := sz + 1
        if G.F[v]!.1 > 0 && G.F[v]!.2 > 0 then ps := ps + 1
        let i := v % N
        let nb : List Nat := (if i > 0 then [v-1] else []) ++ (if i+1 < N then [v+1] else []) ++
          (if v >= N then [v-N] else []) ++ (if v + N < N*N then [v+N] else [])
        for w in nb do
          if lab[w]! == 0 && inK G.g[w]! then
            lab := lab.set! w l
            st := st.push w
      sizes := sizes.push sz
      pos := pos.push ps
      seeds := seeds.push s
  let mut out : Array (Grid × Array Bool × Nat) := #[]
  for l in [1:sizes.size] do
    if pos[l]! > 0 && sizes[l]! >= minN then
      let border := (Array.range N).any fun t => lab[t]! == l || lab[(N-1)*N + t]! == l ||
        lab[t*N]! == l || lab[t*N + N - 1]! == l
      if !border then out := out.push (G, lab.map (· == l), seeds[l]!)
  return out

def inComp (G : Grid) (mem : Array Bool) (x : P2) : Bool :=
  let N := G.N
  let fi := (x.x - G.x0)/G.h
  let fj := (x.y - G.y0)/G.h
  if fi < 0 || fj < 0 || fi > (N-1).toFloat || fj > (N-1).toFloat then false
  else mem[nearestNode G x]!

def polyOf (c : Cfg) (lp : Array P2) : Array (Float × Float) :=
  lp.filterMap (fun x => (chargeF c x).bind fun (a, b) =>
    if a > 0 && b > 0 then some (Float.log a, Float.log b) else none)

end Max.Hypotheses.PolyMax.Scratch.Maxima.Lobes.ChargeMap

open Max.Hypotheses.PolyMax.Scratch.Maxima.Lobes.ChargeMap in
def main (args : List String) : IO Unit := do
  match args with
  | "file" :: N :: files =>
    for f in files do
      let c ← readCfg f 0
      let cr := critPoints c 1
      let maxs := (cr.filter (·.kind == 0)).map (·.x)
      let m := (c.qs.filter (· > 0)).size
      IO.println s!"== {f}: m={m} M={maxs.size}"
      let mut maxSh := 0
      for j in [0:maxs.size] do
        let (_, sh, _, _) ← compAnalyse c maxs j N.toNat! true
        maxSh := max maxSh sh
      IO.println s!"  KSUM {f} m={m} M={maxs.size} maxSheets={maxSh}"
  | ["win", f, cx, cy, half, N] =>
    let c ← readCfg f 0
    let cr := critPoints c 1
    let maxs := (cr.filter (·.kind == 0)).map (·.x)
    for j in [0:maxs.size] do
      IO.println s!"  X{j} = ({fmt maxs[j]!.x}, {fmt maxs[j]!.y}) dmin={fmt (dmin c maxs[j]!)}"
    let _ ← windowScan c maxs ⟨(parseFloat cx).get!, (parseFloat cy).get!⟩
      (parseFloat half).get! N.toNat! 4 "win"
  | ["scan", f, N] =>
    -- global window plus a window around each site
    let c ← readCfg f 0
    let cr := critPoints c 1
    let maxs := (cr.filter (·.kind == 0)).map (·.x)
    let m := (c.qs.filter (· > 0)).size
    IO.println s!"== {f}: m={m} M={maxs.size}"
    let mut cx := 0.0
    let mut cy := 0.0
    for p in c.ps do
      cx := cx + p.x / c.n.toFloat
      cy := cy + p.y / c.n.toFloat
    let D := diam c
    let (n0, s0) ← windowScan c maxs ⟨cx, cy⟩ (1.5*D) N.toNat! 4 "global"
    IO.println s!"  global: comps with F>0: {n0}, max sheets {s0}"
    for k in [0:c.n] do
      let mut dk := 1e300
      for j in [0:c.n] do
        if j != k then dk := min dk (c.ps[j]! - c.ps[k]!).nrm
      for fr in [0.5, 0.05] do
        let (n1, s1) ← windowScan c maxs c.ps[k]! (fr*dk) N.toNat! 4 s!"site{k}x{fr}"
        IO.println (s!"  site {k} (q={fmt c.qs[k]!}) window {fr}*{fmt dk}: " ++
          s!"comps with F>0: {n1}, max sheets {s1}")
  | "union" :: N :: P :: files =>
    let P := P.toNat!
    for f in files do
      let c ← readCfg f 0
      let cr := critPoints c 1
      let maxs := (cr.filter (·.kind == 0)).map (·.x)
      let m := (c.qs.filter (· > 0)).size
      let a0 := -c.qs[0]!
      let b0 := -c.qs[1]!
      let mut covered : Array Bool := Array.replicate maxs.size false
      let mut polys : Array (Array (Float × Float)) := #[]
      let mut multiLoop := false
      let mut undefPts := 0
      IO.println s!"== {f}: m={m} M={maxs.size}"
      for j in [0:maxs.size] do
        if !covered[j]! then
          match findComp c maxs[j]! N.toNat! with
          | none => IO.println s!"   X{j}: no component"
          | some (G, mem, border) =>
            let NN := G.N
            let cont := (Array.range maxs.size).filter fun i =>
              let v := nearestNode G maxs[i]!
              (maxs[i]! - G.pt (v % NN) (v / NN)).nrm < G.h && mem[v]!
            for i in cont do covered := covered.set! i true
            let (up, um) := umbilics c G mem
            let lps := loops G mem
            if lps.size != 1 || border then multiLoop := true
            let sts := lps.map (fun lp => loopStat c lp G.h)
            let tt := sts.foldl (fun a s => a + Float.abs s.turn) 0.0
            let cu := sts.foldl (fun a s => a + s.cusps) 0
            for lp in lps do
              let im := lp.filterMap (fun x => (chargeF c x).bind fun (a, b) =>
                if a > 0 && b > 0 then some (Float.log a, Float.log b) else none)
              undefPts := undefPts + (lp.size - im.size)
              polys := polys.push im
            let wt := lps.foldl (fun a lp => a + (windAt ((lp.filterMap (fun x =>
              (chargeF c x).bind fun (a, b) =>
                if a > 0 && b > 0 then some (Float.log a, Float.log b) else none)))
              (Float.log a0, Float.log b0)).natAbs) 0
            IO.println (s!"   comp of X{j}: maxima={cont.toList.map (fun i => s!"X{i}")} " ++
              s!"border={border} loops={lps.size} |turn|={fmt tt}pi cusps={cu} " ++
              s!"umbilic cells +{up} -{um} winding at target={wt}")
      -- multiplicity sampled on a grid over each polygon's bounding box
      let mut best : Nat := 0
      let mut bestv := (0.0, 0.0)
      for pk in polys do
        if pk.size > 2 then
          let lo1 := pk.foldl (fun a p => min a p.1) 1e300
          let hi1 := pk.foldl (fun a p => max a p.1) (-1e300)
          let lo2 := pk.foldl (fun a p => min a p.2) 1e300
          let hi2 := pk.foldl (fun a p => max a p.2) (-1e300)
          for jj in [0:P] do
            for ii in [0:P] do
              let v := (lo1 + (hi1 - lo1)*(ii.toFloat + 0.5)/P.toFloat,
                lo2 + (hi2 - lo2)*(jj.toFloat + 0.5)/P.toFloat)
              let tot := polys.foldl (fun a q => a + (windAt q v).natAbs) 0
              if tot > best then
                best := tot
                bestv := v
      let tgt := polys.foldl (fun a q => a + (windAt q (Float.log a0, Float.log b0)).natAbs) 0
      IO.println (s!"  UNION {f} m={m} M={maxs.size} sum|winding| at target={tgt} " ++
        s!"max over sampled values={best} at alpha={fmtE (Float.exp bestv.1)} " ++
        s!"beta={fmtE (Float.exp bestv.2)} nonDiscComp={multiLoop} " ++
        s!"undefFrontierPts={undefPts}")
  | "union2" :: N :: P :: files =>
    let P := P.toNat!
    let N := N.toNat!
    for f in files do
      let c ← readCfg f 0
      let cr := critPoints c 1
      let maxs := (cr.filter (·.kind == 0)).map (·.x)
      let m := (c.qs.filter (· > 0)).size
      let a0 := -c.qs[0]!
      let b0 := -c.qs[1]!
      IO.println s!"== {f}: m={m} M={maxs.size}"
      let mut comps : Array (Grid × Array Bool × P2 × String) := #[]
      for j in [0:maxs.size] do
        if !(comps.any fun (G, mem, _, _) => inComp G mem maxs[j]!) then
          match findComp c maxs[j]! N with
          | none => pure ()
          | some (G, mem, border) =>
            if !border then comps := comps.push (G, mem, maxs[j]!, s!"X{j}")
      -- windows
      let mut wins : Array (P2 × Float × String) := #[]
      let mut cx := 0.0
      let mut cy := 0.0
      for p in c.ps do
        cx := cx + p.x / c.n.toFloat
        cy := cy + p.y / c.n.toFloat
      wins := wins.push (⟨cx, cy⟩, 1.5 * diam c, "global")
      for k in [0:c.n] do
        let mut dk := 1e300
        for j in [0:c.n] do
          if j != k then dk := min dk (c.ps[j]! - c.ps[k]!).nrm
        for fr in [0.5, 0.1, 0.02] do
          wins := wins.push (c.ps[k]!, fr*dk, s!"p{k}x{fr}")
      for (ctr, half, tag) in wins do
        for (G, mem, s) in scanComps c ctr half N 6 do
          let x := G.pt (s % G.N) (s / G.N)
          if !(comps.any fun (G2, mem2, _, _) => inComp G2 mem2 x) then
            -- the seed may be on the edge; also test the seed of earlier comps in this one
            if !(comps.any fun (_, _, y, _) => inComp G mem y) then
              comps := comps.push (G, mem, x, tag)
      let mut polys : Array (Array (Float × Float)) := #[]
      for (G, mem, x, tag) in comps do
        let lps := loops G mem
        let sts := lps.map (fun lp => loopStat c lp G.h)
        let tt := sts.foldl (fun a s => a + Float.abs s.turn) 0.0
        let cu := sts.foldl (fun a s => a + s.cusps) 0
        let (up, um) := umbilics c G mem
        let ps := lps.map (polyOf c)
        let wt := ps.foldl (fun a q => a + (windAt q (Float.log a0, Float.log b0)).natAbs) 0
        let nodes := (mem.filter id).size
        let cont := (Array.range maxs.size).filter fun i => inComp G mem maxs[i]!
        let cpos := Id.run do
          let mut bk := 0
          let mut bd := 1e300
          for k in [2:c.n] do
            let d := (x - c.ps[k]!).nrm
            if d < bd then
              bd := d
              bk := k
          return bk
        IO.println s!"   (nearest positive site of comp: p{cpos})"
        IO.println (s!"   comp[{tag}] at ({fmtE x.x},{fmtE x.y}) h={fmt G.h} nodes={nodes} " ++
          s!"maxima={cont.toList.map (fun i => s!"X{i}")} loops={lps.size} " ++
          s!"|turn|={fmt tt}pi cusps={cu} umb +{up} -{um} winding@target={wt}")
        polys := polys ++ ps
      let mut best : Nat := 0
      let mut bestv := (0.0, 0.0)
      for pk in polys do
        if pk.size > 2 then
          let lo1 := pk.foldl (fun a p => min a p.1) 1e300
          let hi1 := pk.foldl (fun a p => max a p.1) (-1e300)
          let lo2 := pk.foldl (fun a p => min a p.2) 1e300
          let hi2 := pk.foldl (fun a p => max a p.2) (-1e300)
          for jj in [0:P] do
            for ii in [0:P] do
              let v := (lo1 + (hi1 - lo1)*(ii.toFloat + 0.5)/P.toFloat,
                lo2 + (hi2 - lo2)*(jj.toFloat + 0.5)/P.toFloat)
              let tot := polys.foldl (fun a q => a + (windAt q v).natAbs) 0
              if tot > best then
                best := tot
                bestv := v
      -- pairwise overlap of component images (one polygon per component assumed)
      let np := polys.size
      let mut ov : Array (Array Bool) := Array.replicate np (Array.replicate np false)
      for a in [0:np] do
        let pk := polys[a]!
        if pk.size > 2 then
          let lo1 := pk.foldl (fun x p => min x p.1) 1e300
          let hi1 := pk.foldl (fun x p => max x p.1) (-1e300)
          let lo2 := pk.foldl (fun x p => min x p.2) 1e300
          let hi2 := pk.foldl (fun x p => max x p.2) (-1e300)
          IO.println (s!"   image {a}: log alpha in [{fmt lo1}, {fmt hi1}], " ++
            s!"log beta in [{fmt lo2}, {fmt hi2}]")
          for jj in [0:P] do
            for ii in [0:P] do
              let v := (lo1 + (hi1 - lo1)*(ii.toFloat + 0.5)/P.toFloat,
                lo2 + (hi2 - lo2)*(jj.toFloat + 0.5)/P.toFloat)
              if windAt pk v != 0 then
                for b in [0:np] do
                  if b != a && windAt polys[b]! v != 0 then ov := ov.set! a (ov[a]!.set! b true)
      for a in [0:np] do
        IO.println (s!"   overlaps of image {a}: " ++
          s!"{(List.range np).filter (fun b => ov[a]![b]! || ov[b]![a]!)}")
      -- rays t(alpha,beta): lines lb - la = const in log coordinates; arcs = crossings / 2
      let dl := polys.foldl (fun a q => q.foldl (fun b p => min b (p.2 - p.1)) a) 1e300
      let dh := polys.foldl (fun a q => q.foldl (fun b p => max b (p.2 - p.1)) a) (-1e300)
      let crossAt := fun (cc : Float) => polys.foldl (fun a q => a + (Id.run do
          let mut k := 0
          for t in [0:q.size] do
            let s0 := q[t]!.2 - q[t]!.1 - cc
            let s1 := q[(t+1) % q.size]!.2 - q[(t+1) % q.size]!.1 - cc
            if s0 * s1 < 0 then k := k + 1
          return k)) 0
      let mut maxArcs := 0
      for t in [0:2000] do
        let cc := dl + (dh - dl) * (t.toFloat + 0.5) / 2000.0
        maxArcs := max maxArcs (crossAt cc / 2)
      IO.println (s!"  RAYS max arcs over rays={maxArcs} " ++
        s!"arcs on the actual ray={crossAt (Float.log b0 - Float.log a0) / 2}")
      let tgt := polys.foldl (fun a q => a + (windAt q (Float.log a0, Float.log b0)).natAbs) 0
      -- verify the best value by a direct planar census
      let c2 := withAB c (Float.exp bestv.1, Float.exp bestv.2)
      let M2 := ((critPoints c2 1).filter (·.kind == 0)).size
      IO.println (s!"  UNION2 {f} m={m} M={maxs.size} comps={comps.size} at target={tgt} " ++
        s!"max over sampled values={best} at alpha={fmtE (Float.exp bestv.1)} " ++
        s!"beta={fmtE (Float.exp bestv.2)} direct census M there={M2}")
  | _ => IO.println "usage"
