/-! # Planar census, separatrix map and peak graph of coplanar charges (Lean `Float`, evidence only)

For charges in the plane z = 0 (sites 0 and 1 negative, the rest positive) this program finds the
critical points of f = V restricted to the plane and tests pointwise and graph assignments of the
planar maxima to the positive sites. Written by the scout of round one of the attack on M ≤ m
(fifteenth session, `max.Nkf0KpTI`, its `Lib.lean`, `Ana.lean` and `Main1b.lean`); see
`README.md` in this directory and `reports/Scout.txt`.

Per configuration: planar census (damped 2-D Newton, step at most 0.3 of the distance to the
nearest site; multistart on log radii around each site, a box over six diameters and the
segments between sites; classes max, light saddle W < 0, heavy saddle W > 0, min, degenerate);
the Poincaré–Hopf check M - S - S_h + μ + m + 3 = 2; the end of the vertical unstable manifold
of every maximum (RK4 ascending flow in R³ from x* ± ε L e_z, ε = 10⁻³, 10⁻⁵, 10⁻⁷); the nearest
positive site and argmax q/r², argmax q/r³; both planar ascending separatrices of every saddle;
the peak graph (vertices positive sites and maxima, edges saddles); Kuhn matchings of the maxima
to positive sites (all saddles, light saddles, clusters of maxima joined by max-max saddles).
Each configuration prints its `CFG` line, a `==` header, lines per maximum and saddle and a
`SUMMARY` line; a final line tallies the failures.

Arguments (FILE: first `CFG` line, or rows `x y z q`; comments after `#`):
- `file DENSE FILE...`: analyse each file (DENSE = 1 in all runs).
- `pert SEED N DELTA MMIN FILE...`: N perturbations of each file (positions += DELTA d_k N(0,1),
  charges *= exp(DELTA N(0,1))); analyse those with at least MMIN maxima.
- `two SEED TRIES m k SEP`: random configurations with k prescribed planar maxima (sites
  (-1, 0), (1, 0) negative, m positive sites; charges from the null space of the equilibrium
  equations); analyse those accepted.
- `rand SEED N m MMIN`: plain random configurations; histogram of M.

Claims backed (scout): C1, C2, C3, C4, C10 and the test set; the verifier's independent check
is `CensusCheck.lean`. Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/x.c <this file>` and
`$HOME/.elan/toolchains/leanprover--lean4---v4.31.0/bin/leanc -O2 $TMPDIR/x.c -o $TMPDIR/x`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Lobes.PeakGraph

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
-- Kuhn matching: adj[j] = list of right vertices for left j
partial def augment (adj : Array (Array Nat)) (j : Nat) (seen : Array Bool)
    (mt : Array (Option Nat)) : Bool × Array Bool × Array (Option Nat) := Id.run do
  let mut seen := seen
  let mut mt := mt
  for k in adj[j]! do
    if !seen[k]! then
      seen := seen.set! k true
      match mt[k]! with
      | none => return (true, seen, mt.set! k (some j))
      | some j2 =>
        let (ok, s2, m2) := augment adj j2 seen mt
        seen := s2
        if ok then return (true, seen, m2.set! k (some j))
        mt := m2
  return (false, seen, mt)

def matching (adj : Array (Array Nat)) (nr : Nat) : Nat := Id.run do
  let mut mt : Array (Option Nat) := Array.replicate nr none
  let mut cnt := 0
  for j in [0:adj.size] do
    let (ok, _, m2) := augment adj j (Array.replicate nr false) mt
    if ok then
      cnt := cnt + 1
      mt := m2
  return cnt

def kn (k : Nat) : String := if k == 1 then "light" else "heavy"

def injective (xs : Array Nat) : Bool := Id.run do
  for i in [0:xs.size] do
    for j in [i+1:xs.size] do
      if xs[i]! == xs[j]! then return false
  return true

def argmaxPos (c : Cfg) (x : P2) (pw : Float) : Nat := Id.run do
  let mut best := 0
  let mut bv := -1.0
  for k in [0:c.n] do
    if c.qs[k]! > 0 then
      let r := (x - c.ps[k]!).nrm
      let v := c.qs[k]! / Float.pow r pw
      if v > bv then
        bv := v
        best := k
  return best

structure Summary where
  M : Nat
  ok3d : Bool      -- 3-D map injective
  okNear : Bool
  okQ2 : Bool
  okQ3 : Bool
  okMatch : Bool
  okMatchL : Bool
  okMatchC : Bool
  maxmax : Nat
  ph : Bool
  deriving Inhabited

def analyse (c : Cfg) (name : String) (dense : Nat) (verbose : Bool) (do3d : Bool) :
    IO Summary := do
  let cr := critPoints c dense
  let m := (c.qs.filter (· > 0)).size
  let Q := c.qs.foldl (· + ·) 0.0
  let maxs := cr.filter (·.kind == 0)
  let sads := cr.filter (fun e => e.kind == 1 || e.kind == 2)
  let nS := (cr.filter (·.kind == 1)).size
  let nSh := (cr.filter (·.kind == 2)).size
  let mu := (cr.filter (·.kind == 3)).size
  let deg := (cr.filter (·.kind == 4)).size
  let M := maxs.size
  let ph : Int := (M : Int) - nS - nSh + mu + m + 3
  let phOk := ph == 2 && deg == 0
  let cfgs := (List.range c.n).foldl
    (fun s k => s ++ s!" {fmtE c.ps[k]!.x} {fmtE c.ps[k]!.y} 0 {fmtE c.qs[k]!}") "CFG"
  if verbose then IO.println cfgs
  IO.println (s!"== {name}: m={m} Q={fmt Q} M={M} S={nS} Sh={nSh} mu={mu} degen={deg} " ++
    s!"PH(M-S-Sh+mu+m+3=2)={phOk}")
  let mx := maxs.map (·.x)
  let stops := maxs.map (fun e => 0.01 * dmin c e.x)
  -- part 1
  let mut k3 : Array Nat := #[]
  let mut knr : Array Nat := #[]
  let mut kq2 : Array Nat := #[]
  let mut kq3 : Array Nat := #[]
  for j in [0:M] do
    let e := maxs[j]!
    let L := dmin c e.x
    let mut codes : Array Nat := #[]
    if do3d then
      for eps in [1e-3, 1e-5, 1e-7] do
        let (cd, _, mr) := flow c e.x (eps*L) false #[] #[]
        let (cd2, _, _) := flow c e.x (-eps*L) false #[] #[]
        codes := codes.push cd
        if cd2 != cd then IO.println s!"   MIRROR MISMATCH max {j} eps {eps}"
        if verbose then
          IO.println s!"   max X{j} eps={eps}: 3d -> {codeStr c cd} (min |g|/gsc {fmt mr})"
    let k := if codes.size > 0 then codes[0]! else 9999
    let consistent := codes.all (· == k)
    k3 := k3.push k
    let near := Id.run do
      let mut b := 0
      let mut bd := 1e300
      for i in [0:c.n] do
        if c.qs[i]! > 0 then
          let d := (e.x - c.ps[i]!).nrm
          if d < bd then
            bd := d
            b := i
      return b
    knr := knr.push near
    kq2 := kq2.push (argmaxPos c e.x 2)
    kq3 := kq3.push (argmaxPos c e.x 3)
    IO.println (s!"  X{j} at ({fmt e.x.x}, {fmt e.x.y}) W/hsc={fmt (e.w / hsc c e.x)} " ++
      s!"dmin={fmt (dmin c e.x)} nearestSite=p{nearest c e.x}: k3d={codeStr c k} " ++
      s!"consistent={consistent} nearestPos=p{near} q/r2=p{argmaxPos c e.x 2} " ++
      s!"q/r3=p{argmaxPos c e.x 3}")
  -- part 3: saddle separatrices
  let mut edges : Array (Nat × Nat × Nat) := #[]
  for i in [0:sads.size] do
    let s := sads[i]!
    let L := dmin c s.x
    let (a, _, _) := flow c (s.x + P2.sc (1e-6*L) s.e2) 0 true mx stops
    let (b, _, _) := flow c (s.x - P2.sc (1e-6*L) s.e2) 0 true mx stops
    edges := edges.push (a, b, s.kind)
    if verbose then
      IO.println (s!"   saddle {i} ({kn s.kind}) at ({fmt s.x.x}, {fmt s.x.y}) " ++
        s!"rho={fmt (s.l2 / (-s.l1))}: {codeStr c a} -- {codeStr c b}")
  -- graph statistics
  let mut maxmax := 0
  let mut pp := 0
  let mut adj : Array (Array Nat) := Array.replicate M #[]
  let mut adjL : Array (Array Nat) := Array.replicate M #[]
  let mut degs : Array Nat := Array.replicate M 0
  let mut degL : Array Nat := Array.replicate M 0
  for (a, b, kd) in edges do
    let isX := fun (u : Nat) => u >= 1000 && u < 9000
    let isP := fun (u : Nat) => u < c.n
    if isX a && isX b then maxmax := maxmax + 1
    if isP a && isP b then pp := pp + 1
    for (u, v) in [(a, b), (b, a)] do
      if isX u then
        let j := u - 1000
        degs := degs.set! j (degs[j]! + 1)
        if kd == 1 then degL := degL.set! j (degL[j]! + 1)
        if isP v then
          adj := adj.set! j (adj[j]!.push v)
          if kd == 1 then adjL := adjL.set! j (adjL[j]!.push v)
  let stall := (edges.filter (fun (a, b, _) => a >= 9001 || b >= 9001)).size
  let mtc := matching adj c.n
  -- clusters of maxima joined by max-max saddles; cluster adjacency to sites
  let mut comp : Array Nat := Array.range M
  for _ in [0:M+1] do
    for (a, b, _) in edges do
      if a >= 1000 && a < 9000 && b >= 1000 && b < 9000 then
        let ca := comp[a-1000]!
        let cb := comp[b-1000]!
        let mn := min ca cb
        for t in [0:M] do
          if comp[t]! == ca || comp[t]! == cb then comp := comp.set! t mn
  let mut adjC : Array (Array Nat) := Array.replicate M #[]
  for j in [0:M] do
    for t in [0:M] do
      if comp[t]! == comp[j]! then adjC := adjC.set! j (adjC[j]! ++ adj[t]!)
  let mtcC := matching adjC c.n
  let mut clus : String := ""
  for j in [0:M] do
    if comp[j]! == j then
      let sz := (comp.filter (· == j)).size
      let ns := (adjC[j]!.foldl
        (fun (acc : Array Nat) k => if acc.contains k then acc else acc.push k) #[]).size
      clus := clus ++ s!" [{sz}:{ns}]"
  let mtcL := matching adjL c.n
  for j in [0:M] do
    let nb := (adj[j]!.map (fun k => s!"p{k}")).toList
    let nbL := (adjL[j]!.map (fun k => s!"p{k}")).toList
    IO.println (s!"  X{j}: deg={degs[j]!} light={degL[j]!} " ++
      s!"site-neighbours(all saddles)={nb} via light={nbL} " ++
      s!"k3d in neighbours={adj[j]!.contains k3[j]!}")
  let s : Summary :=
    { M := M, ok3d := injective k3, okNear := injective knr, okQ2 := injective kq2,
      okQ3 := injective kq3, okMatch := mtc == M, okMatchL := mtcL == M,
      okMatchC := mtcC == M, maxmax := maxmax, ph := phOk }
  IO.println (s!"  SUMMARY {name} m={m} M={M} PH={phOk} inj3d={s.ok3d} injNear={s.okNear} " ++
    s!"injQ2={s.okQ2} injQ3={s.okQ3} matchAll={mtc}/{M} matchLight={mtcL}/{M} " ++
    s!"matchCluster={mtcC}/{M} clusters(size:sites)={clus} maxmaxEdges={maxmax} " ++
    s!"sitesiteEdges={pp} edges={edges.size} stall={stall}")
  return s
def gauss (g : Rng) : Float × Rng :=
  let (u, g) := g.next
  let (v, g) := g.next
  (Float.sqrt (-2 * Float.log (u + 1e-300)) * Float.cos (6.283185307179586 * v), g)

def randCfg (g : Rng) (m : Nat) : Cfg × Rng := Id.run do
  let mut g := g
  let mut ps : Array P2 := #[⟨-1, 0⟩, ⟨1, 0⟩]
  let (u1, g1) := g.next
  let (u2, g2) := g1.next
  g := g2
  let mut qs : Array Float := #[-(Float.exp (-1 + 2*u1)), -(Float.exp (-1 + 2*u2))]
  let (us, g3) := g.next
  g := g3
  let sc := Float.exp (Float.log 0.3 + us * Float.log 10)
  for _ in [0:m] do
    let (a, g4) := gauss g
    let (b, g5) := gauss g4
    let (u, g6) := g5.next
    g := g6
    ps := ps.push ⟨sc*a, sc*b⟩
    qs := qs.push (Float.exp (-3 + 6*u))
  return ({ ps, qs }, g)

def perturb (c : Cfg) (g : Rng) (d : Float) : Cfg × Rng := Id.run do
  let mut g := g
  let mut ps := c.ps
  let mut qs := c.qs
  for k in [0:c.n] do
    let mut dk := 1e300
    for j in [0:c.n] do
      if j != k then dk := min dk (c.ps[j]! - c.ps[k]!).nrm
    let (a, g1) := gauss g
    let (b, g2) := gauss g1
    let (e, g3) := gauss g2
    g := g3
    ps := ps.set! k ⟨c.ps[k]!.x + d*dk*a, c.ps[k]!.y + d*dk*b⟩
    qs := qs.set! k (c.qs[k]! * Float.exp (d*e))
  return ({ ps, qs }, g)

-- configurations with k prescribed planar maxima: charges from the null space of the
-- equilibrium equations
def solveN (A : Array (Array Float)) (b : Array Float) : Option (Array Float) := Id.run do
  -- Gaussian elimination with partial pivoting, square
  let n := A.size
  let mut M := A
  let mut v := b
  for i in [0:n] do
    let mut p := i
    for r in [i+1:n] do
      if Float.abs M[r]![i]! > Float.abs M[p]![i]! then p := r
    if Float.abs M[p]![i]! < 1e-300 then return none
    let tmp := M[i]!
    M := (M.set! i M[p]!).set! p tmp
    let tv := v[i]!
    v := (v.set! i v[p]!).set! p tv
    for r in [i+1:n] do
      let f := M[r]![i]! / M[i]![i]!
      let mut row := M[r]!
      for c in [i:n] do
        row := row.set! c (row[c]! - f * M[i]![c]!)
      M := M.set! r row
      v := v.set! r (v[r]! - f * v[i]!)
  let mut x := Array.replicate n 0.0
  for ii in [0:n] do
    let i := n - 1 - ii
    let mut s := v[i]!
    for c in [i+1:n] do
      s := s - M[i]![c]! * x[c]!
    x := x.set! i (s / M[i]![i]!)
  return some x

-- project r onto the null space of A (rows x cols): r - A^T (A A^T)^{-1} A r
def projNull (A : Array (Array Float)) (r : Array Float) : Option (Array Float) := do
  let nr := A.size
  let nc := r.size
  let G := (Array.range nr).map fun i => (Array.range nr).map fun j =>
    (Array.range nc).foldl (fun s k => s + A[i]![k]! * A[j]![k]!) 0.0
  let Ar := (Array.range nr).map fun i =>
    (Array.range nc).foldl (fun s k => s + A[i]![k]! * r[k]!) 0.0
  let y ← solveN G Ar
  return (Array.range nc).map fun k =>
    r[k]! - (Array.range nr).foldl (fun s i => s + A[i]![k]! * y[i]!) 0.0

def twoCfg (g : Rng) (m npts : Nat) (sep : Float) : Option Cfg × Rng := Id.run do
  let mut g := g
  let mut ps : Array P2 := #[⟨-1, 0⟩, ⟨1, 0⟩]
  for _ in [0:m] do
    let (a, g1) := gauss g
    let (b, g2) := gauss g1
    g := g2
    ps := ps.push ⟨1.2*a, 1.2*b⟩
  let mut xs : Array P2 := #[]
  for _ in [0:npts] do
    let (a, g1) := gauss g
    let (b, g2) := gauss g1
    g := g2
    if sep > 0 && xs.size > 0 then xs := xs.push (xs[0]! + P2.sc sep ⟨a, b⟩)
    else xs := xs.push ⟨1.2*a, 1.2*b⟩
  let n := m + 2
  let mut A : Array (Array Float) := #[]
  for x in xs do
    let mut rx : Array Float := #[]
    let mut ry : Array Float := #[]
    for k in [0:n] do
      let d := x - ps[k]!
      let r := d.nrm
      rx := rx.push (d.x / (r*r*r))
      ry := ry.push (d.y / (r*r*r))
    A := A.push rx
    A := A.push ry
  let mut r : Array Float := #[]
  for k in [0:n] do
    let (u, g1) := g.next
    g := g1
    r := r.push (if k < 2 then -(0.2 + u) else Float.exp (-3 + 4*u))
  match projNull A r with
  | none => return (none, g)
  | some q =>
    for sgn in [1.0, -1.0] do
      let q := q.map (sgn * ·)
      let ok := (Array.range n).all fun k => if k < 2 then q[k]! < 0 else q[k]! > 0
      if ok then
        let c : Cfg := { ps, qs := q }
        let allMax := xs.all fun x => (classify c x).kind == 0 && relres c x < 1e-9
        if allMax then return (some c, g)
    return (none, g)
def dummyTwo := 0

def tally (ss : Array Summary) : String :=
  let f := fun (p : Summary → Bool) => (ss.filter (fun s => !p s)).size
  s!"configs={ss.size} fail: inj3d={f (·.ok3d)} near={f (·.okNear)} q/r2={f (·.okQ2)} " ++
    s!"q/r3={f (·.okQ3)} matchAll={f (·.okMatch)} matchLight={f (·.okMatchL)} " ++
    s!"matchCluster={f (·.okMatchC)} PHfail={f (·.ph)} " ++
    s!"maxM-m={ss.foldl (fun a s => max a s.M) 0}"


end Max.Hypotheses.PolyMax.Scratch.Maxima.Lobes.PeakGraph

open Max.Hypotheses.PolyMax.Scratch.Maxima.Lobes.PeakGraph in
def main (args : List String) : IO Unit := do
  match args with
  | "file" :: dense :: files =>
    let mut ss : Array Summary := #[]
    for f in files do
      let c ← readCfg f 0
      ss := ss.push (← analyse c f dense.toNat! true true)
    IO.println (tally ss)
  | ["rand", seed, n, m, mmin] =>
    let mut g : Rng := ⟨seed.toNat!.toUInt64 * 2654435761 + 12345⟩
    let mut ss : Array Summary := #[]
    let mut hist : Array Nat := Array.replicate 20 0
    for i in [0:n.toNat!] do
      let (c, g2) := randCfg g m.toNat!
      g := g2
      let cr := critPoints c 1
      let M := (cr.filter (·.kind == 0)).size
      hist := hist.set! (min M 19) (hist[min M 19]! + 1)
      if M >= mmin.toNat! then
        ss := ss.push (← analyse c s!"rand {seed} #{i}" 1 true true)
    IO.println s!"histogram of M: {hist.toList.take 8}"
    IO.println (tally ss)
  | "pert" :: seed :: n :: d :: mmin :: files =>
    let mut g : Rng := ⟨seed.toNat!.toUInt64 * 2654435761 + 777⟩
    let mut ss : Array Summary := #[]
    let dd := (parseFloat d).get!
    for f in files do
      let c0 ← readCfg f 0
      for i in [0:n.toNat!] do
        let (c, g2) := perturb c0 g dd
        g := g2
        let cr := critPoints c 1
        let M := (cr.filter (·.kind == 0)).size
        if M >= mmin.toNat! then
          ss := ss.push (← analyse c s!"pert {f} {d} #{i}" 1 true true)
    IO.println (tally ss)
  | ["two", seed, n, m, k, sp] =>
    let mut g : Rng := ⟨seed.toNat!.toUInt64 * 2654435761 + 999⟩
    let mut ss : Array Summary := #[]
    let mut tries := 0
    for _ in [0:n.toNat!] do
      tries := tries + 1
      let (oc, g2) := twoCfg g m.toNat! k.toNat! (parseFloat sp).get!
      g := g2
      match oc with
      | none => pure ()
      | some c => ss := ss.push (← analyse c s!"two {seed} try {tries}" 1 true true)
    IO.println (tally ss)
  | _ => IO.println "usage"
