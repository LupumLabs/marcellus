/-! # A blind census of the equilibria of point charges in space (Lean `Float`, evidence only)

`census FILE [CFG-LINE-INDEX] [STARTS] [SEED]` finds the equilibria of
V = Σ q_k / |x - p_k| in R³ by damped Newton from many starts and counts the crests: the
equilibria with W = Σ q_k / r_k³ < 0 and exactly two negative Hessian eigenvalues. FILE has
lines `CFG x y z q x y z q ... # comment` or rows `x y z q` (comments after `#`).

Starts: a third in a box twice the diameter around the centre, the rest on log-radius shells
around the sites (10⁻⁹ to twice the nearest-neighbour distance); damped Newton with step at most
0.3 of the distance to the nearest site, at most 300 iterations, accepted at relative residual
below 10⁻¹¹; points closer than 10⁻⁶ of that distance are merged; three rounds of reseeding with
200 starts around each point found. Eigenvalues by Jacobi. The `SUMMARY` lines give the counts
by Morse index, the crests, the light points of index 1 and heavy points of index 2, the degree
check, c - h, the smallest eigenvalue ratio, the smallest |W|/Σ|w| over crests, the largest
residual and the fewest hits of a point.

Written in the fifteenth session for the crest census (see `README.md` in this directory). Compile
from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/census.c Max/Hypotheses/PolyMax/Scratch/Census/Census.lean` and
`leanc -O2 $TMPDIR/census.c -o $TMPDIR/census` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Census.Census


abbrev V3 := Float × Float × Float

def sub (a b : V3) : V3 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
def add (a b : V3) : V3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def smul (t : Float) (a : V3) : V3 := (t * a.1, t * a.2.1, t * a.2.2)
def dot (a b : V3) : Float := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
def nrm (a : V3) : Float := Float.sqrt (dot a a)
def comp (a : V3) (i : Nat) : Float := if i == 0 then a.1 else if i == 1 then a.2.1 else a.2.2

structure Cfg where
  ps : Array V3
  qs : Array Float

-- decimal parser: [sign] digits [. digits] [e [sign] digits]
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
  let mut ps : Array V3 := #[]
  let mut qs : Array Float := #[]
  for k in [0:n] do
    ps := ps.push (a[4*k]!, a[4*k+1]!, a[4*k+2]!)
    qs := qs.push a[4*k+3]!
  return { ps, qs }

def grad (c : Cfg) (x : V3) : V3 := Id.run do
  let mut g : V3 := (0, 0, 0)
  for k in [0:c.ps.size] do
    let d := sub x c.ps[k]!
    let r := nrm d
    g := sub g (smul (c.qs[k]! / (r*r*r)) d)
  return g

def hess (c : Cfg) (x : V3) : Array (Array Float) := Id.run do
  let mut h := #[#[0.0,0.0,0.0], #[0.0,0.0,0.0], #[0.0,0.0,0.0]]
  for k in [0:c.ps.size] do
    let d := sub x c.ps[k]!
    let r := nrm d
    let r3 := r*r*r
    let r5 := r3*r*r
    for i in [0:3] do
      for j in [0:3] do
        let dij := if i == j then 1.0 else 0.0
        let t := c.qs[k]! * (3.0 * comp d i * comp d j / r5 - dij / r3)
        h := h.set! i (h[i]!.set! j (h[i]![j]! + t))
  return h

def wsum (c : Cfg) (x : V3) (absq : Bool) : Float := Id.run do
  let mut w := 0.0
  for k in [0:c.ps.size] do
    let r := nrm (sub x c.ps[k]!)
    let q := if absq then Float.abs c.qs[k]! else c.qs[k]!
    w := w + q / (r*r*r)
  return w

def gscale (c : Cfg) (x : V3) : Float := Id.run do
  let mut s := 0.0
  for k in [0:c.ps.size] do
    let r := nrm (sub x c.ps[k]!)
    s := s + Float.abs c.qs[k]! / (r*r)
  return s

def dmin (c : Cfg) (x : V3) : Float :=
  c.ps.foldl (fun m p => min m (nrm (sub x p))) 1e300

def det3 (a : Array (Array Float)) : Float :=
  a[0]![0]! * (a[1]![1]! * a[2]![2]! - a[1]![2]! * a[2]![1]!)
  - a[0]![1]! * (a[1]![0]! * a[2]![2]! - a[1]![2]! * a[2]![0]!)
  + a[0]![2]! * (a[1]![0]! * a[2]![1]! - a[1]![1]! * a[2]![0]!)

def solve3 (a : Array (Array Float)) (b : V3) : V3 :=
  let D := det3 a
  let col (cI : Nat) := det3 (a.mapIdx (fun i row => row.set! cI (comp b i))) / D
  (col 0, col 1, col 2)

def finite (x : V3) : Bool :=
  !(x.1.isNaN || x.2.1.isNaN || x.2.2.isNaN || x.1.isInf || x.2.1.isInf || x.2.2.isInf)

def relres (c : Cfg) (x : V3) : Float := nrm (grad c x) / gscale c x

-- damped Newton on grad V = 0; step limited to 0.3 * distance to the nearest site
def newton (c : Cfg) (x0 : V3) (R : Float) : Option V3 := Id.run do
  let mut x := x0
  let mut polish := 0
  for _ in [0:300] do
    let g := grad c x
    let h := hess c x
    let s := solve3 h g
    if !finite s then return none
    let sl := nrm s
    let lim := 0.3 * dmin c x
    let t := if sl > lim then lim / sl else 1.0
    x := sub x (smul t s)
    if !finite x || nrm x > R then return none
    if relres c x < 1e-13 then
      polish := polish + 1
      if polish ≥ 2 then break
  if relres c x < 1e-11 && dmin c x > 1e-14 then return some x else return none

def jacobi (a0 : Array (Array Float)) : Array Float := Id.run do
  let mut a := a0
  for _ in [0:60] do
    for (p, q) in [(0,1), (0,2), (1,2)] do
      let apq := a[p]![q]!
      if Float.abs apq > 1e-300 then
        let app := a[p]![p]!
        let aqq := a[q]![q]!
        let theta := (aqq - app) / (2.0 * apq)
        let t := (if theta >= 0.0 then 1.0 else -1.0) /
          (Float.abs theta + Float.sqrt (theta*theta + 1.0))
        let cc := 1.0 / Float.sqrt (t*t + 1.0)
        let s := t * cc
        let mut b := a
        for k in [0:3] do
          let akp := a[k]![p]!
          let akq := a[k]![q]!
          b := b.set! k ((b[k]!.set! p (cc*akp - s*akq)).set! q (s*akp + cc*akq))
        let mut d := b
        for k in [0:3] do
          let bpk := b[p]![k]!
          let bqk := b[q]![k]!
          d := d.set! p (d[p]!.set! k (cc*bpk - s*bqk))
          d := d.set! q (d[q]!.set! k (s*bpk + cc*bqk))
        a := d
  return #[a[0]![0]!, a[1]![1]!, a[2]![2]!]

-- 64-bit LCG
structure Rng where
  s : UInt64
  deriving Inhabited

def Rng.next (g : Rng) : Float × Rng :=
  let s := g.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 11).toFloat / 9007199254740992.0, ⟨s⟩)

def Rng.dir (g : Rng) : V3 × Rng := Id.run do
  let mut g := g
  for _ in [0:100] do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    let (c, g3) := g2.next
    g := g3
    let v : V3 := (2*a - 1, 2*b - 1, 2*c - 1)
    let n := nrm v
    if n > 1e-3 && n <= 1.0 then return (smul (1.0 / n) v, g)
  return ((1, 0, 0), g)

structure Pt where
  x : V3
  hits : Nat
  deriving Inhabited

def insert (c : Cfg) (es : Array Pt) (x : V3) : Array Pt × Bool := Id.run do
  let dx := dmin c x
  for i in [0:es.size] do
    let e := es[i]!
    if nrm (sub e.x x) < 1e-6 * min dx (dmin c e.x) then
      return (es.set! i { e with hits := e.hits + 1 }, false)
  return (es.push { x, hits := 1 }, true)

def log10 (x : Float) : Float := Float.log x / Float.log 10.0


end Max.Hypotheses.PolyMax.Scratch.Census.Census

open Max.Hypotheses.PolyMax.Scratch.Census.Census in
def main (args : List String) : IO Unit := do
  let path := args[0]!
  let idx := (args[1]? >>= String.toNat?).getD 0
  let nStarts := (args[2]? >>= String.toNat?).getD 20000
  let seed := (args[3]? >>= String.toNat?).getD 1
  let c ← readCfg path idx
  let n := c.ps.size
  let Q := c.qs.foldl (· + ·) 0.0
  let nNeg := (c.qs.filter (· < 0.0)).size
  let nPos := (c.qs.filter (· > 0.0)).size
  -- scale
  let mut diam := 0.0
  for i in [0:n] do
    for j in [0:n] do
      diam := max diam (nrm (sub c.ps[i]! c.ps[j]!))
  let ctr := smul (1.0 / n.toFloat) (c.ps.foldl add (0, 0, 0))
  let R := 1e3 * diam
  -- nearest-neighbour distance of each site
  let near : Array Float := c.ps.mapIdx fun i p => Id.run do
    let mut m := 1e300
    for j in [0:n] do
      if j != i then m := min m (nrm (sub p c.ps[j]!))
    return m
  IO.println (s!"file {path} line {idx}: n = {n}, negative {nNeg}, positive {nPos}, " ++
    s!"Q = {Q}, diam = {diam}")
  for k in [0:n] do
    IO.println s!"  site {k}: p = {c.ps[k]!} q = {c.qs[k]!} nearest = {near[k]!}"
  let mut g : Rng := ⟨UInt64.ofNat (seed * 7919 + 17)⟩
  let mut es : Array Pt := #[]
  let mut lastNew := 0
  let mut conv := 0
  -- phase 1: box starts and log-radius shells around every site
  for t in [0:nStarts] do
    let mut x0 : V3 := (0, 0, 0)
    if t % 3 == 0 then
      let (a, g1) := g.next
      let (d, g2) := g1.dir
      g := g2
      x0 := add ctr (smul (2.0 * diam * a) d)
    else
      let (a, g1) := g.next
      let (b, g2) := g1.next
      let (d, g3) := g2.dir
      g := g3
      let k := (a * n.toFloat).toUInt64.toNat % n
      -- radius from 1e-9 to 2 times the nearest-neighbour distance, log-uniform
      let r := near[k]! * Float.exp (Float.log 10.0 * (-9.0 + 9.3 * b))
      x0 := add c.ps[k]! (smul r d)
    match newton c x0 R with
    | some x =>
      conv := conv + 1
      let (es', isNew) := insert c es x
      es := es'
      if isNew then lastNew := t
    | none => pure ()
  -- phase 2: reseed around each equilibrium found, three rounds
  let mut reNew := 0
  for _ in [0:3] do
    let cur := es
    for e in cur do
      let de := dmin c e.x
      for _ in [0:200] do
        let (b, g1) := g.next
        let (d, g2) := g1.dir
        g := g2
        let r := de * Float.exp (Float.log 10.0 * (-4.0 + 4.0 * b))
        match newton c (add e.x (smul r d)) R with
        | some x =>
          let (es', isNew) := insert c es x
          es := es'
          if isNew then reNew := reNew + 1
        | none => pure ()
  -- classify
  let mut n0 := 0
  let mut n1 := 0
  let mut n2 := 0
  let mut n3 := 0
  let mut crests := 0
  let mut light1 := 0
  let mut heavy2 := 0
  let mut minRatio := 1e300
  let mut minCrestW := 1e300
  let mut maxRes := 0.0
  let mut minHits := 1000000000
  let sorted := es.qsort (fun a b => a.x.1 < b.x.1 || (a.x.1 == b.x.1 && a.x.2.1 < b.x.2.1))
  for e in sorted do
    let ev := jacobi (hess c e.x)
    let neg := ev.foldl (fun m v => if v < 0.0 then m + 1 else m) 0
    let emax := ev.foldl (fun m v => max m (Float.abs v)) 0.0
    let emin := ev.foldl (fun m v => min m (Float.abs v)) 1e300
    let w := wsum c e.x false / wsum c e.x true
    minRatio := min minRatio (emin / emax)
    maxRes := max maxRes (relres c e.x)
    minHits := min minHits e.hits
    if neg == 0 then n0 := n0 + 1
    if neg == 1 then n1 := n1 + 1
    if neg == 2 then n2 := n2 + 1
    if neg == 3 then n3 := n3 + 1
    let cls :=
      if w < 0.0 then (if neg == 2 then "CREST" else if neg == 1 then "light-1" else "light-?")
      else if w > 0.0 then
        (if neg == 2 then "heavy-2" else if neg == 1 then "heavy-1" else "heavy-?")
      else "W=0"
    if w < 0.0 && neg == 2 then
      crests := crests + 1
      minCrestW := min minCrestW (Float.abs w)
    if w < 0.0 && neg == 1 then light1 := light1 + 1
    if w > 0.0 && neg == 2 then heavy2 := heavy2 + 1
    IO.println (s!"  {cls} neg={neg} W/sum|w|={w} hits={e.hits} dmin={dmin c e.x} " ++
      s!"ratio={emin/emax} x={e.x}")
  let sgnQ : Int := if Q > 0.0 then 1 else if Q < 0.0 then -1 else 0
  let degL : Int := (n1 : Int) - n2
  let degR : Int := sgnQ - ((nPos : Int) - nNeg)
  IO.println (s!"SUMMARY starts={nStarts} seed={seed} converged={conv} " ++
    s!"lastNewAtStart={lastNew} newInReseed={reNew}")
  IO.println (s!"SUMMARY N={sorted.size} n0={n0} n1={n1} n2={n2} n3={n3} crests={crests} " ++
    s!"light1={light1} heavy2={heavy2}")
  IO.println (s!"SUMMARY degree n1-n2={degL} vs sgnQ-(pos-neg)={degR} ok={degL == degR}; " ++
    s!"c-h={(crests : Int) - light1}")
  IO.println (s!"SUMMARY minRatio={minRatio} min|W|/sum|w| over crests={minCrestW} " ++
    s!"maxRelres={maxRes} minHits={minHits}")
