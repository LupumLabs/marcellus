/-! # The checker's spot check of (GK) (Lean `Float`, evidence only)

`gk NCONF SEED`: NCONF random one-sided configurations (m = 2 ... 7, positives at depth 1e-2 ...
3 below ab, charges 0.1 ... 10), K sampled on a grid in H+ (heights 1e-3 ... 4), every pair of
points of K tested for (GK) by the raw difference relative to P + alpha u_a + beta u_b
(threshold 1e-12); prints the failures, the worst value and the totals.

Claim backed: the checker's F-3 (on the hunter's F-4): `gk 60 5`, `gk 200 6`, `gk 200 7`: 399
configurations with K, 725 652 pairs, 0 failures (generic regime only).

Built by the checker from `VLib.lean` and `GKMain.lean` (the file `GKX.lean`, binary `gk`).

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/k.c Max/Hypotheses/PolyMax/Scratch/Maxima/Hunt/CheckGK.lean` and
`leanc -O2 $TMPDIR/k.c -o $TMPDIR/gk` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.CheckGK

-- Independent verifier library (max.mK7iMSxv).  Planar f = sum c_j / r_j, sites in the plane.
structure Site where
  x : Float
  y : Float
  c : Float
deriving Inhabited

structure Jet where
  f : Float
  gx : Float
  gy : Float
  hxx : Float
  hxy : Float
  hyy : Float
  sg : Float
  s3 : Float
deriving Inhabited

def jet (ss : Array Site) (px py : Float) : Jet := Id.run do
  let three : Float := 3.0
  let mut f := 0.0; let mut gx := 0.0; let mut gy := 0.0
  let mut hxx := 0.0; let mut hxy := 0.0; let mut hyy := 0.0
  let mut sg := 0.0; let mut s3 := 0.0
  for s in ss do
    let dx := px - s.x; let dy := py - s.y
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let ir := 1.0/r
    let ir3 := ir*ir*ir
    let ir5 := ir3*ir*ir
    f := f + s.c*ir
    gx := gx - s.c*dx*ir3
    gy := gy - s.c*dy*ir3
    hxx := hxx + s.c*(three*dx*dx - r2)*ir5
    hyy := hyy + s.c*(three*dy*dy - r2)*ir5
    hxy := hxy + s.c*three*dx*dy*ir5
    sg := sg + s.c.abs*ir*ir
    s3 := s3 + s.c.abs*ir3
  return {f, gx, gy, hxx, hxy, hyy, sg, s3}

def eigs (a b d : Float) : Float × Float :=
  let m := (a + d)/2.0
  let r := Float.sqrt (((a - d)/2.0)^2 + b*b)
  (m - r, m + r)

-- ------------------------------------------------------------- formatting and parsing
def natStr (n : Nat) : String := toString n

def fx (v : Float) : String := Id.run do
  if v.isNaN then return "nan"
  if v.isInf then return (if v > 0.0 then "inf" else "-inf")
  if v == 0.0 then return "0"
  let a := v.abs
  let mut e := (Float.log10 a).floor
  let mut mant := a / Float.pow 10.0 e
  if mant >= 10.0 then mant := mant/10.0; e := e + 1.0
  if mant < 1.0 then mant := mant*10.0; e := e - 1.0
  let mut dg := (mant * 1.0e11).round.toUInt64.toNat
  if dg >= 1000000000000 then dg := dg/10; e := e + 1.0
  let ds := (toString dg).toList
  let body := String.ofList (ds.take 1) ++ "." ++ String.ofList (ds.drop 1)
  let ei : Int := if e >= 0.0 then (e.toUInt64.toNat : Int)
      else -(((-e).toUInt64.toNat : Nat) : Int)
  return (if v < 0.0 then "-" else "") ++ body ++ "e" ++ toString ei

def parseF (s : String) : Float := Id.run do
  let mut neg := false; let mut m : Nat := 0; let mut dec : Nat := 0; let mut seenDot := false
  let mut inExp := false; let mut eneg := false; let mut e : Nat := 0
  for ch in s.toList do
    if inExp then
      if ch == '-' then eneg := true
      else if ch.isDigit then e := e*10 + (ch.toNat - '0'.toNat)
    else if ch == '-' then neg := true
    else if ch == '.' then seenDot := true
    else if ch == 'e' || ch == 'E' then inExp := true
    else if ch.isDigit then
      m := m*10 + (ch.toNat - '0'.toNat)
      if seenDot then dec := dec + 1
  let ex : Int := (if eneg then -(e : Int) else (e : Int)) - (dec : Int)
  let v := if ex >= 0 then Float.ofScientific m false ex.toNat
      else Float.ofScientific m true (-ex).toNat
  return if neg then -v else v

def tokens (s : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur : List Char := []
  for ch in s.toList do
    if ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r' || ch == ','
        || ch == '(' || ch == ')' then
      if !cur.isEmpty then
        out := out.push (String.ofList cur.reverse)
        cur := []
    else cur := ch :: cur
  if !cur.isEmpty then out := out.push (String.ofList cur.reverse)
  return out

-- ------------------------------------------------------------- random numbers (xorshift64*)
def nextR (r : IO.Ref UInt64) : IO Float := do
  let mut x ← r.get
  x := x ^^^ (x >>> 12); x := x ^^^ (x <<< 25); x := x ^^^ (x >>> 27)
  r.set x
  let y := x * 2685821657736338717
  return (y >>> 11).toFloat / 9007199254740992.0

def cPi : Float := 3.14159265358979323846

-- -------------------------------------- charge map (a = (-1,0) carries -al, b = (1,0) carries -be)
def cmap (ps : Array Site) (x y : Float) : Float × Float := Id.run do
  let mut gpx := 0.0; let mut gpy := 0.0
  for p in ps do
    let dx := x - p.x; let dy := y - p.y
    let r2 := dx*dx + dy*dy; let r := Float.sqrt r2
    gpx := gpx + p.c*dx/(r2*r); gpy := gpy + p.c*dy/(r2*r)
  let ra2 := (x+1.0)^2 + y*y; let ra3 := ra2*Float.sqrt ra2
  let rb2 := (x-1.0)^2 + y*y; let rb3 := rb2*Float.sqrt rb2
  let al := (gpx*y - (x-1.0)*gpy)*ra3/(2.0*y)
  let be := ((x+1.0)*gpy - y*gpx)*rb3/(2.0*y)
  return (al, be)

def withNeg (ps : Array Site) (al be : Float) : Array Site :=
  #[{x := -1.0, y := 0.0, c := -al}, {x := 1.0, y := 0.0, c := -be}] ++ ps

-- margin: -lambda_max / sum|c|/r^3 of Hess f_{F(x)} at x (positive inside K)
def margin (ps : Array Site) (x y : Float) : Float := Id.run do
  let (al, be) := cmap ps x y
  let j := jet (withNeg ps al be) x y
  let (_, lmax) := eigs j.hxx j.hxy j.hyy
  return -lmax / j.s3
-- independent (GK) spot check on random one-sided configurations (positives in H-, K sampled in H+)
def potP (ps : Array Site) (x y : Float) : Float := ps.foldl (fun a p => a + p.c/Float.sqrt
    ((x-p.x)^2 + (y-p.y)^2)) 0.0

def run (args : List String) : IO Unit := do
  let a := args.toArray
  let nconf := (parseF a[0]!).toUInt64.toNat
  let seed := (parseF a[1]!).toUInt64.toNat
  let r ← IO.mkRef (UInt64.ofNat (seed*2654435761 + 7))
  let mut totPairs := 0; let mut totK := 0; let mut fails := 0; let mut worst := -1e300;
  let mut withK := 0
  for ci in [0:nconf] do
    let m := 2 + ((← nextR r) * 6.0).toUInt64.toNat
    let mut ps : Array Site := #[]
    for _ in [0:m] do
      let x := -3.0 + 6.0*(← nextR r)
      let y := -(Float.pow 10.0 (-2.0 + 2.5*(← nextR r)))
      let q := Float.pow 10.0 (-1.0 + 2.0*(← nextR r))
      ps := ps.push {x, y, c := q}
    -- K points on a grid in H+ (log-spaced heights)
    let mut K : Array (Float × Float × Float × Float × Float × Float) := #[]  -- x y al be P ua ub
    for i in [0:160] do
      for k in [0:80] do
        let x := -4.0 + 8.0*(i.toFloat + 0.5)/160.0
        let y := Float.pow 10.0 (-3.0 + 3.6*(k.toFloat + 0.5)/80.0)
        if margin ps x y > 0.0 then
          let (al, be) := cmap ps x y
          K := K.push (x, y, al, be, potP ps x y, 1.0/Float.sqrt ((x+1.0)^2 + y*y))
    if K.size < 2 then continue
    withK := withK + 1
    -- subsample to at most 600 points
    let step := max 1 (K.size / 600)
    let Ks := (List.range (K.size / step)).toArray.map fun (i : Nat) => K[i*step]!
    totK := totK + Ks.size
    for p1 in Ks do
      let (x1, y1, al1, be1, P1, ua1) := p1
      let ub1 := 1.0/Float.sqrt ((x1-1.0)^2 + y1*y1)
      let f11 := P1 - al1*ua1 - be1*ub1
      let sc := P1 + al1*ua1 + be1*ub1
      for p2 in Ks do
        let (x2, y2, _, _, P2, ua2) := p2
        if x1 == x2 && y1 == y2 then continue
        let ub2 := 1.0/Float.sqrt ((x2-1.0)^2 + y2*y2)
        let d := (P2 - al1*ua2 - be1*ub2 - f11)/sc
        totPairs := totPairs + 1
        if d > worst then worst := d
        if d > 1e-12 then
          fails := fails + 1
          if fails <= 5 then
            IO.println s!"GK FAIL conf {ci} d {fx d} x1 {fx x1} {fx y1} x2 {fx x2} {fx y2}"
    if ci % 10 == 0 then
      IO.println s!"conf {ci}: m {m} K {K.size} worst so far {fx worst}"
      (← IO.getStdout).flush
  IO.println (s!"DONE configs {nconf} with K {withK} "
      ++ s!"K points {totK} pairs {totPairs} worst "
      ++ s!"relative diff {fx worst} fails(>1e-12) {fails}")

end Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.CheckGK

open Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.CheckGK in
/-- Entry point: `CheckGK.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
