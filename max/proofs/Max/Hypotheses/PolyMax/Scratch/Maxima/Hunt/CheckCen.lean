/-! # The checker's census and ridge scan (Lean `Float`, evidence only)

Independent code of the checker (`max.mK7iMSxv`). Configuration files hold one `CFG` line
(`x y z q` per site, the negative sites first); words before `CFG` are skipped.
- `cen cen FILE SEED1 SEED2`: a multistart census (about 19 000 starts: grid, rings at the sites,
  far rings, near-axis lines, random) with polished Newton (8 iterates below 1e-13), for two
  seeds, with the planar Poincaré-Hopf check S = M + mu + m + 1 and the close pairs.
- `cen ridge FILE X Y T N`: at the point (X, Y), the Lyapunov-Schmidt scan of the reduced
  gradient g.e2 along the soft eigenvector, t in [-T, T] with N steps, and its sign changes.

Claims backed: the checker's F-2 (`cen cen records/ctl.txt 7 99`: the (S2) control has max+ 2,
6 saddles, PH true; `cen cen records/bednm.txt 5 77`: the bed near miss is degenerate) and R-1
(`cen cen records/t1cand1.txt 3 41`, also `t1cand2.txt`, `conf22.txt`; `cen ridge
records/t1cand1.txt -6.89496138931e-2 7.11972930440e-1 3e-6 4000`, `cen ridge records/t1cand2.txt
1.12825265399 1.59375672398 2e-5 8000`, `cen ridge records/conf22.txt 1.33091828261
1.56612977249 4e-6 8000`).

Built by the checker from `VLib.lean` and `CenMain.lean` (the file `CenX.lean`, binary `cen`).

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/c.c Max/Hypotheses/PolyMax/Scratch/Maxima/Hunt/CheckCen.lean` and
`leanc -O2 $TMPDIR/c.c -o $TMPDIR/cen` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.CheckCen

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
def readCfg (path : String) : IO (Array Site) := do
  let txt ← IO.FS.readFile path
  let tk := tokens txt
  let mut i := 0
  while i < tk.size && tk[i]! != "CFG" do i := i + 1
  let vals := if i < tk.size then tk.extract (i+1) tk.size else tk
  let mut ss : Array Site := #[]
  let mut k := 0
  while k + 3 < vals.size do
    if vals[k]! == "CFG" then break
    ss := ss.push {x := parseF vals[k]!, y := parseF vals[k+1]!, c := parseF vals[k+3]!}
    k := k + 4
  return ss

structure Crit where
  x : Float
  y : Float
  l1 : Float
  l2 : Float
  f : Float
  g : Float
deriving Inhabited

def nearest (ss : Array Site) (x y : Float) : Float :=
  ss.foldl (fun a s => min a (Float.sqrt ((x-s.x)^2 + (y-s.y)^2))) 1e300

def newton (ss : Array Site) (x0 y0 cx cy L0 : Float) : Option Crit := Id.run do
  let mut x := x0; let mut y := y0
  let mut good := 0
  for _ in [0:150] do
    let j := jet ss x y
    let gr := Float.sqrt (j.gx*j.gx + j.gy*j.gy) / j.sg
    if gr < 1e-13 then good := good + 1 else good := 0
    if good >= 8 then break
    let det := j.hxx*j.hyy - j.hxy*j.hxy
    let mut dx := 0.0; let mut dy := 0.0
    if det.abs > 1e-300 then
      dx := -( j.hyy*j.gx - j.hxy*j.gy)/det
      dy := -(-j.hxy*j.gx + j.hxx*j.gy)/det
    let st := Float.sqrt (dx*dx + dy*dy)
    let cap := min (0.5*nearest ss x y) (0.5*(Float.sqrt ((x-cx)^2 + (y-cy)^2) + L0))
    if st > cap then dx := dx*cap/st; dy := dy*cap/st
    if !(dx.isFinite && dy.isFinite) then return none
    x := x + dx; y := y + dy
    if Float.sqrt ((x-cx)^2 + (y-cy)^2) > 1e7*L0 then return none
  let j := jet ss x y
  let gr := Float.sqrt (j.gx*j.gx + j.gy*j.gy) / j.sg
  if gr > 1e-11 then return none
  let (l1, l2) := eigs j.hxx j.hxy j.hyy
  return some {x, y, l1 := l1/j.s3, l2 := l2/j.s3, f := j.f, g := gr}

def census (ss : Array Site) (seed : Nat) (verbose : Bool) : IO (Array Crit) := do
  let r ← IO.mkRef (UInt64.ofNat (seed*1000003 + 12345))
  let n := ss.size
  let cx := (ss.foldl (fun a s => a + s.x) 0.0)/n.toFloat
  let cy := (ss.foldl (fun a s => a + s.y) 0.0)/n.toFloat
  let L0 := 1.0 + ss.foldl (fun a s => max a (Float.sqrt ((s.x-cx)^2 + (s.y-cy)^2))) 0.0
  let mut starts : Array (Float × Float) := #[]
  let jx ← nextR r; let jy ← nextR r
  let G := 90
  for i in [0:G] do
    for k in [0:G] do
      starts := starts.push (cx - 2.0*L0 + 4.0*L0*(i.toFloat + jx)/G.toFloat,
          cy - 2.0*L0 + 4.0*L0*(k.toFloat + jy)/G.toFloat)
  let rot ← nextR r
  for s in ss do
    let dn := ss.foldl (fun a t => if t.x == s.x
        && t.y == s.y then a else min a (Float.sqrt ((t.x-s.x)^2 + (t.y-s.y)^2))) 1e300
    for kr in [0:14] do
      let rr := dn * Float.pow 10.0 (-4.0 + 4.0*kr.toFloat/13.0) * 0.7
      for ka in [0:16] do
        let th := 2.0*cPi*(ka.toFloat + rot)/16.0
        starts := starts.push (s.x + rr*Float.cos th, s.y + rr*Float.sin th)
  for kr in [0:24] do
    let rr := L0 * Float.pow 10.0 (kr.toFloat/4.0)
    for ka in [0:24] do
      let th := 2.0*cPi*(ka.toFloat + rot)/24.0
      starts := starts.push (cx + rr*Float.cos th, cy + rr*Float.sin th)
  for i in [0:300] do
    let x := cx - 2.0*L0 + 4.0*L0*(i.toFloat + jx)/300.0
    for e in [1:8] do
      let hh := L0 * Float.pow 10.0 (-(e.toFloat))
      starts := starts.push (x, hh); starts := starts.push (x, -hh)
  for _ in [0:4000] do
    let u ← nextR r; let v ← nextR r; let w ← nextR r
    let rr := L0 * Float.pow 10.0 (4.0*u - 2.0)
    let th := 2.0*cPi*v
    let base := if w < 0.5 then (cx, cy)
        else (let s := ss[((w-0.5)*2.0*n.toFloat).toUInt64.toNat % n]!; (s.x, s.y))
    starts := starts.push (base.1 + rr*Float.cos th, base.2 + rr*Float.sin th)
  let mut crits : Array Crit := #[]
  for (x0, y0) in starts do
    match newton ss x0 y0 cx cy L0 with
    | none => pure ()
    | some c =>
      let tol := 1e-8 * nearest ss c.x c.y
      if !(crits.any fun d => Float.sqrt ((d.x-c.x)^2 + (d.y-c.y)^2) < tol) then
        crits := crits.push c
  if verbose then IO.println s!"  starts {starts.size}"
  return crits

def summary (ss : Array Site) (crits : Array Crit) : IO Unit := do
  let m := (ss.filter fun s => s.c > 0.0).size
  let q := ss.foldl (fun a s => a + s.c) 0.0
  let mut mp := 0; let mut mm := 0; let mut ml := 0; let mut mn := 0; let mut sd := 0;
  let mut dg := 0
  for c in crits do
    if c.l2 < 0.0 then
      if c.y > 1e-12 then mp := mp + 1 else if c.y < -1e-12 then mm := mm + 1 else ml := ml + 1
    else if c.l1 > 0.0 then mn := mn + 1
    else if c.l1 < 0.0 && c.l2 > 0.0 then sd := sd + 1
    else dg := dg + 1
  let M := mp + mm + ml
  IO.println (s!"  max+ {mp} max- {mm} maxLine {ml} min "
      ++ s!"{mn} saddles {sd} degenerate {dg} m "
      ++ s!"{m} Q {fx q} PH(S = M+mu+m+1) {sd == M + mn + m + 1}")
  for c in crits do
    if c.l2 < 0.0 then
      IO.println (s!"    max at {fx c.x} {fx c.y} l1/s3 {fx c.l1} "
          ++ s!"l2/s3 {fx c.l2} f {fx c.f} |g|/sg {fx c.g}")
  -- close pairs
  for i in [0:crits.size] do
    for k in [i+1:crits.size] do
      let a := crits[i]!; let b := crits[k]!
      let d := Float.sqrt ((a.x-b.x)^2 + (a.y-b.y)^2)
      if d < 1e-4 * nearest ss a.x a.y then
        IO.println (s!"    CLOSE PAIR d {fx d}: ({fx a.x}, "
            ++ s!"{fx a.y}; l {fx a.l1} {fx a.l2}) ({fx b.x}, "
            ++ s!"{fx b.y}; l {fx b.l1} {fx b.l2})")

-- reduced 1-D scan along the soft eigenvector through (x*, y*)
def ridge (ss : Array Site) (xs ys Lr : Float) (N : Nat) : IO Unit := do
  let j0 := jet ss xs ys
  let (l1, l2) := eigs j0.hxx j0.hxy j0.hyy
  -- soft eigenvector: eigenvalue of smaller modulus
  let lsoft := if l1.abs < l2.abs then l1 else l2
  let lstiff := if l1.abs < l2.abs then l2 else l1
  let (vx, vy) := if j0.hxy.abs > 1e-300 then (j0.hxy, lsoft - j0.hxx)
      else (if (j0.hxx - lsoft).abs < (j0.hyy - lsoft).abs then (1.0, 0.0) else (0.0, 1.0))
  let nv := Float.sqrt (vx*vx + vy*vy)
  let e2 := (vx/nv, vy/nv); let e1 := (-e2.2, e2.1)
  IO.println (s!"  at {fx xs} {fx ys}: lsoft/s3 {fx (lsoft/j0.s3)} "
      ++ s!"lstiff/s3 {fx (lstiff/j0.s3)} soft dir " ++ s!"{fx e2.1} {fx e2.2} noise est |g| ~ "
      ++ s!"{fx (1e-16*j0.sg*Float.sqrt ss.size.toFloat)}")
  let mut prev := 0.0; let mut prevT := 0.0
  let mut out : Array String := #[]
  for i in [0:N+1] do
    let t := -Lr + 2.0*Lr*i.toFloat/N.toFloat
    let mut s := 0.0
    for _ in [0:30] do
      let x := xs + t*e2.1 + s*e1.1; let y := ys + t*e2.2 + s*e1.2
      let j := jet ss x y
      let g1 := j.gx*e1.1 + j.gy*e1.2
      let h11 := e1.1*e1.1*j.hxx + 2.0*e1.1*e1.2*j.hxy + e1.2*e1.2*j.hyy
      s := s - g1/h11
    let x := xs + t*e2.1 + s*e1.1; let y := ys + t*e2.2 + s*e1.2
    let j := jet ss x y
    let g2 := j.gx*e2.1 + j.gy*e2.2
    let (a1, a2) := eigs j.hxx j.hxy j.hyy
    if i > 0 && prev*g2 < 0.0 then
      out := out.push (s!"    SIGN CHANGE of g.e2 between t = "
          ++ s!"{fx prevT} and {fx t}: {fx prev} -> "
          ++ s!"{fx g2} (decreasing => max along ridge) "
          ++ s!"eig/s3 {fx (a1/j.s3)} {fx (a2/j.s3)} at {fx x} {fx y}")
    if i % (N/20) == 0 then
      IO.println (s!"    t {fx t} s {fx s} g.e2 {fx g2} g2/sg "
          ++ s!"{fx (g2/j.sg)} eig/s3 {fx (a1/j.s3)} " ++ s!"{fx (a2/j.s3)} f-f0 {fx (j.f - j0.f)}")
    prev := g2; prevT := t
  for o in out do IO.println o
  IO.println s!"  sign changes {out.size}"

def run (args : List String) : IO Unit := do
  let a := args.toArray
  match a[0]! with
  | "cen" =>
    let ss ← readCfg a[1]!
    IO.println s!"{a[1]!}: {ss.size} sites"
    for sd in [(parseF a[2]!).toUInt64.toNat, (parseF a[3]!).toUInt64.toNat] do
      let cr ← census ss sd true
      IO.println s!" seed {sd}: {cr.size} critical points"
      summary ss cr
  | "ridge" =>
    let ss ← readCfg a[1]!
    ridge ss (parseF a[2]!) (parseF a[3]!) (parseF a[4]!) (parseF a[5]!).toUInt64.toNat
  | _ => IO.println "modes: cen FILE SEED1 SEED2 | ridge FILE x y L N"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.CheckCen

open Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.CheckCen in
/-- Entry point: `CheckCen.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
