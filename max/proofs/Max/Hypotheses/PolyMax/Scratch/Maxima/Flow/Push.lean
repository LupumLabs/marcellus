/-! # Continuation from a test bed towards the line ab (Lean `Float`, evidence only)

`push FILE MODE IDX NSTEP SEED [NTRY]`, see the header below.

Claims backed: the inconclusive continuation runs of section 7 (from `records/beds/gadD_m2.txt` and
`gadD_m3.txt`, 250000 steps: no crossing; no weight). Written by the flow prover (fifteenth
session).

The original header comment of the program:

push FILE MODE IDX NSTEP SEED [NTRY] : continuation test of (S1) and (S2) from a configuration with
several maxima on one side of the line ab.  The sites a, b stay fixed; the positive sites and all
charges (in log scale, signs kept) are perturbed at random; after each proposal every maximum is
re-converged by Newton from its previous place and must stay a nondegenerate maximum, distinct from
the others.  A proposal is accepted if the objective does not increase (neutral moves let the other
parameters wander inside the feasible set).
MODE 0: objective = signed distance of positive site IDX to the line ab, counted positive on the
  side
of the maxima.  Reaching a negative value keeps all M maxima on a side that has lost a positive
site: with (S2) this is impossible when M = (number of positive sites on that side) + 1.
MODE 1: objective = signed distance of maximum IDX; a negative value would put maxima on both sides
  (S1).

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/push.c Max/Hypotheses/PolyMax/Scratch/Maxima/Flow/Push.lean` and
`leanc -O2 $TMPDIR/push.c -o $TMPDIR/push` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Flow.Push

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

def sideOf (a b : Site) (x y : Float) : Float :=
  let dx := b.x - a.x; let dy := b.y - a.y
  (dx*(y - a.y) - dy*(x - a.x)) / Float.sqrt (dx*dx + dy*dy)

def gaussP (rng : Rng) : Rng × Float :=
  let (r1, u) := rng.next
  let (r2, v) := r1.next
  (r2, Float.sqrt (-2.0 * Float.log (u + 1e-300)) * Float.cos (6.283185307179586 * v))

def run (args : List String) : IO Unit := do
  let file := args[0]!
  let mode := args[1]!.toNat!
  let idx := args[2]!.toNat!
  let nstep := args[3]!.toNat!
  let seed := args[4]!.toNat!
  let ntry := (args.getD 5 "1").toNat!
  let txt ← IO.FS.readFile file
  let ss0 := parseCfg txt 0
  let cen := census ss0 5000 7 3
  let mx0 := (cen.cps.filter (fun q => q.kind == 0)).map (fun q => (q.x, q.y))
  let a := ss0[0]!; let b := ss0[1]!
  if mx0.size < 2 then
    IO.println s!"{file}: fewer than two maxima"
    return
  let sg := if sideOf a b mx0[0]!.1 mx0[0]!.2 > 0.0 then 1.0 else -1.0
  let mut same := true
  for p in mx0 do
    if sg * sideOf a b p.1 p.2 <= 0.0 then same := false
  let mut npos := 0
  for k in [2:ss0.size] do
    if sg * sideOf a b ss0[k]!.x ss0[k]!.y > 0.0 then npos := npos + 1
  IO.println (s!"{file}: M={mx0.size} all on one side: {same}; positive sites on that side: " ++
      s!"{npos} of {ss0.size - 2}")
  if !same then return
  if mode == 0 && sg * sideOf a b ss0[2+idx]!.x ss0[2+idx]!.y <= 0.0 then
    IO.println "site IDX is not on the side of the maxima"
    return
  let mut scale := 0.0
  for p in mx0 do
    for q in mx0 do
      let d := Float.sqrt ((p.1-q.1)*(p.1-q.1) + (p.2-q.2)*(p.2-q.2))
      if d > scale then scale := d
  for t in [0:ntry] do
    let mut rng : Rng := {s := (seed + 1000*t).toUInt64 * 2654435761 + 808}
    let mut ss := ss0
    let mut mx := mx0
    let obj (ss : Array Site) (mx : Array (Float × Float)) : Float :=
      if mode == 0 then sg * sideOf a b ss[2+idx]!.x ss[2+idx]!.y
      else sg * sideOf a b mx[idx]!.1 mx[idx]!.2
    let g0 := obj ss mx
    let mut g := g0
    let mut step := 0.02
    let mut acc := 0
    let mut crossed := false
    for _ in [0:nstep] do
      if !crossed then
        let mut s2 := ss
        for k in [0:ss.size] do
          let (r1, u1) := rng.next; rng := r1
          let (r2, g1) := gaussP rng; rng := r2
          let (r3, g2) := gaussP rng; rng := r3
          let (r4, g3) := gaussP rng; rng := r4
          let s := s2[k]!
          let mut nx := s.x; let mut ny := s.y; let mut nq := s.q
          if k >= 2 && u1 < 0.6 then
            nx := s.x + step*scale*g1; ny := s.y + step*scale*g2
          let (r5, u2) := rng.next; rng := r5
          if u2 < 0.6 then nq := s.q * Float.exp (step*3.0*g3)
          s2 := s2.set! k {x := nx, y := ny, q := nq}
        -- re-converge the maxima
        let mut ok := true
        let mut m2 : Array (Float × Float) := #[]
        for p in mx do
          if ok then
            match newton s2 p.1 p.2 1e3 40 with
            | none => ok := false
            | some (x, y) =>
              let d := Float.sqrt ((x-p.1)*(x-p.1) + (y-p.2)*(y-p.2))
              let c := classify s2 x y
              if d > 0.2*scale || c.kind != 0 || c.ratio < 1e-5 then ok := false
              else m2 := m2.push (x, y)
        if ok then
          for i in [0:m2.size] do
            for j in [i+1:m2.size] do
              let d := Float.sqrt ((m2[i]!.1-m2[j]!.1)*(m2[i]!.1-m2[j]!.1) +
                (m2[i]!.2-m2[j]!.2)*(m2[i]!.2-m2[j]!.2))
              if d < 1e-4*scale then ok := false
          -- maxima other than a pushed one stay on their side
          for i in [0:m2.size] do
            if !(mode == 1 && i == idx) then
              if sg * sideOf a b m2[i]!.1 m2[i]!.2 <= 0.0 then ok := false
        if ok then
          let gn := obj s2 m2
          if gn <= g then
            if gn < g then acc := acc + 1
            g := gn; ss := s2; mx := m2
            step := step*1.05
            if step > 0.2 then step := 0.2
            if g < 0.0 then crossed := true
          else
            step := step*0.98
            if step < 1e-7 then step := 1e-7
        else
          step := step*0.98
          if step < 1e-7 then step := 1e-7
    -- final verification by census
    let cen2 := census ss 5000 11 3
    let mxf := cen2.cps.filter (fun q => q.kind == 0)
    let up := (mxf.filter (fun q => sg * sideOf a b q.x q.y > 0.0)).size
    let mut np2 := 0
    for k in [2:ss.size] do
      if sg * sideOf a b ss[k]!.x ss[k]!.y > 0.0 then np2 := np2 + 1
    let mut line := (s!"try {t}: objective {g0} -> {g} (in units of the spread of the maxima: " ++
        s!"{g/scale}); accepted {acc}; crossed {crossed}; census M={mxf.size}, on the original " ++
        s!"side {up}; positive sites on that side {np2}; CFG")
    for s in ss do line := line ++ s!" {s.x} {s.y} 0 {s.q}"
    IO.println line

end Max.Hypotheses.PolyMax.Scratch.Maxima.Flow.Push

open Max.Hypotheses.PolyMax.Scratch.Maxima.Flow.Push in
/-- Entry point: `Push.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
