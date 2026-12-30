/-! # Refinement of a T1 candidate by pushing its two maxima apart (Lean `Float`, evidence only)

`t1refd FILE NSTEP SEED`: reads a one-sided configuration with two maxima in H+ (as found by the
census of the first Newton), tracks them by Newton and climbs (NSTEP steps) over (log alpha,
log beta), optionally also the sites, to push them apart (score: log of their distance while
both stay maxima), with a census at the start and the end.

Claim backed: R-1 (report 4.3): pushing the pair of `records/t1cand1.txt` apart produced 30-32
"maxima" along a ridge of length 8.5e-6 with PH false; the census here is the first one
(2 iterates below the tolerance), which is the point of the claim.

Built by the hunter from `Lib.lean` (first version) and `T1RefDMain.lean` of `max.uSr7SBPg` (the
file `T1RefD.lean`, binary `t1refd`; the usage line inside says `t1ref`, its first version).

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/t1.c Max/Hypotheses/PolyMax/Scratch/Maxima/Hunt/T1RefD.lean` and
`leanc -O2 $TMPDIR/t1.c -o $TMPDIR/t1refd` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.T1RefD

-- Round two, stress tests of (S1), (S2), T1, (GK).  Own code.  Lean 4 Float, evidence only.
-- Frame: a = (-1,0) carries -al, b = (1,0) carries -be, positives ps (x, y, q), plane z = 0.

structure Pos where
  x : Float
  y : Float
  q : Float
deriving Inhabited

structure Cfg where
  al : Float
  be : Float
  ps : Array Pos
deriving Inhabited

def cPi : Float := 3.141592653589793

-- 17 significant digits
def sci (x : Float) : String := Id.run do
  if x == 0.0 then return "0"
  if x.isNaN || x.isInf then return toString x
  let s := if x < 0.0 then "-" else ""
  let ax := x.abs
  let mut e : Int := (Float.floor (Float.log10 ax)).toInt64.toInt
  let mut mn := ax / Float.pow 10.0 (Float.ofInt e)
  if mn >= 10.0 then mn := mn / 10.0; e := e + 1
  if mn < 1.0 then mn := mn * 10.0; e := e - 1
  let mut d := (mn * 1e16).round.toUInt64
  if d >= 100000000000000000 then d := d / 10; e := e + 1
  let ds := toString d
  let body := String.ofList (ds.toList.take 1) ++ "." ++ String.ofList (ds.toList.drop 1)
  return s ++ body ++ "e" ++ toString e

def fx (x : Float) : String := sci x

structure Jet where
  f : Float
  gx : Float
  gy : Float
  hxx : Float
  hxy : Float
  hyy : Float
  w : Float
  bigY : Float
  sc : Float
  sc3 : Float
  dn : Float
deriving Inhabited

@[inline] def addSite (j : Jet) (sx sy q x y : Float) : Jet :=
  let dx := x - sx; let dy := y - sy
  let r2 := dx*dx + dy*dy
  let r := Float.sqrt r2
  let ir := 1.0 / r
  let ir3 := ir*ir*ir
  let ir5 := ir3*ir*ir
  { f := j.f + q*ir, gx := j.gx - q*dx*ir3, gy := j.gy - q*dy*ir3,
    hxx := j.hxx + q*(3.0*dx*dx*ir5 - ir3), hxy := j.hxy + q*3.0*dx*dy*ir5,
    hyy := j.hyy + q*(3.0*dy*dy*ir5 - ir3), w := j.w + q*ir3,
    bigY := j.bigY + q*sy*ir3,
    sc := j.sc + q.abs*ir*ir, sc3 := j.sc3 + q.abs*ir3, dn := if r < j.dn then r else j.dn }

def jet0 : Jet := {f := 0.0, gx := 0.0, gy := 0.0, hxx := 0.0, hxy := 0.0, hyy := 0.0, w := 0.0,
                   bigY := 0.0, sc := 0.0, sc3 := 0.0, dn := 1e300}

def jet (c : Cfg) (x y : Float) : Jet := Id.run do
  let mut j := jet0
  for s in c.ps do j := addSite j s.x s.y s.q x y
  j := addSite j (-1.0) 0.0 (-c.al) x y
  j := addSite j 1.0 0.0 (-c.be) x y
  return j

def posPot (ps : Array Pos) (x y : Float) : Float := Id.run do
  let mut f := 0.0
  for s in ps do
    let dx := x - s.x; let dy := y - s.y
    f := f + s.q / Float.sqrt (dx*dx + dy*dy)
  return f

def fval (c : Cfg) (x y : Float) : Float :=
  posPot c.ps x y - c.al / Float.sqrt ((x+1.0)*(x+1.0)+y*y) - c.be / Float.sqrt
      ((x-1.0)*(x-1.0)+y*y)

-- charge map F(x) = (alpha, beta) making x critical (y /= 0)
def cmap (ps : Array Pos) (x y : Float) : Float × Float := Id.run do
  let mut sx := 0.0; let mut sy := 0.0
  for s in ps do
    let dx := x - s.x; let dy := y - s.y
    let r := Float.sqrt (dx*dx+dy*dy); let ir3 := 1.0/(r*r*r)
    sx := sx + s.q*dx*ir3; sy := sy + s.q*dy*ir3
  let ra := Float.sqrt ((x+1.0)*(x+1.0)+y*y); let rb := Float.sqrt ((x-1.0)*(x-1.0)+y*y)
  let vax := (x+1.0)/(ra*ra*ra); let vay := y/(ra*ra*ra)
  let vbx := (x-1.0)/(rb*rb*rb); let vby := y/(rb*rb*rb)
  let det := vax*vby - vay*vbx
  return ((sx*vby - sy*vbx)/det, (vax*sy - vay*sx)/det)

def lmax (j : Jet) : Float :=
  (j.hxx + j.hyy)/2.0 + Float.sqrt (((j.hxx - j.hyy)/2.0)^2 + j.hxy*j.hxy)
def lmin (j : Jet) : Float :=
  (j.hxx + j.hyy)/2.0 - Float.sqrt (((j.hxx - j.hyy)/2.0)^2 + j.hxy*j.hxy)

-- margin of x in K: -lambda_max / sc3 at the charges F(x)  (> 0 iff x in K)
def kMargin (ps : Array Pos) (x y : Float) : Float :=
  let (al, be) := cmap ps x y
  let j := jet {al, be, ps} x y
  (0.0 - lmax j) / j.sc3

-- ------------------------------------------------------------------ random
def xs (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

def rnd (r : IO.Ref UInt64) : IO Float := do
  let x := xs (← r.get)
  r.set x
  return (x >>> 11).toFloat / 9007199254740992.0
def uni (r : IO.Ref UInt64) (lo hi : Float) : IO Float := do
  return lo + (hi-lo)*(← rnd r)
def logu (r : IO.Ref UInt64) (lo hi : Float) : IO Float := do
  return Float.exp (Float.log lo + (Float.log hi - Float.log lo)*(← rnd r))
def gauss (r : IO.Ref UInt64) : IO Float := do
  let u1 ← rnd r; let u2 ← rnd r
  return Float.sqrt (-2.0 * Float.log (u1 + 1e-300)) * Float.cos (2.0*cPi*u2)

-- ------------------------------------------------------------------ census
structure Crit where
  x : Float
  y : Float
  l1 : Float
  l2 : Float
  w : Float
  f : Float
  sc3 : Float
deriving Inhabited

def newton (c : Cfg) (x0 y0 far : Float) : Option (Float × Float) := Id.run do
  let mut x := x0; let mut y := y0
  let mut good := 0
  for _ in [0:250] do
    let j := jet c x y
    let g := Float.sqrt (j.gx*j.gx + j.gy*j.gy)
    if g.isNaN then return none
    if g < 1e-13 * j.sc then
      good := good + 1
      if good >= 2 then return some (x, y)
    let det := j.hxx*j.hyy - j.hxy*j.hxy
    if det == 0.0 then return none
    let mut px := -(j.hyy*j.gx - j.hxy*j.gy)/det
    let mut py := -(-j.hxy*j.gx + j.hxx*j.gy)/det
    let pn := Float.sqrt (px*px+py*py)
    let cap := 0.3 * j.dn
    if pn > cap then
      px := px*cap/pn; py := py*cap/pn
    x := x + px; y := y + py
    if x.abs > far || y.abs > far || x.isNaN || y.isNaN then return none
  let j := jet c x y
  if Float.sqrt (j.gx*j.gx + j.gy*j.gy) < 1e-11 * j.sc then return some (x, y) else return none

def mkCrit (c : Cfg) (x y : Float) : Crit :=
  let j := jet c x y
  {x, y, l1 := lmin j, l2 := lmax j, w := j.w, f := j.f, sc3 := j.sc3}

-- multistart census: grid over a box, log-polar rings at every site, random starts (seed)
def census (c : Cfg) (g : Nat) (nr : Nat) (seed : UInt64) : Array Crit := Id.run do
  let mut ext := 2.0
  for p in c.ps do
    ext := max ext (max (p.x.abs) (p.y.abs))
  let box := 1.6 * ext
  let far := 1e4 * ext
  let mut starts : Array (Float × Float) := #[]
  for i in [0:g] do
    for k in [0:g] do
      starts := starts.push (-box + 2.0*box*(i.toFloat + 0.5)/g.toFloat,
          -box + 2.0*box*(k.toFloat + 0.37)/g.toFloat)
  let mut sites : Array (Float × Float) := #[(-1.0, 0.0), (1.0, 0.0)]
  for p in c.ps do sites := sites.push (p.x, p.y)
  -- nearest-neighbour distance of each site sets the ring radii
  let mut s : UInt64 := seed * 2654435761 + 88172645463325252
  for st in sites do
    let mut dmin := 1e300
    for o in sites do
      let d := Float.sqrt ((o.1-st.1)^2 + (o.2-st.2)^2)
      if d > 0.0 && d < dmin then dmin := d
    for ir in [0:14] do
      let rr := dmin * Float.pow 2.0 (1.5 - ir.toFloat)
      for a in [0:10] do
        s := xs s
        let ph := (s >>> 11).toFloat / 9007199254740992.0
        let th := 2.0*cPi * (a.toFloat + ph) / 10.0
        starts := starts.push (st.1 + rr*Float.cos th, st.2 + rr*Float.sin th)
  for _ in [0:nr] do
    s := xs s; let r1 := (s >>> 11).toFloat / 9007199254740992.0
    s := xs s; let r2 := (s >>> 11).toFloat / 9007199254740992.0
    s := xs s; let r3 := (s >>> 11).toFloat / 9007199254740992.0
    let L := box * Float.exp (3.0*r3)
    starts := starts.push (L*(2.0*r1-1.0), L*(2.0*r2-1.0))
  -- far field: starts on large circles
  for ir in [0:6] do
    let rr := box * Float.pow 4.0 (ir.toFloat + 1.0)
    for a in [0:16] do
      let th := 2.0*cPi*(a.toFloat + 0.31)/16.0
      starts := starts.push (rr*Float.cos th, rr*Float.sin th)
  let mut out : Array Crit := #[]
  for st in starts do
    match newton c st.1 st.2 far with
    | none => pure ()
    | some (x, y) =>
      let j := jet c x y
      let tol := 1e-7 * (min j.dn 1.0)
      if !(out.any fun e => (e.x - x).abs < tol && (e.y - y).abs < tol) then
        out := out.push (mkCrit c x y)
  return out

structure Counts where
  maxP : Nat := 0
  maxM : Nat := 0
  maxL : Nat := 0
  minN : Nat := 0
  sad : Nat := 0
  lsP : Nat := 0
  lsM : Nat := 0
  deg : Nat := 0
  ph : Bool := false
deriving Inhabited

def classify (c : Cfg) (es : Array Crit) : Counts := Id.run do
  let mut k : Counts := {}
  for e in es do
    if e.l1.abs < 1e-9*e.sc3 || e.l2.abs < 1e-9*e.sc3 then k := {k with deg := k.deg + 1}
    if e.l2 < 0.0 then
      if e.y > 1e-12 then k := {k with maxP := k.maxP + 1}
      else if e.y < -1e-12 then k := {k with maxM := k.maxM + 1}
      else k := {k with maxL := k.maxL + 1}
    else if e.l1 > 0.0 then k := {k with minN := k.minN + 1}
    else
      k := {k with sad := k.sad + 1}
      if e.w < 0.0 then
        if e.y > 0.0 then k := {k with lsP := k.lsP + 1} else k := {k with lsM := k.lsM + 1}
  let M := k.maxP + k.maxM + k.maxL
  -- planar Poincare-Hopf (Q /= 0): saddles = maxima + minima + m + 1
  return {k with ph := k.sad == M + k.minN + c.ps.size + 1}

def showCounts (k : Counts) : String :=
  (s!"max+ {k.maxP} max- {k.maxM} maxLine " ++ s!"{k.maxL} min {k.minN} saddles {k.sad} "
      ++ s!"(light + {k.lsP}, light - {k.lsM}) deg {k.deg} PH {k.ph}")

def mSides (c : Cfg) : Nat × Nat :=
  (c.ps.filter (·.y > 0.0) |>.size, c.ps.filter (·.y < 0.0) |>.size)

def showCfg (c : Cfg) : String := Id.run do
  let mut s := s!"CFG -1 0 0 {fx (-c.al)} 1 0 0 {fx (-c.be)}"
  for p in c.ps do s := s ++ s!" {fx p.x} {fx p.y} 0 {fx p.q}"
  return s

-- two-seed census with report; returns counts of the first seed and agreement flag
def confirm (c : Cfg) (g nr : Nat) (tag : String) : IO (Counts × Bool) := do
  let e1 := census c g nr 1
  let e2 := census c g nr 2
  let k1 := classify c e1
  let k2 := classify c e2
  let agree := k1.maxP == k2.maxP && k1.maxM == k2.maxM && k1.sad == k2.sad && k1.minN == k2.minN
  IO.println s!"{tag} seed1: {showCounts k1}"
  IO.println s!"{tag} seed2: {showCounts k2}  agree {agree}"
  for e in e1 do
    if e.l2 < 0.0 then
      IO.println (s!"{tag}   max at {fx e.x} {fx e.y}  l1/sc3 "
          ++ s!"{fx (e.l1/e.sc3)} l2/sc3 {fx (e.l2/e.sc3)} f {fx e.f}")
  return (k1, agree)

-- ------------------------------------------------------------------ parsing
def parseF (str : String) : Float := Id.run do
  let cs := str.toList
  let mut neg := false
  let mut mant : Nat := 0
  let mut scale : Int := 0
  let mut seenDot := false
  let mut i := 0
  let mut ex : Int := 0
  let mut exNeg := false
  let mut inExp := false
  for ch in cs do
    if inExp then
      if ch == '-' then exNeg := true
      else if ch == '+' then pure ()
      else if ch.isDigit then ex := ex*10 + (ch.toNat - '0'.toNat)
    else if ch == '-' && i == 0 then neg := true
    else if ch == '+' && i == 0 then pure ()
    else if ch == '.' then seenDot := true
    else if ch == 'e' || ch == 'E' then inExp := true
    else if ch.isDigit then
      mant := mant*10 + (ch.toNat - '0'.toNat)
      if seenDot then scale := scale - 1
    i := i + 1
  let e := (if exNeg then -ex else ex) + scale
  let v := if e >= 0 then Float.ofScientific mant false e.toNat
      else Float.ofScientific mant true (-e).toNat
  return if neg then -v else v

def words (s : String) : List String := Id.run do
  let mut out : List String := []
  let mut cur : List Char := []
  for ch in s.toList do
    if ch == ' ' || ch == '\t' then
      if !cur.isEmpty then out := out ++ [String.ofList cur]; cur := []
    else cur := cur ++ [ch]
  if !cur.isEmpty then out := out ++ [String.ofList cur]
  return out

-- general 4-tuples (x y z q), first two negative; normalised so that a -> (-1,0), b -> (1,0)
def normCfg (rows : Array (Float × Float × Float)) : Cfg := Id.run do
  let (ax, ay, qa) := rows[0]!
  let (bx, by', qb) := rows[1]!
  -- z -> 2 (z - a)/(b - a) - 1
  let dx := bx - ax; let dy := by' - ay
  let d2 := dx*dx + dy*dy
  let mut ps : Array Pos := #[]
  for i in [2:rows.size] do
    let (x, y, q) := rows[i]!
    let ux := x - ax; let uy := y - ay
    -- (ux + i uy)/(dx + i dy) = ((ux dx + uy dy) + i (uy dx - ux dy))/d2
    let re := 2.0*(ux*dx + uy*dy)/d2 - 1.0
    let im := 2.0*(uy*dx - ux*dy)/d2
    ps := ps.push {x := re, y := im, q}
  return {al := -qa, be := -qb, ps}

def readBed (path : String) : IO Cfg := do
  let txt ← IO.FS.readFile path
  let mut rows : Array (Float × Float × Float) := #[]
  for ln in txt.splitOn "\n" do
    let w := words ln
    match w with
    | [] => pure ()
    | h :: rest =>
      if h.startsWith "#" then pure ()
      else if h == "CFG" then
        let nums := (rest.takeWhile (fun t => !t.startsWith "#")).map parseF
        let arr := nums.toArray
        let mut rr : Array (Float × Float × Float) := #[]
        for i in [0:arr.size/4] do
          rr := rr.push (arr[4*i]!, arr[4*i+1]!, arr[4*i+3]!)
        if rows.isEmpty then rows := rr
      else
        let nums := w.map parseF
        if nums.length >= 4 then rows := rows.push (nums[0]!, nums[1]!, nums[3]!)
  return normCfg rows

-- resolvability of two maxima: the dip of f along the segment, relative to |f| (needs > 1e-12 to be
-- resolvable)
def maxDip (c : Cfg) (x1 y1 x2 y2 : Float) : Float := Id.run do
  let f1 := fval c x1 y1; let f2 := fval c x2 y2
  let mut fm := 1e300
  for i in [1:40] do
    let t := i.toFloat / 40.0
    let v := fval c (x1 + t*(x2-x1)) (y1 + t*(y2-y1))
    if v < fm then fm := v
  return ((min f1 f2) - fm) / (f1.abs + 1e-300)

def pairReport (c : Cfg) (es : Array Crit) (tag : String) : IO Unit := do
  let mx := es.filter (·.l2 < 0.0)
  for i in [0:mx.size] do
    for k in [i+1:mx.size] do
      let a := mx[i]!; let b := mx[k]!
      if a.y * b.y > 0.0 then
        let d := Float.sqrt ((a.x-b.x)^2 + (a.y-b.y)^2)
        let dip := maxDip c a.x a.y b.x b.y
        IO.println (s!"{tag} pair of maxima on one side: distance "
            ++ s!"{fx d}, relative dip of f along the "
            ++ s!"segment {fx dip} ("
            ++ (if dip > 1e-12 then "resolved" else "UNRESOLVED: same maximum within rounding")
            ++ ")")
-- refine a T1 candidate: two maxima of one f in H+ for a one-sided configuration.
-- usage: t1ref BEDFILE NSTEP SEED ; tracks the two maxima of largest f found by census and
-- maximises min_i rho_i (rho = -lambda_max/|lambda_min|) over (log alpha, log beta) and,
-- optionally, the sites.
def rhoAt (c : Cfg) (x y : Float) : Float :=
  let j := jet c x y
  (0.0 - lmax j) / (lmin j).abs

def track (c : Cfg) (p : Float × Float) : Option (Float × Float) :=
  match newton c p.1 p.2 1e4 with
  | some q => if q.2 > 0.0 then some q else none
  | none => none

def score (c : Cfg) (p1 p2 : Float × Float) : Option (Float × (Float × Float) ×
    (Float × Float)) := do
  let q1 ← track c p1
  let q2 ← track c p2
  let d := Float.sqrt ((q1.1-q2.1)^2 + (q1.2-q2.2)^2)
  if d < 1e-12 then none
  let r1 := rhoAt c q1.1 q1.2; let r2 := rhoAt c q2.1 q2.2
  some (if r1 > 0.0 && r2 > 0.0 then Float.log d else -1e3 + min r1 r2, q1, q2)

def run (args : List String) : IO Unit := do
  let c0 ← readBed args[0]!
  let nstep := args[1]!.toNat!
  let seed := args[2]!.toNat!
  let moveSites := args.length > 3 && args[3]! == "sites"
  let r ← IO.mkRef (UInt64.ofNat (seed * 131 + 7))
  let es := census c0 70 600 1
  let k := classify c0 es
  IO.println s!"start: {showCounts k}"
  let mx := es.filter fun e => e.l2 < 0.0 && e.y > 0.0
  if mx.size < 2 then
    IO.println "fewer than two maxima in H+"; return
  let mut p1 := (mx[0]!.x, mx[0]!.y); let mut p2 := (mx[1]!.x, mx[1]!.y)
  let mut c := c0
  let mut best := match score c p1 p2 with | some (v, _, _) => v | none => -1e300
  IO.println s!"start score {fx best} distance {fx (Float.sqrt ((p1.1-p2.1)^2 + (p1.2-p2.2)^2))}"
  let mut step := 1e-6
  for it in [0:nstep] do
    let g1 ← gauss r; let g2 ← gauss r
    let mut c2 := {c with al := c.al * Float.exp (step*g1), be := c.be * Float.exp (step*g2)}
    if moveSites && (← rnd r) < 0.5 then
      let i := ((← rnd r) * c.ps.size.toFloat).toUInt64.toNat
      let p := c.ps[i]!
      let g3 ← gauss r; let g4 ← gauss r; let g5 ← gauss r
      let np : Pos := {x := p.x + step*g3, y := min (-1e-12) (p.y * Float.exp (step*g4*100.0)),
                       q := p.q * Float.exp (step*g5)}
      c2 := {c2 with ps := c2.ps.set! i np}
    match score c2 p1 p2 with
    | some (v, q1, q2) =>
      if v >= best then
        best := v; c := c2; p1 := q1; p2 := q2; step := min 0.1 (step*1.5)
      else step := max 1e-12 (step*0.9)
    | none => step := max 1e-12 (step*0.9)
    if it % (nstep/10) == 0 then
      IO.println (s!"it {it}: score {fx best} distance "
          ++ s!"{fx (Float.sqrt ((p1.1-p2.1)^2 + (p1.2-p2.2)^2))} step {fx step}")
  IO.println s!"final score (min rho of the two maxima) {fx best}"
  IO.println (s!"  maxima {fx p1.1} {fx p1.2} | {fx p2.1} "
      ++ s!"{fx p2.2}  distance {fx (Float.sqrt ((p1.1-p2.1)^2 + (p1.2-p2.2)^2))}")
  IO.println s!"  f values {fx (fval c p1.1 p1.2)} {fx (fval c p2.1 p2.2)}"
  IO.println s!"  {showCfg c}"
  let _ ← confirm c 70 600 "   "

end Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.T1RefD

open Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.T1RefD in
/-- Entry point: `T1RefD.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
