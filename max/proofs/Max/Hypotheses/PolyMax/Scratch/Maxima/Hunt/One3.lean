/-! # T1 and (GK) in extreme one-sided regimes, second round (Lean `Float`, evidence only)

`one3 REGIME NCONF SEED MLO MHI NCAND CAP NT1`: as `One.lean`, with the polished Newton (8
iterates below the tolerance), the (GK) difference integrated by Gauss-Legendre quadrature of
the gradient and normalised by |u1 - u2|², and two more regimes: 6 (flat, K sampled around the
umbilics of the collinear projection) and 7 (flat, K sampled near the higher line umbilics s**).
The T1 hits are confirmed by a census with two seeds.

Claims backed: F-4 (report 6.2: `one3 REGIME 80 SEED 2 10 40000 60 6` for REGIME = 0 ... 7,
seeds not recorded; the logs `out/oneR_r*.txt`) and R-1 (regime 6 found the candidates
`records/t1cand1.txt`, `records/t1cand2.txt` and configuration 22, `records/conf22.txt`).

Built by the hunter from `Lib.lean`, `Pre.lean`, `FlagSK.lean`, `ColMain.lean`, `LineCore.lean` and
`OneMain7.lean` of `max.uSr7SBPg` (the file `One3.lean`, binary `one3`). The build `one2` of the
report (without regime 7) prints the same on regimes 0 ... 6 (checked again).

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/one3.c Max/Hypotheses/PolyMax/Scratch/Maxima/Hunt/One3.lean` and
`leanc -O2 $TMPDIR/one3.c -o $TMPDIR/one3` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.One3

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
      if good >= 8 then return some (x, y)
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
def normRho : Bool := false
def lexPos : Bool := false
-- --------------------------------------------------------- prescribed maxima, convex inner problem
-- Sites: index 0 = a (-1,0), 1 = b (1,0) (sign -1), 2.. = positives (sign +1).  Charges c >= 0.
-- Points X_i prescribed.  grad f(X_i) = 0 is linear in c: A c = 0 (2k rows).
-- "X_i nondegenerate maximum" is a second-order-cone condition in c:  -tr H_i > |(h11-h22, 2 h12)|.
-- For fixed geometry the set of admissible charges is convex; we maximise
--   obj(c) = min( min_i (-2 lambda_max(H_i(c)))/S_i(c) , kap * min_j c_j w_j / sum_l |c_l| w_l )
-- over the null space of A (quasi-concave on the positive cone).

structure Geo where
  px : Array Float   -- positives
  py : Array Float
  xx : Array Float   -- prescribed points
  xy : Array Float
deriving Inhabited

structure Pre where
  n : Nat
  k : Nat
  gx : Array (Array Float)   -- [i][j]
  gy : Array (Array Float)
  h11 : Array (Array Float)
  h12 : Array (Array Float)
  h22 : Array (Array Float)
  ir3 : Array (Array Float)
  w : Array Float
  nb : Array (Array Float)    -- null basis vectors (length n)
deriving Inhabited

def siteX (g : Geo) (j : Nat) : Float := if j == 0 then -1.0 else if j == 1 then 1.0 else g.px[j-2]!
def siteY (g : Geo) (j : Nat) : Float := if j < 2 then 0.0 else g.py[j-2]!
def sgnJ (j : Nat) : Float := if j < 2 then -1.0 else 1.0

def dot (a b : Array Float) : Float := Id.run do
  let mut s := 0.0
  for i in [0:a.size] do s := s + a[i]!*b[i]!
  return s

def nullBasis (rows : Array (Array Float)) (n : Nat) : Array (Array Float) := Id.run do
  let mut q : Array (Array Float) := #[]
  for r in rows do
    let mut v := r
    for _ in [0:2] do
      for u in q do
        let d := dot v u
        v := Array.ofFn (n := n) fun i => v[i]! - d*u[i]!
    let nv := Float.sqrt (dot v v)
    let nr := Float.sqrt (dot r r)
    if nv > 1e-11 * nr then q := q.push (v.map (· / nv))
  let rank := q.size
  let mut nb : Array (Array Float) := #[]
  for j in [0:n] do
    if q.size - rank >= n - rank then break
    let mut v : Array Float := Array.ofFn (n := n) fun i => if i.val == j then 1.0 else 0.0
    for _ in [0:2] do
      for u in q do
        let d := dot v u
        v := Array.ofFn (n := n) fun i => v[i]! - d*u[i]!
    let nv := Float.sqrt (dot v v)
    if nv > 1e-8 then
      let vv := v.map (· / nv)
      q := q.push vv
      nb := nb.push vv
  return nb

def mkPre (g : Geo) : Pre := Id.run do
  let n := g.px.size + 2
  let k := g.xx.size
  let mut gx : Array (Array Float) := #[]
  let mut gy : Array (Array Float) := #[]
  let mut h11 : Array (Array Float) := #[]
  let mut h12 : Array (Array Float) := #[]
  let mut h22 : Array (Array Float) := #[]
  let mut ir3a : Array (Array Float) := #[]
  let mut w : Array Float := Array.replicate n 0.0
  for i in [0:k] do
    let x := g.xx[i]!; let y := g.xy[i]!
    let mut rgx : Array Float := #[]
    let mut rgy : Array Float := #[]
    let mut r11 : Array Float := #[]
    let mut r12 : Array Float := #[]
    let mut r22 : Array Float := #[]
    let mut ri : Array Float := #[]
    for j in [0:n] do
      let dx := x - siteX g j; let dy := y - siteY g j
      let r2 := dx*dx + dy*dy
      let r := Float.sqrt r2
      let ir := 1.0/r
      let ir3 := ir*ir*ir
      let ir5 := ir3*ir*ir
      let s := sgnJ j
      rgx := rgx.push (-s*dx*ir3); rgy := rgy.push (-s*dy*ir3)
      r11 := r11.push (s*(3.0*dx*dx*ir5 - ir3)); r12 := r12.push (s*3.0*dx*dy*ir5)
      r22 := r22.push (s*(3.0*dy*dy*ir5 - ir3))
      ri := ri.push ir3
      w := w.set! j (w[j]! + ir3)
    gx := gx.push rgx; gy := gy.push rgy; h11 := h11.push r11; h12 := h12.push r12;
    h22 := h22.push r22
    ir3a := ir3a.push ri
  let mut rows : Array (Array Float) := #[]
  for i in [0:k] do
    rows := rows.push gx[i]!; rows := rows.push gy[i]!
  return {n, k, gx, gy, h11, h12, h22, ir3 := ir3a, w, nb := nullBasis rows n}

def kap : Float := 1.0

-- margins of the prescribed points for the charge vector c
def margins (p : Pre) (c : Array Float) : Array Float := Id.run do
  let mut out : Array Float := #[]
  for i in [0:p.k] do
    let mut a := 0.0; let mut b := 0.0; let mut d := 0.0; let mut s := 0.0
    let r11 := p.h11[i]!; let r12 := p.h12[i]!; let r22 := p.h22[i]!; let ri := p.ir3[i]!
    for j in [0:p.n] do
      let cj := c[j]!
      a := a + cj*r11[j]!; b := b + cj*r12[j]!; d := d + cj*r22[j]!; s := s + cj.abs*ri[j]!
    let nu := Float.sqrt ((a - d)*(a - d) + 4.0*b*b)
    -- rho = -lambda_max / (|lambda_max| + |lambda_min|)  (scale free; > 0 iff maximum)
    let lmx := (a + d + nu)/2.0; let lmn := (a + d - nu)/2.0
    out := out.push (if normRho then (0.0 - lmx) / (lmx.abs + lmn.abs) else (0.0 - 2.0*lmx) / s)
  return out

def posTerm (p : Pre) (c : Array Float) : Float := Id.run do
  let mut tot := 0.0
  for j in [0:p.n] do tot := tot + c[j]!.abs * p.w[j]!
  let mut mn := 1e300
  for j in [0:p.n] do
    let v := c[j]! * p.w[j]! / tot
    if v < mn then mn := v
  return kap * mn

def objC (p : Pre) (c : Array Float) : Float := Id.run do
  let ms := margins p c
  let pt := posTerm p c
  if lexPos then
    if pt < 0.0 then return -2.0 + pt
    let mut mn := 1e300
    for v in ms do if v < mn then mn := v
    return mn
  let mut mn := pt
  for v in ms do if v < mn then mn := v
  return mn

def combo (p : Pre) (s : Array Float) : Array Float := Id.run do
  let mut c : Array Float := Array.replicate p.n 0.0
  for l in [0:p.nb.size] do
    let v := p.nb[l]!
    let sl := s[l]!
    c := Array.ofFn (n := p.n) fun i => c[i]! + sl*v[i]!
  return c

-- Nelder-Mead maximisation of fn over R^d
def nmMax (fn : Array Float → Float) (x0 : Array Float) (step : Float) (iters : Nat)
    : Array Float × Float := Id.run do
  let d := x0.size
  if d == 0 then return (x0, fn x0)
  let mut sim : Array (Array Float) := #[x0]
  for i in [0:d] do
    sim := sim.push (x0.set! i (x0[i]! + step))
  let mut val : Array Float := sim.map fn
  for _ in [0:iters] do
    -- sort descending by value (insertion sort, small d)
    let mut idx : Array Nat := (List.range (d+1)).toArray
    for a in [1:d+1] do
      let mut b := a
      while b > 0 && val[idx[b-1]!]! < val[idx[b]!]! do
        let t := idx[b-1]!
        idx := (idx.set! (b-1) idx[b]!).set! b t
        b := b - 1
    let best := idx[0]!; let worst := idx[d]!; let second := idx[d-1]!
    let mut cen : Array Float := Array.replicate d 0.0
    for a in [0:d] do
      let v := sim[idx[a]!]!
      cen := Array.ofFn (n := d) fun i => cen[i]! + v[i]! / d.toFloat
    let xw := sim[worst]!
    let refl := Array.ofFn (n := d) fun i => cen[i]! + (cen[i]! - xw[i]!)
    let fr := fn refl
    if fr > val[best]! then
      let ex := Array.ofFn (n := d) fun i => cen[i]! + 2.0*(cen[i]! - xw[i]!)
      let fe := fn ex
      if fe > fr then
        sim := sim.set! worst ex; val := val.set! worst fe
      else
        sim := sim.set! worst refl; val := val.set! worst fr
    else if fr > val[second]! then
      sim := sim.set! worst refl; val := val.set! worst fr
    else
      let con := Array.ofFn (n := d) fun i => cen[i]! + 0.5*(xw[i]! - cen[i]!)
      let fc := fn con
      if fc > val[worst]! then
        sim := sim.set! worst con; val := val.set! worst fc
      else
        let xb := sim[best]!
        for a in [0:d+1] do
          if a != best then
            let v := sim[a]!
            let nv := Array.ofFn (n := d) fun i => xb[i]! + 0.5*(v[i]! - xb[i]!)
            sim := sim.set! a nv; val := val.set! a (fn nv)
  let mut bi := 0
  for a in [0:d+1] do
    if val[a]! > val[bi]! then bi := a
  return (sim[bi]!, val[bi]!)

-- inner problem: best charges for a geometry; warm start s0 (coefficients in the null basis)
def inner (p : Pre) (s0 : Array Float) (rounds : Nat := 3) (it0 : Nat := 60)
    : Array Float × Float := Id.run do
  let d := p.nb.size
  if d == 0 then return (#[], -1e300)
  if d == 1 then
    let v1 := objC p (combo p #[1.0]); let v2 := objC p (combo p #[-1.0])
    return if v1 >= v2 then (#[1.0], v1) else (#[-1.0], v2)
  -- projective: s = b + sum t_i e_i where e_i orthonormal complement of b
  let mut b := if s0.size == d then s0 else (Array.replicate d 0.0).set! 0 1.0
  let nb0 := Float.sqrt (dot b b)
  b := b.map (· / nb0)
  -- also try the best signed basis direction as a start
  let mut bestB := b; let mut bestV := objC p (combo p b)
  for l in [0:d] do
    for sg in [1.0, -1.0] do
      let e := (Array.replicate d 0.0).set! l sg
      let v := objC p (combo p e)
      if v > bestV then bestV := v; bestB := e
  b := bestB
  for _ in [0:rounds] do
    -- complement basis
    let mut es : Array (Array Float) := #[]
    for l in [0:d] do
      let mut v : Array Float := (Array.replicate d 0.0).set! l 1.0
      let db := dot v b
      v := Array.ofFn (n := d) fun i => v[i]! - db*b[i]!
      for u in es do
        let du := dot v u
        v := Array.ofFn (n := d) fun i => v[i]! - du*u[i]!
      let nv := Float.sqrt (dot v v)
      if nv > 1e-6 && es.size < d - 1 then es := es.push (v.map (· / nv))
    let bb := b
    let ees := es
    let fn := fun (t : Array Float) => Id.run do
      let mut s := bb
      for l in [0:ees.size] do
        let e := ees[l]!
        s := Array.ofFn (n := d) fun i => s[i]! + t[l]!*e[i]!
      return objC p (combo p s)
    let (t, v) := nmMax fn (Array.replicate (d-1) 0.0)
        (if rounds == 1 then 0.1 else 0.3) (it0 + it0*d/2)
    let mut s := b
    for l in [0:es.size] do
      let e := es[l]!
      s := Array.ofFn (n := d) fun i => s[i]! + t[l]!*e[i]!
    let ns := Float.sqrt (dot s s)
    b := s.map (· / ns)
    bestV := v
  return (b, bestV)

-- configuration from geometry and charges (normalised so that the largest charge is 1)
def geoCfg (g : Geo) (c : Array Float) : Cfg := Id.run do
  let mut mx := 0.0
  for v in c do if v.abs > mx then mx := v.abs
  let mut ps : Array Pos := #[]
  for i in [0:g.px.size] do ps := ps.push {x := g.px[i]!, y := g.py[i]!, q := c[i+2]! / mx}
  return {al := c[0]! / mx, be := c[1]! / mx, ps}

def showGeo (g : Geo) : String := Id.run do
  let mut s := "X"
  for i in [0:g.xx.size] do s := s ++ s!" ({fx g.xx[i]!}, {fx g.xy[i]!})"
  return s
-- -------------------------------------------------------------- (S1) near collinear configurations
-- Collinear limit: positives (xi_k, 0).  Umbilic x0: Hessian of f_{F(x0)} at x0 vanishes.
-- Heights y_k = h eta_k.  Z(x) = sum q_k eta_k / r_k^3 (collinear distances).
-- tune 0: eta random; 1: Z(x0) = 0; 2: Z(x0) = 0 and grad Z(x0) = 0.

def hessAt (ps : Array Pos) (x y : Float) : Float × Float × Float :=
  let (al, be) := cmap ps x y
  let j := jet {al, be, ps} x y
  (j.hxx, j.hxy, j.sc3)

-- Newton on (hxx, hxy) = 0, finite-difference Jacobian
def umbNewton (ps : Array Pos) (x0 y0 : Float) : Option (Float × Float) := Id.run do
  let mut x := x0; let mut y := y0
  for _ in [0:80] do
    let (a, b, sc) := hessAt ps x y
    if (a.abs + b.abs) < 1e-13 * sc then return some (x, y)
    let e := 1e-7 * (1.0 + y.abs)
    let (ax, bx, _) := hessAt ps (x+e) y
    let (ay, by', _) := hessAt ps x (y+e)
    let j11 := (ax - a)/e; let j12 := (ay - a)/e; let j21 := (bx - b)/e; let j22 := (by' - b)/e
    let det := j11*j22 - j12*j21
    if det == 0.0 || det.isNaN then return none
    let mut dx := -(j22*a - j12*b)/det
    let mut dy := -(-j21*a + j11*b)/det
    let dn := Float.sqrt (dx*dx+dy*dy)
    let cap := 0.25 * y.abs
    if dn > cap then dx := dx*cap/dn; dy := dy*cap/dn
    x := x + dx; y := y + dy
    if y <= 0.0 || x.abs > 50.0 || y > 50.0 then return none
  let (a, b, sc) := hessAt ps x y
  if (a.abs + b.abs) < 1e-10 * sc then return some (x, y) else return none

def umbilics (ps : Array Pos) : Array (Float × Float) := Id.run do
  let mut out : Array (Float × Float) := #[]
  for i in [0:36] do
    for k in [0:30] do
      let x := -5.0 + 10.0*(i.toFloat + 0.5)/36.0
      let y := Float.exp (Float.log 0.03 + (Float.log 6.0 - Float.log 0.03)*(k.toFloat+0.5)/30.0)
      match umbNewton ps x y with
      | none => pure ()
      | some (u, v) =>
        let (al, be) := cmap ps u v
        if v > 1e-2 && al > 0.0 && be > 0.0 && !(out.any fun p => (p.1-u).abs +
            (p.2-v).abs < 1e-6) then
          out := out.push (u, v)
  return out

-- Z rows at x0 (collinear distances)
def zRows (ps : Array Pos) (x y : Float) : Array (Array Float) := Id.run do
  let mut r0 : Array Float := #[]; let mut r1 : Array Float := #[]; let mut r2 : Array Float := #[]
  for p in ps do
    let dx := x - p.x
    let r2' := dx*dx + y*y
    let r := Float.sqrt r2'
    let ir3 := 1.0/(r*r2')
    let ir5 := ir3/r2'
    r0 := r0.push (p.q*ir3); r1 := r1.push (-3.0*p.q*dx*ir5); r2 := r2.push (-3.0*p.q*y*ir5)
  return #[r0, r1, r2]

def withH (ps : Array Pos) (eta : Array Float) (h : Float) : Array Pos := Id.run do
  let mut out : Array Pos := #[]
  for i in [0:ps.size] do out := out.push {ps[i]! with y := h*eta[i]!}
  return out

-- maximise the K-margin near a start point (Nelder-Mead in the plane, side kept)
def lobeCentre (ps : Array Pos) (x0 y0 : Float) (R : Float := 1e300) (cx : Float := 0.0)
    : Float × Float × Float := Id.run do
  let sg := if y0 > 0.0 then 1.0 else -1.0
  let fn := fun (v : Array Float) => if v[1]! * sg <= 0.0 || (v[0]! - cx).abs > R || v[1]!.abs > R
      then -1e300 else kMargin ps v[0]! v[1]!
  let mut best := (#[x0, y0], fn #[x0, y0])
  for st in [0.1, 0.01, 1e-3, 1e-4] do
    let (v, f) := nmMax fn best.1 (st * y0.abs) 300
    if f > best.2 then best := (v, f)
  return (best.1[0]!, best.1[1]!, best.2)

-- boundary of the lobe around c by rays; returns points (or none if not star shaped / unbounded)
def lobeRays (ps : Array Pos) (cx cy : Float) (nr : Nat) : Option
    (Array (Float × Float)) := Id.run do
  let mut out : Array (Float × Float) := #[]
  let t0 := 1e-9 * (1.0 + cy.abs)
  for i in [0:nr] do
    let th := 2.0*cPi*i.toFloat/nr.toFloat
    let ux := Float.cos th; let uy := Float.sin th
    let mut lo := 0.0; let mut hi := t0
    let mut found := false
    for _ in [0:200] do
      let y := cy + hi*uy
      if y*cy <= 0.0 then break
      if kMargin ps (cx + hi*ux) y < 0.0 then found := true; break
      lo := hi; hi := hi * 1.2
    if !found then return none
    for _ in [0:50] do
      let mid := (lo + hi)/2.0
      if kMargin ps (cx + mid*ux) (cy + mid*uy) >= 0.0 then lo := mid else hi := mid
    -- star-shape check: no re-entry up to 4 hi
    for s in [1:20] do
      let t := hi * (1.0 + 3.0*s.toFloat/19.0)
      let y := cy + t*uy
      if y*cy > 0.0 && kMargin ps (cx + t*ux) y > 0.0 then return none
    out := out.push (cx + lo*ux, cy + lo*uy)
  return some out

def logF (ps : Array Pos) (x y : Float) : Float × Float :=
  let (al, be) := cmap ps x y
  (Float.log al, Float.log be)

def segDist (a b c d : Float × Float) : Float := Id.run do
  -- distance between segments ab and cd (0 if they cross)
  let cross := fun (o p q : Float × Float) => (p.1-o.1)*(q.2-o.2) - (p.2-o.2)*(q.1-o.1)
  let d1 := cross a b c; let d2 := cross a b d; let d3 := cross c d a; let d4 := cross c d b
  if d1*d2 < 0.0 && d3*d4 < 0.0 then return 0.0
  let pd := fun (p a b : Float × Float) =>
    let vx := b.1 - a.1; let vy := b.2 - a.2
    let l2 := vx*vx + vy*vy
    let t := if l2 == 0.0 then 0.0 else max 0.0 (min 1.0 (((p.1-a.1)*vx + (p.2-a.2)*vy)/l2))
    Float.sqrt ((p.1 - a.1 - t*vx)^2 + (p.2 - a.2 - t*vy)^2)
  return min (min (pd a c d) (pd b c d)) (min (pd c a b) (pd d a b))

def inPoly (p : Float × Float) (poly : Array (Float × Float)) : Bool := Id.run do
  let mut ins := false
  let n := poly.size
  for i in [0:n] do
    let a := poly[i]!; let b := poly[(i+1) % n]!
    if (a.2 > p.2) != (b.2 > p.2) then
      let xc := a.1 + (p.2 - a.2)*(b.1 - a.1)/(b.2 - a.2)
      if p.1 < xc then ins := !ins
  return ins

structure Gap where
  ok : Bool        -- both lobes found and star shaped
  muP : Float
  muM : Float
  -- min distance between the images of the frontiers (log charges); negative if they overlap
  gap : Float
  cP : Float × Float
  cM : Float × Float
  szP : Float
  szM : Float
  dP : Float := 0.0
  dM : Float := 0.0
deriving Inhabited

def gapOf (ps : Array Pos) (sP sM : Float × Float) (nr : Nat) : Gap := Id.run do
  let (px, py, mp) := lobeCentre ps sP.1 sP.2
  let (mx, my, mm) := lobeCentre ps sM.1 sM.2
  let bad : Gap := {ok := false, muP := mp, muM := mm, gap := 1e300, cP := (px,py), cM := (mx,my),
                    szP := 0.0, szM := 0.0}
  if mp <= 0.0 || mm <= 0.0 then return bad
  match lobeRays ps px py nr, lobeRays ps mx my nr with
  | some bp, some bm =>
    let ip := bp.map fun q => logF ps q.1 q.2
    let im := bm.map fun q => logF ps q.1 q.2
    let mut dmin := 1e300
    for i in [0:nr] do
      for k in [0:nr] do
        let d := segDist ip[i]! ip[(i+1)%nr]! im[k]! im[(k+1)%nr]!
        if d < dmin then dmin := d
    let cpi := logF ps px py; let cmi := logF ps mx my
    let overlap := dmin == 0.0 || inPoly cpi im || inPoly cmi ip
    let sz := fun (b : Array (Float × Float)) (cx cy : Float) => b.foldl
        (fun a q => max a (Float.sqrt ((q.1-cx)^2+(q.2-cy)^2))) 0.0
    return {ok := true, muP := mp, muM := mm,
            gap := if overlap then -1.0 else dmin, cP := (px,py), cM := (mx,my),
            szP := sz bp px py, szM := sz bm mx my, dP := sz ip cpi.1 cpi.2, dM :=
                sz im cmi.1 cmi.2}
  | _, _ => return bad

def randCol (r : IO.Ref UInt64) (m : Nat) : IO (Array Pos) := do
  let mut ps : Array Pos := #[]
  for _ in [0:m] do
    ps := ps.push {x := ← uni r (-3.0) 3.0, y := 0.0, q := ← logu r 0.1 10.0}
  return ps

def tuneEta (r : IO.Ref UInt64) (ps : Array Pos) (x0 y0 : Float) (tune : Nat) : IO
    (Array Float) := do
  let m := ps.size
  let mut eta : Array Float := #[]
  for _ in [0:m] do eta := eta.push (← gauss r)
  if tune == 0 then return eta
  let rows := zRows ps x0 y0
  let use := if tune == 1 then #[rows[0]!] else rows
  let nb := nullBasis use m
  if nb.isEmpty then return #[]
  let mut e : Array Float := Array.replicate m 0.0
  for v in nb do
    let g ← gauss r
    e := Array.ofFn (n := m) fun i => e[i]! + g*v[i]!
  let ne := Float.sqrt (dot e e)
  return e.map (· / ne * Float.sqrt m.toFloat)

def showPs (ps : Array Pos) : String := Id.run do
  let mut s := ""
  for p in ps do s := s ++ s!" {fx p.x} {fx p.y} {fx p.q}"
  return s

-- first-order prediction of the gap: 2 h |grad_u (y Z)(x0)| (u = (1/r_a, 1/r_b)), in log charges
def predGap (ps : Array Pos) (eta : Array Float) (x0 y0 h : Float) : Float := Id.run do
  -- dimensionless report: |grad_x (yZ)| only (the conversion to log charges is not done here)
  let rows := zRows ps x0 y0
  let z := dot rows[0]! eta; let zx := dot rows[1]! eta; let zy := dot rows[2]! eta
  return 2.0 * h * Float.sqrt ((y0*zx)^2 + (z + y0*zy)^2)

def modeGap (m n seed tune nr : Nat) : IO Unit := do
  let r ← IO.mkRef (UInt64.ofNat (seed * 7777 + 31))
  let hs : List Float := [0.3, 0.1, 0.03, 0.01, 0.003, 0.001]
  let mut cnt := 0
  for _ in [0:n] do
    let ps ← randCol r m
    let us := umbilics ps
    for (x0, y0) in us do
      if y0 < 0.3 || x0.abs > 6.0 then continue
      let eta ← tuneEta r ps x0 y0 tune
      if eta.isEmpty then continue
      cnt := cnt + 1
      let (al0, be0) := cmap ps x0 y0
      let j0 := jet {al := al0, be := be0, ps} x0 y0
      let mut s5 := 0.0
      for i in [0:ps.size] do
        let p := ps[i]!
        let r2 := (x0 - p.x)^2 + y0*y0
        s5 := s5 + p.q*eta[i]!*eta[i]! / (r2*r2*Float.sqrt r2)
      IO.println (s!"CONF {cnt} collinear{showPs ps} umbilic "
          ++ s!"{fx x0} {fx y0} eta {eta.toList.map fx} "
          ++ s!"pred mu/h^2 = -1.5 sum q eta^2/r^5 / " ++ s!"sc3 = {fx (-1.5*s5/j0.sc3)}")
      for h in hs do
        let ph := withH ps eta h
        let g := gapOf ph (x0, y0) (x0, -y0) nr
        IO.println (s!"  h {fx h}: ok {g.ok} muP {fx g.muP} "
            ++ s!"muM {fx g.muM} gap {fx g.gap} gap/h "
            ++ s!"{fx (g.gap/h)} gap/h^2 {fx (g.gap/(h*h))} "
            ++ s!"sizes {fx g.szP} {fx g.szM} pred(1st "
            ++ s!"order, x-grad) {fx (predGap ps eta x0 y0 h)}")
  IO.println s!"DONE {cnt} umbilic configurations"

-- hill-climb on the gap at fixed h, parameters xi, q, eta (all positives), from tuned starts
def modeClimb (m n seed nstep nr : Nat) (h : Float) (tune : Nat) : IO Unit := do
  let r ← IO.mkRef (UInt64.ofNat (seed * 7919 + 17))
  let mut best := 1e300
  let mut done := 0
  while done < n do
    let ps0 ← randCol r m
    let us := umbilics ps0
    if us.isEmpty then continue
    let (x0, y0) := us[0]!
    let eta ← tuneEta r ps0 x0 y0 tune
    if eta.isEmpty then continue
    done := done + 1
    let mut ps := withH ps0 eta h
    let mut g := gapOf ps (x0, y0) (x0, -y0) nr
    -- objective: gap if both lobes, else 1 + (deficit of margins) (to steer back)
    let score := fun (gg : Gap) => if gg.ok then gg.gap
        else 10.0 + (max 0.0 (-gg.muP)) + (max 0.0 (-gg.muM))
    let mut sc := score g
    let s0 := sc
    let mut step := 0.05
    for _ in [0:nstep] do
      let i := ((← rnd r) * m.toFloat).toUInt64.toNat
      let kind ← rnd r
      let p := ps[i]!
      let np : Pos ←
        if kind < 0.33 then pure {p with x := p.x + step*(← gauss r)}
        else if kind < 0.66 then pure {p with y := p.y + step*h*(← gauss r)}
        else pure {p with q := p.q * Float.exp (step*(← gauss r))}
      let ps2 := ps.set! i np
      let g2 := gapOf ps2 g.cP g.cM nr
      let sc2 := score g2
      if sc2 <= sc then
        ps := ps2; g := g2; sc := sc2; step := min 0.3 (step*1.3)
      else step := max 1e-6 (step*0.95)
      if sc < 0.0 then break
    IO.println (s!"climb {done}: gap {fx s0} -> {fx sc} "
        ++ s!" muP {fx g.muP} muM {fx g.muM} cP {fx g.cP.1} "
        ++ s!"{fx g.cP.2} cM {fx g.cM.1} {fx g.cM.2}")
    IO.println s!"  ps{showPs ps}"
    if sc < best then best := sc
    if sc < 0.0 then
      let (al, be) := cmap ps g.cP.1 g.cP.2
      let cfg : Cfg := {al, be, ps}
      IO.println s!"  OVERLAP; census at the charges of the plus centre: {showCfg cfg}"
      let _ ← confirm cfg 70 600 "   "
  IO.println s!"DONE best gap {fx best}"


-- show: h x0 y0 then triples (xi q eta)
def modeShow (args : List String) : IO Unit := do
  let h := parseF args[0]!
  let x0 := parseF args[1]!; let y0 := parseF args[2]!
  let rest := (args.drop 3).toArray.map parseF
  let mut ps : Array Pos := #[]
  for i in [0:rest.size/3] do ps := ps.push {x := rest[3*i]!, y := h*rest[3*i+2]!,
                                             q := rest[3*i+1]!}
  let g := gapOf ps (x0, y0) (x0, -y0) 360
  IO.println (s!"h {fx h}: ok {g.ok} muP {fx g.muP} muM "
      ++ s!"{fx g.muM} gap {fx g.gap} centres {fx g.cP.1} "
      ++ s!"{fx g.cP.2} | {fx g.cM.1} {fx g.cM.2} " ++ s!"sizes {fx g.szP} {fx g.szM}")
  let (a1, b1) := cmap ps g.cP.1 g.cP.2
  let (a2, b2) := cmap ps g.cM.1 g.cM.2
  IO.println (s!"  charges at centres: + {fx a1} {fx b1} "
      ++ s!"  - {fx a2} {fx b2}   image diameters "
      ++ s!"{fx g.dP} {fx g.dM} gap/diam {fx (g.gap / (max g.dP g.dM))}")

-- ------------------------------------------------------------------ line umbilics (boundary layer)
-- charges making s* a degenerate critical point of the axial function: A'(s*) = A''(s*) = 0
def lineCharges (ps : Array Pos) (s : Float) : Float × Float := Id.run do
  -- A(s) = sum q/|s - xi| - al/|s+1| - be/|s-1| ; derivatives of 1/|s - c|: -sg/d^2, 2/d^3 (d =
  -- |s-c|, sg = sign(s-c))

  let mut p1 := 0.0; let mut p2 := 0.0
  for p in ps do
    let d := (s - p.x).abs; let sg := if s > p.x then 1.0 else -1.0
    p1 := p1 + p.q*(-sg/(d*d)); p2 := p2 + p.q*(2.0/(d*d*d))
  let da := (s + 1.0).abs; let sa := if s > -1.0 then 1.0 else -1.0
  let db := (s - 1.0).abs; let sb := if s > 1.0 then 1.0 else -1.0
  -- al*(-sa/da^2) + be*(-sb/db^2) = p1 ; al*(2/da^3) + be*(2/db^3) = p2
  let a11 := -sa/(da*da); let a12 := -sb/(db*db); let a21 := 2.0/(da*da*da);
  let a22 := 2.0/(db*db*db)
  let det := a11*a22 - a12*a21
  return ((p1*a22 - a12*p2)/det, (a11*p2 - a21*p1)/det)

def bestLobe (ps : Array Pos) (s : Float) (sg h : Float) : Float × Float × Float := Id.run do
  let mut best := (s, sg*0.1*Float.sqrt h, -1e300)
  for c in [0.03, 0.1, 0.3, 1.0, 3.0] do
    let (x, y, m) := lobeCentre ps s (sg*c*Float.sqrt h) (8.0*Float.sqrt h) s
    if m > best.2.2 then best := (x, y, m)
  return best

def gapLine (ps : Array Pos) (s h : Float) (nr : Nat) : Gap := Id.run do
  let (px, py, _) := bestLobe ps s 1.0 h
  let (mx, my, _) := bestLobe ps s (-1.0) h
  return gapOf ps (px, py) (mx, my) nr

def randLineCfg (r : IO.Ref UInt64) (m : Nat) : IO (Array Pos × Float) := do
  let mut tries := 0
  while tries < 10000 do
    tries := tries + 1
    let ps ← randCol r m
    let s ← uni r (-3.0) 3.0
    let mut dmin := min (s+1.0).abs (s-1.0).abs
    for p in ps do dmin := min dmin (s - p.x).abs
    if dmin < 0.2 then continue
    let (al, be) := lineCharges ps s
    if al > 0.0 && be > 0.0 then return (ps, s)
  return (#[], 0.0)

-- eta with Z0(s*) = 0 (tune 1) or also Z0'(s*) = 0 (tune 2), Z on the axis
def tuneLine (r : IO.Ref UInt64) (ps : Array Pos) (s : Float) (tune : Nat) : IO (Array Float) := do
  let m := ps.size
  let mut eta : Array Float := #[]
  for _ in [0:m] do eta := eta.push (← gauss r)
  if tune == 0 then return eta
  let mut r0 : Array Float := #[]; let mut r1 : Array Float := #[]
  for p in ps do
    let d := (s - p.x).abs; let sg := if s > p.x then 1.0 else -1.0
    r0 := r0.push (p.q/(d*d*d)); r1 := r1.push (-3.0*p.q*sg/(d*d*d*d))
  let rows := if tune == 1 then #[r0] else #[r0, r1]
  let nb := nullBasis rows m
  if nb.isEmpty then return #[]
  let mut e : Array Float := Array.replicate m 0.0
  for v in nb do
    let g ← gauss r
    e := Array.ofFn (n := m) fun i => e[i]! + g*v[i]!
  let ne := Float.sqrt (dot e e)
  return e.map (· / ne * Float.sqrt m.toFloat)

def modeLine (m n seed tune nr : Nat) : IO Unit := do
  let r ← IO.mkRef (UInt64.ofNat (seed * 4441 + 7))
  for c in [0:n] do
    let (ps0, s) ← randLineCfg r m
    let eta ← tuneLine r ps0 s tune
    if eta.isEmpty then continue
    IO.println s!"LCONF {c} s* {fx s} collinear{showPs ps0} eta {eta.toList.map fx}"
    for h in [0.1, 0.03, 0.01, 0.003, 0.001] do
      let ps := withH ps0 eta h
      let g := gapLine ps s h nr
      IO.println (s!"  h {fx h}: ok {g.ok} muP {fx g.muP} "
          ++ s!"muM {fx g.muM} gap {fx g.gap} gap/h^2 " ++ s!"{fx (g.gap/(h*h))} imgdiam {fx g.dP} "
          ++ s!"{fx g.dM} gap/diam {fx (g.gap/(max g.dP g.dM))} "
          ++ s!"yP {fx g.cP.2} yM {fx g.cM.2}")

-- margin search for common charges: max over x+ of min(mu(x+), mu(x-)) with x- a critical point
-- near cM
def commonMax (ps : Array Pos) (cP cM : Float × Float)
    : Float × Float × Float × Float × Float := Id.run do
  let fn := fun (v : Array Float) => Id.run do
    if v[1]! <= 0.0 then return -1e300
    let mp := kMargin ps v[0]! v[1]!
    let (al, be) := cmap ps v[0]! v[1]!
    let c : Cfg := {al, be, ps}
    match newton c cM.1 cM.2 1e4 with
    | none => return -1e300
    | some (x, y) =>
      if y >= 0.0 then return -1e300
      let j := jet c x y
      let mm := (0.0 - lmax j)/j.sc3
      return min mp mm
  let mut best := (#[cP.1, cP.2], fn #[cP.1, cP.2])
  for st in [0.3, 0.1, 0.03, 0.01] do
    let (v, f) := nmMax fn best.1 (st*cP.2.abs) 400
    if f > best.2 then best := (v, f)
  let (al, be) := cmap ps best.1[0]! best.1[1]!
  return (best.1[0]!, best.1[1]!, best.2, al, be)

def modeLClimb (m n seed nstep nr : Nat) (h : Float) (tune : Nat) : IO Unit := do
  let r ← IO.mkRef (UInt64.ofNat (seed * 6007 + 3))
  let mut best := 1e300
  let mut done := 0
  while done < n do
    let (ps0, s) ← randLineCfg r m
    let eta ← tuneLine r ps0 s tune
    if eta.isEmpty then continue
    let mut ps := withH ps0 eta h
    let mut g := gapLine ps s h nr
    if !g.ok then continue
    done := done + 1
    let score := fun (gg : Gap) => if gg.ok then gg.gap / (max gg.dP gg.dM) else 1e6
    let mut sc := score g
    let s0 := sc
    let mut step := 0.05
    for _ in [0:nstep] do
      let i := ((← rnd r) * m.toFloat).toUInt64.toNat
      let kind ← rnd r
      let p := ps[i]!
      let np : Pos ←
        if kind < 0.33 then pure {p with x := p.x + step*(← gauss r)}
        else if kind < 0.66 then pure {p with y := p.y + step*h*(← gauss r)}
        else pure {p with q := p.q * Float.exp (step*(← gauss r))}
      let ps2 := ps.set! i np
      let g2 := gapOf ps2 g.cP g.cM nr
      let sc2 := score g2
      if sc2 <= sc then
        ps := ps2; g := g2; sc := sc2; step := min 0.3 (step*1.3)
      else step := max 1e-6 (step*0.95)
      if sc < 0.0 then break
    IO.println (s!"lclimb {done}: gap/diam {fx s0} -> {fx sc} "
        ++ s!"gap {fx g.gap} diam {fx g.dP} {fx g.dM} "
        ++ s!"muP {fx g.muP} muM {fx g.muM} cP {fx g.cP.1} "
        ++ s!"{fx g.cP.2} cM {fx g.cM.1} {fx g.cM.2}")
    IO.println s!"  ps{showPs ps}"
    if sc < best then best := sc
    if sc < 0.0 then
      let (x, y, v, al, be) := commonMax ps g.cP g.cM
      IO.println s!"  OVERLAP; common-charge margin {fx v} at {fx x} {fx y}"
      if v > 0.0 then
        let cfg : Cfg := {al, be, ps}
        IO.println s!"  {showCfg cfg}"
        let _ ← confirm cfg 70 600 "   "
  IO.println s!"DONE best gap/diam {fx best}"


-- third derivative of the axial function at s for the line charges of s
def axialA3 (ps : Array Pos) (s : Float) : Float := Id.run do
  let (al, be) := lineCharges ps s
  let d3 := fun (q c : Float) => let d := (s - c).abs; let sg := if s > c then 1.0
      else -1.0; q * (-6.0*sg/(d*d*d*d))
  let mut a3 := d3 (-al) (-1.0) + d3 (-be) 1.0
  for p in ps do a3 := a3 + d3 p.q p.x
  -- normalise by the size of one term
  let mut sc := 0.0
  for p in ps do sc := sc + p.q / ((s-p.x).abs^4)
  sc := sc + al/((s+1.0).abs^4) + be/((s-1.0).abs^4)
  return a3 / sc


def findS2 (ps : Array Pos) (s0 : Float) : Float := Id.run do
  -- secant on A3 near s0
  let mut a := s0 - 0.01; let mut b := s0 + 0.01
  let mut fa := axialA3 ps a; let mut fb := axialA3 ps b
  for _ in [0:60] do
    if fb == fa then break
    let c := b - fb*(b - a)/(fb - fa)
    a := b; fa := fb; b := c; fb := axialA3 ps b
    if fb.abs < 1e-15 then break
  return b

def zVec (ps : Array Pos) (s : Float) : Array Float := Id.run do
  let mut r0 : Array Float := #[]
  for p in ps do
    let d := (s - p.x).abs
    r0 := r0.push (p.q/(d*d*d))
  return r0

-- zscan h s0 t1,t2,... then triples (xi q eta)
def modeZscan (args : List String) : IO Unit := do
  let h := parseF args[0]!
  let s0 := parseF args[1]!
  let ts := (args[2]!.splitOn ",").map parseF
  let rest := (args.drop 3).toArray.map parseF
  let mut ps0 : Array Pos := #[]
  let mut eta : Array Float := #[]
  for i in [0:rest.size/3] do
    ps0 := ps0.push {x := rest[3*i]!, y := 0.0, q := rest[3*i+1]!}
    eta := eta.push rest[3*i+2]!
  let s := findS2 ps0 s0
  let r0 := zVec ps0 s
  let n2 := dot r0 r0
  IO.println s!"s** {fx s} A3 {fx (axialA3 ps0 s)} Z0(eta) {fx (dot r0 eta)}"
  for t in ts do
    let e2 := Array.ofFn (n := eta.size) fun i => eta[i]! + (t - dot r0 eta) * r0[i]! / n2
    let ps := withH ps0 e2 h
    let g := gapLine ps s h 360
    IO.println (s!"t {fx t} (Z0 = t, Z0/sqrt h = {fx (t/Float.sqrt h)}): "
        ++ s!"ok {g.ok} muP {fx g.muP} muM {fx g.muM} "
        ++ s!"gap {fx g.gap} diam {fx g.dP} {fx g.dM} "
        ++ s!"gap/diam {fx (g.gap/(max g.dP g.dM))}")


-- ------------------------------------------ climb at the higher line umbilic (A' = A'' = A''' = 0)
structure HU where
  ps0 : Array Pos     -- collinear base
  eta : Array Float
  t : Float           -- Z0 offset
deriving Inhabited

def huBuild (u : HU) (h : Float) (sGuess : Float) : Option (Array Pos × Float) := Id.run do
  let s := findS2 u.ps0 sGuess
  if s.isNaN || (s - sGuess).abs > 0.5 then return none
  let (al, be) := lineCharges u.ps0 s
  if !(al > 0.0 && be > 0.0) then return none
  for p in u.ps0 do
    if (p.x - s).abs < 0.05 then return none
  if (s+1.0).abs < 0.05 || (s-1.0).abs < 0.05 then return none
  let r0 := zVec u.ps0 s
  let n2 := dot r0 r0
  let e2 := Array.ofFn (n := u.eta.size) fun i => u.eta[i]! + (u.t - dot r0 u.eta) * r0[i]! / n2
  return some (withH u.ps0 e2 h, s)

def huScore (u : HU) (h : Float) (sGuess : Float) (nr : Nat) : Float × Float × Gap := Id.run do
  match huBuild u h sGuess with
  | none => return (1e9, sGuess, default)
  | some (ps, s) =>
    let g := gapLine ps s h nr
    if !g.ok then return (1e6, s, g)
    return (g.gap / (max g.dP g.dM), s, g)

def findS2grid (ps : Array Pos) : Array Float := Id.run do
  let mut out : Array Float := #[]
  let n := 600
  let mut prev := 0.0; let mut prevS := 0.0
  for i in [0:n] do
    let s := -4.0 + 8.0*(i.toFloat + 0.5)/n.toFloat
    let v := axialA3 ps s
    let (al, be) := lineCharges ps s
    if i > 0 && prev*v < 0.0 && al > 0.0 && be > 0.0 && !v.isNaN && !prev.isNaN then
      out := out.push (findS2 ps ((s + prevS)/2.0))
    prev := v; prevS := s
  return out

def modeHClimb (m n seed nstep nr : Nat) (h : Float) : IO Unit := do
  let r ← IO.mkRef (UInt64.ofNat (seed * 3571 + 13))
  let mut done := 0
  let mut tries := 0
  let mut best := 1e300
  while done < n && tries < 50*n do
    tries := tries + 1
    let ps0 ← randCol r m
    let ss := findS2grid ps0
    if ss.isEmpty then continue
    let s0 := ss[0]!
    let eta ← tuneLine r ps0 s0 1
    if eta.isEmpty then continue
    let mut u : HU := {ps0, eta, t := 0.0}
    let (sc0, s1, g0) := huScore u h s0 nr
    if sc0 >= 1e5 then continue
    done := done + 1
    let mut sc := sc0; let mut s := s1; let mut g := g0
    let mut step := 0.03
    for _ in [0:nstep] do
      let kind ← rnd r
      let i := ((← rnd r) * m.toFloat).toUInt64.toNat
      let gg ← gauss r
      let u2 : HU :=
        if kind < 0.3 then {u with ps0 := u.ps0.set! i {u.ps0[i]! with x := u.ps0[i]!.x + step*gg}}
        else if kind < 0.6 then
          {u with ps0 := u.ps0.set! i {u.ps0[i]! with q := u.ps0[i]!.q * Float.exp (step*gg)}}
        else if kind < 0.9 then {u with eta := u.eta.set! i (u.eta[i]! + step*gg)}
        else {u with t := u.t + step*h*gg}
      let (sc2, s2, g2) := huScore u2 h s nr
      if sc2 <= sc then
        u := u2; sc := sc2; s := s2; g := g2; step := min 0.3 (step*1.3)
      else step := max 1e-6 (step*0.95)
      if sc < 0.0 then break
    IO.println (s!"hclimb {done}: gap/diam {fx sc0} -> "
        ++ s!"{fx sc}  s** {fx s} t {fx u.t} gap {fx g.gap} "
        ++ s!"diam {fx g.dP} {fx g.dM} muP {fx g.muP} muM {fx g.muM}")
    IO.println s!"  base{showPs u.ps0} eta {u.eta.toList.map fx}"
    (← IO.getStdout).flush
    if sc < best then best := sc
    if sc < 0.0 then
      match huBuild u h s with
      | none => pure ()
      | some (ps, _) =>
        let (x, y, v, al, be) := commonMax ps g.cP g.cM
        IO.println s!"  OVERLAP; common-charge margin {fx v} at {fx x} {fx y}"
        let cfg : Cfg := {al, be, ps}
        IO.println s!"  {showCfg cfg}"
        if v > 0.0 then
          let _ ← confirm cfg 70 600 "   "
  IO.println s!"DONE best gap/diam {fx best} after {done} climbs"


def modeHScan (m n seed nr : Nat) : IO Unit := do
  let r ← IO.mkRef (UInt64.ofNat (seed * 2713 + 19))
  let mut done := 0
  let mut tries := 0
  let mut cmin := 1e300
  let mut nOk := 0
  while done < n && tries < 100*n do
    tries := tries + 1
    let ps0 ← randCol r m
    let ss := findS2grid ps0
    if ss.isEmpty then continue
    let s0 := ss[((← rnd r) * ss.size.toFloat).toUInt64.toNat]!
    let eta ← tuneLine r ps0 s0 1
    if eta.isEmpty then continue
    done := done + 1
    let u : HU := {ps0, eta, t := 0.0}
    let mut line := s!"HS {done} s** {fx s0}:"
    let mut cs : Array Float := #[]
    for h in [1e-3, 1e-4] do
      let (sc, _, g) := huScore u h s0 nr
      line := line ++ (s!" h {fx h} gap/diam {fx sc} c=gap/diam/sqrt(h) "
          ++ s!"{fx (sc/Float.sqrt h)} muP {fx g.muP} muM {fx g.muM} |")
      if sc < 1e5 then cs := cs.push (sc/Float.sqrt h)
    IO.println line
    if cs.size == 2 then
      nOk := nOk + 1
      if cs[1]! < cmin then
        cmin := cs[1]!
        IO.println s!"  new least c {fx cmin}: base{showPs ps0} eta {eta.toList.map fx}"
  IO.println s!"DONE {done} higher line umbilics, both lobes at both h in {nOk}, least c {fx cmin}"
-- --------------------------------------------------------- T1 and (GK), one-sided, extreme regimes
-- Positives in H- (y < 0); K = {x in H+ : Hess f_{F(x)}(x) < 0}.
-- (GK): x1, x2 in K  =>  f_{F(x1)}(x2) <= f_{F(x1)}(x1).
-- T1: for x1 in K the function f_{F(x1)} has no other nondegenerate maximum in H+ (tested by
--     Newton from every sampled point of K, then by census for any hit).

def genPos (r : IO.Ref UInt64) (regime : Nat) (centres : Array (Float × Float)) : IO Pos := do
  let reg ← if regime == 5 then pure (((← rnd r) * 5.0).toUInt64.toNat) else pure regime
  match reg with
  | 1 => -- flat: within 1e-3 of the line
    return {x := ← uni r (-3.0) 3.0, y := -(← logu r 1e-7 1e-3), q := ← logu r 0.1 10.0}
  | 2 => -- charge ratios up to 1e6
    return {x := ← uni r (-3.0) 3.0, y := -(← logu r 0.01 3.0), q := ← logu r 1e-6 1.0}
  | 3 => -- far
    let rad ← logu r 10.0 1000.0
    let th ← uni r 0.02 (cPi - 0.02)
    return {x := rad*Float.cos th, y := -rad*Float.sin th, q := ← logu r 0.1 1000.0}
  | 4 => -- cluster
    let k := ((← rnd r) * centres.size.toFloat).toUInt64.toNat
    let c := centres[k]!
    let rad ← logu r 1e-4 0.1
    let th ← uni r 0.0 (2.0*cPi)
    let y := min (-1e-7) (c.2 + rad*Float.sin th)
    return {x := c.1 + rad*Float.cos th, y, q := ← logu r 0.1 10.0}
  | _ =>
    return {x := ← uni r (-3.0) 3.0, y := -(← logu r 0.05 3.0), q := ← logu r 0.1 10.0}

def genOne (r : IO.Ref UInt64) (regime m : Nat) : IO (Array Pos) := do
  let nc := 1 + ((← rnd r) * 3.0).toUInt64.toNat
  let mut centres : Array (Float × Float) := #[]
  for _ in [0:nc] do centres := centres.push (← uni r (-3.0) 3.0, -(← logu r 0.003 2.0))
  let mut ps : Array Pos := #[]
  for _ in [0:m] do ps := ps.push (← genPos r regime centres)
  return ps

structure KP where
  x : Float
  y : Float
  al : Float
  be : Float
  p : Float
  ua : Float
  ub : Float
  mu : Float
deriving Inhabited

def mkKP (ps : Array Pos) (x y : Float) : KP :=
  let (al, be) := cmap ps x y
  let j := jet {al, be, ps} x y
  { x, y, al, be, p := posPot ps x y, ua := 1.0/Float.sqrt ((x+1.0)^2 + y*y),
    ub := 1.0/Float.sqrt ((x-1.0)^2 + y*y), mu := (0.0 - lmax j)/j.sc3 }

-- sample candidate points in H+ and keep the points of K
def sampleK (r : IO.Ref UInt64) (ps : Array Pos) (ncand cap : Nat)
    (cents : Array (Float × Float) := #[]) (hsc : Float := 1.0) : IO (Array KP) := do
  let mut L := 3.0
  for p in ps do L := max L (Float.sqrt (p.x*p.x + p.y*p.y))
  let mut out : Array KP := #[]
  for _ in [0:ncand] do
    if out.size >= cap then break
    let kind0 ← rnd r
    let kind := if cents.isEmpty then kind0 else kind0 * 2.0 - 1.0
    let (x, y) ← do
      if kind < 0.0 then
        let c := cents[((← rnd r) * cents.size.toFloat).toUInt64.toNat]!
        let rad ← logu r (1e-3*hsc) (30.0*hsc)
        let th ← uni r 0.0 (2.0*cPi)
        pure (c.1 + rad*Float.cos th, c.2 + rad*Float.sin th)
      else if kind < 0.35 then
        let rad ← logu r 1e-3 (2.0*L)
        let th ← uni r 0.0 cPi
        pure (rad*Float.cos th, rad*Float.sin th)
      else if kind < 0.7 then
        let k := ((← rnd r) * ps.size.toFloat).toUInt64.toNat
        let p := ps[k]!
        let rad ← logu r (1e-3*p.y.abs) (20.0*p.y.abs + 0.1)
        let th ← uni r 0.0 (2.0*cPi)
        pure (p.x + rad*Float.cos th, -p.y + rad*Float.sin th)
      else if kind < 0.85 then
        let rad ← logu r 1e-4 2.0
        let th ← uni r 0.0 cPi
        let c := if (← rnd r) < 0.5 then -1.0 else 1.0
        pure (c + rad*Float.cos th, rad*Float.sin th)
      else
        pure (← uni r (-L) L, ← logu r 1e-6 L)
    if y <= 0.0 then continue
    let mu := kMargin ps x y
    if mu > 0.0 then out := out.push (mkKP ps x y)
  return out

def gkVal (a b : KP) : Float :=
  -- f_{F(a)}(b) - f_{F(a)}(a), normalised
  let fb := b.p - a.al*b.ua - a.be*b.ub
  let fa := a.p - a.al*a.ua - a.be*a.ub
  (fb - fa) / (a.p + a.al*a.ua + a.be*a.ub)

def glX : Array Float := #[0.1834346424956498, 0.5255324099163290, 0.7966664774136267,
    0.9602898564975363]
def glW : Array Float := #[0.3626837833783620, 0.3137066458778873, 0.2223810344533745,
    0.1012285362903763]

-- f_{F(a)}(b) - f_{F(a)}(a) by composite Gauss-Legendre quadrature of the gradient (no
-- cancellation)
def gkQ (ps : Array Pos) (a b : KP) : Float := Id.run do
  let c : Cfg := {al := a.al, be := a.be, ps}
  let dx := b.x - a.x; let dy := b.y - a.y
  let nsub := 6
  let mut s := 0.0
  for k in [0:nsub] do
    for i in [0:4] do
      for sg in [1.0, -1.0] do
        let t := (k.toFloat + 0.5 + sg*0.5*glX[i]!)/nsub.toFloat
        let j := jet c (a.x + t*dx) (a.y + t*dy)
        s := s + glW[i]! * 0.5 / nsub.toFloat * (j.gx*dx + j.gy*dy)
  return s / (a.p + a.al*a.ua + a.be*a.ub)

def gkNormQ (ps : Array Pos) (a b : KP) : Float :=
  let du := ((a.ua - b.ua)^2 + (a.ub - b.ub)^2) / (a.ua*a.ua + a.ub*a.ub)
  gkQ ps a b / (du + 1e-300)

def gkNorm (a b : KP) : Float :=
  let du := ((a.ua - b.ua)^2 + (a.ub - b.ub)^2) / (a.ua*a.ua + a.ub*a.ub)
  gkVal a b / (du + 1e-300)

def showOne (ps : Array Pos) : String := Id.run do
  let mut s := ""
  for p in ps do s := s ++ s!" {fx p.x} {fx p.y} 0 {fx p.q}"
  return s

-- hill-climb on the GK violation over (x1, x2), both kept in K
def gkClimb (r : IO.Ref UInt64) (ps : Array Pos) (a0 b0 : KP) (nstep : Nat) : IO
    (KP × KP × Float) := do
  let mut a := a0; let mut b := b0
  let mut v := gkNormQ ps a b
  let mut step := 0.1
  for _ in [0:nstep] do
    let which ← rnd r
    let sa := step * a.y; let sb := step * b.y
    let g1 ← gauss r; let g2 ← gauss r
    let a2 := if which < 0.5 then mkKP ps (a.x + sa*g1) (a.y + sa*g2) else a
    let b2 := if which >= 0.5 then mkKP ps (b.x + sb*g1) (b.y + sb*g2) else b
    if a2.y > 0.0 && b2.y > 0.0 && a2.mu > 0.0 && b2.mu > 0.0 then
      let v2 := gkNormQ ps a2 b2
      if v2 >= v then a := a2; b := b2; v := v2; step := min 0.5 (step*1.3)
      else step := max 1e-8 (step*0.95)
    else step := max 1e-8 (step*0.95)
  return (a, b, gkQ ps a b)

def mainOne (regime nconf seed mlo mhi ncand cap nt1 : Nat) : IO Unit := do
  let r ← IO.mkRef (UInt64.ofNat (seed * 9973 + regime*101 + 5))
  let mut nWithK := 0; let mut nK := 0; let mut nPairs := 0
  let mut worst := -1e300
  let mut t1Tests := 0; let mut t1Hits := 0
  let mut gkFail := 0
  for ci in [0:nconf] do
    let m := mlo + ((← rnd r) * (mhi - mlo + 1).toFloat).toUInt64.toNat
    let ps ← genOne r (if regime >= 6 then 1 else regime) m
    let hsc0 := ps.foldl (fun a p => max a p.y.abs) 0.0
    let cents := if regime == 6 then umbilics (ps.map fun p => {p with y := 0.0})
      else if regime == 7 then
        (findS2grid (ps.map fun p => {p with y := 0.0})).map (fun s => (s, 0.3*Float.sqrt hsc0))
      else #[]
    let hsc := if regime == 7 then Float.sqrt hsc0 else hsc0
    if regime >= 6 then
      IO.println s!"conf {ci}: {cents.size} collinear umbilics, max height {fx hsc}"
    let ks ← sampleK r ps ncand cap cents hsc
    if ks.isEmpty then continue
    nWithK := nWithK + 1; nK := nK + ks.size
    -- GK over all pairs
    let mut wv := -1e300; let mut wi := 0; let mut wk := 0
    for i in [0:ks.size] do
      for k in [0:ks.size] do
        if i != k then
          let v := gkVal ks[i]! ks[k]!
          nPairs := nPairs + 1
          if v > wv then wv := v; wi := i; wk := k
    -- refine the worst pair (raw) and the worst pair in the normalised measure
    let mut ni := 0; let mut nk := 0; let mut nv := -1e300
    for i in [0:ks.size] do
      for k in [0:ks.size] do
        if i != k then
          let v := gkNormQ ps ks[i]! ks[k]!
          if v > nv then nv := v; ni := i; nk := k
    let (a, b, v0) ← if ks.size >= 2 then gkClimb r ps ks[ni]! ks[nk]! 600
        else pure (ks[0]!, ks[0]!, -1e300)
    let v := max v0 wv
    let _ := wi; let _ := wk
    if ks.size >= 2 then
      IO.println (s!"  normalised GK: sampled max {fx nv}, "
          ++ s!"after climb {fx (gkNormQ ps a b)} raw "
          ++ s!"{fx v0} at {fx a.x} {fx a.y} | {fx b.x} {fx b.y}")
    if v > worst then worst := v
    if v > 1e-12 then
      gkFail := gkFail + 1
      IO.println s!"GK-FAIL conf {ci} m {m} value {fx v} x1 {fx a.x} {fx a.y} x2 {fx b.x} {fx b.y}"
      IO.println s!"  CFG -1 0 0 {fx (-a.al)} 1 0 0 {fx (-a.be)}{showOne ps}"
    -- T1: Newton from every K sample for the charges of a few x1
    let mut hitsHere := 0
    for t in [0:min nt1 ks.size] do
      let idx := (t * ks.size) / (min nt1 ks.size)
      let a := ks[idx]!
      let c : Cfg := {al := a.al, be := a.be, ps}
      t1Tests := t1Tests + 1
      let mut found : Array (Float × Float) := #[(a.x, a.y)]
      for b in ks do
        match newton c b.x b.y 1e6 with
        | none => pure ()
        | some (x, y) =>
          if y > 0.0 && !(found.any fun q => (q.1-x).abs +
              (q.2-y).abs < 1e-7*(1.0 + x.abs + y.abs)) then
            let j := jet c x y
            found := found.push (x, y)
            if lmax j < 0.0 then
              hitsHere := hitsHere + 1
              IO.println (s!"T1-CANDIDATE conf {ci} second maximum "
                  ++ s!"at {fx x} {fx y} (first {fx a.x} {fx a.y})")
              IO.println s!"  {showCfg c}"
              let _ ← confirm c 70 600 "   "
    t1Hits := t1Hits + hitsHere
    if ci % 20 == 0 then
      IO.println (s!"conf {ci} m {m} K-points {ks.size} worst "
          ++ s!"GK here {fx v} (pair {fx a.x} {fx a.y} | {fx b.x} {fx b.y})")
  IO.println (s!"DONE regime {regime} m {mlo}..{mhi}: "
      ++ s!"configurations {nconf}, with K {nWithK}, " ++ s!"K points {nK}, pairs {nPairs}, worst "
      ++ s!"normalised GK value {fx worst}, GK failures "
      ++ s!"{gkFail}, T1 Newton tests {t1Tests}, T1 candidates {t1Hits}")

def run (args : List String) : IO Unit := do
  match args.map String.toNat! with
  | [regime, nconf, seed, mlo, mhi, ncand, cap, nt1] =>
      mainOne regime nconf seed mlo mhi ncand cap nt1
  | _ => IO.println "usage: one REGIME NCONF SEED MLO MHI NCAND CAP NT1"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.One3

open Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.One3 in
/-- Entry point: `One3.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
