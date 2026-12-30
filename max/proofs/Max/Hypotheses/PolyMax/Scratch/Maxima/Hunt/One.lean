/-! # T1 and (GK) in extreme one-sided regimes, first round (Lean `Float`, evidence only)

`one REGIME NCONF SEED MLO MHI NCAND CAP NT1`: NCONF random one-sided configurations (positives
in H-, m from MLO to MHI) of the regime (0 base, 1 flat, 2 charge ratios, 3 far sites,
4 clusters, 5 mixed), the crest region K in H+ sampled from NCAND candidates (at most CAP
points), every pair tested for (GK) and the worst pair climbed, and T1 tested by Newton from
every sampled point for NT1 points x1. It ends with a line `DONE regime ...` with the counts.

Claim backed: F-4, first round (report 4.2 and 6.2: `one REGIME 200 SEED 2 10 NCAND 200 6`, for
REGIME = 0 ... 5; seeds and NCAND not recorded). The checker recounted the DONE lines of these
runs (`out/one_r*.txt`): 974 configurations with K, not 1174. This is the hunter's first build
(`One.lean` of `max.uSr7SBPg`, binary `one`), with the first Newton (2 iterates below the
tolerance); `One3.lean` is the later version with the polished Newton and regime 7.

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/one.c Max/Hypotheses/PolyMax/Scratch/Maxima/Hunt/One.lean` and
`leanc -O2 $TMPDIR/one.c -o $TMPDIR/one` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.One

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
def sampleK (r : IO.Ref UInt64) (ps : Array Pos) (ncand cap : Nat) : IO (Array KP) := do
  let mut L := 3.0
  for p in ps do L := max L (Float.sqrt (p.x*p.x + p.y*p.y))
  let mut out : Array KP := #[]
  for _ in [0:ncand] do
    if out.size >= cap then break
    let kind ← rnd r
    let (x, y) ← do
      if kind < 0.35 then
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
  let mut v := gkNorm a b
  let mut step := 0.1
  for _ in [0:nstep] do
    let which ← rnd r
    let sa := step * a.y; let sb := step * b.y
    let g1 ← gauss r; let g2 ← gauss r
    let a2 := if which < 0.5 then mkKP ps (a.x + sa*g1) (a.y + sa*g2) else a
    let b2 := if which >= 0.5 then mkKP ps (b.x + sb*g1) (b.y + sb*g2) else b
    if a2.y > 0.0 && b2.y > 0.0 && a2.mu > 0.0 && b2.mu > 0.0 then
      let v2 := gkNorm a2 b2
      if v2 >= v then a := a2; b := b2; v := v2; step := min 0.5 (step*1.3)
      else step := max 1e-8 (step*0.95)
    else step := max 1e-8 (step*0.95)
  return (a, b, gkVal a b)

def mainOne (regime nconf seed mlo mhi ncand cap nt1 : Nat) : IO Unit := do
  let r ← IO.mkRef (UInt64.ofNat (seed * 9973 + regime*101 + 5))
  let mut nWithK := 0; let mut nK := 0; let mut nPairs := 0
  let mut worst := -1e300
  let mut t1Tests := 0; let mut t1Hits := 0
  let mut gkFail := 0
  for ci in [0:nconf] do
    let m := mlo + ((← rnd r) * (mhi - mlo + 1).toFloat).toUInt64.toNat
    let ps ← genOne r regime m
    let ks ← sampleK r ps ncand cap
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
          let v := gkNorm ks[i]! ks[k]!
          if v > nv then nv := v; ni := i; nk := k
    let (a, b, v0) ← if ks.size >= 2 then gkClimb r ps ks[ni]! ks[nk]! 600
        else pure (ks[0]!, ks[0]!, -1e300)
    let v := max v0 wv
    let _ := wi; let _ := wk
    if ks.size >= 2 then
      IO.println (s!"  normalised GK: sampled max {fx nv}, "
          ++ s!"after climb {fx (gkNorm a b)} raw {fx v0} "
          ++ s!"at {fx a.x} {fx a.y} | {fx b.x} {fx b.y}")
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

end Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.One

open Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.One in
/-- Entry point: `One.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
