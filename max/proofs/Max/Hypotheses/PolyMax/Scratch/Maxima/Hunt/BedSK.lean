/-! # Prescribed maxima from a test bed, SK margin (Lean `Float`, evidence only)

`bedsSK BEDFILE MODE NEXTRA NRES NSTEP SEED`: reads a test bed (rows `x y z q` or a `CFG` line,
normalised to a = (-1, 0), b = (1, 0)), prints its census, and searches as `Search*.lean`.
MODE 2: the M_B maxima of the bed (side B) and one light saddle of side B are prescribed (target
M_B + 1 on side B, against (S2)), with NEXTRA extra positives on side A and the positives of
side B kept on side B. MODE 1: the M_B maxima plus one point on side A (an (S1) target).

Claim backed: F-3 (report section 3, "from the beds"): `bedsSK $R/beds/gadD_m3.txt 2 6 8 8000 SEED`
and the like on `gadD_m2`, `m3c5`, `m4c7`; the commands and seeds are in `run3.sh` and
`run4.sh` of the source. 0 candidates. The checker found the closest near miss
(`records/bednm.txt`, from `bedsSK` on `m3c5`) degenerate.

Built by the hunter from `Lib.lean` (first version, 2 Newton iterates), `Pre.lean`, `FlagSK.lean`,
`SearchCore.lean`, `BedSCore.lean` and `BedSMain.lean` of `max.uSr7SBPg` (the file `BedSK.lean`,
binary `bedsSK`).

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/b.c Max/Hypotheses/PolyMax/Scratch/Maxima/Hunt/BedSK.lean` and
`leanc -O2 $TMPDIR/b.c -o $TMPDIR/bedsSK` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.BedSK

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
-- ------------------------------------------------------------------ outer search over geometry
-- usage: search PSIDES XSIDES NRESTART NSTEP SEED HS [HPOW] [CONF]
-- PSIDES: one char per positive site ('+', '-', '0' = free); XSIDES: one char per prescribed
-- maximum.
--   HS: scale of the initial heights of the positives (1 = generic, 1e-2 = near collinear).
--   HPOW: the objective is divided by (max_k |y_k|)^HPOW (0 = plain); only used for steering.
def sideOk (ch : Char) (y : Float) : Bool :=
  if ch == '+' then y > 0.0 else if ch == '-' then y < 0.0 else true

def negGap : Float := 0.05

def admissible (ps xs : List Char) (dmin dx : Float) (g : Geo) : Bool := Id.run do
  let n := g.px.size
  for i in [0:n] do
    if !(sideOk ps[i]! g.py[i]!) then return false
    if g.px[i]!.abs > 30.0 || g.py[i]!.abs > 30.0 then return false
  for i in [0:g.xx.size] do
    if !(sideOk xs[i]! g.xy[i]!) then return false
    if g.xy[i]!.abs < 1e-9 then return false
    if g.xx[i]!.abs > 30.0 || g.xy[i]!.abs > 30.0 then return false
  -- distinct points
  let mut pts : Array (Float × Float) := #[(-1.0,0.0),(1.0,0.0)]
  for i in [0:n] do pts := pts.push (g.px[i]!, g.py[i]!)
  for i in [0:g.xx.size] do pts := pts.push (g.xx[i]!, g.xy[i]!)
  for a in [0:pts.size] do
    for b in [a+1:pts.size] do
      let d := Float.sqrt ((pts[a]!.1-pts[b]!.1)^2 + (pts[a]!.2-pts[b]!.2)^2)
      let lim := if a >= 2 + n && b >= 2 + n then dx else if a < 2 && b >= 2 && b < 2 + n
          then max dmin negGap else dmin
      if d < lim then return false
  return true

def hmax (g : Geo) : Float := g.py.foldl (fun a y => max a y.abs) 0.0

def evalGeo (g : Geo) (cprev : Array Float) (full : Bool := false)
    : Array Float × Float := Id.run do
  let p := mkPre g
  let s0 := if cprev.size == p.n then p.nb.map (fun v => dot v cprev) else #[]
  let (s, v) := if full || s0.isEmpty then inner p s0 else inner p s0 1 24
  return (combo p s, v)

def nearest (g : Geo) (isX : Bool) (i : Nat) : Float := Id.run do
  let (x, y) := if isX then (g.xx[i]!, g.xy[i]!) else (g.px[i]!, g.py[i]!)
  let mut d := Float.sqrt ((x+1.0)^2 + y*y)
  d := min d (Float.sqrt ((x-1.0)^2 + y*y))
  for j in [0:g.px.size] do
    if isX || j != i then d := min d (Float.sqrt ((x-g.px[j]!)^2 + (y-g.py[j]!)^2))
  for j in [0:g.xx.size] do
    if !isX || j != i then d := min d (Float.sqrt ((x-g.xx[j]!)^2 + (y-g.xy[j]!)^2))
  return d

def randSide (r : IO.Ref UInt64) (ch : Char) : IO Float := do
  if ch == '+' then return 1.0
  if ch == '-' then return -1.0
  return (if (← rnd r) < 0.5 then 1.0 else -1.0)

def initGeo (r : IO.Ref UInt64) (ps xs : List Char) (hs : Float) : IO Geo := do
  let mut px : Array Float := #[]; let mut py : Array Float := #[]
  for ch in ps do
    px := px.push (← uni r (-3.0) 3.0)
    py := py.push ((← randSide r ch) * hs * (← logu r 0.05 3.0))
  let mut xx : Array Float := #[]; let mut xy : Array Float := #[]
  for ch in xs do
    xx := xx.push (← uni r (-2.5) 2.5)
    xy := xy.push ((← randSide r ch) * (← logu r 0.2 3.0))
  return {px, py, xx, xy}

def perturb (r : IO.Ref UInt64) (g : Geo) (step : Float) : IO Geo := do
  let n := g.px.size; let k := g.xx.size
  let mut h := g
  let r1 ← rnd r
  let r2 ← rnd r
  let nmove := if r1 < 0.2 then n + k else 1 + (r2 * 2.0).toUInt64.toNat
  for _ in [0:nmove] do
    let t := ((← rnd r) * (n + k).toFloat).toUInt64.toNat
    let isX := t >= n
    let i := if isX then t - n else t
    let sc := min 1.0 (nearest g isX i)
    let mult := (← rnd r) < 0.3
    if isX then
      if mult then
        h := {h with xy := h.xy.set! i (h.xy[i]! * Float.exp (step * (← gauss r)))}
      else
        h := {h with xx := h.xx.set! i (h.xx[i]! + step*sc*(← gauss r)),
                     xy := h.xy.set! i (h.xy[i]! + step*sc*(← gauss r))}
    else
      if mult then
        h := {h with py := h.py.set! i (h.py[i]! * Float.exp (step * (← gauss r)))}
      else
        h := {h with px := h.px.set! i (h.px[i]! + step*sc*(← gauss r)),
                     py := h.py.set! i (h.py[i]! + step*sc*(← gauss r))}
  return h

def mainSearch (args : List String) : IO Unit := do
  let ps := args[0]!.toList
  let xs := args[1]!.toList
  let nres := args[2]!.toNat!
  let nstep := args[3]!.toNat!
  let seed := args[4]!.toNat!
  let hs := parseF args[5]!
  let hpow := if args.length > 6 then parseF args[6]! else 0.0
  let dmin := if args.length > 7 then parseF args[7]! else 1e-3
  let dx := if args.length > 8 then parseF args[8]! else 3e-2
  let r ← IO.mkRef (UInt64.ofNat (seed * 1000003 + 977))
  let mut globalBest := -1e300
  let mut nSucc := 0
  for res in [0:nres] do
    let mut g ← initGeo r ps xs hs
    let mut tries := 0
    while !(admissible ps xs dmin dx g) && tries < 100 do
      g ← initGeo r ps xs hs; tries := tries + 1
    let (c0, v0) := evalGeo g #[]
    let mut c := c0
    let mut v := v0
    let steer := fun (gg : Geo) (vv : Float) => if hpow == 0.0 then vv
        else vv / Float.pow (hmax gg) hpow
    let mut sv := steer g v
    let mut step := 0.3
    for it in [0:nstep] do
      if it % 250 == 249 then
        let (cf, vf) := evalGeo g c true
        if vf > v then c := cf; v := vf; sv := steer g v
      let h ← perturb r g step
      if admissible ps xs dmin dx h then
        let (c2, v2) := evalGeo h c
        let sv2 := steer h v2
        if sv2 >= sv && !v2.isNaN then
          g := h; c := c2; v := v2; sv := sv2
          step := min 1.0 (step * 1.3)
        else
          step := max 1e-7 (step * 0.97)
      else
        step := max 1e-7 (step * 0.97)
    let (cf, vf) := evalGeo g c true
    if vf > v then c := cf; v := vf
    let p := mkPre g
    let ms := margins p c
    IO.println (s!"restart {res}: obj {fx v} steer {fx sv} "
        ++ s!"hmax {fx (hmax g)} margins {ms.toList.map fx} " ++ s!"pos {fx (posTerm p c)}")
    let cfg := geoCfg g c
    IO.println s!"  {showGeo g}"
    IO.println s!"  {showCfg cfg}"
    if v > globalBest then globalBest := v
    if v > 0.0 then
      nSucc := nSucc + 1
      IO.println s!"  CANDIDATE: obj > 0; census:"
      let _ ← confirm cfg 70 600 "   "
  IO.println s!"DONE best obj {fx globalBest}, candidates {nSucc} of {nres}"

-- ------------------------------------------------------------ (S2)/(S1) attacks started from a bed
-- usage: beds BEDFILE MODE NEXTRA NRES NSTEP SEED
-- MODE 2: prescribe the M_B maxima of the bed (side B) plus one light saddle of side B (target M_B
-- + 1);
-- NEXTRA extra positives on side A (charges free), the positives of side B kept on side B.
-- MODE 1: prescribe the M_B maxima plus one point on side A (S1 target), NEXTRA extra positives
-- anywhere.
def climbGeo (r : IO.Ref UInt64) (ps xs : List Char) (g0 : Geo) (nstep : Nat) (dmin dx : Float) : IO
    (Geo × Array Float × Float) := do
  let mut g := g0
  let (c0, v0) := evalGeo g #[] true
  let mut c := c0; let mut v := v0
  let mut step := 0.05
  for it in [0:nstep] do
    if it % 250 == 249 then
      let (cf, vf) := evalGeo g c true
      if vf > v then c := cf; v := vf
    let h ← perturb r g step
    if admissible ps xs dmin dx h then
      let (c2, v2) := evalGeo h c
      if v2 >= v && !v2.isNaN then
        g := h; c := c2; v := v2; step := min 1.0 (step * 1.3)
      else step := max 1e-7 (step * 0.97)
    else step := max 1e-7 (step * 0.97)
  let (cf, vf) := evalGeo g c true
  if vf > v then c := cf; v := vf
  return (g, c, v)

def mainBeds (args : List String) : IO Unit := do
  let bed ← readBed args[0]!
  let mode := args[1]!.toNat!
  let nextra := args[2]!.toNat!
  let nres := args[3]!.toNat!
  let nstep := args[4]!.toNat!
  let seed := args[5]!.toNat!
  let r ← IO.mkRef (UInt64.ofNat (seed * 1000033 + 71))
  let es := census bed 60 400 1
  let k := classify bed es
  IO.println s!"bed {args[0]!}: {showCounts k}"
  let sB := if k.maxM > k.maxP then -1.0 else 1.0
  let chB := if sB < 0.0 then '-' else '+'
  let chA := if sB < 0.0 then '+' else '-'
  let maxB := es.filter fun e => e.l2 < 0.0 && e.y * sB > 0.0
  let sadB := es.filter fun e => e.l2 > 0.0 && e.l1 < 0.0 && e.y * sB > 0.0
  let mut best := -1e300
  for res in [0:nres] do
    let mut px : Array Float := #[]; let mut py : Array Float := #[]; let mut psd : List Char := []
    for p in bed.ps do
      px := px.push p.x; py := py.push p.y
      psd := psd ++ [if p.y > 0.0 then '+' else '-']
    for _ in [0:nextra] do
      let x ← uni r (-3.0) 3.0
      let y ← logu r 0.05 3.0
      let rr ← rnd r
      let side := if mode == 2 then -sB else (if rr < 0.5 then 1.0 else -1.0)
      px := px.push x; py := py.push (side*y)
      psd := psd ++ [if mode == 2 then chA else '0']
    let mut xx : Array Float := #[]; let mut xy : Array Float := #[]; let mut xsd : List Char := []
    for e in maxB do
      xx := xx.push e.x; xy := xy.push e.y; xsd := xsd ++ [chB]
    if mode == 2 then
      let e := sadB[((← rnd r) * sadB.size.toFloat).toUInt64.toNat]!
      xx := xx.push e.x; xy := xy.push e.y; xsd := xsd ++ [chB]
    else
      xx := xx.push (← uni r (-2.0) 2.0); xy := xy.push (-sB * (← logu r 0.1 2.0));
      xsd := xsd ++ [chA]
    let g0 : Geo := {px, py, xx, xy}
    let (g, c, v) ← climbGeo r psd xsd g0 nstep 1e-5 1e-3
    let p := mkPre g
    IO.println (s!"restart {res}: obj {fx v} margins {(margins p c).toList.map fx} "
        ++ s!"pos {fx (posTerm p c)} null dim {p.nb.size}")
    IO.println s!"  {showGeo g}"
    let cfg := geoCfg g c
    IO.println s!"  {showCfg cfg}"
    if v > best then best := v
    if v > 0.0 then
      IO.println "  CANDIDATE"
      let _ ← confirm cfg 70 600 "   "
  IO.println s!"DONE best {fx best}"

def run (args : List String) : IO Unit := mainBeds args

end Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.BedSK

open Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.BedSK in
/-- Entry point: `BedSK.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
