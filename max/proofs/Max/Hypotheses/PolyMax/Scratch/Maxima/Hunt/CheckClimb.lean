/-! # The checker's climb of c with a relaxed bound on s** (Lean `Float`, evidence only)

`hclimb SEED NSTEP h SEPMIN THAT S0 xi q eta ...`: from the collinear base (xi, q, eta), the
higher line umbilic s** searched from S0 and Z(s**) = THAT h, a random climb (NSTEP steps) of
c = gap/(rad sqrt h) at height h over the sites, the log charges, eta and THAT, with
|s** - b| ≥ SEPMIN; it prints every 20th step and the final configuration as a `CFG-HU` line
(triples, `that`, `sGuess`). The lobes are computed as in `CheckLobe.lean` with 160 rays.

Claims backed: the checker's F-1 (a) and C-1: `hclimb 1 400 1e-5 0.01 -0.029674178944757824
0.95` and `hclimb 2 400 ...` on `records/hu_c019.txt` reach c = 8.07e-3 and 6.27e-3
(`records/hu_c0081.txt`, `records/hu_c0063.txt`), below the hunter's least c = 0.0191, which sat
on the hunter's bound |s** - 1| ≥ 0.05.

Built by the checker from `VLib.lean`, `Lobe.lean` and `HClimbMain.lean` (the file `HClimbX.lean`,
binary `hclimb`).

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/h.c Max/Hypotheses/PolyMax/Scratch/Maxima/Hunt/CheckClimb.lean` and
`leanc -O2 $TMPDIR/h.c -o $TMPDIR/hclimb` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.CheckClimb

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
-- ------------------------------------------------------------- axis function of the collinear base
def axD (q c s : Float) (k : Nat) : Float :=
  let d := (s - c).abs
  let sg := if s > c then 1.0 else -1.0
  if k == 1 then q*(-sg/(d*d)) else if k == 2 then q*(2.0/(d*d*d)) else q*(-6.0*sg/(d*d*d*d))

def lineCh (ps0 : Array Site) (s : Float) : Float × Float := Id.run do
  let mut p1 := 0.0; let mut p2 := 0.0
  for p in ps0 do
    p1 := p1 + axD p.c p.x s 1; p2 := p2 + axD p.c p.x s 2
  -- al*axD(1,-1) + be*axD(1,1) = p1 (k = 1), same for k = 2
  let a11 := axD 1.0 (-1.0) s 1; let a12 := axD 1.0 1.0 s 1
  let a21 := axD 1.0 (-1.0) s 2; let a22 := axD 1.0 1.0 s 2
  let det := a11*a22 - a12*a21
  return ((p1*a22 - a12*p2)/det, (a11*p2 - a21*p1)/det)

def a3rel (ps0 : Array Site) (s : Float) : Float := Id.run do
  let (al, be) := lineCh ps0 s
  let mut v := axD (-al) (-1.0) s 3 + axD (-be) 1.0 s 3
  let mut sc := (axD al (-1.0) s 3).abs + (axD be 1.0 s 3).abs
  for p in ps0 do
    v := v + axD p.c p.x s 3; sc := sc + (axD p.c p.x s 3).abs
  return v / sc

def findS2 (ps0 : Array Site) (s0 : Float) (w : Float) : Option Float := Id.run do
  -- sign change of A''' on [s0-w, s0+w], nearest to s0, then bisection
  let n := 400
  let mut best : Option (Float × Float) := none
  for i in [0:n] do
    let a := s0 - w + 2.0*w*i.toFloat/n.toFloat
    let b := s0 - w + 2.0*w*(i+1).toFloat/n.toFloat
    let fa := a3rel ps0 a; let fb := a3rel ps0 b
    if fa*fb <= 0.0 then
      match best with
      | none => best := some (a, b)
      | some (a1, b1) => if ((a+b)/2.0 - s0).abs < ((a1+b1)/2.0 - s0).abs then best := some (a, b)
  match best with
  | none => return none
  | some (a0, b0) =>
    let mut a := a0; let mut b := b0
    let mut fa := a3rel ps0 a
    for _ in [0:200] do
      let c := (a+b)/2.0
      let fc := a3rel ps0 c
      if fc == 0.0 then a := c; b := c; break
      if fa*fc < 0.0 then b := c else a := c; fa := fc
    return some ((a+b)/2.0)

def zAxis (ps0 : Array Site) (eta : Array Float) (s : Float) : Float := Id.run do
  let mut z := 0.0
  for i in [0:ps0.size] do
    let d := (s - ps0[i]!.x).abs
    z := z + ps0[i]!.c*eta[i]!/(d*d*d)
  return z

def withH (ps0 : Array Site) (eta : Array Float) (h : Float) : Array Site :=
  Array.ofFn (n := ps0.size) fun i => {ps0[i]! with y := h*eta[i]!}

-- ------------------------------------------------------------- lobe centre by zooming grid search
def zoomMax (ps : Array Site) (cx cy R : Float) (sg : Float) (n : Nat) (lev : Nat)
    : Float × Float × Float := Id.run do
  let mut bx := cx; let mut by_ := cy; let mut bm := -1e300
  let mut gx := cx; let mut gy := cy; let mut r := R
  for _ in [0:lev] do
    for i in [0:n+1] do
      for k in [0:n+1] do
        let x := gx - r + 2.0*r*i.toFloat/n.toFloat
        let y := gy - r + 2.0*r*k.toFloat/n.toFloat
        if y*sg <= 0.0 then continue
        let m := margin ps x y
        if m > bm then bm := m; bx := x; by_ := y
    gx := bx; gy := by_; r := r * 4.0 / n.toFloat
  return (bx, by_, bm)

-- frontier point on the ray from (cx,cy) at angle th; returns (x, y, ok, star)
def bnd (ps : Array Site) (cx cy th : Float) (t0 : Float) : Float × Float × Bool × Bool := Id.run do
  let ux := Float.cos th; let uy := Float.sin th
  let mut lo := 0.0; let mut hi := t0
  let mut found := false
  for _ in [0:300] do
    let y := cy + hi*uy
    if y*cy <= 0.0 then break
    if margin ps (cx + hi*ux) y < 0.0 then found := true; break
    lo := hi; hi := hi*1.25
  if !found then return (cx, cy, false, false)
  for _ in [0:80] do
    let mid := (lo + hi)/2.0
    if margin ps (cx + mid*ux) (cy + mid*uy) < 0.0 then hi := mid else lo := mid
  -- star check: margin > 0 at 30 interior fractions
  let mut star := true
  for j in [1:30] do
    let t := lo*j.toFloat/30.0
    if margin ps (cx + t*ux) (cy + t*uy) <= 0.0 then star := false
  return (cx + lo*ux, cy + lo*uy, true, star)

def logF (ps : Array Site) (x y : Float) : Float × Float :=
  let (al, be) := cmap ps x y
  (Float.log al, Float.log be)

def d2 (p q : Float × Float) : Float := Float.sqrt ((p.1-q.1)^2 + (p.2-q.2)^2)

def ptSeg (p a b : Float × Float) : Float :=
  let vx := b.1 - a.1; let vy := b.2 - a.2
  let L := vx*vx + vy*vy
  let t := if L == 0.0 then 0.0 else max 0.0 (min 1.0 (((p.1-a.1)*vx + (p.2-a.2)*vy)/L))
  d2 p (a.1 + t*vx, a.2 + t*vy)

def cross (o a b : Float × Float) : Float := (a.1-o.1)*(b.2-o.2) - (a.2-o.2)*(b.1-o.1)

def segX (a b c d : Float × Float) : Bool :=
  let d1 := cross a b c; let d2' := cross a b d; let d3 := cross c d a; let d4 := cross c d b
  d1*d2' < 0.0 && d3*d4 < 0.0

def segDist (a b c d : Float × Float) : Float :=
  if segX a b c d then 0.0
      else min (min (ptSeg a c d) (ptSeg b c d)) (min (ptSeg c a b) (ptSeg d a b))

def inPoly (p : Float × Float) (poly : Array (Float × Float)) : Bool := Id.run do
  let n := poly.size
  let mut ins := false
  for i in [0:n] do
    let a := poly[i]!; let b := poly[(i+1) % n]!
    if (a.2 > p.2) != (b.2 > p.2) then
      let xc := a.1 + (p.2 - a.2)*(b.1 - a.1)/(b.2 - a.2)
      if p.1 < xc then ins := !ins
  return ins

structure Lobe where
  cx : Float
  cy : Float
  mu : Float
  pts : Array (Float × Float)
  img : Array (Float × Float)
  cimg : Float × Float
  ok : Bool
  nstar : Nat
  rad : Float
  diam : Float
  t0 : Float
deriving Inhabited

def mkLobe (ps : Array Site) (cx cy mu : Float) (nr : Nat) (t0 : Float) : Lobe := Id.run do
  let mut pts : Array (Float × Float) := #[]
  let mut img : Array (Float × Float) := #[]
  let mut ok := true; let mut nstar := 0
  for i in [0:nr] do
    let th := 2.0*cPi*i.toFloat/nr.toFloat
    let (x, y, o, st) := bnd ps cx cy th t0
    if !o then ok := false
    if !st then nstar := nstar + 1
    pts := pts.push (x, y); img := img.push (logF ps x y)
  let ci := logF ps cx cy
  let rad := img.foldl (fun a q => max a (d2 q ci)) 0.0
  let mut dm := 0.0
  let step := max 1 (nr/200)
  for i in [0:nr/step] do
    for k in [0:nr/step] do
      dm := max dm (d2 img[i*step]! img[k*step]!)
  return {cx, cy, mu, pts, img, cimg := ci, ok, nstar, rad, diam := dm, t0}

structure GapR where
  gapD : Float      -- discrete polygon distance
  gapC : Float      -- continuous refinement
  cross : Bool
  cin : Bool
  th1 : Float
  th2 : Float
  sp1 : Float       -- |dG/dth| at the closest points relative to rad (cusp if small)
  sp2 : Float
  nin : Nat         -- interior sample points of one lobe whose image is inside the other polygon
deriving Inhabited

def imgAt (ps : Array Site) (L : Lobe) (th : Float) : Float × Float :=
  let (x, y, _, _) := bnd ps L.cx L.cy th L.t0
  logF ps x y

def gapOf (ps : Array Site) (P M : Lobe) : GapR := Id.run do
  let n1 := P.img.size; let n2 := M.img.size
  let mut dmin := 1e300; let mut bi := 0; let mut bk := 0; let mut cr := false
  for i in [0:n1] do
    for k in [0:n2] do
      let d := segDist P.img[i]! P.img[(i+1)%n1]! M.img[k]! M.img[(k+1)%n2]!
      if d == 0.0 then cr := true
      if d < dmin then dmin := d; bi := i; bk := k
  let cin := inPoly P.cimg M.img || inPoly M.cimg P.img
  -- continuous refinement over the two ray angles
  let mut t1 := 2.0*cPi*bi.toFloat/n1.toFloat; let mut t2 := 2.0*cPi*bk.toFloat/n2.toFloat
  -- start at the better vertex pair among neighbours
  let mut best := d2 (imgAt ps P t1) (imgAt ps M t2)
  for a in [0:3] do
    for b in [0:3] do
      let u1 := 2.0*cPi*(bi + a).toFloat/n1.toFloat - 2.0*cPi/n1.toFloat
      let u2 := 2.0*cPi*(bk + b).toFloat/n2.toFloat - 2.0*cPi/n2.toFloat
      let v := d2 (imgAt ps P u1) (imgAt ps M u2)
      if v < best then best := v; t1 := u1; t2 := u2
  let mut st := 2.0*cPi/n1.toFloat
  for _ in [0:400] do
    if st < 1e-13 then break
    let mut imp := false
    for (e1, e2) in [(1.0,0.0),(-1.0,0.0),(0.0,1.0),(0.0,-1.0),(1.0,1.0),(-1.0,-1.0),(1.0,-1.0),
        (-1.0,1.0)] do
      let v := d2 (imgAt ps P (t1 + e1*st)) (imgAt ps M (t2 + e2*st))
      if v < best then best := v; t1 := t1 + e1*st; t2 := t2 + e2*st; imp := true; break
    if !imp then st := st/2.0
  let ds := 1e-6
  let sp1 := d2 (imgAt ps P (t1+ds)) (imgAt ps P (t1-ds)) / (2.0*ds) / P.rad
  let sp2 := d2 (imgAt ps M (t2+ds)) (imgAt ps M (t2-ds)) / (2.0*ds) / M.rad
  -- interior samples of each lobe (polar fractions) tested against the other polygon
  let mut nin := 0
  for (A, B) in [(P, M), (M, P)] do
    let na := A.pts.size
    for i in [0:na] do
      if i % 4 != 0 then continue
      let (bx, by_) := A.pts[i]!
      for j in [1:10] do
        let fr := j.toFloat/10.0
        let q := logF ps (A.cx + fr*(bx - A.cx)) (A.cy + fr*(by_ - A.cy))
        if inPoly q B.img then nin := nin + 1
  return {gapD := (if cr then -1.0 else dmin), gapC := best, cross := cr, cin, th1 := t1,
          th2 := t2, sp1, sp2, nin}
-- own climb of c = gap/(rad sqrt h) at higher line umbilics, with the constraint |s** - b| relaxed
def bndF (ps : Array Site) (cx cy th t0 : Float) : Option (Float × Float) := Id.run do
  let ux := Float.cos th; let uy := Float.sin th
  let mut lo := 0.0; let mut hi := t0
  let mut found := false
  for _ in [0:200] do
    let y := cy + hi*uy
    if y*cy <= 0.0 then break
    if margin ps (cx + hi*ux) y < 0.0 then found := true; break
    lo := hi; hi := hi*1.5
  if !found then return none
  for _ in [0:45] do
    let mid := (lo + hi)/2.0
    if margin ps (cx + mid*ux) (cy + mid*uy) < 0.0 then hi := mid else lo := mid
  return some (cx + lo*ux, cy + lo*uy)

def fastLobe (ps : Array Site) (cx cy mu : Float) (nr : Nat) (t0 : Float) : Option
    (Array (Float × Float) × (Float × Float) × Float) := Id.run do
  if mu <= 0.0 then return none
  let mut img : Array (Float × Float) := #[]
  for i in [0:nr] do
    match bndF ps cx cy (2.0*cPi*i.toFloat/nr.toFloat) t0 with
    | none => return none
    | some (x, y) => img := img.push (logF ps x y)
  let ci := logF ps cx cy
  return some (img, ci, img.foldl (fun a q => max a (d2 q ci)) 0.0)

structure HS where
  xs : Array Float
  lq : Array Float
  eta : Array Float
  that : Float
  s : Float
deriving Inhabited

def build (u : HS) (h : Float) (sepMin : Float) : Option (Array Site × Float × Float) := Id.run do
  let ps0 := Array.ofFn (n := u.xs.size) fun i =>
      ({x := u.xs[i]!, y := 0.0, c := Float.exp u.lq[i]!} : Site)
  match findS2 ps0 u.s 0.02 with
  | none => return none
  | some s =>
    let (al, be) := lineCh ps0 s
    if !(al > 0.0 && be > 0.0) then return none
    for p in ps0 do
      if (p.x - s).abs < sepMin then return none
      if (p.x + 1.0).abs < 1e-4 || (p.x - 1.0).abs < 1e-4 then return none
    if (s+1.0).abs < sepMin || (s-1.0).abs < sepMin then return none
    let z0 := zAxis ps0 u.eta s
    let r0 := Array.ofFn (n := ps0.size) fun i => let d := (s - ps0[i]!.x).abs; ps0[i]!.c/(d*d*d)
    let n2 := r0.foldl (fun a v => a + v*v) 0.0
    let e2 := Array.ofFn (n := ps0.size) fun i => u.eta[i]! + (u.that*h - z0)*r0[i]!/n2
    return some (withH ps0 e2 h, s, be)

def score (u : HS) (h : Float) (nr : Nat) (sepMin : Float) : Float × Float × Float := Id.run do
  match build u h sepMin with
  | none => return (1e9, u.s, 0.0)
  | some (ps, s, be) =>
    let sq := Float.sqrt h
    let (px, py, pm) := zoomMax ps s (0.6*sq) (1.2*sq) 1.0 40 10
    let (mx, my, mm) := zoomMax ps s (-0.6*sq) (1.2*sq) (-1.0) 40 10
    match fastLobe ps px py pm nr (1e-5*sq), fastLobe ps mx my mm nr (1e-5*sq) with
    | some (ip, cp, rp), some (im, cm, rm) =>
      let mut dmin := 1e300
      for i in [0:nr] do
        for k in [0:nr] do
          let d := segDist ip[i]! ip[(i+1)%nr]! im[k]! im[(k+1)%nr]!
          if d < dmin then dmin := d
      if dmin == 0.0 || inPoly cp im || inPoly cm ip then return (-1.0, s, be)
      return (dmin/((max rp rm)*sq), s, be)
    | _, _ => return (1e6 + (max 0.0 (-pm)) + (max 0.0 (-mm)), s, be)

def gaussR (r : IO.Ref UInt64) : IO Float := do
  let u ← nextR r; let v ← nextR r
  return Float.sqrt (-2.0*Float.log (u + 1e-300)) * Float.cos (2.0*cPi*v)

def showHS (u : HS) : String := Id.run do
  let mut s := ""
  for i in [0:u.xs.size] do s := s ++ s!" {fx u.xs[i]!} {fx (Float.exp u.lq[i]!)} {fx u.eta[i]!}"
  return s ++ s!" that {fx u.that} sGuess {fx u.s}"

-- climb SEED NSTEP h sepMin that s0 xi q eta ...
def run (args : List String) : IO Unit := do
  let a := args.toArray
  let seed := (parseF a[0]!).toUInt64.toNat
  let nstep := (parseF a[1]!).toUInt64.toNat
  let h := parseF a[2]!; let sepMin := parseF a[3]!
  let that := parseF a[4]!; let s0 := parseF a[5]!
  let rest := (a.extract 6 a.size).map parseF
  let m := rest.size/3
  let r ← IO.mkRef (UInt64.ofNat (seed*7919 + 13))
  let xs0 := (List.range m).toArray.map fun (i : Nat) => rest[3*i]!
  let lq0 := (List.range m).toArray.map fun (i : Nat) => Float.log rest[3*i+1]!
  let et0 := (List.range m).toArray.map fun (i : Nat) => rest[3*i+2]!
  let mut u : HS := {xs := xs0, lq := lq0, eta := et0, that, s := s0}
  let nr := 160
  let (sc0, s1, be0) := score u h nr sepMin
  u := {u with s := s1}
  let mut sc := sc0
  IO.println s!"start c {fx sc} s** {fx s1} beta {fx be0}"
  let mut step := 0.05
  for it in [0:nstep] do
    let kind ← nextR r
    let i := ((← nextR r) * m.toFloat).toUInt64.toNat % m
    let g ← gaussR r
    let v : HS :=
      if kind < 0.3 then {u with xs := u.xs.set! i (u.xs[i]! + step*g)}
      else if kind < 0.55 then {u with lq := u.lq.set! i (u.lq[i]! + step*g)}
      else if kind < 0.85 then {u with eta := u.eta.set! i (u.eta[i]! + step*g)}
      else {u with that := u.that + step*g*(1.0 + u.that.abs)}
    let (sc2, s2, be2) := score v h nr sepMin
    if sc2 <= sc then
      u := {v with s := s2}; sc := sc2; step := min 0.3 (step*1.3)
      if sc < 0.0 then
        IO.println s!"OVERLAP at step {it}: {showHS u} s** {fx s2} beta {fx be2}"
        break
    else step := max 1e-7 (step*0.93)
    if it % 20 == 0 then
      IO.println s!"step {it} c {fx sc} s** {fx u.s} 1-s** {fx (1.0 - u.s)} step {fx step}"
      (← IO.getStdout).flush
  let (scF, sF, beF) := score u h nr sepMin
  IO.println s!"END c {fx scF} s** {fx sF} beta {fx beF}"
  IO.println s!"CFG-HU{showHS u}"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.CheckClimb

open Max.Hypotheses.PolyMax.Scratch.Maxima.Hunt.CheckClimb in
/-- Entry point: `CheckClimb.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
