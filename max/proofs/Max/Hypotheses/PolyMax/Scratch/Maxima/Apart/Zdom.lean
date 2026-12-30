/-! # Dominant equilibria on the two sides of the line ab (Lean `Float`, evidence only)

A planar equilibrium `x` of `f` is called DOMINANT here when the planar Hessian `H` has
`lmin + 2 lmax < 0`, that is `S = (H + W I)/3 = sum_j w_j e_j e_j^T` is negative definite
(`W = tr H`, `w_j = c_j/r_j^3`, `e_j` the unit vector to site `j`). Every nondegenerate maximum is
dominant, and a dominant equilibrium becomes a nondegenerate maximum when a small positive charge
is put next to it (claim D2 of `reports/Apart.txt`). So a configuration with dominant equilibria
on both sides of the line ab would refute (S1) with two more charges: this is a sharper test of
(S1) than a search for two maxima.

`zdom rand NCONF MUP MLOW SEED [NGRID]`: NCONF random configurations with `a = (-1, 0)`,
`b = (1, 0)`, MUP positive sites in H+ and MLOW in H- (abscissae in [-3, 3], heights in
[0.02, 3], charges 10^[-1.5, 1]); the charges at `a`, `b` are the charge map at a random point of
H+ or H- (kept when both are positive), so that the configuration has an equilibrium there. For
each one a planar census (grid NGRID x NGRID on [-4.5, 4.5]^2, log-polar rings at every site,
polished Newton: 8 more iterates after convergence, duplicates merged at relative distance 1e-7,
planar Poincare-Hopf count `saddles = maxima + minima + m + 1`). It prints the number of
configurations with dominant equilibria in H+, in H-, on both sides, and the same for maxima; a
configuration with both is printed as a `CFG` line.

`zdom file FILE [NGRID]`: the same census for the configurations of FILE (lines
`CFG x y z q ...` or rows `x y z q`, negative sites first; the line through the first two sites
is mapped to the x-axis), with the list of equilibria.

Dominance is tested with a margin: `-lmax/(|lmax| + |lmin|) > -1/3 + 1e-6`, `|y| > 1e-6`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Apart.Zdom

@[noinline] def c0 : Float := 0.0
@[noinline] def c1 : Float := 1.0
@[noinline] def c2 : Float := 2.0
@[noinline] def c3 : Float := 3.0
@[noinline] def cH : Float := 0.5
@[noinline] def cQ : Float := 0.25
@[noinline] def cTiny : Float := 1e-300
@[noinline] def cTol : Float := 1e-13
@[noinline] def cDup : Float := 1e-7
@[noinline] def cTwoPi : Float := 6.283185307179586
@[noinline] def cThird : Float := 0.3333333333333333

structure Rng where
  s : UInt64

def Rng.next (g : Rng) : Float × Rng :=
  let s := g.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 11).toFloat / 9007199254740992.0, ⟨s⟩)

structure Site where
  x : Float
  y : Float
  q : Float
deriving Inhabited

structure Jet where
  f : Float
  gx : Float
  gy : Float
  hxx : Float
  hxy : Float
  hyy : Float
  sg : Float      -- sum |q|/r^2
  sh : Float      -- sum |q|/r^3
  dn : Float      -- distance to the nearest site
deriving Inhabited

def jet (ss : Array Site) (x y : Float) : Jet := Id.run do
  let mut f := c0
  let mut gx := c0
  let mut gy := c0
  let mut hxx := c0
  let mut hxy := c0
  let mut hyy := c0
  let mut sg := c0
  let mut sh := c0
  let mut dn := 1e300
  for s in ss do
    let u := x - s.x
    let v := y - s.y
    let r2 := u*u + v*v
    let r := Float.sqrt r2
    let r3 := r2*r
    let r5 := r3*r2
    f := f + s.q/r
    gx := gx - s.q*u/r3
    gy := gy - s.q*v/r3
    hxx := hxx + s.q*(c3*u*u - r2)/r5
    hxy := hxy + s.q*c3*u*v/r5
    hyy := hyy + s.q*(c3*v*v - r2)/r5
    sg := sg + Float.abs s.q/r2
    sh := sh + Float.abs s.q/r3
    if r < dn then dn := r
  return { f := f, gx := gx, gy := gy, hxx := hxx, hxy := hxy, hyy := hyy,
           sg := sg, sh := sh, dn := dn }

def eig2 (a b c : Float) : Float × Float :=
  let m := cH*(a + c)
  let d := Float.sqrt (cH*(a - c)*(cH*(a - c)) + b*b)
  (m - d, m + d)

/-- polished Newton from `(x, y)`; `none` if it does not converge to an equilibrium -/
def newton (ss : Array Site) (x0 y0 : Float) : Option (Float × Float) := Id.run do
  let mut x := x0
  let mut y := y0
  let mut ok := 0
  for _ in [0:80] do
    let j := jet ss x y
    let gn := Float.sqrt (j.gx*j.gx + j.gy*j.gy)
    if gn < cTol * j.sg then
      ok := ok + 1
      if ok > 8 then return some (x, y)
    else
      ok := 0
    let det := j.hxx*j.hyy - j.hxy*j.hxy
    if Float.abs det < 1e-30 * j.sh * j.sh then return none
    let mut dx := -(j.hyy*j.gx - j.hxy*j.gy)/det
    let mut dy := -(j.hxx*j.gy - j.hxy*j.gx)/det
    let dl := Float.sqrt (dx*dx + dy*dy)
    let cap := cQ * j.dn
    if dl > cap then
      dx := dx*cap/dl
      dy := dy*cap/dl
    x := x + dx
    y := y + dy
    if Float.abs x > 1e4 || Float.abs y > 1e4 then return none
  return none

structure Eq where
  x : Float
  y : Float
  f : Float
  lmin : Float
  lmax : Float
  kind : Nat     -- 0 maximum, 1 saddle, 2 minimum
  dom : Bool
deriving Inhabited

def classify (ss : Array Site) (x y : Float) : Eq :=
  let j := jet ss x y
  let (l1, l2) := eig2 j.hxx j.hxy j.hyy
  let s := Float.abs l1 + Float.abs l2
  let mg := if s > cTiny then -l2/s else -c1
  let kind := if l2 < c0 then 0 else if l1 > c0 then 2 else 1
  { x := x, y := y, f := j.f, lmin := l1, lmax := l2, kind := kind,
    dom := mg > -cThird + 1e-6 && Float.abs y > 1e-6 }

def census (ss : Array Site) (nGrid : Nat) : Array Eq := Id.run do
  let mut pts : Array (Float × Float) := #[]
  let add (pts : Array (Float × Float)) (x y : Float) : Array (Float × Float) :=
    match newton ss x y with
    | none => pts
    | some (u, v) =>
      if pts.any (fun p =>
          Float.abs (p.1 - u) + Float.abs (p.2 - v) < cDup * (c1 + Float.abs u + Float.abs v))
      then pts else pts.push (u, v)
  for i in [0:nGrid] do
    for k in [0:nGrid] do
      let x := -4.5 + 9.0 * (i.toFloat + 0.37) / nGrid.toFloat
      let y := -4.5 + 9.0 * (k.toFloat + 0.41) / nGrid.toFloat
      pts := add pts x y
  for s in ss do
    for k in [0:14] do
      let r := 1e-3 * Float.exp (0.62 * k.toFloat)
      for i in [0:12] do
        let t := cTwoPi * (i.toFloat + cH * (k % 2).toFloat) / 12.0
        pts := add pts (s.x + r * Float.cos t) (s.y + r * Float.sin t)
  for k in [0:6] do
    let r := 6.0 * Float.exp (0.7 * k.toFloat)
    for i in [0:16] do
      let t := cTwoPi * i.toFloat / 16.0
      pts := add pts (r * Float.cos t) (r * Float.sin t)
  return pts.map (fun p => classify ss p.1 p.2)

/-- charges at a = (-1,0), b = (1,0) that make `(x, y)` an equilibrium of the positives -/
def chargeMap (pos : Array Site) (x y : Float) : Float × Float :=
  let j := jet pos x y
  -- al (x+1, y)/ra^3 + be (x-1, y)/rb^3 = -grad P
  let ra2 := (x + c1)*(x + c1) + y*y
  let rb2 := (x - c1)*(x - c1) + y*y
  let ra3 := ra2 * Float.sqrt ra2
  let rb3 := rb2 * Float.sqrt rb2
  let a11 := (x + c1)/ra3
  let a12 := (x - c1)/rb3
  let a21 := y/ra3
  let a22 := y/rb3
  let det := a11*a22 - a12*a21
  let r1 := -j.gx
  let r2 := -j.gy
  ((r1*a22 - a12*r2)/det, (a11*r2 - a21*r1)/det)

def fmt (x : Float) : String := toString x

/-- 17 significant digits -/
def fmtE (x : Float) : String := Id.run do
  if x == c0 then return "0"
  let ax := Float.abs x
  let mut e := Float.floor (Float.log10 ax)
  let mut m := ax / Float.pow 10.0 e
  if m < c1 then
    m := m * 10.0
    e := e - c1
  if m >= 10.0 then
    m := m / 10.0
    e := e + c1
  let mut mi := (m * 1e16).round.toUInt64.toNat
  if mi >= 100000000000000000 then
    mi := mi / 10
    e := e + c1
  let cs := (toString mi).toList
  let ei : Int :=
    if e < c0 then -(Int.ofNat (-e).toUInt64.toNat) else Int.ofNat e.toUInt64.toNat
  return (if x < c0 then "-" else "") ++ String.ofList (cs.take 1) ++ "." ++
    String.ofList (cs.drop 1) ++ "e" ++ toString ei

def cfgLine (ss : Array Site) : String :=
  ss.foldl (fun acc s => acc ++ " " ++ fmtE s.x ++ " " ++ fmtE s.y ++ " 0 " ++ fmtE s.q) "CFG"

def getN (args : List String) (i : Nat) (d : Nat) : Nat := (args[i]? >>= String.toNat?).getD d

structure Tally where
  maxP : Nat := 0
  maxM : Nat := 0
  domP : Nat := 0
  domM : Nat := 0
  sad : Nat := 0
  mn : Nat := 0
deriving Inhabited

def tally (eqs : Array Eq) : Tally := Id.run do
  let mut t : Tally := {}
  for e in eqs do
    if e.kind == 0 then
      if e.y > c0 then t := { t with maxP := t.maxP + 1 } else t := { t with maxM := t.maxM + 1 }
    if e.kind == 1 then t := { t with sad := t.sad + 1 }
    if e.kind == 2 then t := { t with mn := t.mn + 1 }
    if e.dom then
      if e.y > c0 then t := { t with domP := t.domP + 1 } else t := { t with domM := t.domM + 1 }
  return t

def runRand (args : List String) : IO Unit := do
  let nConf := getN args 1 100
  let mUp := getN args 2 1
  let mLow := getN args 3 1
  let seed := getN args 4 1
  let nGrid := getN args 5 36
  let mut g : Rng := ⟨seed.toUInt64 * 2654435761 + 97⟩
  let mut done := 0
  let mut nDomP := 0
  let mut nDomM := 0
  let mut nDomBoth := 0
  let mut nMaxP := 0
  let mut nMaxM := 0
  let mut nMaxBoth := 0
  let mut nPH := 0
  let mut nDomOpp := 0   -- dominant equilibrium on the side opposite to a maximum
  let mut tries := 0
  while done < nConf && tries < 200 * nConf do
    tries := tries + 1
    let mut pos : Array Site := #[]
    for i in [0:mUp + mLow] do
      let (r1, g1) := g.next
      let (r2, g2) := g1.next
      let (r3, g3) := g2.next
      g := g3
      let h := 0.02 + 2.98*r2
      pos := pos.push { x := -c3 + 6.0*r1, y := if i < mUp then h else -h,
                        q := Float.exp (Float.log 10.0 * (-1.5 + 2.5*r3)) }
    let (r1, g1) := g.next
    let (r2, g2) := g1.next
    let (r3, g3) := g2.next
    g := g3
    let x0 := -c3 + 6.0*r1
    let y0 := (0.05 + 2.95*r2) * (if r3 < cH then c1 else -c1)
    let (al, be) := chargeMap pos x0 y0
    if al > 1e-6 && be > 1e-6 && al < 1e4 && be < 1e4 then
      let ss : Array Site :=
        #[{ x := -c1, y := c0, q := -al }, { x := c1, y := c0, q := -be }] ++ pos
      let eqs := census ss nGrid
      let t := tally eqs
      done := done + 1
      if t.sad == t.maxP + t.maxM + t.mn + (mUp + mLow) + 1 then nPH := nPH + 1
      if t.domP > 0 then nDomP := nDomP + 1
      if t.domM > 0 then nDomM := nDomM + 1
      if t.maxP > 0 then nMaxP := nMaxP + 1
      if t.maxM > 0 then nMaxM := nMaxM + 1
      if (t.maxP > 0 && t.domM > 0) || (t.maxM > 0 && t.domP > 0) then nDomOpp := nDomOpp + 1
      if t.maxP > 0 && t.maxM > 0 then
        nMaxBoth := nMaxBoth + 1
        IO.println s!"MAXIMA ON BOTH SIDES: {cfgLine ss}"
      if t.domP > 0 && t.domM > 0 then
        nDomBoth := nDomBoth + 1
        IO.println s!"DOMINANT ON BOTH SIDES: {cfgLine ss}"
        for e in eqs do
          if e.dom then
            IO.println s!"   dominant ({fmtE e.x}, {fmtE e.y}) eig ({fmt e.lmin}, {fmt e.lmax})"
  IO.println s!"configurations {done} (m+ = {mUp}, m- = {mLow}), Poincare-Hopf holds in {nPH}"
  IO.println s!"  with a maximum in H+: {nMaxP}, in H-: {nMaxM}, on both sides: {nMaxBoth}"
  IO.println
    s!"  with a dominant equilibrium in H+: {nDomP}, in H-: {nDomM}, on both sides: {nDomBoth}"
  IO.println s!"  with a maximum on one side and a dominant equilibrium on the other: {nDomOpp}"

-- ------------------------------------------------------------ files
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

def parseCfgs (txt : String) : Array (Array Site) := Id.run do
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
        cfgs := cfgs.push (groups4 (t.filterMap numOf) #[])
      else
        let nums := ws.filterMap numOf
        if nums.length == 4 then rows := rows.push {x := nums[0]!, y := nums[1]!, q := nums[3]!}
  if cfgs.size > 0 then return cfgs else return #[rows]

/-- similarity that maps site 0 to (-1, 0) and site 1 to (1, 0); charges scaled with lengths -/
def normalise (ss : Array Site) : Array Site :=
  if ss.size < 2 then ss else
  let a := ss[0]!
  let b := ss[1]!
  let mx := cH*(a.x + b.x)
  let my := cH*(a.y + b.y)
  let dx := cH*(b.x - a.x)
  let dy := cH*(b.y - a.y)
  let d2 := dx*dx + dy*dy
  let d := Float.sqrt d2
  ss.map (fun s =>
    let u := s.x - mx
    let v := s.y - my
    { x := (u*dx + v*dy)/d2, y := (v*dx - u*dy)/d2, q := s.q/d })

def runFile (args : List String) : IO Unit := do
  let path : String := (args[1]?).getD ""
  if path == "" then
    IO.println "zdom file FILE [NGRID]"
    return
  let nGrid := getN args 2 60
  let txt ← IO.FS.readFile (System.FilePath.mk path)
  let cfgs := parseCfgs txt
  let mut idx := 0
  for cfg in cfgs do
    let ss := normalise cfg
    let m := (ss.filter (fun s => s.q > c0)).size
    let eqs := census ss nGrid
    let t := tally eqs
    let ph := t.sad == t.maxP + t.maxM + t.mn + m + 1
    IO.println (s!"{path} #{idx}: m = {m}  maxima +{t.maxP} -{t.maxM}  " ++
      s!"dominant +{t.domP} -{t.domM}  saddles {t.sad}  minima {t.mn}  PH {ph}")
    for e in eqs do
      if e.dom || e.kind == 0 then
        let nm := if e.kind == 0 then "max" else "dom"
        IO.println (s!"   {nm} ({fmtE e.x}, {fmtE e.y})  f {fmtE e.f}  " ++
          s!"eig ({fmt e.lmin}, {fmt e.lmax})")
    idx := idx + 1

def run (args : List String) : IO Unit := do
  match args[0]? with
  | some "rand" => runRand args
  | some "file" => runFile args
  | _ => IO.println "usage: zdom rand NCONF MUP MLOW SEED [NGRID] | file FILE [NGRID]"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Apart.Zdom

def main (args : List String) : IO Unit :=
  Max.Hypotheses.PolyMax.Scratch.Maxima.Apart.Zdom.run args
