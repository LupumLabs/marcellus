/-! # Independent recheck of the lifted crest records (Lean `Float`, evidence only)

The verifier's census, written without the agent's code. V(x) = Σ q_i / |x - p_i| on R³,
V4(x, w) = Σ q_i / √(|x - p_i|² + w²) on R⁴, W = Σ q_i / r_i³. Configuration files have lines
`site x y z q`; the two negative charges are found by sign, not by position.

`verify FILE S S4 SEED [HF QI QT]`: `S` Newton starts in R³ (near sites, in the box, at small
heights, on lines through two sites, far field; step capped at 0.5 or 0.25 of the distance to
the nearest site; accepted after three iterates with relative residual below 10⁻¹³), `S4`
Newton starts in R⁴ for ghosts. Before the census the heights of all sites are multiplied by
`HF`/10⁶ (digits before an optional `x`; the default `1` means 10⁻⁶, so pass `1000000` to keep
the heights) and the charge number `QI` (from 1; `0` for none) is multiplied by `QT`. It prints
every equilibrium (class, index, position, W, V, eigenvalues, u, residual, hits), the degree
and Morse checks, the R⁴ count of ghosts and of R³ points missed by the census, and a `SUMMARY`
line.

Claims backed (`reports/LiftCheck.txt`; see `README.md` in this directory): the verdict on F1
(the records m = 2 .. 6 reproduce with seeds 11 and 22), the flattened and rescaled records
(heights 0, ×0.5, ×2, ×3), the coplanar chain record, and the q4 scans behind E2 and the check
of F4. The verifier's first version `Ver.lean` (no `HF QI QT`, no `# height factor` line) ran
the record censuses; this final version with `HF QI QT = 1000000 0 1` computes the same.

Written in the fifteenth session. Compile from `proofs/` to a binary under `$TMPDIR`, never in
the tree: `lake env lean -c $TMPDIR/verify.c Max/Hypotheses/PolyMax/Scratch/Census/Lift/Verify.lean`
and `leanc -O2 $TMPDIR/verify.c -o $TMPDIR/verify` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Census.Lift.Verify

-- splitmix64
def smix (s : UInt64) : UInt64 × UInt64 :=
  let s' := s + 0x9E3779B97F4A7C15
  let z := s'
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), s')

structure G where
  s : UInt64

def G.u (g : G) : Float × G :=
  let (z, s') := smix g.s
  ((z >>> 11).toFloat / 9007199254740992.0, ⟨s'⟩)

def G.gauss (g : G) : Float × G :=
  let (a, g) := g.u
  let (b, g) := g.u
  let a := if a < 1e-300 then 1e-300 else a
  (Float.sqrt (-2.0 * Float.log a) * Float.cos (6.283185307179586 * b), g)

def G.dir (g : G) (n : Nat) : Array Float × G := Id.run do
  let mut g := g
  let mut v : Array Float := #[]
  let mut s := 0.0
  for _ in [0:n] do
    let (a, g') := g.gauss
    g := g'
    v := v.push a
    s := s + a * a
  let r := Float.sqrt s
  return (v.map (· / r), g)

partial def digs (cs : List Char) (acc : Nat) (cnt : Nat) : Nat × Nat × List Char :=
  match cs with
  | c :: r =>
    if c.isDigit then digs r (acc * 10 + (c.toNat - '0'.toNat)) (cnt + 1) else (acc, cnt, cs)
  | [] => (acc, cnt, [])

def pf? (s : String) : Option Float :=
  let cs := s.toList
  let (neg, cs) : Bool × List Char := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let (ip, ni, cs) := digs cs 0 0
  let (mant, nf, cs) : Nat × Nat × List Char := match cs with
    | '.' :: r => digs r ip 0
    | _ => (ip, 0, cs)
  let ex : Option Int := match cs with
    | [] => some 0
    | 'e' :: r | 'E' :: r =>
      match r with
      | '-' :: r2 =>
        let (a, n, rem) := digs r2 0 0
        if n > 0 && rem.isEmpty then some (-(a : Int)) else none
      | '+' :: r2 =>
        let (a, n, rem) := digs r2 0 0
        if n > 0 && rem.isEmpty then some (a : Int) else none
      | _ =>
        let (a, n, rem) := digs r 0 0
        if n > 0 && rem.isEmpty then some (a : Int) else none
    | _ => none
  match ex with
  | none => none
  | some e =>
    if ni + nf == 0 then none else
    let e10 : Int := e - (nf : Int)
    let v := if e10 < 0 then Float.ofScientific mant true e10.natAbs
      else Float.ofScientific mant false e10.natAbs
    some (if neg then -v else v)

def pow10 (k : Int) : Float :=
  if k ≥ 0 then Float.ofScientific 1 false k.natAbs else Float.ofScientific 1 true k.natAbs

/-- scientific notation with `d` significant digits -/
def sci (x : Float) (d : Nat := 15) : String :=
  if x.isNaN then "NaN" else if x.isInf then (if x > 0 then "inf" else "-inf") else
  if x == 0.0 then "0" else
  let sgn := if x < 0 then "-" else ""
  let a := x.abs
  let e0 : Int := (Float.floor (Float.log10 a)).toInt64.toInt
  -- mantissa digits
  let mk (e : Int) : Nat := (a / pow10 e * pow10 ((d : Int) - 1)).round.toUInt64.toNat
  let (m, e) := Id.run do
    let mut e := e0
    let mut m := mk e
    if m ≥ 10 ^ d then
      e := e + 1
      m := mk e
    if m < 10 ^ (d - 1) then
      e := e - 1
      m := mk e
    return (m, e)
  let s := toString m
  let s := if s.length < d then String.ofList (List.replicate (d - s.length) '0') ++ s else s
  let head := String.ofList [s.toList.head!]
  let tail := String.ofList s.toList.tail!
  sgn ++ head ++ (if d > 1 then "." ++ tail else "") ++ "e" ++ toString e

def s3 (x : Float) : String := sci x 3

structure Cfg where
  p : Array (Array Float)   -- each length 3
  q : Array Float

def Cfg.Q (c : Cfg) : Float := c.q.foldl (· + ·) 0.0
def Cfg.negIdx (c : Cfg) : Array Nat := Id.run do
  let mut r := #[]
  for i in [0:c.q.size] do
    if c.q[i]! < 0.0 then r := r.push i
  return r

def parseCfg (t : String) : Cfg := Id.run do
  let mut ps := #[]
  let mut qs := #[]
  for ln in t.splitOn "\n" do
    let ws := (ln.splitOn " ").filter (· ≠ "")
    if ws.length == 5 && ws[0]! == "site" then
      let v := (ws.drop 1).map fun w => (pf? w).getD (0.0/0.0)
      ps := ps.push #[v[0]!, v[1]!, v[2]!]
      qs := qs.push v[3]!
  return ⟨ps, qs⟩

structure Ev where
  g : Array Float
  H : Array Float
  W : Float
  sw : Float
  V : Float
  dmin : Float
  gs : Float

/-- gradient and Hessian of V (n = 3) or V4 (n = 4, last coordinate w; sites at w = 0) -/
def ev (c : Cfg) (x : Array Float) : Ev := Id.run do
  let n := x.size
  let mut g := Array.replicate n 0.0
  let mut H := Array.replicate (n * n) 0.0
  let mut W := 0.0
  let mut sw := 0.0
  let mut V := 0.0
  let mut dmin := 1e300
  let mut gs := 0.0
  for i in [0:c.q.size] do
    let q := c.q[i]!
    let p := c.p[i]!
    let mut d := Array.replicate n 0.0
    let mut r2 := 0.0
    for k in [0:n] do
      let dk := x[k]! - (if k < 3 then p[k]! else 0.0)
      d := d.set! k dk
      r2 := r2 + dk * dk
    let r := Float.sqrt r2
    let r3 := r2 * r
    let r5 := r3 * r2
    V := V + q / r
    W := W + q / r3
    sw := sw + q.abs / r3
    gs := gs + q.abs / r2
    if r < dmin then dmin := r
    for k in [0:n] do
      g := g.set! k (g[k]! - q * d[k]! / r3)
      for l in [0:n] do
        let delta := if k == l then 1.0 / r3 else 0.0
        H := H.set! (k * n + l) (H[k * n + l]! + q * (3.0 * d[k]! * d[l]! / r5 - delta))
  return ⟨g, H, W, sw, V, dmin, gs⟩

def nrm (v : Array Float) : Float := Float.sqrt (v.foldl (fun s a => s + a * a) 0.0)

/-- Gaussian elimination with partial pivoting: solve A s = b -/
def gsolve (A0 : Array Float) (b0 : Array Float) : Option (Array Float) := Id.run do
  let n := b0.size
  let mut A := A0
  let mut b := b0
  let mut scale := 0.0
  for a in A0 do scale := max scale a.abs
  for col in [0:n] do
    let mut piv := col
    for r in [col+1:n] do
      if (A[r * n + col]!).abs > (A[piv * n + col]!).abs then piv := r
    if (A[piv * n + col]!).abs ≤ 1e-14 * scale then return none
    if piv != col then
      for k in [0:n] do
        let t := A[col * n + k]!
        A := A.set! (col * n + k) A[piv * n + k]!
        A := A.set! (piv * n + k) t
      let t := b[col]!
      b := b.set! col b[piv]!
      b := b.set! piv t
    for r in [col+1:n] do
      let f := A[r * n + col]! / A[col * n + col]!
      for k in [col:n] do
        A := A.set! (r * n + k) (A[r * n + k]! - f * A[col * n + k]!)
      b := b.set! r (b[r]! - f * b[col]!)
  let mut s := Array.replicate n 0.0
  for ii in [0:n] do
    let i := n - 1 - ii
    let mut acc := b[i]!
    for k in [i+1:n] do acc := acc - A[i * n + k]! * s[k]!
    s := s.set! i (acc / A[i * n + i]!)
  return some s

/-- cyclic Jacobi eigenvalues (ascending) of a symmetric n×n matrix -/
def eigs (A0 : Array Float) (n : Nat) : Array Float := Id.run do
  let mut A := A0
  for _ in [0:60] do
    let mut off := 0.0
    let mut dia := 0.0
    for p in [0:n] do
      dia := dia + A[p * n + p]! * A[p * n + p]!
      for q in [p+1:n] do off := off + A[p * n + q]! * A[p * n + q]!
    if off ≤ 1e-34 * dia then break
    for p in [0:n] do
      for q in [p+1:n] do
        let apq := A[p * n + q]!
        if apq != 0.0 then
          let th := (A[q * n + q]! - A[p * n + p]!) / (2.0 * apq)
          let sg := if th ≥ 0.0 then 1.0 else -1.0
          let t := sg / (th.abs + Float.sqrt (th * th + 1.0))
          let cc := 1.0 / Float.sqrt (t * t + 1.0)
          let ss := t * cc
          for k in [0:n] do
            let akp := A[k * n + p]!
            let akq := A[k * n + q]!
            A := A.set! (k * n + p) (cc * akp - ss * akq)
            A := A.set! (k * n + q) (ss * akp + cc * akq)
          for k in [0:n] do
            let apk := A[p * n + k]!
            let aqk := A[q * n + k]!
            A := A.set! (p * n + k) (cc * apk - ss * aqk)
            A := A.set! (q * n + k) (ss * apk + cc * aqk)
  let d := (List.range n).map fun i => A[i * n + i]!
  return (d.toArray.qsort (· < ·))

/-- Newton for grad = 0 from x0, step capped at `cap`·dmin. Returns the polished point and its
residual. -/
def newton (c : Cfg) (x0 : Array Float) (ctr : Array Float) (far : Float) (cap : Float)
    (maxIt : Nat := 400) :
    Option (Array Float × Float) := Id.run do
  let n := x0.size
  let mut x := x0
  let mut good := 0
  for _ in [0:maxIt] do
    let e := ev c x
    let res := nrm e.g / e.gs
    if res < 1e-13 then good := good + 1 else good := 0
    if good ≥ 3 then
      return some (x, res)
    match gsolve e.H (e.g.map (- ·)) with
    | none => return none
    | some s =>
      let ls := nrm s
      let lim := cap * e.dmin
      let f := if ls > lim then lim / ls else 1.0
      x := (List.range n).toArray.map fun k => x[k]! + f * s[k]!
      let mut dc := 0.0
      for k in [0:min n 3] do dc := dc + (x[k]! - ctr[k]!) ^ 2
      if Float.sqrt dc > far then return none
  return none

structure Eq3 where
  x : Array Float
  hits : Nat
  res : Float
deriving Inhabited

def dist (a b : Array Float) : Float := Id.run do
  let mut s := 0.0
  for k in [0:a.size] do s := s + (a[k]! - b[k]!) ^ 2
  return Float.sqrt s

def insertEq (es : Array Eq3) (x : Array Float) (dm : Float) (res : Float) (tol : Float := 1e-7) :
    Array Eq3 × Bool := Id.run do
  for i in [0:es.size] do
    if dist es[i]!.x x < tol * dm then
      let e := es[i]!
      return (es.set! i { e with hits := e.hits + 1, res := min e.res res }, false)
  return (es.push ⟨x, 1, res⟩, true)

/-- start point families in R^3 -/
def start (c : Cfg) (g : G) (ctr : Array Float) (L : Float) (lo hi : Array Float) :
    Array Float × G := Id.run do
  let mut g := g
  let (u, g1) := g.u
  g := g1
  let ns := c.q.size
  let pick (g : G) (k : Nat) : Nat × G :=
    let (a, g') := g.u; (min (k - 1) (a * k.toFloat).toUInt64.toNat, g')
  if u < 0.40 then
    -- near a site, log-uniform radius 1e-6 .. 3 L
    let (i, g1) := pick g ns
    let (a, g2) := g1.u
    let (d, g3) := g2.dir 3
    g := g3
    let r := L * Float.exp (Float.log 1e-6 + a * (Float.log 3.0 - Float.log 1e-6))
    let p := c.p[i]!
    return ((List.range 3).toArray.map fun k => p[k]! + r * d[k]!, g)
  else if u < 0.65 then
    -- uniform in an enlarged box (z box enlarged to ±L)
    let mut x := #[]
    for k in [0:3] do
      let (a, g') := g.u
      g := g'
      let l := if k < 2 then lo[k]! - 0.5 * L else ctr[2]! - L
      let h := if k < 2 then hi[k]! + 0.5 * L else ctr[2]! + L
      x := x.push (l + a * (h - l))
    return (x, g)
  else if u < 0.80 then
    -- box in x,y with log-uniform small |z|
    let mut x := #[]
    for k in [0:2] do
      let (a, g') := g.u
      g := g'
      x := x.push (lo[k]! - 0.5 * L + a * (hi[k]! - lo[k]! + L))
    let (a, g1) := g.u
    let (b, g2) := g1.u
    g := g2
    let z := ctr[2]! + (if b < 0.5 then 1.0 else -1.0) * L *
      Float.exp (Float.log 1e-6 + a * (Float.log 0.5 - Float.log 1e-6))
    return (x.push z, g)
  else if u < 0.92 then
    -- on a segment between two sites, with an offset
    let (i, g1) := pick g ns
    let (j, g2) := pick g1 ns
    let (t, g3) := g2.u
    let (a, g4) := g3.u
    let (d, g5) := g4.dir 3
    g := g5
    let r := L * Float.exp (Float.log 1e-5 + a * (Float.log 1.0 - Float.log 1e-5))
    let t := -0.5 + 2.0 * t
    let pi := c.p[i]!
    let pj := c.p[j]!
    return ((List.range 3).toArray.map fun k => pi[k]! + t * (pj[k]! - pi[k]!) + r * d[k]!, g)
  else
    -- far field, radius log-uniform L .. 40 L around the centre
    let (a, g1) := g.u
    let (d, g2) := g1.dir 3
    g := g2
    let r := L * Float.exp (a * Float.log 40.0)
    return ((List.range 3).toArray.map fun k => ctr[k]! + r * d[k]!, g)

structure Info where
  x : Array Float
  idx : Nat
  W : Float
  wr : Float
  V : Float
  e : Array Float
  ratio : Float
  u : Array Float
  hits : Nat
  res : Float
  dmin : Float
deriving Inhabited

def info (c : Cfg) (e : Eq3) : Info :=
  let v := ev c e.x
  let ei := eigs v.H 3
  let idx := (ei.filter (· < 0.0)).size
  let mn := ei.foldl (fun m a => min m a.abs) 1e300
  let mx := ei.foldl (fun m a => max m a.abs) 0.0
  let ng := c.negIdx
  let u := ng.map fun i => 1.0 / dist e.x c.p[i]!
  ⟨e.x, idx, v.W, v.W / v.sw, v.V, ei, mn / mx, u, e.hits, nrm v.g / v.gs, v.dmin⟩

def isZeroW (i : Info) : Bool := i.wr.abs < 1e-10
def isLight (i : Info) : Bool := i.W ≤ 0.0 || isZeroW i
def isCrest (i : Info) : Bool := isLight i && i.idx == 2
def isStrict (i : Info) : Bool := i.W < 0.0 && !isZeroW i

def uDedupe (us : Array (Array Float)) : Nat := Id.run do
  let mut reps : Array (Array Float) := #[]
  for u in us do
    let mut found := false
    for r in reps do
      if dist u r < 1e-8 * nrm r then found := true
    if !found then reps := reps.push u
  return reps.size

def fv (x : Array Float) (d : Nat := 15) : String :=
  "(" ++ ", ".intercalate (x.toList.map (sci · d)) ++ ")"

end Max.Hypotheses.PolyMax.Scratch.Census.Lift.Verify

open Max.Hypotheses.PolyMax.Scratch.Census.Lift.Verify in
def main (args : List String) : IO Unit := do
  let file := args[0]!
  let S := (args[1]!).toNat!
  let S4 := (args[2]!).toNat!
  let seed := (args[3]!).toNat!.toUInt64
  let c0 := parseCfg (← IO.FS.readFile file)
  let hf : Float := ((args.getD 4 "1").splitOn "x").head!.toNat!.toFloat / 1000000.0
  let qi := (args.getD 5 "0").toNat!
  let qt : Float := (pf? (args.getD 6 "1")).getD 1.0
  let c : Cfg := ⟨c0.p.map (fun p => #[p[0]!, p[1]!, hf * p[2]!]),
    (List.range c0.q.size).toArray.map fun i =>
      if i + 1 == qi then qt * c0.q[i]! else c0.q[i]!⟩
  IO.println s!"# height factor {hf}  charge index {qi} scaled by {qt}"
  let ns := c.q.size
  let ng := c.negIdx
  let m := ns - ng.size
  IO.println s!"# verifier census  file={file}  starts={S} starts4={S4} seed={seed}"
  IO.println s!"sites={ns} negative={ng.size} m={m} Q={sci c.Q}"
  for i in [0:ns] do
    IO.println s!"  p{i+1} = {fv c.p[i]!}  q{i+1} = {sci c.q[i]!}"
  if ng.size != 2 then IO.println "WARNING: not exactly two negative charges"
  -- geometry
  let mut ctr := #[0.0, 0.0, 0.0]
  for p in c.p do ctr := (List.range 3).toArray.map fun k => ctr[k]! + p[k]! / ns.toFloat
  let mut L := 0.0
  let mut lo := #[1e300, 1e300, 1e300]
  let mut hi := #[-1e300, -1e300, -1e300]
  for p in c.p do
    L := max L (dist p ctr)
    lo := (List.range 3).toArray.map fun k => min lo[k]! p[k]!
    hi := (List.range 3).toArray.map fun k => max hi[k]! p[k]!
  -- minimal site separation
  let mut sep := 1e300
  for i in [0:ns] do
    for j in [i+1:ns] do sep := min sep (dist c.p[i]! c.p[j]!)
  IO.println s!"scale L={s3 L} min site separation={s3 sep}"
  -- planarity: max |height| of sites over the least-squares plane through p1,p2,p3-ish:
  -- use max tetra volume / area
  -- R^3 census
  let mut g : G := ⟨seed * 7919 + 17⟩
  let mut es : Array Eq3 := #[]
  let mut conv := 0
  let mut newAt : Array Nat := #[]
  for k in [0:S] do
    let (x0, g') := start c g ctr L lo hi
    g := g'
    -- alternate caps for diversity
    let cap := if k % 2 == 0 then 0.5 else 0.25
    match newton c x0 ctr (200.0 * L) cap with
    | none => pure ()
    | some (x, res) =>
      conv := conv + 1
      let dm := (ev c x).dmin
      let (es', isNew) := insertEq es x dm res
      es := es'
      if isNew then newAt := newAt.push k
  let infos := (es.map (info c)).qsort
    (fun a b => a.x[0]! < b.x[0]! || (a.x[0]! == b.x[0]! && a.x[1]! < b.x[1]!))
  let n1 := (infos.filter (·.idx == 1)).size
  let n2 := (infos.filter (·.idx == 2)).size
  let nOther := (infos.filter fun i => i.idx != 1 && i.idx != 2).size
  let crests := infos.filter isCrest
  let cS := (crests.filter isStrict).size
  let cZ := (crests.filter isZeroW).size
  let h := (infos.filter fun i => i.idx == 1 && isStrict i).size
  let hZ := (infos.filter fun i => i.idx == 1 && isZeroW i).size
  let H1 := (infos.filter fun i => i.idx == 1 && !isLight i).size
  let H2 := (infos.filter fun i => i.idx == 2 && !isLight i).size
  let cU := uDedupe (crests.map (·.u))
  let cSU := uDedupe ((crests.filter isStrict).map (·.u))
  let sQ : Int := if c.Q > 0.0 then 1 else if c.Q < 0.0 then -1 else 0
  let degL : Int := (n1 : Int) - (n2 : Int)
  let degR : Int := sQ - ((m : Int) - 2)
  IO.println (s!"R3: converged={conv} distinct={infos.size} idx1={n1} idx2={n2} " ++
    s!"other(idx0/3)={nOther}")
  IO.println (s!"    crests={crests.size} (strict W<0: {cS}, W=0: {cZ})  " ++
    s!"crest u-points={cU} strict u-points={cSU}")
  IO.println s!"    light idx1 W<0 h={h} (W=0 idx1: {hZ})  heavy idx1 H1={H1}  heavy idx2 H2={H2}"
  IO.println (s!"    last start index that found a new point = {newAt.back?.getD 0} of {S}; " ++
    s!"minimal hits = {infos.foldl (fun a i => min a i.hits) 1000000000}")
  IO.println (s!"degree check: n1-n2 = {degL}  vs sign(Q)-(m-2) = {degR}  -> " ++
    s!"{degL == degR && nOther == 0}")
  let mut minR := 1.0
  let mut minRc := 1.0
  let mut maxRes := 0.0
  let mut minSep := 1e300
  for i in infos do
    minR := min minR i.ratio
    maxRes := max maxRes i.res
    if isCrest i then minRc := min minRc i.ratio
  for i in [0:infos.size] do
    for j in [i+1:infos.size] do
      minSep := min minSep (dist infos[i]!.x infos[j]!.x / min infos[i]!.dmin infos[j]!.dmin)
  IO.println (s!"nondegeneracy: min|eig|/max|eig| all={s3 minR} crests={s3 minRc}; " ++
    s!"max residual |gradV|/sum|q|/r^2={s3 maxRes}; min pair distance/dmin={s3 minSep}")
  -- trace check
  let mut maxTr := 0.0
  for i in infos do
    let tr := i.e.foldl (· + ·) 0.0
    let sc := i.e.foldl (fun a b => max a b.abs) 0.0
    maxTr := max maxTr (tr.abs / sc)
  IO.println s!"max |trace Hess|/max|eig| = {s3 maxTr} (harmonic: 0)"
  for i in infos do
    let cls := if isCrest i then (if isZeroW i then "CREST(W=0)" else "CREST")
      else if isLight i then "light" else "heavy"
    IO.println (s!"  {cls} idx={i.idx} x={fv i.x} W={sci i.W} W/sum|w|={s3 i.wr} " ++
      s!"V={sci i.V} eig={fv i.e 6} ratio={s3 i.ratio} u={fv i.u} dmin={s3 i.dmin} " ++
      s!"res={s3 i.res} hits={i.hits}")
  -- R^4 ghost search
  let mut gh : Array Eq3 := #[]
  let mut r3from4 : Array Eq3 := #[]
  let mut conv4 := 0
  let mut conv4on3 := 0
  for k in [0:S4] do
    let (x0, g1) := start c g ctr L lo hi
    let (a, g2) := g1.u
    g := g2
    let w := L * Float.exp (Float.log 1e-4 + a * (Float.log 2.0 - Float.log 1e-4))
    let cap := if k % 2 == 0 then 0.5 else 0.25
    match newton c (x0.push w) ctr (200.0 * L) cap with
    | none => pure ()
    | some (x, res) =>
      conv4 := conv4 + 1
      let dm := (ev c x).dmin
      if x[3]!.abs > 1e-6 * dm then
        let x' := x.set! 3 x[3]!.abs
        gh := (insertEq gh x' dm res).1
      else
        conv4on3 := conv4on3 + 1
        let x3 := #[x[0]!, x[1]!, x[2]!]
        r3from4 := (insertEq r3from4 x3 dm res 1e-6).1
  -- R^3 points reached from R^4 starts that are absent from the R^3 census
  let mut missing := 0
  for e in r3from4 do
    let mut f := false
    for i in infos do
      if dist i.x e.x < 1e-6 * i.dmin then f := true
    if !f then
      missing := missing + 1
      IO.println s!"  MISSING from R3 census (found via R4): x={fv e.x}"
  let mut M4 := 0
  let mut S4c := 0
  for gg in gh do
    let v := ev c gg.x
    let ei := eigs v.H 4
    let id := (ei.filter (· < 0.0)).size
    if id % 2 == 0 then M4 := M4 + 1 else S4c := S4c + 1
    IO.println s!"  GHOST x={fv gg.x} idx4={id} eig={fv ei 4}"
  IO.println (s!"R4: converged={conv4} (to w=0: {conv4on3}, distinct R3 points reached " ++
    s!"{r3from4.size}, missing from R3 census {missing}) ghost pairs={gh.size} M4={M4} " ++
    s!"S4={S4c}")
  let lhs : Int := (cS : Int) - (h : Int) + (M4 : Int) - (S4c : Int)
  let rhs : Int := if c.Q > 0.0 then -2 else -1
  IO.println (s!"Morse: c-h+M4-S4 = {cS}-{h}+{M4}-{S4c} = {lhs} vs -1-[Q>0] = {rhs} -> " ++
    s!"{lhs == rhs && cZ == 0 && hZ == 0}")
  IO.println (s!"SUMMARY file={file} seed={seed} N={infos.size} n1={n1} n2={n2} " ++
    s!"crests={crests.size} strict={cS} crestU={cU} h={h} H1={H1} H2={H2} " ++
    s!"deg={degL == degR} morse={lhs == rhs} ghosts={gh.size} missing={missing} " ++
    s!"minRatioCrest={s3 minRc} minRatioAll={s3 minR}")
