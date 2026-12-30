/-! # Independent verifier of the gadget records (Lean `Float`, evidence only)

Written from scratch by the verifier, no code shared with the agent. Jets of V in dimension
d = 3 or 4 (sites in R³, padded with 0), Newton with Gaussian elimination and partial pivoting,
step at most 0.3 of the distance to the nearest site, converged when |grad V| / Σ |q_k| / r_k²
< 10⁻¹⁴ twice; eigenvalues by cyclic Jacobi. Starts: log-radius shells around every site
(e⁻¹⁴ to e^0.5 diam, half flattened towards z = 0 for coplanar sites), box and slab starts,
starts along segments between sites, exact in-plane starts; then up to five rounds of K local
restarts around every point found (radius e⁻⁹ to 1 of the nearest-site distance, mirrored in z
for coplanar sites) until nothing new appears. Points merged within 10⁻⁷ of the nearest-site
distance, u-points within 10⁻⁹. A crest has index 2 and W / Σ|w| ≤ 10⁻¹⁰, strict if below
-10⁻¹⁰.

- `ver3 c3 FILE N SEED [K]` (K = 300): census in R³ of the configuration in FILE (rows
  `x y z q`); prints the sites, every equilibrium, and the summary: degree check
  n₁ - n₂ = sgn Q - (m - 2), crests as u-points (strict and W = 0), light points of index 1,
  heavy points, the Morse check c - h = -1 - [Q > 0] over u-points, the smallest eigenvalue
  ratio, the largest residual, the fewest hits and the failed starts.
- `ver3 r4 FILE N SEED [K]`: census in R⁴ of the equilibria off R³ (w > 0), seeded also by
  every R³ equilibrium lifted to w = 10⁻³ of its nearest-site distance; prints M4 (det H > 0)
  and S4 (det H < 0).
- `ver3 tilt FILE DELTA SEED OUT`: writes FILE with every height raised by
  DELTA · diam · U[-1, 1] (the verifier's own random stream) to OUT.

Backs the verifier's checks V1 to V3 in `README.md` (`reports/MechanismCheck.txt`): every
record reproduces, M4 = S4 = 0 for the tilted records and `rec2`, and the counterexamples
`my_m<m>_t<delta>_s<seed>.txt` to the robustness under tilt claimed in C7.

Written in the fifteenth session.
Source: verifier `max.2K3fI9am`, built there as `V.lean` from `VLib.lean` and `VMain.lean`, binary
`ver3`.
See `README.md` in this directory. Compile from `proofs/` to a binary under `$TMPDIR`,
never in the tree:
`lake env lean -c $TMPDIR/ver3.c Max/Hypotheses/PolyMax/Scratch/Census/Gadget/Verify.lean` and
`leanc -O2 $TMPDIR/ver3.c -o $TMPDIR/ver3` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Census.Gadget.Verify

structure Site where
  p : Array Float   -- length 4
  q : Float
deriving Inhabited

-- ---------- parsing / formatting ----------
def digitsL (s : List Char) : Nat :=
  s.foldl (fun a c => if c.isDigit then a*10 + (c.toNat - '0'.toNat) else a) 0

def parseF (s0 : String) : Float := Id.run do
  let cs := s0.toList.filter (fun c => c != ' ' && c != '\t' && c != '\r' && c != '\n')
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let mant := cs.takeWhile (fun c => c != 'e' && c != 'E')
  let rest := cs.dropWhile (fun c => c != 'e' && c != 'E')
  let ex : Int := match rest with
    | _ :: '-' :: r => -((digitsL r : Nat) : Int)
    | _ :: '+' :: r => ((digitsL r : Nat) : Int)
    | _ :: r => ((digitsL r : Nat) : Int)
    | [] => 0
  let ip := mant.takeWhile (· != '.')
  let fp := (mant.dropWhile (· != '.')).drop 1
  let m := digitsL (ip ++ fp)
  let e10 : Int := ex - fp.length
  let v := if e10 >= 0 then Float.ofScientific m false e10.toNat
    else Float.ofScientific m true (-e10).toNat
  return if neg then -v else v

def padL (s : String) (n : Nat) (c : Char) : String :=
  String.ofList (List.replicate (n - s.length) c) ++ s

def tokens (ln : String) : List String :=
  let rec go (cs : List Char) (cur : List Char) (acc : List String) : List String :=
    match cs with
    | [] => (if cur.isEmpty then acc else String.ofList cur.reverse :: acc).reverse
    | c :: r =>
      if c == ' ' || c == '\t' || c == '\r' then
        go r [] (if cur.isEmpty then acc else String.ofList cur.reverse :: acc)
      else go r (c :: cur) acc
  go ln.toList [] []

/-- 15 significant digits, scientific. -/
def fmt (x : Float) : String := Id.run do
  if x == 0.0 then return "0.00000000000000e0"
  if x.isNaN then return "NaN"
  let sg := if x < 0.0 then "-" else ""
  let a := x.abs
  let mut e : Int := (Float.floor (Float.log10 a)).toInt64.toInt
  let mut mt := a / Float.pow 10.0 (Float.ofInt e)
  if mt >= 10.0 then mt := mt / 10.0; e := e + 1
  if mt < 1.0 then mt := mt * 10.0; e := e - 1
  let mut dg := (Float.round (mt * 1e14)).toUInt64.toNat
  if dg >= 1000000000000000 then dg := dg / 10; e := e + 1
  let hd := dg / 100000000000000
  let tl := dg % 100000000000000
  return sg ++ toString hd ++ "." ++ padL (toString tl) 14 '0' ++ "e" ++ toString e

/-- short format, 6 significant digits -/
def fs (x : Float) : String := Id.run do
  if x == 0.0 then return "0"
  let sg := if x < 0.0 then "-" else ""
  let a := x.abs
  let mut e : Int := (Float.floor (Float.log10 a)).toInt64.toInt
  let mut mt := a / Float.pow 10.0 (Float.ofInt e)
  if mt >= 10.0 then mt := mt / 10.0; e := e + 1
  if mt < 1.0 then mt := mt * 10.0; e := e - 1
  let mut dg := (Float.round (mt * 1e5)).toUInt64.toNat
  if dg >= 1000000 then dg := dg / 10; e := e + 1
  return sg ++ toString (dg / 100000) ++ "." ++ padL (toString (dg % 100000)) 5 '0' ++ "e"
    ++ toString e

def readCfg (path : String) : IO (Array Site) := do
  let txt ← IO.FS.readFile path
  let mut out : Array Site := #[]
  for ln in txt.splitOn "\n" do
    let ws := tokens ln
    if ws.isEmpty || (ws[0]!.toList.headD (Char.ofNat 32)) == (Char.ofNat 35) then continue
    if ws.length < 4 then continue
    out := out.push
      { p := #[parseF ws[0]!, parseF ws[1]!, parseF ws[2]!, 0.0], q := parseF ws[3]! }
  return out

-- ---------- RNG ----------
def xs (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)
def u01 (s : UInt64) : Float := ((s * 2685821657736338717) >>> 11).toFloat / 9007199254740992.0

-- ---------- jets ----------
structure Jet where
  V : Float
  g : Array Float
  H : Array Float   -- flat d*d
  W : Float
  Wa : Float
  gs : Float
  rmin : Float
deriving Inhabited

def jet (ss : Array Site) (d : Nat) (x : Array Float) : Jet := Id.run do
  let mut V := 0.0
  let mut g := Array.replicate d 0.0
  let mut H := Array.replicate (d*d) 0.0
  let mut W := 0.0; let mut Wa := 0.0; let mut gs := 0.0; let mut rmin := 1e300
  for s in ss do
    let mut r2 := 0.0
    let mut dv := Array.replicate d 0.0
    for j in [0:d] do
      let dj := x[j]! - s.p[j]!
      dv := dv.set! j dj
      r2 := r2 + dj*dj
    let r := Float.sqrt r2
    let r3 := r2*r
    let r5 := r3*r2
    V := V + s.q / r
    W := W + s.q / r3
    Wa := Wa + s.q.abs / r3
    gs := gs + s.q.abs / r2
    if r < rmin then rmin := r
    for j in [0:d] do
      g := g.set! j (g[j]! - s.q * dv[j]! / r3)
      for k in [0:d] do
        let h := s.q * (3.0*dv[j]!*dv[k]!/r5 - (if j == k then 1.0/r3 else 0.0))
        H := H.set! (j*d+k) (H[j*d+k]! + h)
  return {V, g, H, W, Wa, gs, rmin}

def nrm (v : Array Float) : Float := Float.sqrt (v.foldl (fun a b => a + b*b) 0.0)

/-- Gaussian elimination with partial pivoting; returns none if singular. -/
def solve (d : Nat) (A0 : Array Float) (b0 : Array Float) : Option (Array Float) := Id.run do
  let mut A := A0
  let mut b := b0
  for c in [0:d] do
    let mut piv := c
    let mut best := (A[c*d+c]!).abs
    for r in [c+1:d] do
      if (A[r*d+c]!).abs > best then best := (A[r*d+c]!).abs; piv := r
    if best == 0.0 then return none
    if piv != c then
      for k in [0:d] do
        let t := A[c*d+k]!
        A := A.set! (c*d+k) A[piv*d+k]!
        A := A.set! (piv*d+k) t
      let t := b[c]!
      b := b.set! c b[piv]!
      b := b.set! piv t
    for r in [c+1:d] do
      let f := A[r*d+c]! / A[c*d+c]!
      for k in [c:d] do
        A := A.set! (r*d+k) (A[r*d+k]! - f*A[c*d+k]!)
      b := b.set! r (b[r]! - f*b[c]!)
  let mut x := Array.replicate d 0.0
  for i' in [0:d] do
    let i := d - 1 - i'
    let mut s := b[i]!
    for k in [i+1:d] do s := s - A[i*d+k]!*x[k]!
    x := x.set! i (s / A[i*d+i]!)
  return some x

/-- cyclic Jacobi eigenvalues of a symmetric d x d matrix (flat), sorted ascending. -/
def eigs (d : Nat) (A0 : Array Float) : Array Float := Id.run do
  let mut A := A0
  for _ in [0:100] do
    let mut off := 0.0
    let mut tot := 0.0
    for i in [0:d] do
      for j in [0:d] do
        tot := tot + A[i*d+j]!*A[i*d+j]!
        if i != j then off := off + A[i*d+j]!*A[i*d+j]!
    if off <= 1e-34 * tot then break
    for p in [0:d] do
      for q in [p+1:d] do
        let apq := A[p*d+q]!
        if apq != 0.0 then
          let app := A[p*d+p]!
          let aqq := A[q*d+q]!
          let th := (aqq - app) / (2.0*apq)
          let t := (if th >= 0.0 then 1.0 else -1.0) / (th.abs + Float.sqrt (th*th + 1.0))
          let c := 1.0 / Float.sqrt (t*t + 1.0)
          let s := t*c
          -- rotate rows/cols p,q : A' = J^T A J
          for k in [0:d] do
            let akp := A[k*d+p]!
            let akq := A[k*d+q]!
            A := A.set! (k*d+p) (c*akp - s*akq)
            A := A.set! (k*d+q) (s*akp + c*akq)
          for k in [0:d] do
            let apk := A[p*d+k]!
            let aqk := A[q*d+k]!
            A := A.set! (p*d+k) (c*apk - s*aqk)
            A := A.set! (q*d+k) (s*apk + c*aqk)
  let mut ev := (List.range d).toArray.map (fun i => A[i*d+i]!)
  ev := ev.qsort (· < ·)
  return ev

def det (d : Nat) (A : Array Float) : Float := (eigs d A).foldl (· * ·) 1.0

/-- damped Newton on grad V = 0.  Step capped at 0.3 * distance to nearest site. -/
def newton (ss : Array Site) (d : Nat) (x0 : Array Float) (far : Float) (ctr : Array Float) :
    Option (Array Float) := Id.run do
  let mut x := x0
  let mut good := 0
  for _ in [0:400] do
    let J := jet ss d x
    if J.rmin < 1e-14 * far then return none
    let rel := nrm J.g / J.gs
    if rel < 1e-14 then
      good := good + 1
      if good >= 2 then return some x
    match solve d J.H (J.g.map (fun t => -t)) with
    | none => return none
    | some s =>
      let ns := nrm s
      let cap := 0.3 * J.rmin
      let f := if ns > cap then cap / ns else 1.0
      x := (List.range d).toArray.map (fun j => x[j]! + f*s[j]!)
    let mut dc := 0.0
    for j in [0:d] do dc := dc + (x[j]! - ctr[j]!)*(x[j]! - ctr[j]!)
    if Float.sqrt dc > far then return none
  return none

structure Eqp where
  x : Array Float
  V : Float
  W : Float
  Wa : Float
  ev : Array Float
  idx : Nat
  rel : Float
  rmin : Float
  ua : Float
  ub : Float
  hits : Nat
deriving Inhabited

def mkEq (ss : Array Site) (d : Nat) (x : Array Float) : Eqp :=
  let J := jet ss d x
  let ev := eigs d J.H
  let idx := ev.foldl (fun a e => if e < 0.0 then a+1 else a) 0
  let dist (i : Nat) : Float := Id.run do
    let mut r2 := 0.0
    for j in [0:d] do r2 := r2 + (x[j]! - ss[i]!.p[j]!)^2
    return Float.sqrt r2
  { x, V := J.V, W := J.W, Wa := J.Wa, ev, idx, rel := nrm J.g / J.gs, rmin := J.rmin,
    ua := 1.0 / dist 0, ub := 1.0 / dist 1, hits := 1 }

def dist2 (a b : Array Float) : Float := Id.run do
  let mut s := 0.0
  for j in [0:a.size] do s := s + (a[j]! - b[j]!)^2
  return s

/-- insert or count a hit -/
def insertEq (es : Array Eqp) (e : Eqp) : Array Eqp × Bool := Id.run do
  for i in [0:es.size] do
    let f := es[i]!
    if Float.sqrt (dist2 f.x e.x) < 1e-7 * f.rmin then
      return (es.set! i { f with hits := f.hits + 1 }, false)
  return (es.push e, true)

def randDir (s0 : UInt64) (d : Nat) : UInt64 × Array Float := Id.run do
  let mut s := s0
  let mut v := Array.replicate d 0.0
  for j in [0:d] do
    s := xs s; let a := u01 s
    s := xs s; let b := u01 s
    let gsn := Float.sqrt (-2.0 * Float.log (a + 1e-300)) * Float.cos (6.283185307179586 * b)
    v := v.set! j gsn
  let n := nrm v
  return (s, v.map (· / n))

def boxOf (ss : Array Site) : Array Float × Array Float × Float := Id.run do
  let mut lo := #[1e300, 1e300, 1e300]
  let mut hi := #[-1e300, -1e300, -1e300]
  for s in ss do
    for j in [0:3] do
      lo := lo.set! j (min lo[j]! s.p[j]!)
      hi := hi.set! j (max hi[j]! s.p[j]!)
  let mut D := 0.0
  for a in ss do
    for b in ss do
      D := max D (Float.sqrt (dist2 a.p b.p))
  return (lo, hi, D)

/-- one random start in dimension d (3 or 4).  For d = 4 the 4th coordinate is set to a positive
log-height. -/
def genStart (ss : Array Site) (d : Nat) (planar : Bool) (s0 : UInt64) (t : Nat) :
    UInt64 × Array Float × Bool := Id.run do
  let (lo, hi, D) := boxOf ss
  let n := ss.size
  let mut s := s0
  s := xs s; let r1 := u01 s
  s := xs s; let r2 := u01 s
  s := xs s; let r3 := u01 s
  s := xs s; let r4 := u01 s
  s := xs s; let r5 := u01 s
  s := xs s; let r6 := u01 s
  let kind := t % 10
  let mut x := Array.replicate d 0.0
  let mut inPlane := false
  if kind <= 2 then
    let k := (r1 * n.toFloat).toUInt64.toNat % n
    let rad := D * Float.exp (-14.0 * r2 + 0.5)
    let (s', v) := randDir s 3
    s := s'
    let flat := if planar && r3 < 0.5 then Float.exp (-10.0 * r4) else 1.0
    x := #[ss[k]!.p[0]! + rad*v[0]!, ss[k]!.p[1]! + rad*v[1]!, ss[k]!.p[2]! + rad*v[2]!*flat]
  else if kind <= 4 then
    let h := D * Float.exp (-12.0 * r3) * (if r4 < 0.5 then -1.0 else 1.0)
    x := #[lo[0]! - 0.5*D + (hi[0]! - lo[0]! + D)*r1, lo[1]! - 0.5*D + (hi[1]! - lo[1]! + D)*r2,
      0.5*(lo[2]!+hi[2]!) + h]
  else if kind == 5 then
    x := #[lo[0]! - D + (hi[0]! - lo[0]! + 2.0*D)*r1, lo[1]! - D + (hi[1]! - lo[1]! + 2.0*D)*r2,
      0.5*(lo[2]!+hi[2]!) + D*(2.0*r3-1.0)]
  else if kind <= 7 then
    let i := (r1 * n.toFloat).toUInt64.toNat % n
    let j := (r2 * n.toFloat).toUInt64.toNat % n
    let j := if i == j then (j + 1) % n else j
    let L := Float.sqrt (dist2 ss[i]!.p ss[j]!.p)
    let (s', v) := randDir s 3
    s := s'
    let rad := L * Float.exp (-10.0 * r4)
    let flat := if planar && r5 < 0.5 then Float.exp (-10.0 * r6) else 1.0
    x := (List.range 3).toArray.map (fun c =>
      ss[i]!.p[c]! + r3*(ss[j]!.p[c]! - ss[i]!.p[c]!) + rad*v[c]! * (if c == 2 then flat else 1.0))
  else
    -- in-plane starts (exact plane z = 0 for coplanar sites)
    inPlane := planar
    if r5 < 0.5 then
      let k := (r1 * n.toFloat).toUInt64.toNat % n
      let rad := D * Float.exp (-14.0 * r2 + 0.5)
      let th := 6.283185307179586 * r3
      x := #[ss[k]!.p[0]! + rad*Float.cos th, ss[k]!.p[1]! + rad*Float.sin th,
        if planar then 0.0 else ss[k]!.p[2]!]
    else
      x := #[lo[0]! - 0.5*D + (hi[0]! - lo[0]! + D)*r1, lo[1]! - 0.5*D + (hi[1]! - lo[1]! + D)*r2,
        if planar then 0.0 else 0.5*(lo[2]!+hi[2]!)]
  if d == 4 then
    s := xs s; let r7 := u01 s
    x := x.push (D * Float.exp (-12.0 * r7 + 0.5))
  return (s, x, inPlane)

def center (ss : Array Site) (d : Nat) : Array Float :=
  (List.range d).toArray.map (fun j => (ss.foldl (fun a s => a + s.p[j]!) 0.0) / ss.size.toFloat)

/-- full census in R^d.  For d = 3 every equilibrium; for d = 4 only those with
|w| > 1e-8 * rmin (normalised w > 0). -/
def census (ss : Array Site) (d : Nat) (N : Nat) (seed : UInt64) (K : Nat)
    (extra : Array (Array Float)) : Array Eqp × Nat := Id.run do
  let (_, _, D) := boxOf ss
  let planar := ss.all (fun s => s.p[2]! == 0.0)
  let ctr := center ss d
  let far := 200.0 * D
  let mut s : UInt64 := seed * 0x9E3779B97F4A7C15 + 0x1234567
  let mut es : Array Eqp := #[]
  let mut fails := 0
  let accept (x : Array Float) : Option (Array Float) :=
    if d == 4 then
      let J := jet ss 4 x
      if x[3]!.abs > 1e-8 * J.rmin then some (x.set! 3 x[3]!.abs) else none
    else
      let x := if planar && x[2]!.abs < 1e-13 * D then x.set! 2 0.0 else x
      some x
  for t in [0:N] do
    let (s', x0, _) := genStart ss d planar s t
    s := s'
    match newton ss d x0 far ctr with
    | some x =>
      match accept x with
      | some x => es := (insertEq es (mkEq ss d x)).1
      | none => pure ()
    | none => fails := fails + 1
  -- seeds supplied from outside (e.g. R^3 equilibria lifted to R^4)
  let mut seeds := extra
  -- phase 2: local restarts around every point found, until nothing new
  for _round in [0:5] do
    let base := (es.map (·.x)) ++ seeds
    seeds := #[]
    let before := es.size
    for e in base do
      let J := jet ss d e
      for k in [0:K] do
        s := xs s; let r := u01 s
        let (s', v) := randDir s d
        s := s'
        let rad := J.rmin * Float.exp (-9.0 * r)
        let mut x0 := (List.range d).toArray.map (fun j => e[j]! + rad * v[j]!)
        if d == 3 && planar && k % 3 == 0 then x0 := x0.set! 2 0.0
        if d == 3 && planar && k % 3 == 1 then x0 := x0.set! 2 (-x0[2]!)
        match newton ss d x0 far ctr with
        | some x =>
          match accept x with
          | some x => es := (insertEq es (mkEq ss d x)).1
          | none => pure ()
        | none => fails := fails + 1
    if es.size == before then break
  return (es.qsort (fun a b => a.V < b.V), fails)

def sameU (a b : Eqp) : Bool := (a.ua - b.ua).abs < 1e-9 * a.ua && (a.ub - b.ub).abs < 1e-9 * a.ub

def uCount (es : Array Eqp) : Nat := Id.run do
  let mut out : Array Eqp := #[]
  for e in es do
    if !(out.any (sameU e)) then out := out.push e
  return out.size

def fmtV (v : Array Float) : String := "(" ++ ", ".intercalate (v.toList.map fmt) ++ ")"

def tiltMain (args : List String) : IO Unit := do
  let ss ← readCfg args[1]!
  let delta := parseF args[2]!
  let seed := args[3]!.toNat!.toUInt64
  let out := args[4]!
  let (_, _, D) := boxOf ss
  let mut s : UInt64 := seed * 0x9E3779B97F4A7C15 + 0x51ab
  let mut txt := "# tilted by verifier: z += delta*diam*U[-1,1], delta=" ++ args[2]! ++
    " seed=" ++ args[3]! ++ "\n"
  for st in ss do
    s := xs s
    let z := st.p[2]! + delta * D * (2.0 * u01 s - 1.0)
    txt := txt ++ s!"{fmt st.p[0]!} {fmt st.p[1]!} {fmt z} {fmt st.q}\n"
  IO.FS.writeFile out txt


end Max.Hypotheses.PolyMax.Scratch.Census.Gadget.Verify

open Max.Hypotheses.PolyMax.Scratch.Census.Gadget.Verify in
def main (args : List String) : IO Unit := do
  let mode := args[0]!
  if mode == "tilt" then tiltMain args; return
  let file := args[1]!
  let N := args[2]!.toNat!
  let seed := args[3]!.toNat!.toUInt64
  let K := (args.getD 4 "300").toNat!
  let ss ← readCfg file
  let n := ss.size
  let m := n - 2
  let Q := ss.foldl (fun a s => a + s.q) 0.0
  let planar := ss.all (fun s => s.p[2]! == 0.0)
  let (_, _, D) := boxOf ss
  IO.println (s!"=== {mode} {file} N={N} seed={seed} K={K}  m={m} Q={fmt Q} planar={planar} " ++
    s!"diam={fmt D}")
  for i in [0:n] do
    IO.println s!"  site {i}: {fmtV (ss[i]!.p.extract 0 3)} q={fmt ss[i]!.q}"
  if ss[0]!.q >= 0.0 || ss[1]!.q >= 0.0 || (ss.extract 2 n).any (fun s => s.q <= 0.0) then
    IO.println "  WARNING: sign pattern is not (-,-,+,...)"
  if mode == "c3" then
    let (es, fails) := census ss 3 N seed K #[]
    let tol := 1e-10
    let mut n1 := 0; let mut n2 := 0; let mut nO := 0
    let mut crest : Array Eqp := #[]; let mut crestStrict : Array Eqp := #[]
    let mut crestZero : Array Eqp := #[]
    let mut lh1 : Array Eqp := #[]; let mut lh1s : Array Eqp := #[]
    let mut heavy1 := 0; let mut heavy2 := 0
    let mut minR := 1e300; let mut minRc := 1e300; let mut maxRel := 0.0
    let mut minHits := 1000000000
    for e in es do
      let wr := e.W / e.Wa
      let light := wr <= tol
      let strict := wr < -tol
      let mx := e.ev.foldl (fun a b => max a b.abs) 0.0
      let mn := e.ev.foldl (fun a b => min a b.abs) 1e300
      minR := min minR (mn / mx)
      maxRel := max maxRel e.rel
      minHits := min minHits e.hits
      if e.idx == 1 then n1 := n1 + 1
      else if e.idx == 2 then n2 := n2 + 1
      else nO := nO + 1
      let tag := if e.idx == 2 && light then (if strict then "CREST(W<0)" else "CREST(W=0)")
                 else if e.idx == 1 && light then (if strict then "light1(W<0)" else "light1(W=0)")
                 else s!"heavy{e.idx}"
      if e.idx == 2 && light then
        crest := crest.push e; minRc := min minRc (mn / mx)
        if strict then crestStrict := crestStrict.push e else crestZero := crestZero.push e
      if e.idx == 1 && light then
        lh1 := lh1.push e
        if strict then lh1s := lh1s.push e
      if !light then
        if e.idx == 1 then heavy1 := heavy1 + 1 else heavy2 := heavy2 + 1
      IO.println (s!"   {tag} x={fmtV e.x} W={fmt e.W} W/sum|w|={fmt wr} eig={fmtV e.ev} " ++
        s!"ratio={fs (mn/mx)} V={fmt e.V} u=({fmt e.ua}, {fmt e.ub}) rel={fs e.rel} " ++
        s!"hits={e.hits}")
    let sgnQ : Int := if Q > 0.0 then 1 else if Q < 0.0 then -1 else 0
    let degL : Int := (n1 : Int) - (n2 : Int)
    let degR : Int := sgnQ - ((m : Int) - 2)
    let cU := uCount crest; let cS := uCount crestStrict; let cZ := uCount crestZero
    let hU := uCount lh1; let hS := uCount lh1s
    let morseR : Int := -1 - (if Q > 0.0 then 1 else 0)
    IO.println (s!"SUMMARY {file}: total={es.size} n1={n1} n2={n2} other={nO} | " ++
      s!"degree n1-n2={degL} vs sgnQ-(m-2)={degR} -> {decide (degL = degR) && nO == 0}")
    IO.println (s!"  crests (u-points)={cU} [strict W<0: {cS}, W=0: {cZ}] " ++
      s!"crest points={crest.size} | light idx1 u-points={hU} (strict {hS}) | " ++
      s!"heavy idx1={heavy1} idx2={heavy2}")
    IO.println (s!"  Morse (u-points, W<=0): c-h={(cU:Int)-(hU:Int)} vs -1-[Q>0]={morseR} -> " ++
      s!"{decide ((cU:Int)-(hU:Int) = morseR)} ; strict only: c-h={(cS:Int)-(hS:Int)}")
    IO.println (s!"  min|eig|/max|eig| all={fs minR} crests={fs minRc} ; " ++
      s!"max rel residual={fs maxRel} ; min hits={minHits} ; failed starts={fails}")
  else if mode == "r4" then
    -- lift every R^3 equilibrium into R^4 as extra seeds (w small)
    let (e3, _) := census ss 3 (N/2) (seed+77) (K/3) #[]
    let extra := e3.map (fun e => e.x.push (1e-3 * e.rmin))
    let (es, fails) := census ss 4 N seed K extra
    let mut M4 := 0; let mut S4 := 0
    for e in es do
      let dt := det 4 (jet ss 4 e.x).H
      if dt > 0.0 then M4 := M4 + 1 else S4 := S4 + 1
      IO.println (s!"   R4 idx={e.idx} x={fmtV e.x} W={fmt e.W} det={fmt dt} eig={fmtV e.ev} " ++
        s!"rel={fs e.rel} hits={e.hits}")
    IO.println (s!"R4SUMMARY {file}: off-R^3 points (w>0, mirror pairs counted once) = " ++
      s!"{es.size}: M4(det>0)={M4} S4(det<0)={S4} ; R^3 eq in seed census={e3.size} ; " ++
      s!"failed={fails}")
  else
    IO.println "mode?"
