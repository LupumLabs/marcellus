/-! # CheckCorner: the verifier's program for the local models of claims C, C1 and P

Lean `Float` program, evidence only, written by the verifier of `reports/Probe.txt` (it shares no
code with `Probe.lean`). Local models at a point of the line ab,

  `g = P(ξ) + a₄ (x⁴/24 - x² y²/8 + y⁴/64) - w / |ξ|`,
  `P = k₁ x³ + k₂ x² y + k₃ x y² + k₄ y³ + (h₁ x² + 2 h₂ x y + h₃ y²) / 2 + l₁ x + l₂ y`.

The corner model of the report is `k = (c₁, 0, -3c₁/2, 0)`, `h₁ + 2 h₃ = s₀ ≥ 0`, `w = 1`.
Maxima are found by damped Newton from a log-polar grid of starts (40 radii from `10⁻⁴ R` to
`R`, 36 angles) and kept when the planar Hessian is negative definite.

Arguments:

- `ex`: the explicit corner model `c₁ = 1`, `h = (-2, 3, 1)`, `l = (-3/2, -2)` (so `s₀ = 0`):
  its jet at `(0, 1)` and all its maxima (claim C1 of the report is false).
- `rand N SEED SCALE S0 QUART`: `N` corner models drawn as the report describes (`c₁ = ±1`,
  `h₁, h₂ ∈ SCALE [-1, 1]`, `s₀ ∈ [0, S0 SCALE]`, `l ∈ SCALE² [-1, 1]`; with `QUART = 1`,
  `a₄ = ±1`, `c₁ ∈ SCALE [-1, 1]`, `h` and `s₀` scaled by `SCALE²`, `l` by `SCALE³`); histogram
  of the number of maxima, counts by side, models with maxima on both sides.
- `plant N SEED S0 QUART H2`: plant a maximum: a random point `ξ₀` (radius in `[0.3, 3]`),
  random `h₁ ∈ [-3, 3]`, `h₂ ∈ H2 [-1, 1]`, `s₀ ∈ [0, S0]`, `l` solved from `∇g(ξ₀) = 0`, kept
  when the Hessian at `ξ₀` is negative definite; counts the kept models, the maxima on the
  other side of `y = 0`, how many kept models lie in the box of `rand` with `SCALE = 1` and `3`,
  and the smallest `max |hᵢ|` of a kept model.
- `pit N SEED SCALE W`: general cubic `P` (`k ∈ [-1, 1]`, `h` scale `SCALE`, `l` scale `SCALE²`)
  without a local maximum (radius 50), histogram of the maxima of `P - W / |ξ|`.
- `pitrec`: the model of `records/pit873.txt`: its maxima, the eigenvalues of `h`, and
  `max_e (tr h + h_{e⊥e⊥})`.

Backs claims VC1, VC2, VC3, VP of `reports/ProbeCheck.txt`. Compile from `proofs/` to a binary
under `$TMPDIR`, never in the tree.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Probe.CheckCorner

@[noinline] def f0 : Float := 0.0
@[noinline] def f1 : Float := 1.0
@[noinline] def f2 : Float := 2.0
@[noinline] def f3 : Float := 3.0
@[noinline] def fH : Float := 0.5
@[noinline] def fTwoPi : Float := 6.283185307179586

structure Model where
  k : Array Float
  h : Array Float
  l : Array Float
  a4 : Float
  w : Float
deriving Inhabited

/-- Gradient and Hessian `(gx, gy, hxx, hxy, hyy)` of the model at `(x, y)`. -/
def jet (m : Model) (x y : Float) : Float × Float × Float × Float × Float := Id.run do
  let k1 := m.k[0]!; let k2 := m.k[1]!; let k3 := m.k[2]!; let k4 := m.k[3]!
  let h1 := m.h[0]!; let h2 := m.h[1]!; let h3 := m.h[2]!
  let mut gx := f3*k1*x*x + f2*k2*x*y + k3*y*y + h1*x + h2*y + m.l[0]!
  let mut gy := k2*x*x + f2*k3*x*y + f3*k4*y*y + h2*x + h3*y + m.l[1]!
  let mut hxx := 6.0*k1*x + f2*k2*y + h1
  let mut hxy := f2*k2*x + f2*k3*y + h2
  let mut hyy := f2*k3*x + 6.0*k4*y + h3
  let a := m.a4
  if a != f0 then
    gx := gx + a*(x*x*x/6.0 - x*y*y/4.0)
    gy := gy + a*(-x*x*y/4.0 + y*y*y/16.0)
    hxx := hxx + a*(x*x/f2 - y*y/4.0)
    hxy := hxy - a*x*y/f2
    hyy := hyy + a*(-x*x/4.0 + f3*y*y/16.0)
  if m.w != f0 then
    let r2 := x*x + y*y
    let r := Float.sqrt r2
    let i3 := f1/(r2*r)
    let i5 := i3/r2
    gx := gx + m.w*x*i3
    gy := gy + m.w*y*i3
    hxx := hxx + m.w*(i3 - f3*x*x*i5)
    hxy := hxy - m.w*f3*x*y*i5
    hyy := hyy + m.w*(i3 - f3*y*y*i5)
  return (gx, gy, hxx, hxy, hyy)

/-- Is the symmetric matrix negative definite (with a relative margin)? -/
def negDef (hxx hxy hyy : Float) : Bool :=
  hxx < f0 && hyy < f0 && hxx*hyy - hxy*hxy > 1e-10*(hxx*hxx + hyy*hyy + hxy*hxy)

/-- Newton from `(x, y)`; returns the limit when it converged. -/
def newton (m : Model) (x0 y0 : Float) : Option (Float × Float) := Id.run do
  let mut x := x0; let mut y := y0
  for _ in [0:300] do
    let (gx, gy, hxx, hxy, hyy) := jet m x y
    let det := hxx*hyy - hxy*hxy
    if det == f0 || det.isNaN then return none
    let dx := (-hyy*gx + hxy*gy)/det
    let dy := (hxy*gx - hxx*gy)/det
    let st := Float.sqrt (dx*dx + dy*dy)
    let r := Float.sqrt (x*x + y*y)
    let cap := if m.w == f0 then f1 + fH*r else 0.4*r
    let s := if st > cap then cap/st else f1
    x := x + s*dx; y := y + s*dy
    if x.isNaN || y.isNaN || x.abs + y.abs > 1e5 then return none
    if st < 1e-13*(f1 + r) then return some (x, y)
  return none

/-- All nondegenerate local maxima found from the log-polar grid of radius `R`. -/
def maxima (m : Model) (R : Float) : Array (Float × Float) := Id.run do
  let mut out : Array (Float × Float) := #[]
  for i in [0:40] do
    let rr := R * Float.exp (Float.log 1e-4 * (f1 - i.toFloat/39.0))
    for j in [0:36] do
      let t := fTwoPi*(j.toFloat + 0.37)/36.0
      match newton m (rr*Float.cos t) (rr*Float.sin t) with
      | none => pure ()
      | some (x, y) =>
        let (_, _, hxx, hxy, hyy) := jet m x y
        if negDef hxx hxy hyy then
          if out.all (fun (u, v) => (u-x).abs + (v-y).abs > 1e-7*(f1 + x.abs + y.abs)) then
            out := out.push (x, y)
  return out

/-- xorshift64* generator; `next` gives a uniform number in `[0, 1)`. -/
structure Rng where
  s : UInt64

def Rng.next (g : Rng) : Rng × Float :=
  let a := g.s ^^^ (g.s >>> 12)
  let b := a ^^^ (a <<< 25)
  let c := b ^^^ (b >>> 27)
  let o := c * 2685821657736338717
  ({ s := c }, (o >>> 11).toFloat / 9007199254740992.0)

def Rng.ofSeed (n : Nat) : Rng := { s := (n.toUInt64 + 1) * 0x9E3779B97F4A7C15 }

/-- A uniform number in `[-1, 1)`. -/
def Rng.sym (g : Rng) : Rng × Float := let (g, u) := g.next; (g, f2*u - f1)

def parseFloat (s : String) : Float := Id.run do
  let cs := s.toList
  let (neg, cs) := match cs with
    | '-' :: t => (true, t) | '+' :: t => (false, t) | t => (false, t)
  let mant := cs.takeWhile (fun c => c != 'e' && c != 'E')
  let ex := (cs.dropWhile (fun c => c != 'e' && c != 'E')).drop 1
  let ip := mant.takeWhile (· != '.')
  let fp := (mant.dropWhile (· != '.')).drop 1
  let digs := ip ++ fp
  let n := digs.foldl (fun a c => 10*a + (c.toNat - 48)) 0
  let (eneg, ed) := match ex with
    | '-' :: t => (true, t) | '+' :: t => (false, t) | t => (false, t)
  let e := ed.foldl (fun a c => 10*a + (c.toNat - 48)) 0
  let v : Float :=
    if eneg then Float.ofScientific n true (e + fp.length)
    else if e ≥ fp.length then Float.ofScientific n false (e - fp.length)
    else Float.ofScientific n true (fp.length - e)
  return if neg then -v else v

def showJet (m : Model) (x y : Float) : IO Unit := do
  let (gx, gy, hxx, hxy, hyy) := jet m x y
  let tr := hxx + hyy
  let d := Float.sqrt ((hxx - hyy)*(hxx - hyy)/4.0 + hxy*hxy)
  IO.println s!"  at ({x}, {y}): grad ({gx}, {gy}), Hessian [[{hxx}, {hxy}], [{hxy}, {hyy}]], \
    eigenvalues {tr/f2 - d}, {tr/f2 + d}"

def cmdEx : IO Unit := do
  let m : Model := { k := #[f1, f0, -1.5, f0], h := #[-f2, f3, f1], l := #[-1.5, -f2],
                     a4 := f0, w := f1 }
  IO.println "corner model c1 = 1, h = (-2, 3, 1), l = (-1.5, -2), s0 = h1 + 2 h3 = 0"
  showJet m f0 f1
  let mx := maxima m 30.0
  IO.println s!"maxima found: {mx.size}"
  for (x, y) in mx do showJet m x y
  let mp : Model := { m with w := f0 }
  IO.println s!"maxima of P alone (radius 50): {(maxima mp 50.0).size}"

/-- A corner model drawn as `rand` describes. -/
def drawCorner (g : Rng) (scale s0max quart : Float) : Rng × Model := Id.run do
  let mut g := g
  let mut v : Array Float := #[]
  for _ in [0:7] do
    let (g1, u) := g.sym; g := g1; v := v.push u
  let sg := if v[0]! > f0 then f1 else -f1
  let q := quart != f0
  let hs := if q then scale*scale else scale
  let ls := if q then scale*scale*scale else scale*scale
  let s0 := s0max * hs * fH * (v[6]! + f1)
  let c1 := if q then scale*v[5]! else sg
  let a4 := if q then sg else f0
  let h1 := hs*v[1]!
  let m : Model := { k := #[c1, f0, -1.5*c1, f0], h := #[h1, hs*v[2]!, fH*(s0 - h1)],
                     l := #[ls*v[3]!, ls*v[4]!], a4, w := f1 }
  return (g, m)

def cmdRand (n seed : Nat) (scale s0max quart : Float) : IO Unit := do
  let mut g := Rng.ofSeed seed
  let mut hist : Array Nat := Array.replicate 5 0
  let mut up := 0; let mut dn := 0; let mut both := 0
  for t in [0:n] do
    let (g1, m) := drawCorner g scale s0max quart; g := g1
    let mx := maxima m 30.0
    hist := hist.modify (min mx.size 4) (· + 1)
    let u := (mx.filter (·.2 > f0)).size
    let d := (mx.filter (·.2 < f0)).size
    up := up + u; dn := dn + d
    if u > 0 && d > 0 then both := both + 1
    if mx.size > 0 && (hist[1]! + hist[2]! + hist[3]! + hist[4]!) ≤ 3 then
      IO.println s!"model {t}: maxima {mx} k={m.k} h={m.h} l={m.l} a4={m.a4}"
  IO.println s!"rand {n} {seed} {scale} {s0max} {quart}: histogram {hist}; maxima in y>0 {up}, \
    y<0 {dn}; models with both sides {both}"

def cmdPlant (n seed : Nat) (s0max quart h2max : Float) : IO Unit := do
  let mut g := Rng.ofSeed seed
  let mut kept := 0; let mut other := 0; let mut box1 := 0; let mut box3 := 0
  let mut maxl := f0; let mut minl := 1e9; let mut minh := 1e9
  for t in [0:n] do
    let mut v : Array Float := #[]
    for _ in [0:8] do
      let (g1, u) := g.sym; g := g1; v := v.push u
    let sg := if v[0]! > f0 then f1 else -f1
    let q := quart != f0
    let c1 := if q then v[7]! else sg
    let a4 := if q then sg else f0
    let r0 := 0.3 * Float.exp (Float.log 10.0 * fH * (v[1]! + f1))
    let th := Float.acos f0 * f2 * v[2]!
    let x0 := r0*Float.cos th; let y0 := r0*Float.sin th
    let s0 := s0max*fH*(v[5]! + f1)
    let h1 := f3*v[3]!
    let base : Model := { k := #[c1, f0, -1.5*c1, f0], h := #[h1, h2max*v[4]!, fH*(s0 - h1)],
                          l := #[f0, f0], a4, w := f1 }
    let (gx, gy, hxx, hxy, hyy) := jet base x0 y0
    let m : Model := { base with l := #[-gx, -gy] }
    if !negDef hxx hxy hyy then continue
    kept := kept + 1
    let lm := max (m.l[0]!).abs (m.l[1]!).abs
    let hm := max (max (m.h[0]!).abs (m.h[1]!).abs) (m.h[2]!).abs
    maxl := max maxl lm; minl := min minl lm
    if hm < minh then
      minh := hm
      IO.println s!"kept model {t}: max |h| {hm}, planted ({x0}, {y0}) k={m.k} h={m.h} l={m.l}"
    if !q && lm ≤ f1 && hm ≤ f1 && s0 ≤ f1 then box1 := box1 + 1
    if !q && lm ≤ 9.0 && hm ≤ f3 && s0 ≤ f3 then box3 := box3 + 1
    let mx := maxima m 30.0
    let opp := mx.filter (fun (_, y) => y * y0 < f0)
    if opp.size > 0 then
      other := other + 1
      IO.println s!"model {t}: planted ({x0}, {y0}), maxima {mx} k={m.k} h={m.h} l={m.l}"
  IO.println s!"plant {n} {seed} {s0max} {quart} {h2max}: kept {kept}; with a maximum on the \
    other side {other}; in box SCALE=1: {box1}, SCALE=3: {box3}; |l| range [{minl}, {maxl}]; \
    smallest max |h| {minh}"

def cmdPit (n seed : Nat) (scale w : Float) : IO Unit := do
  let mut g := Rng.ofSeed seed
  let mut hist : Array Nat := Array.replicate 5 0
  let mut rej := 0
  for t in [0:n] do
    let mut v : Array Float := #[]
    for _ in [0:9] do
      let (g1, u) := g.sym; g := g1; v := v.push u
    let m : Model := { k := #[v[0]!, v[1]!, v[2]!, v[3]!],
                       h := #[scale*v[4]!, scale*v[5]!, scale*v[6]!],
                       l := #[scale*scale*v[7]!, scale*scale*v[8]!], a4 := f0, w := f0 }
    if (maxima m 50.0).size > 0 then
      rej := rej + 1
    else
      let mx := maxima { m with w := w } 30.0
      hist := hist.modify (min mx.size 4) (· + 1)
      if mx.size ≥ 2 then IO.println s!"model {t}: maxima {mx} k={m.k} h={m.h} l={m.l}"
  IO.println s!"pit {n} {seed} {scale} {w}: rejected {rej}; histogram {hist}"

def cmdPitRec : IO Unit := do
  let m : Model := { k := #[-3.2667457609394092e-1, 9.6236217116863312e-1,
                            -7.7170188565059520e-1, 2.2363732665788592e-1],
                     h := #[-1.1943416426509330e-1, -2.2881415307158912e-1,
                            -2.4589163229306492e-1],
                     l := #[-5.4484557167902912e-2, 6.2358966698754280e-3], a4 := f0, w := f1 }
  let mx := maxima m 30.0
  IO.println s!"pit873: maxima found {mx.size}"
  for (x, y) in mx do showJet m x y
  IO.println s!"maxima of P alone (radius 50): {(maxima { m with w := f0 } 50.0).size}"
  let a := m.h[0]!; let b := m.h[1]!; let c := m.h[2]!
  let tr := a + c
  let d := Float.sqrt ((a - c)*(a - c)/4.0 + b*b)
  IO.println s!"h eigenvalues {tr/f2 - d}, {tr/f2 + d}; max over e of tr h + h_perp = \
    {tr + tr/f2 + d}"

def run (args : List String) : IO Unit := do
  match args with
  | ["ex"] => cmdEx
  | ["rand", n, s, sc, s0, q] =>
    cmdRand n.toNat! s.toNat! (parseFloat sc) (parseFloat s0) (parseFloat q)
  | ["plant", n, s, s0, q, h2] =>
    cmdPlant n.toNat! s.toNat! (parseFloat s0) (parseFloat q) (parseFloat h2)
  | ["pit", n, s, sc, w] => cmdPit n.toNat! s.toNat! (parseFloat sc) (parseFloat w)
  | ["pitrec"] => cmdPitRec
  | _ => IO.println "usage: see the module docstring"

end Max.Hypotheses.PolyMax.Scratch.Maxima.Probe.CheckCorner

/-- Entry point, see the module docstring. -/
def main (args : List String) : IO Unit :=
  Max.Hypotheses.PolyMax.Scratch.Maxima.Probe.CheckCorner.run args
