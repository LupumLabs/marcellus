/-! # The support defect of one source (Lean `Float`, evidence only)

For a unit source φ (a point charge of the plane, or the uniform field y) and two points x1, x2 of
H+ the program computes, in the chart u = (1/r_a, 1/r_b), a = (-1, 0), b = (1, 0),

  D(x1 → x2) = φ(x1) + ⟨grad_u φ(x1), u(x2) - u(x1)⟩ - φ(x2),
  Ψ(x1, x2) = D(x1 → x2) - Σ A1(ρ_i, ρ_j) W_ij(x1) - Σ A2(ρ_i, ρ_j) W_ij(x2),

where ρ = (u_a(x2)/u_a(x1), u_b(x2)/u_b(x1), 1), W_ij are the edge weights of -Hess_u φ / 3 and
A1, A2 are the kernels of the support certificate (`Support/Core.lean`). Theorem 1 of the support
report says Ψ ≥ 0 for a source of the closed lower half-space. For maxima x_1, ..., x_n in H+ of
one potential with near charges q_k at p_k and levels c_i, the chain inequality of
`reports/Pole.txt` (claim C1) is  c_i - c_j ≥ Σ_k q_k Ψ_{p_k}(x_i, x_j)  for all i ≠ j, so every
directed cycle of maxima has a negative sum of Σ_k q_k Ψ_{p_k}.

Usage:

* `psi pair px py x1 y1 x2 y2` prints D, the two pairings and Ψ in both directions (`px` =
  `inf` is the uniform field).
* `psi far N SEED` checks Ψ ≥ 0 on N random pairs for random sources of the lower half-plane.
* `psi near N SEED [UNI]` samples N random (p, x1, x2) with p in H+ (the uniform field when
  `UNI` is 1) and prints how often Ψ(x1, x2) < 0, how often the symmetric sum is < 0, and for
  random triples how often every directed cycle has a negative sum (a triple that the chain
  inequality alone cannot exclude).
* `psi cyc px py x1 y1 x2 y2 x3 y3` prints the matrix Ψ(x_i, x_j) and the sums over the two
  2-cycles through each pair and the two 3-cycles.

Backs claims C1 (numerical check of the identity behind it) and R1 of `reports/Pole.txt`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Psi

def parseNat (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else
  cs.foldl (fun acc c => acc.bind fun n =>
    if c.isDigit then some (10 * n + (c.toNat - '0'.toNat)) else none) (some 0)

def parseFloat (s : String) : Option Float := Id.run do
  let cs := s.toList.filter (fun c => !c.isWhitespace)
  let (neg, cs) := match cs with
    | '-' :: t => (true, t)
    | '+' :: t => (false, t)
    | t => (false, t)
  let (m, e) := cs.span (fun c => c != 'e' && c != 'E')
  let (ip, fp) := m.span (fun c => c != '.')
  let fp := fp.drop 1
  let some M := parseNat (ip ++ fp) | return none
  let ex : Option Int := match e with
    | [] => some 0
    | _ :: t =>
      match t with
      | '-' :: d => (parseNat d).map fun n => -(n : Int)
      | '+' :: d => (parseNat d).map fun n => (n : Int)
      | d => (parseNat d).map fun n => (n : Int)
  let some ex := ex | return none
  let k : Int := ex - fp.length
  let v := if k < 0 then Float.ofScientific M true k.natAbs else Float.ofScientific M false k.natAbs
  return some (if neg then -v else v)

@[inline] def rstep (g : UInt64) : UInt64 :=
  let g := g ^^^ (g >>> 12)
  let g := g ^^^ (g <<< 25)
  g ^^^ (g >>> 27)
@[inline] def rfl01 (g : UInt64) : Float :=
  ((g * 2685821657736338717) >>> 11).toFloat / 9007199254740992.0

/-- A unit source: a point charge at (x, y) of the plane, or the uniform field y. -/
structure Src where
  x : Float
  y : Float
  uni : Bool := false
  deriving Inhabited

/-- Value, gradient and Hessian (f, gx, gy, hxx, hxy, hyy) of the source at (X, Y). -/
def jet (s : Src) (X Y : Float) : Float × Float × Float × Float × Float × Float :=
  if s.uni then (Y, 0.0, 1.0, 0.0, 0.0, 0.0) else
  let dx := X - s.x
  let dy := Y - s.y
  let l := dx*dx + dy*dy
  let r := Float.sqrt l
  let r3 := l*r
  let r5 := r3*l
  (1.0/r, -dx/r3, -dy/r3, (3.0*dx*dx - l)/r5, 3.0*dx*dy/r5, (3.0*dy*dy - l)/r5)

/-- Chart data of the source at a point: value, u, grad_u φ and the edge weights. -/
structure Loc where
  f : Float
  ua : Float
  ub : Float
  fa : Float
  fb : Float
  wab : Float
  wac : Float
  wbc : Float
  deriving Inhabited

def loc (s : Src) (X Y : Float) : Loc :=
  let (f, gx, gy, hxx, hxy, hyy) := jet s X Y
  let (ua, ax, ay, axx, axy, ayy) := jet { x := -1.0, y := 0.0 } X Y
  let (ub, bx, by', bxx, bxy, byy) := jet { x := 1.0, y := 0.0 } X Y
  -- own charges: grad φ = fa grad u_a + fb grad u_b
  let det := ax*by' - ay*bx
  let fa := (gx*by' - gy*bx)/det
  let fb := (ax*gy - ay*gx)/det
  -- Hessian in x of φ - fa u_a - fb u_b
  let kxx := hxx - fa*axx - fb*bxx
  let kxy := hxy - fa*axy - fb*bxy
  let kyy := hyy - fa*ayy - fb*byy
  -- columns of J⁻¹ (J has rows grad u_a, grad u_b)
  let cax := by'/det
  let cay := -bx/det
  let cbx := -ay/det
  let cby := ax/det
  let maa := cax*(kxx*cax + kxy*cay) + cay*(kxy*cax + kyy*cay)
  let mab := cax*(kxx*cbx + kxy*cby) + cay*(kxy*cbx + kyy*cby)
  let mbb := cbx*(kxx*cbx + kxy*cby) + cby*(kxy*cbx + kyy*cby)
  { f, ua, ub, fa, fb, wab := ua*ub*mab/3.0, wac := -ua*(ua*maa + ub*mab)/3.0,
    wbc := -ub*(ua*mab + ub*mbb)/3.0 }

def s5 (x y : Float) : Float := x*x*x*x + x*x*x*y + x*x*y*y + x*y*y*y + y*y*y*y
def kA1 (x y : Float) : Float := (x-y)*(x-y)*(x+y)*(2.0*x*x + x*y + 2.0*y*y)/(2.0*s5 x y)
def kA2 (x y : Float) : Float := (x-y)*(x-y)*(x*x + 3.0*x*y + y*y)/(2.0*s5 x y)

/-- (D, pairing at x1, pairing at x2, Ψ) for the ordered pair. -/
def psi4 (s : Src) (x1 y1 x2 y2 : Float) : Float × Float × Float × Float :=
  let l1 := loc s x1 y1
  let l2 := loc s x2 y2
  let d := l1.f + l1.fa*(l2.ua - l1.ua) + l1.fb*(l2.ub - l1.ub) - l2.f
  let ra := l2.ua/l1.ua
  let rb := l2.ub/l1.ub
  let p1 := kA1 ra rb*l1.wab + kA1 ra 1.0*l1.wac + kA1 rb 1.0*l1.wbc
  let p2 := kA2 ra rb*l2.wab + kA2 ra 1.0*l2.wac + kA2 rb 1.0*l2.wbc
  (d, p1, p2, d - p1 - p2)

def psi (s : Src) (x1 y1 x2 y2 : Float) : Float := (psi4 s x1 y1 x2 y2).2.2.2

/-- Scale for relative errors: the sum of the absolute values of the terms of Ψ. -/
def psiScale (s : Src) (x1 y1 x2 y2 : Float) : Float :=
  let l1 := loc s x1 y1
  let l2 := loc s x2 y2
  let ra := l2.ua/l1.ua
  let rb := l2.ub/l1.ub
  Float.abs l1.f + Float.abs (l1.fa*(l2.ua - l1.ua)) + Float.abs (l1.fb*(l2.ub - l1.ub)) +
    Float.abs l2.f + Float.abs (kA1 ra rb*l1.wab) + Float.abs (kA1 ra 1.0*l1.wac) +
    Float.abs (kA1 rb 1.0*l1.wbc) + Float.abs (kA2 ra rb*l2.wab) + Float.abs (kA2 ra 1.0*l2.wac) +
    Float.abs (kA2 rb 1.0*l2.wbc)

def rndPt (g : UInt64) : Float × Float × UInt64 :=
  let g1 := rstep g
  let x := -3.0 + 6.0*rfl01 g1
  let g2 := rstep g1
  let y := Float.exp (Float.log 0.03 + (Float.log 5.0 - Float.log 0.03)*rfl01 g2)
  (x, y, g2)

def getF (args : List String) (i : Nat) (d : Float) : Float :=
  ((args[i]?) >>= parseFloat).getD d
def getN (args : List String) (i : Nat) (d : Nat) : Nat :=
  ((args[i]?) >>= String.toNat?).getD d

def srcOf (args : List String) (i : Nat) : Src :=
  if args[i]? == some "inf" then { x := 0.0, y := 0.0, uni := true }
  else { x := getF args i 0.0, y := getF args (i+1) 1.0 }

end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Psi

open Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Psi in
def main (args : List String) : IO Unit := do
  let mode := args[0]?.getD "help"
  if mode == "pair" then
    let s := srcOf args 1
    let x1 := getF args 3 0.0
    let y1 := getF args 4 1.0
    let x2 := getF args 5 0.5
    let y2 := getF args 6 1.0
    let (d, p1, p2, ps) := psi4 s x1 y1 x2 y2
    IO.println s!"1->2: D={d} pair1={p1} pair2={p2} Psi={ps}"
    let (d, p1, p2, ps') := psi4 s x2 y2 x1 y1
    IO.println s!"2->1: D={d} pair1={p1} pair2={p2} Psi={ps'}"
    IO.println s!"sym: {ps + ps'}"
  else if mode == "far" then
    let n := getN args 1 100000
    let seed := getN args 2 1
    let mut g : UInt64 := (seed.toUInt64 + 5) * 0x9E3779B97F4A7C15
    let mut worst := 1.0e300
    let mut neg := 0
    for _ in [0:n] do
      let (px, py, g1) := rndPt g
      let (x1, y1, g2) := rndPt g1
      let (x2, y2, g3) := rndPt g2
      g := g3
      let s : Src := { x := px, y := -py }
      let v := psi s x1 y1 x2 y2 / psiScale s x1 y1 x2 y2
      if v < worst then worst := v
      if v < -1e-9 then neg := neg + 1
    IO.println s!"far: N={n} seed={seed}: least Psi/scale {worst}, below -1e-9: {neg}"
  else if mode == "near" then
    let n := getN args 1 100000
    let seed := getN args 2 1
    let uni := getN args 3 0 == 1
    let mut g : UInt64 := (seed.toUInt64 + 5) * 0x9E3779B97F4A7C15
    let mut negOne := 0
    let mut negSym := 0
    let mut posBoth := 0
    let mut triOpen := 0
    let mut least := 1.0e300
    let mut most := -1.0e300
    for _ in [0:n] do
      let (px, py, g1) := rndPt g
      let (x1, y1, g2) := rndPt g1
      let (x2, y2, g3) := rndPt g2
      let (x3, y3, g4) := rndPt g3
      g := g4
      let s : Src := if uni then { x := 0.0, y := 0.0, uni := true } else { x := px, y := py }
      let p12 := psi s x1 y1 x2 y2
      let p21 := psi s x2 y2 x1 y1
      let p13 := psi s x1 y1 x3 y3
      let p31 := psi s x3 y3 x1 y1
      let p23 := psi s x2 y2 x3 y3
      let p32 := psi s x3 y3 x2 y2
      let sc := psiScale s x1 y1 x2 y2
      if p12/sc < least then least := p12/sc
      if p12/sc > most then most := p12/sc
      if p12 < 0.0 then negOne := negOne + 1
      if p12 + p21 < 0.0 then negSym := negSym + 1
      if p12 > 0.0 && p21 > 0.0 then posBoth := posBoth + 1
      if p12 + p21 < 0.0 && p13 + p31 < 0.0 && p23 + p32 < 0.0 && p12 + p23 + p31 < 0.0
          && p13 + p32 + p21 < 0.0 then triOpen := triOpen + 1
    IO.println (s!"near: N={n} seed={seed} uni={uni}: Psi(1,2) < 0: {negOne}; symmetric sum < 0:"
      ++ s!" {negSym}; both > 0: {posBoth}; triples with all five cycles negative: {triOpen};")
    IO.println s!"  range of Psi/scale: [{least}, {most}]"
  else if mode == "cyc" then
    let s := srcOf args 1
    let xs := #[getF args 3 0.0, getF args 5 0.0, getF args 7 0.0]
    let ys := #[getF args 4 1.0, getF args 6 1.0, getF args 8 1.0]
    let mut m : Array Float := #[]
    for i in [0:3] do
      let mut line := ""
      for j in [0:3] do
        let v := if i == j then 0.0 else psi s xs[i]! ys[i]! xs[j]! ys[j]!
        m := m.push v
        line := line ++ s!" {v}"
      IO.println s!"Psi({i},·):{line}"
    IO.println s!"2-cycles: (0,1) {m[1]! + m[3]!}  (0,2) {m[2]! + m[6]!}  (1,2) {m[5]! + m[7]!}"
    IO.println s!"3-cycles: 0>1>2>0 {m[1]! + m[5]! + m[6]!}  0>2>1>0 {m[2]! + m[7]! + m[3]!}"
  else if mode == "map" then
    -- map px py x1 y1 G x0 x1 y0 y1: signs over a grid of second points x2
    let s := srcOf args 1
    let x1 := getF args 3 0.0
    let y1 := getF args 4 1.0
    let G := getN args 5 30
    let bx0 := getF args 6 (-3.0)
    let bx1 := getF args 7 3.0
    let by0 := getF args 8 0.05
    let by1 := getF args 9 4.0
    for i in [0:G] do
      let mut line := ""
      for j in [0:G] do
        let x2 := bx0 + (bx1 - bx0)*(j.toFloat + 0.5)/G.toFloat
        let y2 := by0 + (by1 - by0)*((G - 1 - i).toFloat + 0.5)/G.toFloat
        let a := psi s x1 y1 x2 y2
        let b := psi s x2 y2 x1 y1
        let ch := if a >= 0.0 && b >= 0.0 then "#" else if a + b >= 0.0 then "+"
          else if a >= 0.0 then ">" else if b >= 0.0 then "<" else "."
        line := line ++ ch
      IO.println line
    IO.println ("# both >= 0;  + sum >= 0;  > only Psi(x1,x2) >= 0;  " ++
      "< only Psi(x2,x1) >= 0;  . both < 0")
  else
    IO.println "usage: psi pair|far|near|cyc|map ...  (see the module docstring)"
