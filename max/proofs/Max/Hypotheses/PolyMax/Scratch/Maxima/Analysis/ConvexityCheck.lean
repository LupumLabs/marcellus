/-! # Verifier, attack A3: T1+, (GK) and (Mon) with near-collinear heights (Lean `Float`)

`convexityCheck M NCFG SEED NSAMPLE NPAIR`: a = (-1,0), b = (1,0) negative, M positive charges
at x in [-4,4] with heights log-uniform in [10⁻³, 3] below the line ab, charges over three
decades. It collects up to 400 points of K per configuration by rejection from NSAMPLE samples,
tests NPAIR random pairs at one random interior point of the u-segment and of the s-segment,
and tests (GK) and (Mon). The `SUMMARY` line gives the configurations with K, the pairs and the
failures of each test.

Backs attack A3 and the verifier's confirmation of T1+ and GK in `reports/AnalysisCheck.txt`,
sections 2 and 4. Written by the verifier of round one (fifteenth session) as `KC.lean` (parts
`SymLib.lean`, `KCMain.lean`). Compile from `proofs/` to a binary under `$TMPDIR`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.ConvexityCheck

-- SymLib.lean: fast evaluation of the charge map F and of the Hessian of f at the charges F(x). a =
-- (-1,0), b = (1,0); positives px, py, q. (Float literals inside hot loops are compiled to calls of
-- Float.ofScientific; use top-level constants.)
def k0 : Float := 0.0
def k1 : Float := 1.0
def k3 : Float := 3.0

structure Ev where
  al : Float
  be : Float
  tr : Float
  det : Float
deriving Inhabited

partial def acc (px py q : FloatArray) (x y : Float) (k : Nat)
    (gx gy hxx hxy hyy : Float) : Ev :=
  if k < px.size then
    let dx := x - px[k]!
    let dy := y - py[k]!
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let r3 := r2 * r
    let r5 := r3 * r2
    let c := q[k]!
    acc px py q x y (k+1) (gx - c * dx / r3) (gy - c * dy / r3)
      (hxx + c * (k3*dx*dx - r2) / r5) (hxy + c * (k3*dx*dy) / r5) (hyy + c * (k3*dy*dy - r2) / r5)
  else
    let ax := x + k1
    let bx := x - k1
    let ra2 := ax*ax + y*y
    let rb2 := bx*bx + y*y
    let ra := Float.sqrt ra2
    let rb := Float.sqrt rb2
    let ra3 := ra2*ra
    let rb3 := rb2*rb
    let Ax := -ax/ra3
    let Ay := -y/ra3
    let Bx := -bx/rb3
    let By := -y/rb3
    let d := Ax*By - Ay*Bx
    let al := (gx*By - gy*Bx)/d
    let be := (Ax*gy - Ay*gx)/d
    let ra5 := ra3*ra2
    let rb5 := rb3*rb2
    let hxx := hxx - al*(k3*ax*ax - ra2)/ra5 - be*(k3*bx*bx - rb2)/rb5
    let hxy := hxy - al*(k3*ax*y)/ra5 - be*(k3*bx*y)/rb5
    let hyy := hyy - al*(k3*y*y - ra2)/ra5 - be*(k3*y*y - rb2)/rb5
    { al, be, tr := hxx + hyy, det := hxx*hyy - hxy*hxy }

def ev (px py q : FloatArray) (x y : Float) : Ev := acc px py q x y 0 k0 k0 k0 k0 k0

def inK (e : Ev) : Bool := e.al > k0 && e.be > k0 && e.tr < k0 && e.det > k0

def lerpLog (lo hi : Float) (i n : Nat) : Float :=
  if n <= 1 then lo else lo * Float.exp (Float.log (hi/lo) * i.toFloat / (n.toFloat - 1.0))
structure Rng where
  s : UInt64
def Rng.next (g : Rng) : Float × Rng :=
  let s := g.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 11).toFloat / 9007199254740992.0, ⟨s⟩)

def pv (px py q : FloatArray) (x y : Float) : Float := Id.run do
  let mut s := 0.0
  for k in [0:px.size] do
    let dx := x - px[k]!
    let dy := y - py[k]!
    s := s + q[k]! / Float.sqrt (dx*dx + dy*dy)
  return s

def fromS (sa sb : Float) : Option (Float × Float) :=
  let xi := (sa - sb)/4.0
  let y2 := (sa + sb)/2.0 - 1.0 - xi*xi
  if sa > 0.0 && sb > 0.0 && y2 > 0.0 then some (xi, Float.sqrt y2) else none

structure KP where
  x : Float
  y : Float
  al : Float
  be : Float
  p : Float
deriving Inhabited

end Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.ConvexityCheck

open Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.ConvexityCheck in
def main (args : List String) : IO Unit := do
  let geti (i : Nat) (d : Nat) : Nat := (args[i]? >>= String.toNat?).getD d
  let m := geti 0 3
  let nCfg := geti 1 200
  let seed := geti 2 1
  let nS := geti 3 100000
  let nPair := geti 4 2000
  let mut g : Rng := ⟨UInt64.ofNat (seed * 7919 + 3)⟩
  let mut cfgK := 0
  let mut pairs := 0
  let mut badU := 0
  let mut badS := 0
  let mut badGK := 0
  let mut badMon := 0
  for t in [0:nCfg] do
    let mut pxl : Array Float := #[]
    let mut pyl : Array Float := #[]
    let mut ql : Array Float := #[]
    for _ in [0:m] do
      let (u1, g1) := g.next
      let (u2, g2) := g1.next
      let (u3, g3) := g2.next
      g := g3
      pxl := pxl.push (8.0*u1 - 4.0)
      pyl := pyl.push (-(Float.exp (Float.log 10.0 * (-3.0 + 3.5*u2))))
      ql := ql.push (Float.exp (Float.log 10.0 * (-2.0 + 3.0*u3)))
    let px := FloatArray.mk pxl
    let py := FloatArray.mk pyl
    let q := FloatArray.mk ql
    let mut ks : Array KP := #[]
    for _ in [0:nS] do
      if ks.size >= 400 then break
      let (u1, g1) := g.next
      let (u2, g2) := g1.next
      g := g2
      let x := 12.0*u1 - 6.0
      let y := Float.exp (Float.log 10.0 * (-3.0 + 4.0*u2))
      let e := ev px py q x y
      if inK e then ks := ks.push { x, y, al := e.al, be := e.be, p := pv px py q x y }
    if ks.size >= 2 then
      cfgK := cfgK + 1
      let mut cb := 0
      for _ in [0:nPair] do
        let (u1, g1) := g.next
        let (u2, g2) := g1.next
        let (u3, g3) := g2.next
        g := g3
        let i := (u1 * ks.size.toFloat).floor.toUInt64.toNat % ks.size
        let j := (u2 * ks.size.toFloat).floor.toUInt64.toNat % ks.size
        if i != j then
          let a := ks[i]!
          let b := ks[j]!
          pairs := pairs + 1
          let lam := 0.1 + 0.8*u3
          let ua1 := 1.0/Float.sqrt ((a.x+1.0)*(a.x+1.0) + a.y*a.y)
          let ub1 := 1.0/Float.sqrt ((a.x-1.0)*(a.x-1.0) + a.y*a.y)
          let ua2 := 1.0/Float.sqrt ((b.x+1.0)*(b.x+1.0) + b.y*b.y)
          let ub2 := 1.0/Float.sqrt ((b.x-1.0)*(b.x-1.0) + b.y*b.y)
          -- u-segment
          let ua := (1.0-lam)*ua1 + lam*ua2
          let ub := (1.0-lam)*ub1 + lam*ub2
          let okU := match fromS (1.0/(ua*ua)) (1.0/(ub*ub)) with
            | some (x, y) => inK (ev px py q x y)
            | none => false
          if !okU then
            badU := badU + 1
            cb := cb + 1
          -- s-segment
          let sa := (1.0-lam)/(ua1*ua1) + lam/(ua2*ua2)
          let sb := (1.0-lam)/(ub1*ub1) + lam/(ub2*ub2)
          let okS := match fromS sa sb with
            | some (x, y) => inK (ev px py q x y)
            | none => false
          if !okS then badS := badS + 1
          -- (GK): P(x2) <= T_{x1}(x2) = P(x1) + <F(x1), u(x2) - u(x1)>
          let tg := a.p + a.al*(ua2 - ua1) + a.be*(ub2 - ub1)
          if b.p > tg + 1e-12*(Float.abs b.p + Float.abs tg) then badGK := badGK + 1
          -- (Mon)
          let mon := (a.al - b.al)*(ua1 - ua2) + (a.be - b.be)*(ub1 - ub2)
          if mon > 1e-12*(Float.abs (a.al*ua1) + Float.abs (b.al*ua2) + Float.abs (a.be*ub1) +
              Float.abs (b.be*ub2)) then badMon := badMon + 1
      if cb > 0 then IO.println s!"cfg {t}: u-nonconvex pairs {cb}; px={pxl} py={pyl} q={ql}"
  IO.println (s!"SUMMARY m={m} configs with K {cfgK}/{nCfg}, pairs {pairs}: u-nonconvex " ++
    s!"{badU}, s-nonconvex {badS}, (GK) fails {badGK}, (Mon) fails {badMon}")
