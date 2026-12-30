/-! # The verifier's independent checks (Lean `Float`, evidence only)

`v tha N SEED`: Theorem A, Ψ against the sum of Löwner forms and Ψ ≥ 0, signed weights,
n = 2..8, repeated nodes and l₁ or l₂ pushed towards 0, then the equality cases.
`v src N SEED YMINEXP DIRECT RMAX`: section 3.2, the formulas for one wall source against
automatic differentiation in the chart u (heights down to `10^-YMINEXP`, `DIRECT = 1` for the
direct second evaluation as well, points with `|x| < RMAX`).
`v sweep N`: section 3.1, the Poisson integral of the half-space against `1/|x - p|` (midpoint
rule on `N × N` cells).
`v pci M NCFG SEED NS MODE`: Theorem 1, Theorem 2 and Corollary 3 end to end (AD in the chart u),
modes 0 to 9 as in `reports/SupportCheck.txt`, section 3 (5 is the two-sided control).
`v bed FILE NS SEED`: the same on a bed (rows `x y z q` or a `CFG` line, the two negative sites
first), on both sides of the line.

Claims backed (verdicts of `reports/SupportCheck.txt`): T1-pointwise-certificate (`v sweep 300`,
`v sweep 600`, the `pci` runs), GK-strong and T1-strong (the K x K pairs of the `pci` runs),
TheoremA-source-certificate (`v tha 60000 1`, `v tha 60000 2`), sweep-and-derivatives
(`v src 40000 2 1 1 6`, `v src 40000 4 5 0`), equality-case (the `EQ` lines of `v tha`),
float-end-to-end (36 runs `v pci M 30 (10 M + MODE) 1200 MODE`), refuted-two-sided
(`v pci M 30 SEED 1200 5`, m = 2, 4, 8) and the beds of section 3 (`v bed`). Written by the
verifier of the fifteenth session, round two (`V.lean` of `max.JT447p3q`).

Compile from `proofs/` to a binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/v.c Max/Hypotheses/PolyMax/Scratch/Maxima/Support/Verify.lean` and
`leanc -O2 $TMPDIR/v.c -o $TMPDIR/v` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Support.Verify

-- V.lean  (verifier, own program; Lean 4 Float only)
-- subcommands:
--   v tha N SEED            Theorem A: identity Psi = sum of Loewner forms and Psi >= 0, signed
--     weights, n = 2..8
--   v src N SEED            3.2: formulas for one wall source against automatic differentiation in
--     the chart u
--   v sweep N               3.1: Poisson integral of the half-space against 1/|x-p| (midpoint rule,
--     N x N)
--   v pci M NCFG SEED NS MODE   Theorem 1, Theorem 2, Corollary 3 end to end (AD in the chart u)
--   v bed FILE NS SEED      the same on a bed file (rows "x y z q", the two negative sites first),
--     both sides
def k0 : Float := 0.0
def k1 : Float := 1.0
def k2 : Float := 2.0
def k3 : Float := 3.0
def k4 : Float := 4.0
def k5 : Float := 5.0
def kh : Float := 0.5
def kq : Float := 0.25
def k34 : Float := 0.75
def k54 : Float := 1.25
def kln10 : Float := Float.log 10.0
def kpi : Float := 3.141592653589793
def ktiny : Float := 1.0e-300
def kbig : Float := 1.0e300

structure Rng where
  s : UInt64

/-- splitmix64 -/
def Rng.next (g : Rng) : Float × Rng :=
  let z0 := g.s + 0x9E3779B97F4A7C15
  let z1 := (z0 ^^^ (z0 >>> 30)) * 0xBF58476D1CE4E5B9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94D049BB133111EB
  let z3 := z2 ^^^ (z2 >>> 31)
  ((z3 >>> 11).toFloat / 9007199254740992.0, ⟨z0⟩)

def rnd (r : IO.Ref Rng) : IO Float := r.modifyGet fun g => g.next

def exp10 (x : Float) : Float := Float.exp (kln10 * x)

def sci (x : Float) : String :=
  if x == 0.0 then "0" else
  if x != x then "NaN" else
  let ax := Float.abs x
  if ax > 1.0e299 then (if x > 0.0 then "+BIG" else "-BIG") else
  let e := Float.floor (Float.log10 ax)
  let mant := ax / Float.exp (e * kln10)
  let sgn := if x < 0.0 then "-" else ""
  let es := if e < 0.0 then "-" ++ toString ((-e).toUInt64) else toString (e.toUInt64)
  s!"{sgn}{mant}e{es}"

def getN (args : List String) (i : Nat) (d : Nat) : Nat :=
  match args[i]? with
  | some s => (s.toNat?).getD d
  | none => d

/-! second-order jets in two variables -/
structure J2 where
  v : Float
  a : Float
  b : Float
  aa : Float
  ab : Float
  bb : Float
deriving Inhabited

namespace J2
def cst (c : Float) : J2 := ⟨c, k0, k0, k0, k0, k0⟩
def add (x y : J2) : J2 := ⟨x.v+y.v, x.a+y.a, x.b+y.b, x.aa+y.aa, x.ab+y.ab, x.bb+y.bb⟩
def sub (x y : J2) : J2 := ⟨x.v-y.v, x.a-y.a, x.b-y.b, x.aa-y.aa, x.ab-y.ab, x.bb-y.bb⟩
def smul (c : Float) (x : J2) : J2 := ⟨c*x.v, c*x.a, c*x.b, c*x.aa, c*x.ab, c*x.bb⟩
def mul (x y : J2) : J2 :=
  ⟨x.v*y.v, x.a*y.v + x.v*y.a, x.b*y.v + x.v*y.b,
   x.aa*y.v + k2*x.a*y.a + x.v*y.aa,
   x.ab*y.v + x.a*y.b + x.b*y.a + x.v*y.ab,
   x.bb*y.v + k2*x.b*y.b + x.v*y.bb⟩
/-- composition with a scalar function with value f, derivatives f1, f2 at x.v -/
def un (x : J2) (f f1 f2 : Float) : J2 :=
  ⟨f, f1*x.a, f1*x.b, f2*x.a*x.a + f1*x.aa, f2*x.a*x.b + f1*x.ab, f2*x.b*x.b + f1*x.bb⟩
def inv (x : J2) : J2 := un x (k1/x.v) (-(k1/(x.v*x.v))) (k2/(x.v*x.v*x.v))
def sqrt (x : J2) : J2 :=
  let s := Float.sqrt x.v
  un x s (kh/s) (-(kq/(s*x.v)))
def rsqrt (x : J2) : J2 :=
  let s := Float.sqrt x.v
  un x (k1/s) (-(kh/(s*x.v))) (k34/(s*x.v*x.v))
def setv (x : J2) (v : Float) : J2 := { x with v := v }
end J2

structure Src where
  x : Float
  y : Float
  z : Float
  q : Float
deriving Inhabited

structure Pt where
  x : Float
  y : Float
  ua : Float
  ub : Float
  p : Float
  ga : Float
  gb : Float
  haa : Float
  hab : Float
  hbb : Float
  -- relative error of grad_x P = F_a grad u_a + F_b grad u_b (analytic x-gradient)
  ferr : Float
deriving Inhabited

/-- P as a function of u = (1/r_a, 1/r_b): x1 = (s_a - s_b)/4, x2 = sqrt(s_a - (x1+1)^2), s = u^-2.
Values are overwritten by the exact coordinates, the derivatives come from the jets. -/
def jetAtG (direct : Bool) (srcs : Array Src) (x y : Float) : Pt := Id.run do
  let ra2 := (x+k1)*(x+k1) + y*y
  let rb2 := (x-k1)*(x-k1) + y*y
  let ua0 := k1/Float.sqrt ra2
  let ub0 := k1/Float.sqrt rb2
  let ua : J2 := ⟨ua0, k1, k0, k0, k0, k0⟩
  let ub : J2 := ⟨ub0, k0, k1, k0, k0, k0⟩
  let sa := (J2.inv (J2.mul ua ua)).setv ra2
  let sb := (J2.inv (J2.mul ub ub)).setv rb2
  let x1 := (J2.smul kq (J2.sub sa sb)).setv x
  let xp := J2.add x1 (J2.cst k1)
  let qq := (J2.sub sa (J2.mul xp xp)).setv (y*y)
  let x2 := (J2.sqrt qq).setv y
  let mut p := J2.cst k0
  let mut gx := k0
  let mut gy := k0
  let mut gs := k0
  for s in srcs do
    let dx := J2.sub x1 (J2.cst s.x)
    let dy := J2.sub x2 (J2.cst s.y)
    let r2 := (x - s.x)*(x - s.x) + (y - s.y)*(y - s.y) + s.z*s.z
    -- direct: |x - p|^2 from the coordinates; otherwise Stewart: affine in s, minus 2 eta x2
    let d2 := if direct then J2.add (J2.add (J2.mul dx dx) (J2.mul dy dy)) (J2.cst (s.z*s.z))
      else (J2.sub (J2.add (J2.smul ((k1 - s.x)*kh) sa) (J2.smul ((k1 + s.x)*kh) sb))
        (J2.smul (k2*s.y) x2)).setv r2
    p := J2.add p (J2.smul s.q (J2.rsqrt d2))
    let r3 := r2*Float.sqrt r2
    gx := gx - s.q*(x - s.x)/r3
    gy := gy - s.q*(y - s.y)/r3
    gs := gs + Float.abs s.q*Float.sqrt ((x - s.x)*(x - s.x) + (y - s.y)*(y - s.y))/r3
  -- grad_x u_a = -(x+1, y) u_a^3,  grad_x u_b = -(x-1, y) u_b^3
  let ua3 := ua0*ua0*ua0
  let ub3 := ub0*ub0*ub0
  let ex := gx - (p.a*(-(x+k1)*ua3) + p.b*(-(x-k1)*ub3))
  let ey := gy - (p.a*(-y*ua3) + p.b*(-y*ub3))
  let sc := gs + Float.abs p.a*ua0*ua0 + Float.abs p.b*ub0*ub0 + ktiny
  return { x, y, ua := ua0, ub := ub0, p := p.v, ga := p.a, gb := p.b, haa := p.aa, hab := p.ab,
           hbb := p.bb, ferr := (Float.abs ex + Float.abs ey)/sc }

/-- the well conditioned form (Stewart) -/
def jetAt (srcs : Array Src) (x y : Float) : Pt := jetAtG false srcs x y

def hessDiff (p q : Pt) : Float :=
  (Float.abs (p.haa - q.haa) + Float.abs (p.hab - q.hab) + Float.abs (p.hbb - q.hbb))
    /(Float.abs p.haa + Float.abs p.hab + Float.abs p.hbb + ktiny)
    + (Float.abs (p.ga - q.ga) + Float.abs (p.gb - q.gb))/(Float.abs p.ga + Float.abs p.gb + ktiny)

def s5 (x y : Float) : Float := x*x*x*x + x*x*x*y + x*x*y*y + x*y*y*y + y*y*y*y
def h2f (x y : Float) : Float := x*x + x*y + y*y
def h3f (x y : Float) : Float := x*x*x + x*x*y + x*y*y + y*y*y
/-- the second closed forms of the report (not the factored ones), on purpose -/
def a1k (x y : Float) : Float := if x == y then k0 else x + y - (k5/k2)*x*y*h3f x y/s5 x y
def a2k (x y : Float) : Float := if x == y then k0 else kh - (k5/k2)*x*x*y*y/s5 x y
def a1fac (x y : Float) : Float := (x-y)*(x-y)*(x+y)*(k2*x*x + x*y + k2*y*y)/(k2*s5 x y)
def a2fac (x y : Float) : Float := (x-y)*(x-y)*(x*x + k3*x*y + y*y)/(k2*s5 x y)

structure PairRes where
  d : Float
  c1 : Float
  c2 : Float
  sc : Float
deriving Inhabited

def pairChk (p1 p2 : Pt) : PairRes :=
  let d := p1.p + p1.ga*(p2.ua - p1.ua) + p1.gb*(p2.ub - p1.ub) - p2.p
  let sD := Float.abs p1.p + Float.abs p1.ga*(p2.ua + p1.ua) + Float.abs p1.gb*(p2.ub + p1.ub)
    + Float.abs p2.p
  let ra := p2.ua/p1.ua
  let rb := p2.ub/p1.ub
  let w1ab := p1.ua*p1.ub*p1.hab/k3
  let w1ac := -(p1.ua*(p1.ua*p1.haa + p1.ub*p1.hab))/k3
  let w1bc := -(p1.ub*(p1.ua*p1.hab + p1.ub*p1.hbb))/k3
  let w2ab := p2.ua*p2.ub*p2.hab/k3
  let w2ac := -(p2.ua*(p2.ua*p2.haa + p2.ub*p2.hab))/k3
  let w2bc := -(p2.ub*(p2.ua*p2.hab + p2.ub*p2.hbb))/k3
  let aab := a1fac ra rb
  let aac := a1fac ra k1
  let abc := a1fac rb k1
  let bab := a2fac ra rb
  let bac := a2fac ra k1
  let bbc := a2fac rb k1
  let c1 := aab*w1ab + aac*w1ac + abc*w1bc
  let c2 := bab*w2ab + bac*w2ac + bbc*w2bc
  let s1 := (aab*Float.abs (p1.ua*p1.ub*p1.hab)
            + aac*(Float.abs (p1.ua*p1.ua*p1.haa) + Float.abs (p1.ua*p1.ub*p1.hab))
            + abc*(Float.abs (p1.ua*p1.ub*p1.hab) + Float.abs (p1.ub*p1.ub*p1.hbb)))/k3
  let s2 := (bab*Float.abs (p2.ua*p2.ub*p2.hab)
            + bac*(Float.abs (p2.ua*p2.ua*p2.haa) + Float.abs (p2.ua*p2.ub*p2.hab))
            + bbc*(Float.abs (p2.ua*p2.ub*p2.hab) + Float.abs (p2.ub*p2.ub*p2.hbb)))/k3
  { d, c1, c2, sc := sD + s1 + s2 + ktiny }

def inK (p : Pt) : Bool := p.haa + p.hbb < k0 && p.haa*p.hbb - p.hab*p.hab > k0

/-! ## Theorem A -/
structure PsiRes where
  psi : Float
  sos : Float
  sc : Float
deriving Inhabited

def psiBoth (t c : Array Float) : PsiRes := Id.run do
  let n := t.size
  let mut l1 := k0
  let mut l2 := k0
  let mut m1 := k0
  let mut sm := k0
  for i in [0:n] do
    l1 := l1 + c[i]!
    l2 := l2 + c[i]!*t[i]!*t[i]!
    m1 := m1 + c[i]!/t[i]!
    sm := sm + Float.abs c[i]!/t[i]!
  let mut q1 := k0
  let mut q2 := k0
  let mut q1s := k0
  let mut q2s := k0
  for i in [0:n] do
    for j in [i+1:n] do
      let ri := k1/t[i]!
      let rj := k1/t[j]!
      let e1 := c[i]!*c[j]!*a1k ri rj
      let e2 := c[i]!*c[j]!*t[i]!*t[i]!*t[j]!*t[j]!*a2k ri rj
      q1 := q1 + e1
      q2 := q2 + e2
      q1s := q1s + Float.abs e1
      q2s := q2s + Float.abs e2
  let s1 := Float.sqrt l1
  let s2 := Float.sqrt l2
  let psi := m1/(l1*s1) - k1/s2 - q1/(l1*l1*s1) - q2/(l2*l2*s2)
  let sc := sm/(l1*s1) + k1/s2 + q1s/(l1*l1*s1) + q2s/(l2*l2*s2)
  let tau := s2/s1
  let mut tot := k0
  let mut tk := k1
  for k in [0:4] do
    let mut f := k0
    for i in [0:n] do
      for j in [0:n] do
        let ti := t[i]!
        let tj := t[j]!
        let hk := if k == 0 then k1 else if k == 1 then ti + tj else if k == 2 then h2f ti tj
          else h3f ti tj
        let vi := c[i]!*(ti - tau)*ti^(3 - k).toFloat
        let vj := c[j]!*(tj - tau)*tj^(3 - k).toFloat
        f := f + vi*vj*hk/s5 ti tj
    tot := tot + tk*f
    tk := tk*tau
  let sos := k54*tot/(l1*l1*s1*tau^k5)
  return { psi, sos, sc }

def mainThA (args : List String) : IO Unit := do
  let nCfg := getN args 1 20000
  let seed := getN args 2 1
  let r ← IO.mkRef (Rng.mk (UInt64.ofNat (seed*1000003 + 17)))
  let mut used := 0
  let mut worstId := k0
  let mut worstPsi := kbig
  let mut neg := 0
  let mut nDeg := 0
  let mut worstIdG := k0
  let mut negG := 0
  for it in [0:nCfg] do
    let n := 2 + (it % 7)
    let mut t : Array Float := #[]
    let mut c : Array Float := #[]
    let rg ← rnd r
    let range := if rg < 0.3 then 0.05 else if rg < 0.7 then 1.5 else 4.0
    let cl ← rnd r
    for _ in [0:n] do
      let u ← rnd r
      let w ← rnd r
      let s ← rnd r
      -- a third of the runs have repeated nodes
      let ti := if cl < 0.33 then Float.exp (range*(Float.floor (3.0*u) - 1.0))
        else Float.exp (range*(2.0*u - 1.0))
      t := t.push ti
      c := c.push ((2.0*w - 1.0)*exp10 (4.0*s - 2.0))
    -- near-degenerate: push l1 or l2 towards 0+
    let dg ← rnd r
    let dl ← rnd r
    let mut sa := k0
    for i in [0:n] do
      sa := sa + Float.abs c[i]!
    if dg < 0.25 then
      let mut l1 := k0
      for i in [1:n] do
        l1 := l1 + c[i]!
      c := c.set! 0 (-l1 + sa*exp10 (-(6.0*dl) - 1.0))
      nDeg := nDeg + 1
    else if dg < 0.5 then
      let mut l2 := k0
      for i in [1:n] do
        l2 := l2 + c[i]!*t[i]!*t[i]!
      c := c.set! 0 ((-l2 + sa*exp10 (-(6.0*dl) - 1.0))/(t[0]!*t[0]!))
      nDeg := nDeg + 1
    let mut l1 := k0
    let mut l2 := k0
    for i in [0:n] do
      l1 := l1 + c[i]!
      l2 := l2 + c[i]!*t[i]!*t[i]!
    if l1 > 0.0 && l2 > 0.0 then
      used := used + 1
      let res := psiBoth t c
      let e := Float.abs (res.psi - res.sos)/res.sc
      if e > worstId then worstId := e
      let v := res.psi/res.sc
      if v < worstPsi then worstPsi := v
      if res.sos < 0.0 then
        neg := neg + 1
        if neg <= 4 then IO.println <| s!"SOSNEG n={n} psi/sc={sci (res.psi/res.sc)} " ++
            s!"sos/sc={sci (res.sos/res.sc)} t={t} c={c}"
      if dg >= 0.5 then
        if e > worstIdG then worstIdG := e
        if res.sos < 0.0 then negG := negG + 1
      if v < -1.0e-9 then
        IO.println s!"NEG n={n} t={t} c={c} psi={sci res.psi} sos={sci res.sos} sc={sci res.sc}"
  IO.println <| s!"THA cfgs={nCfg} used={used} (degenerate pushes {nDeg}): max " ++
      s!"|Psi-SOS|/absscale={sci worstId}, min Psi/absscale={sci worstPsi}, SOS " ++
      s!"negative={neg}; without the degenerate pushes: max " ++
      s!"|Psi-SOS|/absscale={sci worstIdG}, SOS negative={negG}"
  -- equality cases
  let e1 := psiBoth #[1.7, 1.7, 1.7] #[0.3, -0.1, 2.0]
  let e2 := psiBoth #[0.6, 0.6, 2.5] #[1.3, -1.3, 0.8]
  let e3 := psiBoth #[0.6, 0.6, 2.5] #[1.3, -1.2, 0.8]
  let e4 := psiBoth #[0.6, 1.1, 2.5] #[1.3, 0.0, 0.0]
  IO.println s!"EQ all nodes equal: Psi/sc={sci (e1.psi/e1.sc)} sos/sc={sci (e1.sos/e1.sc)}"
  IO.println <| s!"EQ group sum zero, other node = tau: Psi/sc={sci (e2.psi/e2.sc)} " ++
      s!"sos/sc={sci (e2.sos/e2.sc)}"
  IO.println s!"EQ control (group sum 0.1): Psi/sc={sci (e3.psi/e3.sc)} sos/sc={sci (e3.sos/e3.sc)}"
  IO.println <| s!"EQ one atom alone (tau = its node): Psi/sc={sci (e4.psi/e4.sc)} " ++
      s!"sos/sc={sci (e4.sos/e4.sc)}"
  -- the two closed forms of A1, A2
  let mut wa := k0
  for _ in [0:20000] do
    let u ← rnd r
    let w ← rnd r
    let x := Float.exp (6.0*u - 3.0)
    let y := Float.exp (6.0*w - 3.0)
    let d1 := Float.abs (a1k x y - a1fac x y)/(x + y)
    let d2 := Float.abs (a2k x y - a2fac x y)
    if d1 > wa then wa := d1
    if d2 > wa then wa := d2
  IO.println s!"A1, A2: two closed forms agree to {sci wa}"

/-! ## 3.2 one wall source -/
def randPoint (r : IO.Ref Rng) : IO (Float × Float) := do
  let st ← rnd r
  let u1 ← rnd r
  let u2 ← rnd r
  if st < 0.5 then
    return (10.0*u1 - 5.0, exp10 (3.0*u2 - 2.0))
  else if st < 0.65 then
    let rr := exp10 (4.0*u1 - 4.0)
    let th := kpi*(0.02 + 0.96*u2)
    let sg ← rnd r
    return ((if sg < 0.5 then -1.0 else 1.0) + rr*Float.cos th, rr*Float.sin th)
  else if st < 0.8 then
    let rr := exp10 (1.0 + 2.0*u1)
    let th := kpi*(0.02 + 0.96*u2)
    return (rr*Float.cos th, rr*Float.sin th)
  else
    return (8.0*u1 - 4.0, exp10 (-(3.0*u2) - 2.0))

def mainSrc (args : List String) : IO Unit := do
  let nCfg := getN args 1 20000
  let seed := getN args 2 1
  let r ← IO.mkRef (Rng.mk (UInt64.ofNat (seed*1000003 + 29)))
  let ymin := exp10 (-((getN args 3 3).toFloat))
  let direct := getN args 4 0 == 1
  let rmax := (getN args 5 100000).toFloat
  let mut nUsed := 0
  let mut wW := k0
  let mut wD := k0
  let mut wL := k0
  let mut wPsi := kbig
  let mut wId := k0
  let mut nNegLam := 0
  for _ in [0:nCfg] do
    let u1 ← rnd r
    let u2 ← rnd r
    let u3 ← rnd r
    let c := 6.0*u1 - 3.0
    let z := if u3 < 0.15 then 0.0 else (if u3 < 0.6 then 1.0 else -1.0)*exp10 (3.0*u2 - 2.0)
    let (xa, ya) ← randPoint r
    let (xb, yb) ← randPoint r
    -- keep moderate heights so that the AD is well conditioned
    if ya > ymin && yb > ymin && xa*xa + ya*ya < rmax*rmax && xb*xb + yb*yb < rmax*rmax then
      nUsed := nUsed + 1
      let srcs : Array Src := #[⟨c, 0.0, z, 1.0⟩]
      let p1 := jetAtG direct srcs xa ya
      let p2 := jetAtG direct srcs xb yb
      let lam : Array Float := #[(1.0 - c)/2.0, (1.0 + c)/2.0, c*c + z*z - 1.0]
      if lam[0]! < 0.0 || lam[1]! < 0.0 || lam[2]! < 0.0 then nNegLam := nNegLam + 1
      let y1 : Array Float := #[1.0/(p1.ua*p1.ua), 1.0/(p1.ub*p1.ub), 1.0]
      let cc : Array Float := #[lam[0]!*y1[0]!, lam[1]!*y1[1]!, lam[2]!]
      let rho : Array Float := #[p2.ua/p1.ua, p2.ub/p1.ub, 1.0]
      let tt : Array Float := #[1.0/rho[0]!, 1.0/rho[1]!, 1.0]
      let l1 := cc[0]! + cc[1]! + cc[2]!
      let l1true := (xa - c)*(xa - c) + ya*ya + z*z
      let l2 := cc[0]!*tt[0]!*tt[0]! + cc[1]!*tt[1]!*tt[1]! + cc[2]!
      let l2true := (xb - c)*(xb - c) + yb*yb + z*z
      let labs := Float.abs cc[0]! + Float.abs cc[1]! + Float.abs cc[2]!
      let eL := Float.abs (l1 - l1true)/labs
      let labs2 := Float.abs (cc[0]!*tt[0]!*tt[0]!) + Float.abs (cc[1]!*tt[1]!*tt[1]!)
        + Float.abs cc[2]!
      let eL2 := Float.abs (l2 - l2true)/labs2
      if eL > wL then wL := eL
      if eL2 > wL then wL := eL2
      -- use the true squared distances in the formulas (the sums may cancel)
      let f52 := l1true*l1true*Float.sqrt l1true
      let wab := p1.ua*p1.ub*p1.hab/3.0
      let wac := -(p1.ua*(p1.ua*p1.haa + p1.ub*p1.hab))/3.0
      let wbc := -(p1.ub*(p1.ua*p1.hab + p1.ub*p1.hbb))/3.0
      let wsc := (Float.abs (p1.ua*p1.ua*p1.haa) + 2.0*Float.abs (p1.ua*p1.ub*p1.hab)
                    + Float.abs (p1.ub*p1.ub*p1.hbb))/3.0
                  + (Float.abs (cc[0]!*cc[1]!) + Float.abs (cc[0]!*cc[2]!)
                    + Float.abs (cc[1]!*cc[2]!))/f52
      let eW := (Float.abs (wab - cc[0]!*cc[1]!/f52) + Float.abs (wac - cc[0]!*cc[2]!/f52)
                  + Float.abs (wbc - cc[1]!*cc[2]!/f52))/wsc
      if eW > wW then
        wW := eW
        if eW > 1.0e-9 then IO.println <| s!"  worstW so far {sci eW}: om=({c},{z}) " ++
            s!"x1=({xa},{ya}) W_AD=({sci wab},{sci wac},{sci wbc}) " ++
            s!"formula=({sci (cc[0]!*cc[1]!/f52)},{sci (cc[0]!*cc[2]!/f52)}," ++
            s!"{sci (cc[1]!*cc[2]!/f52)}) " ++
            s!"hess=({sci p1.haa},{sci p1.hab},{sci p1.hbb}) u=({sci p1.ua},{sci p1.ub})"
      let pr := pairChk p1 p2
      let dform := (cc[0]!*rho[0]! + cc[1]!*rho[1]! + cc[2]!)/(l1true*Float.sqrt l1true)
        - 1.0/Float.sqrt l2true
      let eD := Float.abs (pr.d - dform)/pr.sc
      if eD > wD then wD := eD
      -- Theorem A with n = 3 against the end-to-end defect
      if l1 > 0.0 && l2 > 0.0 then
        let ps := psiBoth tt cc
        let v := (pr.d - pr.c1 - pr.c2)/pr.sc
        if v < wPsi then wPsi := v
        let eI := Float.abs ((pr.d - pr.c1 - pr.c2) - ps.sos)/pr.sc
        if eI > wId then wId := eI
  IO.println <| s!"SRC n={nCfg} used={nUsed} direct={direct} (sources with a negative lam: " ++
      s!"{nNegLam}): max |l - lam.y|/abs={sci wL}; max |W_AD - c_i c_j l^-5/2|/abs={sci wW}; " ++
      s!"max |D_AD - formula|/abs={sci wD}; max |(D-c1-c2)_AD - SOS|/abs={sci wId}; min " ++
      s!"(D-c1-c2)/abs={sci wPsi}"

/-! ## 3.1 the sweep -/
def mainSweep (args : List String) : IO Unit := do
  let n := getN args 1 400
  let r ← IO.mkRef (Rng.mk 777)
  let mut worst := k0
  for it in [0:12] do
    let u1 ← rnd r
    let u2 ← rnd r
    let u3 ← rnd r
    let u4 ← rnd r
    let u5 ← rnd r
    let px := 4.0*u1 - 2.0
    let py := -(exp10 (2.0*u2 - 1.5))
    let pz := if it % 2 == 0 then 0.0 else 2.0*u3 - 1.0
    let x := 4.0*u4 - 2.0
    let y := if it % 4 == 3 then 0.0 else exp10 (2.0*u5 - 1.5)
    let mut s := k0
    let hpsi := kpi/(2.0*n.toFloat)
    let hth := 2.0*kpi/n.toFloat
    for i in [0:n] do
      let psi := (i.toFloat + 0.5)*hpsi
      let rho := (-py)*Float.tan psi
      let sp := Float.sin psi
      for j in [0:n] do
        let th := (j.toFloat + 0.5)*hth
        let oc := px + rho*Float.cos th
        let oz := pz + rho*Float.sin th
        let d := Float.sqrt ((x - oc)*(x - oc) + y*y + oz*oz)
        s := s + sp/d
    let integ := s*hpsi*hth/(2.0*kpi)
    let ex := 1.0/Float.sqrt ((x - px)*(x - px) + (y - py)*(y - py) + pz*pz)
    let e := Float.abs (integ - ex)/ex
    if e > worst then worst := e
    IO.println s!"sweep p=({px},{py},{pz}) x=({x},{y}): exact={ex} quadrature={integ} rel={sci e}"
  IO.println s!"SWEEP N={n}: max rel. difference {sci worst}"

/-! ## end to end -/
def genSrcs (r : IO.Ref Rng) (m mode : Nat) : IO (Array Src) := do
  let mut out : Array Src := #[]
  let uc1 ← rnd r
  let uc2 ← rnd r
  for k in [0:m] do
    let u1 ← rnd r
    let u2 ← rnd r
    let u3 ← rnd r
    let u4 ← rnd r
    let q := exp10 (3.0*u3 - 2.0)
    if mode == 0 then        -- generic planar one-sided
      out := out.push ⟨8.0*u1 - 4.0, -(exp10 (3.7*u2 - 3.0)), 0.0, q⟩
    else if mode == 1 then   -- hugging the line
      out := out.push ⟨6.0*u1 - 3.0, -(exp10 (5.0*u2 - 7.0)), 0.0, q⟩
    else if mode == 2 then   -- off the plane, lower half-space
      out := out.push ⟨8.0*u1 - 4.0, -(exp10 (3.7*u2 - 3.0)), 6.0*u4 - 3.0, q⟩
    else if mode == 3 then   -- wall sources (any sign of lam)
      out := out.push ⟨8.0*u1 - 4.0, 0.0, (if u4 < 0.5 then 1.0 else -1.0)*exp10 (3.7*u2 - 3.0), q⟩
    else if mode == 4 then   -- on the line ab itself (collinear sources)
      out := out.push ⟨8.0*u1 - 4.0, 0.0, 0.0, q⟩
    else if mode == 5 then   -- two-sided control
      let h := exp10 (3.7*u2 - 3.0)
      out := out.push ⟨8.0*u1 - 4.0, if k % 2 == 0 then -h else h, 0.0, q⟩
    else if mode == 6 then   -- deep and far
      out := out.push ⟨80.0*u1 - 40.0, -(exp10 (2.5*u2 + 0.3)), 0.0, q⟩
    else if mode == 7 then   -- right below a or b, charges over 8 decades
      out := out.push ⟨(if k % 2 == 0 then -1.0 else 1.0) + 0.001*(u1 - 0.5),
        -(exp10 (4.0*u2 - 5.0)), 0.0, exp10 (8.0*u3 - 4.0)⟩
    else if mode == 8 then   -- a cluster
      out := out.push ⟨6.0*uc1 - 3.0 + 0.01*u1, -(exp10 (2.5*uc2 - 2.0))*(1.0 + 0.01*u2), 0.0,
        exp10 (6.0*u3 - 4.0)⟩
    else                     -- mixed: plane, lower half-space, wall
      if k % 3 == 0 then out := out.push ⟨8.0*u1 - 4.0, -(exp10 (3.7*u2 - 3.0)), 0.0, q⟩
      else if k % 3 == 1 then
        out := out.push ⟨8.0*u1 - 4.0, -(exp10 (3.7*u2 - 3.0)), 6.0*u4 - 3.0, q⟩
      else out := out.push ⟨8.0*u1 - 4.0, 0.0, exp10 (3.7*u2 - 3.0), q⟩
  return out

structure Stats where
  tot : Nat := 0
  worst : Float := 1.0e300
  bad9 : Nat := 0
  bad6 : Nat := 0
  nPts : Nat := 0
  nK : Nat := 0
  nKK : Nat := 0
  worstGK : Float := 1.0e300
  badGK : Nat := 0
  worstMon : Float := 1.0e300
  badMon : Nat := 0
  worstF : Float := 0.0
  worstX : Float := 0.0
  rhsNegInK : Nat := 0

def runCfg (r : IO.Ref Rng) (srcs : Array Src) (nS kcap : Nat) (st0 : Stats) (verbose : Bool) :
    IO Stats := do
  let mut st := st0
  let mut pts : Array Pt := #[]
  let mut kpts : Array Pt := #[]
  for _ in [0:nS] do
    let (x, y) ← randPoint r
    let p := jetAt srcs x y
    pts := pts.push p
    st := { st with nPts := st.nPts + 1 }
    if y > 1.0e-3 && p.ferr > st.worstF then st := { st with worstF := p.ferr }
    if y > 0.05 && x*x + y*y < 36.0 && p.ua < 20.0 && p.ub < 20.0 then
      let hd := hessDiff p (jetAtG true srcs x y)
      if hd > st.worstX then st := { st with worstX := hd }
    if inK p then
      st := { st with nK := st.nK + 1 }
      if kpts.size < kcap then
        kpts := kpts.push p
        -- a few neighbours of a point of K (to get pairs inside K, near and far)
        for _ in [0:4] do
          let v1 ← rnd r
          let v2 ← rnd r
          let v3 ← rnd r
          let sc := exp10 (-(3.0*v3))
          let xn := x + sc*(2.0*v1 - 1.0)*(1.0 + Float.abs x)
          let yn := y*Float.exp (sc*(2.0*v2 - 1.0))
          let pn := jetAt srcs xn yn
          if inK pn && kpts.size < kcap then kpts := kpts.push pn
  -- pointwise certificate: consecutive pairs both ways, and a close partner
  let n := pts.size
  for i in [0:n] do
    let v1 ← rnd r
    let v2 ← rnd r
    let v3 ← rnd r
    let sc := exp10 (-(4.0*v3) - 0.5)
    let pi := pts[i]!
    let pc := jetAt srcs (pi.x + sc*(2.0*v1 - 1.0)*(1.0 + Float.abs pi.x))
      (pi.y*Float.exp (sc*(2.0*v2 - 1.0)))
    let pj := pts[(i + 1) % n]!
    for (p1, p2) in [(pi, pj), (pj, pi), (pi, pc), (pc, pi)] do
      let pr := pairChk p1 p2
      let v := (pr.d - pr.c1 - pr.c2)/pr.sc
      st := { st with tot := st.tot + 1 }
      if v < st.worst then st := { st with worst := v }
      if v < -1.0e-9 then st := { st with bad9 := st.bad9 + 1 }
      if v < -1.0e-6 then
        st := { st with bad6 := st.bad6 + 1 }
        if verbose && st.bad6 <= 2 then
          IO.println <| s!"  BAD x1=({p1.x},{p1.y}) x2=({p2.x},{p2.y}) D={sci pr.d} " ++
              s!"c1={sci pr.c1} c2={sci pr.c2} v={sci v}"
  -- (GK) and monotonicity on K x K
  for a in [0:kpts.size] do
    for b in [0:kpts.size] do
      if a != b then
        let p1 := kpts[a]!
        let p2 := kpts[b]!
        if p1.x != p2.x || p1.y != p2.y then
          let pr := pairChk p1 p2
          st := { st with nKK := st.nKK + 1 }
          let rr := pr.d/pr.sc
          if rr < st.worstGK then st := { st with worstGK := rr }
          if pr.d <= 0.0 then
            st := { st with badGK := st.badGK + 1 }
            let rv := pairChk p2 p1
            IO.println <| s!"  GKBAD x1=({sci p1.x},{sci p1.y}) x2=({sci p2.x},{sci p2.y}) " ++
                s!"dx=({sci (p2.x - p1.x)},{sci (p2.y - p1.y)}) D={sci pr.d} c1={sci pr.c1} " ++
                s!"c2={sci pr.c2} abs={sci pr.sc} reverse D={sci rv.d} P1={sci p1.p} " ++
                s!"F1=({sci p1.ga},{sci p1.gb}) " ++
                s!"du=({sci (p2.ua - p1.ua)},{sci (p2.ub - p1.ub)}) " ++
                s!"hess1=({sci p1.haa},{sci p1.hab},{sci p1.hbb}) " ++
                s!"srcs={srcs.map fun s => (s.x, s.y, s.z, s.q)}"
          if pr.c1 + pr.c2 < -(1.0e-9*pr.sc) then st := { st with rhsNegInK := st.rhsNegInK + 1 }
          if a < b then
            let dfa := p1.ga - p2.ga
            let dfb := p1.gb - p2.gb
            let dua := p1.ua - p2.ua
            let dub := p1.ub - p2.ub
            let ip := dfa*dua + dfb*dub
            let nrm := Float.sqrt (dfa*dfa + dfb*dfb)*Float.sqrt (dua*dua + dub*dub) + ktiny
            let mon := -(ip/nrm)
            if mon < st.worstMon then st := { st with worstMon := mon }
            if ip >= 0.0 then st := { st with badMon := st.badMon + 1 }
  return st

def report (tag : String) (st : Stats) : IO Unit :=
  IO.println <| s!"{tag} points={st.nPts} (in K: {st.nK}); AD check max |grad_x f_F|/abs " ++
      s!"(y>1e-3)={sci st.worstF}, two ADs differ by at most {sci st.worstX} (conditioned " ++
      s!"points); PCI pairs={st.tot}: min (D-c1-c2)/abs={sci st.worst}, below -1e-9: " ++
      s!"{st.bad9}, below -1e-6: {st.bad6}; KxK ordered pairs={st.nKK}: min " ++
      s!"D/abs={sci st.worstGK}, GK failures={st.badGK}, rhs<0 in KxK={st.rhsNegInK}; min " ++
      s!"monotonicity cosine={sci st.worstMon}, MON failures={st.badMon}"

def mainPci (args : List String) : IO Unit := do
  let m := getN args 1 2
  let nCfg := getN args 2 40
  let seed := getN args 3 1
  let nS := getN args 4 1500
  let mode := getN args 5 0
  let r ← IO.mkRef (Rng.mk (UInt64.ofNat (seed*1000003 + 41 + 97*mode)))
  let mut st : Stats := {}
  for _ in [0:nCfg] do
    let srcs ← genSrcs r m mode
    st ← runCfg r srcs nS 150 st (mode != 5)
  report s!"PCI m={m} mode={mode} cfgs={nCfg}" st

/-! ## beds -/
def splitWs (s : String) : List String := Id.run do
  let mut out : List String := []
  let mut cur : List Char := []
  for ch in s.toList do
    if ch == ' ' || ch == '\t' || ch == '\r' then
      if !cur.isEmpty then
        out := String.ofList cur.reverse :: out
        cur := []
    else cur := ch :: cur
  if !cur.isEmpty then out := String.ofList cur.reverse :: out
  return out.reverse

def parseF (s : String) : Option Float := Id.run do
  -- sign, digits, optional fraction, optional exponent
  let cs := s.toList
  let (neg, cs) := match cs with
    | '-' :: t => (true, t)
    | '+' :: t => (false, t)
    | t => (false, t)
  let mut mant : Nat := 0
  let mut frac : Nat := 0
  let mut seenDot := false
  let mut rest := cs
  let mut ok := false
  let mut go := true
  while go do
    match rest with
    | [] => go := false
    | ch :: t =>
      if ch.isDigit then
        mant := mant*10 + (ch.toNat - '0'.toNat)
        if seenDot then frac := frac + 1
        ok := true
        rest := t
      else if ch == '.' && !seenDot then
        seenDot := true
        rest := t
      else go := false
  if !ok then return none
  let mut e : Int := 0
  match rest with
  | [] => pure ()
  | ch :: t =>
    if ch == 'e' || ch == 'E' then
      let (eneg, t) := match t with
        | '-' :: t' => (true, t')
        | '+' :: t' => (false, t')
        | t' => (false, t')
      let mut ev : Nat := 0
      for d in t do
        if d.isDigit then ev := ev*10 + (d.toNat - '0'.toNat) else return none
      e := if eneg then -(Int.ofNat ev) else Int.ofNat ev
    else return none
  let ex : Int := e - Int.ofNat frac
  let v := if ex < 0 then Float.ofScientific mant true ex.natAbs
    else Float.ofScientific mant false ex.natAbs
  return some (if neg then -v else v)

def mainBed (args : List String) : IO Unit := do
  let file := args[1]!
  let nS := getN args 2 4000
  let seed := getN args 3 1
  let txt ← IO.FS.readFile file
  let mut nums : Array Float := #[]
  for line in txt.toList.splitOn '\n' do
    -- drop comments
    let body := (line.splitOn '#').headD []
    for tok in splitWs (String.ofList body) do
      match parseF tok with
      | some v => nums := nums.push v
      | none => pure ()
  let nSites := nums.size/4
  if nSites < 3 then
    IO.println s!"bed {file}: could not parse"
    return
  -- sites 0, 1 negative: map them to (-1,0), (1,0) by a similarity w = (2 z - (a+b))/(b - a)
  let ax := nums[0]!
  let ay := nums[1]!
  let bx := nums[4]!
  let by' := nums[5]!
  let dx := bx - ax
  let dy := by' - ay
  let dd := dx*dx + dy*dy
  let mut srcsP : Array Src := #[]
  let mut srcsM : Array Src := #[]
  let mut nUp := 0
  let mut nDown := 0
  for k in [2:nSites] do
    let zx := 2.0*nums[4*k]! - (ax + bx)
    let zy := 2.0*nums[4*k+1]! - (ay + by')
    let wx := (zx*dx + zy*dy)/dd
    let wy := (zy*dx - zx*dy)/dd
    let q := nums[4*k+3]!
    srcsP := srcsP.push ⟨wx, wy, 0.0, q⟩
    srcsM := srcsM.push ⟨wx, -wy, 0.0, q⟩
    if wy > 0.0 then nUp := nUp + 1 else nDown := nDown + 1
  IO.println <| s!"bed {file}: m={nSites - 2}, positives above the line: {nUp}, below: " ++
      s!"{nDown}; alpha={-(nums[3]!)} beta={-(nums[7]!)}"
  let r ← IO.mkRef (Rng.mk (UInt64.ofNat (seed*1000003 + 53)))
  let st1 ← runCfg r srcsP nS 300 {} false
  report "BED side H+" st1
  let st2 ← runCfg r srcsM nS 300 {} false
  report "BED side H- (mirrored)" st2

def run (args : List String) : IO Unit := do
  match args with
  | "tha" :: _ => mainThA args
  | "src" :: _ => mainSrc args
  | "sweep" :: _ => mainSweep args
  | "pci" :: _ => mainPci args
  | "bed" :: _ => mainBed args
  | _ => IO.println "usage: v tha|src|sweep|pci|bed ..."

end Max.Hypotheses.PolyMax.Scratch.Maxima.Support.Verify

open Max.Hypotheses.PolyMax.Scratch.Maxima.Support.Verify in
/-- Entry point: `Verify.run`, see the module docstring. -/
def main (args : List String) : IO Unit := run args
