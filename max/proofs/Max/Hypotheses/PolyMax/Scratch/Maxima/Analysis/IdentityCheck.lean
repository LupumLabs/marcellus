/-! # Verifier: independent checks of the identities P1–P10 (Lean `Float`, evidence)

`identityCheck NCFG NPTS SEED MODE`: a = (-1,0), b = (1,0) negative, positive charges below the
line ab (MODE 0) or on both sides (MODE 1); NPTS random points of H+ per configuration. It
prints one line per claim: P1 (moment identity y W + f_y = m, finite differences), P2 (formula
of Hess_s P, its sign where m ≤ 0, concavity of P^-2 on s-segments), P3 (hyperbolic form), P4
(conformal criterion against the Hessian at the points that are maxima for their own charges),
P8 (F_i = -2 s_i^(3/2) P_i, K against P_i < 0 and M > 0, level h ≤ 0 on K), P9 (radial
inequality), P10 (Kelvin formula).

Backs the verifier's verdicts on P1, P2, P3, P4, P8, P9, P10 in `reports/AnalysisCheck.txt`,
section 1. Written by the verifier of round one (fifteenth session) as `V.lean`. Compile from
`proofs/` to a binary under `$TMPDIR`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.IdentityCheck

structure Rng where
  s : UInt64

def Rng.next (g : Rng) : Float × Rng :=
  let s := g.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 11).toFloat / 9007199254740992.0, ⟨s⟩)

structure Cfg where
  px : Array Float      -- positives only
  py : Array Float
  q : Array Float
deriving Inhabited

def absf (x : Float) : Float := if x < 0.0 then -x else x

-- P and its moment m at a point
def pval (c : Cfg) (x y : Float) : Float := Id.run do
  let mut s := 0.0
  for k in [0:c.px.size] do
    let dx := x - c.px[k]!
    let dy := y - c.py[k]!
    s := s + c.q[k]! / Float.sqrt (dx*dx + dy*dy)
  return s

def mom (c : Cfg) (x y : Float) : Float := Id.run do
  let mut s := 0.0
  for k in [0:c.px.size] do
    let dx := x - c.px[k]!
    let dy := y - c.py[k]!
    let r2 := dx*dx + dy*dy
    s := s + c.q[k]! * c.py[k]! / (r2 * Float.sqrt r2)
  return s

def ra (x y : Float) : Float := Float.sqrt ((x+1.0)*(x+1.0) + y*y)
def rb (x y : Float) : Float := Float.sqrt ((x-1.0)*(x-1.0) + y*y)

def fval (c : Cfg) (al be x y : Float) : Float := pval c x y - al / ra x y - be / rb x y

-- gradient and Hessian of f (analytic, x-chart): (fx, fy, fxx, fxy, fyy)
def d2 (c : Cfg) (al be x y : Float) : Float × Float × Float × Float × Float := Id.run do
  let mut gx := 0.0
  let mut gy := 0.0
  let mut hxx := 0.0
  let mut hxy := 0.0
  let mut hyy := 0.0
  let n := c.px.size
  for k in [0:n+2] do
    let (sx, sy, ch) := if k < n then (c.px[k]!, c.py[k]!, c.q[k]!)
      else if k == n then (-1.0, 0.0, -al) else (1.0, 0.0, -be)
    let dx := x - sx
    let dy := y - sy
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let r3 := r2*r
    let r5 := r3*r2
    gx := gx - ch*dx/r3
    gy := gy - ch*dy/r3
    hxx := hxx + ch*(3.0*dx*dx - r2)/r5
    hxy := hxy + ch*3.0*dx*dy/r5
    hyy := hyy + ch*(3.0*dy*dy - r2)/r5
  return (gx, gy, hxx, hxy, hyy)

-- charge map F(x) = (alpha, beta): grad f = 0
def chargeMap (c : Cfg) (x y : Float) : Float × Float :=
  let (gx, gy, _, _, _) := d2 c 0.0 0.0 x y
  let a3 := (ra x y)^3
  let b3 := (rb x y)^3
  let Ax := -(x+1.0)/a3
  let Ay := -y/a3
  let Bx := -(x-1.0)/b3
  let By := -y/b3
  let d := Ax*By - Ay*Bx
  ((gx*By - gy*Bx)/d, (Ax*gy - Ay*gx)/d)

-- s-chart
def xOfS (sa sb : Float) : Float × Float :=
  let xi := (sa - sb)/4.0
  let sig := (sa + sb)/2.0 - 1.0
  (xi, Float.sqrt (sig - xi*xi))

def pS (c : Cfg) (sa sb : Float) : Float := let (x, y) := xOfS sa sb; pval c x y

-- formula of P2 (iii): gradient and Hessian of P in the s-chart
def hessS (c : Cfg) (x y : Float) : Float × Float × Float × Float × Float := Id.run do
  let ya := (0.5 - x/2.0)/(2.0*y)
  let yb := (0.5 + x/2.0)/(2.0*y)
  let yaa := -(1.0/16.0 + ya*ya)/y
  let yab := -(-1.0/16.0 + ya*yb)/y
  let ybb := -(1.0/16.0 + yb*yb)/y
  let mut pa := 0.0
  let mut pb := 0.0
  let mut haa := 0.0
  let mut hab := 0.0
  let mut hbb := 0.0
  for k in [0:c.px.size] do
    let dx := x - c.px[k]!
    let dy := y - c.py[k]!
    let r2 := dx*dx + dy*dy
    let r := Float.sqrt r2
    let ga := 0.5 - c.px[k]!/2.0 - 2.0*c.py[k]!*ya
    let gb := 0.5 + c.px[k]!/2.0 - 2.0*c.py[k]!*yb
    let w5 := 0.75 * c.q[k]! / (r2*r2*r)
    pa := pa - 0.5*c.q[k]!/(r2*r)*ga
    pb := pb - 0.5*c.q[k]!/(r2*r)*gb
    haa := haa + w5*ga*ga
    hab := hab + w5*ga*gb
    hbb := hbb + w5*gb*gb
  let m := mom c x y
  return (pa, pb, haa + m*yaa, hab + m*yab, hbb + m*ybb)

def minEig (a b d : Float) : Float := (a + d)/2.0 - Float.sqrt ((a - d)*(a - d)/4.0 + b*b)

def genCfg (g : Rng) (m mode : Nat) : Cfg × Rng := Id.run do
  let mut g := g
  let mut px := #[]
  let mut py := #[]
  let mut q := #[]
  for k in [0:m] do
    let (u1, g1) := g.next
    let (u2, g2) := g1.next
    let (u3, g3) := g2.next
    let (u4, g4) := g3.next
    g := g4
    let h := 0.05 + 2.95*u2
    let sgn := if mode == 1 && (u4 < 0.5 || k == 0) then 1.0 else -1.0
    px := px.push (-3.0 + 6.0*u1)
    py := py.push (if mode == 1 && k == 1 then -h else sgn*h)
    q := q.push (Float.exp (Float.log 10.0 * (-2.0 + 3.0*u3)))
  return ({ px, py, q }, g)

def farFrom (c : Cfg) (x y d : Float) : Bool := Id.run do
  if ra x y < d || rb x y < d then return false
  for k in [0:c.px.size] do
    let dx := x - c.px[k]!
    let dy := y - c.py[k]!
    if Float.sqrt (dx*dx + dy*dy) < d then return false
  return true

end Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.IdentityCheck

open Max.Hypotheses.PolyMax.Scratch.Maxima.Analysis.IdentityCheck in
def main (args : List String) : IO Unit := do
  let geti (i : Nat) (d : Nat) : Nat := (args[i]? >>= String.toNat?).getD d
  let nCfg := geti 0 50
  let nPts := geti 1 200
  let seed := geti 2 1
  let mode := geti 3 0
  let mut g : Rng := ⟨UInt64.ofNat (seed * 7919 + 13)⟩
  -- counters
  let mut pts := 0
  -- P1: max relative error of y W + f_y = m (finite differences)
  let mut e1 := 0.0
  -- P2 (iii): max relative error of Hess_s P formula vs finite differences
  let mut e2 := 0.0
  let mut nMneg := 0
  let mut p2fail := 0                    -- min eig Hess_s P < 0 at m <= 0
  let mut p2pos := 0                     -- min eig Hess_s P < 0 at m > 0 (power of the test)
  let mut cvPairs := 0
  let mut cvFail := 0                    -- midpoint concavity of P^-2 in s fails
  let mut e3 := 0.0                      -- P3: hyperbolic form
  let mut e4a := 0.0                     -- P4: |sum v theta - h| relative
  let mut p4mis := 0                     -- P4: criterion disagrees with Hessian test
  let mut p4max := 0                     -- number of points that are maxima for their own charges
  let mut e8 := 0.0                      -- P8: F_i = -2 s_i^(3/2) P_i vs charge map
  let mut p8mis := 0
  let mut nK := 0
  let mut p9fail := 0
  let mut p9neg := 0
  let mut p9n := 0
  let mut e10 := 0.0
  let mut hneg := 0                      -- level h <= 0 at a point of K
  for _ in [0:nCfg] do
    let (mu, g1) := g.next
    g := g1
    let m := 1 + (mu * 5.0).floor.toUInt64.toNat
    let (c, g2) := genCfg g m mode
    g := g2
    let mut lastS : Option (Float × Float × Float) := none
    for _ in [0:nPts] do
      let (u1, g1) := g.next
      let (u2, g2) := g1.next
      let (u3, g3) := g2.next
      let (u4, g4) := g3.next
      let (u5, g5) := g4.next
      g := g5
      let x := -3.0 + 6.0*u1
      let y := 0.05 + 2.95*u2
      if farFrom c x y 0.15 then
        pts := pts + 1
        let al := Float.exp (Float.log 10.0 * (-2.0 + 3.0*u3))
        let be := Float.exp (Float.log 10.0 * (-2.0 + 3.0*u4))
        -- P1
        let h := 1e-4
        let f0 := fval c al be x y
        let fy := (fval c al be x (y+h) - fval c al be x (y-h))/(2.0*h)
        let lap := (fval c al be (x+h) y + fval c al be (x-h) y + fval c al be x (y+h) +
          fval c al be x (y-h) - 4.0*f0)/(h*h)
        let mm := mom c x y
        let (_, gy, hxx, _, hyy) := d2 c al be x y
        let W := hxx + hyy
        let err1 := absf (y*lap + fy - mm) / (absf (y*lap) + absf fy + absf mm)
        let err1b := absf (y*W + gy - mm) / (absf (y*W) + absf gy + absf mm)
        e1 := max e1 (max err1 err1b)
        -- P2 (iii)
        let sa := (ra x y)^2
        let sb := (rb x y)^2
        let hs := 1e-4
        let p0 := pS c sa sb
        let faa := (pS c (sa+hs) sb + pS c (sa-hs) sb - 2.0*p0)/(hs*hs)
        let fbb := (pS c sa (sb+hs) + pS c sa (sb-hs) - 2.0*p0)/(hs*hs)
        let fab := (pS c (sa+hs) (sb+hs) - pS c (sa+hs) (sb-hs) - pS c (sa-hs) (sb+hs) +
          pS c (sa-hs) (sb-hs))/(4.0*hs*hs)
        let (pa, pb, haa, hab, hbb) := hessS c x y
        let nrm := absf haa + absf hab + absf hbb
        if y > 0.2 then
          e2 := max e2 ((absf (faa - haa) + absf (fab - hab) + absf (fbb - hbb))/nrm)
        let me := minEig haa hab hbb
        if mm <= 0.0 then
          nMneg := nMneg + 1
          if me < -1e-12*nrm then p2fail := p2fail + 1
        else if me < -1e-12*nrm then p2pos := p2pos + 1
        -- concavity of P^-2 along the s-segment to the previous point
        match lastS with
        | some (ta, tb, gPrev) =>
          let (xm, ym) := xOfS ((sa+ta)/2.0) ((sb+tb)/2.0)
          let gm := (pval c xm ym)^(-2.0)
          let g0 := p0^(-2.0)
          cvPairs := cvPairs + 1
          if gm < (g0 + gPrev)/2.0 - 1e-12*(g0 + gPrev) then cvFail := cvFail + 1
        | none => pure ()
        lastS := some (sa, sb, p0^(-2.0))
        -- P3: hyperbolic form of sqrt(y) f
        let mut hyp := - al*Float.sqrt (y/sa) - be*Float.sqrt (y/sb)
        for k in [0:c.px.size] do
          let eta := c.py[k]!
          let ae := absf eta
          let dx := x - c.px[k]!
          let dy := y - ae
          let ch := 1.0 + (dx*dx + dy*dy)/(2.0*y*ae)      -- cosh d(x, p*) or cosh d(x, p)
          if eta < 0.0 then
            hyp := hyp + c.q[k]!/(2.0*Float.sqrt ae) / Float.sqrt ((ch + 1.0)/2.0)
          else
            hyp := hyp + c.q[k]!/(2.0*Float.sqrt ae) / Float.sqrt ((ch - 1.0)/2.0)
        e3 := max e3 (absf (hyp - Float.sqrt y * f0)/(absf hyp + Float.sqrt y * absf f0 + 1e-300))
        -- P4, P8: own charges
        let (a0, b0) := chargeMap c x y
        let h0 := fval c a0 b0 x y
        let (rx, ry, kxx, kxy, kyy) := d2 c a0 b0 x y
        let isMax := kxx + kyy < 0.0 && kxx*kyy - kxy*kxy > 0.0
        -- complex sums: theta_j = (conj p_j - x)/(conj p_j - conj x), v_j = c_j/r_j
        let mut s0 := 0.0
        let mut s1r := 0.0
        let mut s1i := 0.0
        let mut s2r := 0.0
        let mut s2i := 0.0
        let mut sm := 0.0
        let n := c.px.size
        for k in [0:n+2] do
          let (sx, sy, chg) := if k < n then (c.px[k]!, c.py[k]!, c.q[k]!)
            else if k == n then (-1.0, 0.0, -a0) else (1.0, 0.0, -b0)
          -- numerator (sx - x) + i(-sy - y); denominator (sx - x) + i(-sy + y)
          let nr := sx - x
          let ni := -sy - y
          let dr := sx - x
          let di := -sy + y
          let dd := dr*dr + di*di
          let tr := (nr*dr + ni*di)/dd
          let ti := (ni*dr - nr*di)/dd
          let v := chg / Float.sqrt dd
          s0 := s0 + v
          s1r := s1r + v*tr
          s1i := s1i + v*ti
          s2r := s2r + v*(tr*tr - ti*ti)
          s2i := s2i + v*2.0*tr*ti
          sm := sm + v*(1.0 - tr*tr - ti*ti)
        let scale := absf a0/ra x y + absf b0/rb x y + pval c x y
        e4a := max e4a ((absf (s0 - h0) + absf (s1r - h0) + absf s1i)/scale)
        let lhs := 3.0*Float.sqrt ((s2r - h0)*(s2r - h0) + s2i*s2i)
        let crit := lhs < sm
        let tie := absf (lhs - sm) < 1e-9*(absf lhs + absf sm)
        if isMax then p4max := p4max + 1
        if !tie && crit != isMax then p4mis := p4mis + 1
        let _ := (rx, ry)
        -- P8
        e8 := max e8 ((absf (a0 + 2.0*sa*Float.sqrt sa*pa) + absf (b0 + 2.0*sb*Float.sqrt sb*pb)) /
          (absf a0 + absf b0))
        let maa := 1.5*absf pa/sa - haa
        let mab := -hab
        let mbb := 1.5*absf pb/sb - hbb
        let inKx := a0 > 0.0 && b0 > 0.0 && isMax
        let inKs := pa < 0.0 && pb < 0.0 && maa + mbb > 0.0 && maa*mbb - mab*mab > 0.0
        let tie8 := absf (maa*mbb - mab*mab) < 1e-9*(absf (maa*mbb) + mab*mab) ||
          absf (kxx*kyy - kxy*kxy) < 1e-9*(absf (kxx*kyy) + kxy*kxy)
        if inKx then
          nK := nK + 1
          if h0 <= 0.0 then hneg := hneg + 1
        if !tie8 && inKx != inKs then p8mis := p8mis + 1
        -- P9: radial inequality by finite differences along the ray of the u-chart
        let ua := 1.0/ra x y
        let ub := 1.0/rb x y
        let hr := 1e-3
        let pr (rho : Float) : Float := pS c (1.0/(rho*ua)^2) (1.0/(rho*ub)^2)
        let gp := pr (1.0 + hr)
        let gm := pr (1.0 - hr)
        if y > 0.2 then
          let e9 := (gp + gm - 2.0*p0)/(hr*hr) - 3.0*(gp - gm)/(2.0*hr) + 3.0*p0
          p9n := p9n + 1
          if mm <= 0.0 then
            if e9 < -1e-5*p0 then p9fail := p9fail + 1
          else if e9 < -1e-5*p0 then p9neg := p9neg + 1
        -- P10: Kelvin identity with centre (cx, 0) and radius R
        let cx := -4.0 + 8.0*u5
        let R := 0.5 + 2.0*u3
        let dcx := x - cx
        let rc2 := dcx*dcx + y*y
        let xp := cx + R*R*dcx/rc2
        let yp := R*R*y/rc2
        let rcp := Float.sqrt ((xp - cx)*(xp - cx) + yp*yp)
        let hh := 0.37
        let mut rhs := - hh*R/rcp
        for k in [0:n+2] do
          let (sx, sy, chg) := if k < n then (c.px[k]!, c.py[k]!, c.q[k]!)
            else if k == n then (-1.0, 0.0, -al) else (1.0, 0.0, -be)
          let ex := sx - cx
          let e2n := ex*ex + sy*sy
          let qx := cx + R*R*ex/e2n
          let qy := R*R*sy/e2n
          let chp := chg*R/Float.sqrt e2n
          rhs := rhs + chp/Float.sqrt ((xp - qx)*(xp - qx) + (yp - qy)*(yp - qy))
        let lhs10 := f0 - hh
        if absf (cx + 1.0) > 0.05 && absf (cx - 1.0) > 0.05 then
          e10 := max e10 (absf (lhs10 - rcp/R*rhs)/(absf lhs10 + scale))
  IO.println s!"mode {mode}: {nCfg} configurations (m = 1..5), {pts} points of H+"
  IO.println s!"P1  y W + f_y = m: max relative error {e1}"
  IO.println s!"P2  Hess_s P formula vs finite differences (y > 0.2): max relative error {e2}"
  IO.println (s!"P2  points with m <= 0: {nMneg}; Hess_s P not >= 0 there: {p2fail}; not >= 0 " ++
    s!"at points with m > 0: {p2pos}")
  IO.println s!"P2  midpoint concavity of P^-2 on s-segments: {cvFail} failures of {cvPairs} pairs"
  IO.println s!"P3  hyperbolic form of sqrt(y) f: max relative error {e3}"
  IO.println (s!"P4  sum v = h = sum v theta at own charges: max relative error {e4a}; maxima " ++
    s!"for own charges: {p4max}; criterion mismatches: {p4mis}")
  IO.println (s!"P8  F_i = -2 s_i^(3/2) P_i: max relative error {e8}; points of K: {nK}; K vs " ++
    s!"(P_i < 0, M > 0) mismatches: {p8mis}; points of K with level h <= 0: {hneg}")
  IO.println (s!"P9  radial inequality (y > 0.2, {p9n} points): negative at m <= 0: {p9fail}; " ++
    s!"negative at m > 0: {p9neg}")
  IO.println s!"P10 Kelvin identity: max relative error {e10}"
