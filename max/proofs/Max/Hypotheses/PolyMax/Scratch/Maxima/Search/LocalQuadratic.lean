/-! # Maxima of the local quadratic model with one charge (Lean `Float`, evidence only)

`loc [NS]` (default 4000) counts the planar maxima of h(w) = wᵀ M w / 2 + L·w + 1 / |w| with
M = diag(mu1, mu2), mu1 + mu2 = -1, through the roots t = |w|⁻³ of
phi(t) = L1² / (t - mu1)² + L2² / (t - mu2)² - t^(-2/3) on a log grid of NS points in
[10⁻⁹, 10³]; a root is a maximum when t < 1 and the determinant (mu1 - t)(mu2 - t) phi'(t) > 0.
The grid is 41 values of mu1 in [-0.5, 3.5], 60 values of |L| in [10⁻⁴, 10²] and 61 angles; it
prints the most maxima per mu1 and the histogram.

Backs, in `reports/Search.txt`: the local quadratic model of C5 ("at most one maximum"), which
`reports/SearchCheck.txt` C6 refutes: the grid steps mu1 by 0.1 and misses small negative mu1.

Written in the fifteenth session (round one of the attack on M ≤ m); see `README.md` in this
directory for the claims, the records and the commands. Compile from `proofs/` to a binary under
`$TMPDIR`, never in the tree.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Search.LocalQuadratic

-- Local model: h(w) = w^T M w / 2 + L.w + 1/|w| in the plane, M = diag(mu1, mu2), mu1 + mu2 = -1
-- (W_bg = -1).
-- Critical points <-> roots t = |w|^-3 of phi(t) = L1^2/(t-mu1)^2 + L2^2/(t-mu2)^2 - t^(-2/3).
-- det Hess h = (mu1-t)(mu2-t) (3/2) t^(5/3) phi'(t), trace = t - 1.  Maxima: t < 1 and det > 0.
@[noinline] def k0 : Float := 0.0
@[noinline] def k1 : Float := 1.0
@[noinline] def k2 : Float := 2.0
@[noinline] def kE : Float := -(2.0/3.0)

def phi (m1 m2 L1 L2 t : Float) : Float :=
  L1*L1/((t-m1)*(t-m1)) + L2*L2/((t-m2)*(t-m2)) - Float.exp (kE * Float.log t)

def countMax (m1 L1 L2 : Float) (ns : Nat) (lo hi : Float) : Nat × Nat := Id.run do
  let m2 := -k1 - m1
  let mut nmax := 0
  let mut ncrit := 0
  let mut tp := Float.exp lo
  let mut fp := phi m1 m2 L1 L2 tp
  let dl := (hi - lo) / ns.toFloat
  for i in [1:ns+1] do
    let t := Float.exp (lo + dl * i.toFloat)
    let f := phi m1 m2 L1 L2 t
    let pole := (tp < m1 && t >= m1) || (tp < m2 && t >= m2)
    if !pole && ((fp < k0 && f >= k0) || (fp > k0 && f <= k0)) then
      ncrit := ncrit + 1
      let tr := (tp + t) / k2
      let up := f > fp
      let dm := (m1 - tr) * (m2 - tr)
      let detpos := (dm > k0 && up) || (dm < k0 && !up)
      if detpos && tr < k1 then nmax := nmax + 1
    tp := t
    fp := f
  return (nmax, ncrit)

end Max.Hypotheses.PolyMax.Scratch.Maxima.Search.LocalQuadratic

open Max.Hypotheses.PolyMax.Scratch.Maxima.Search.LocalQuadratic in
def main (args : List String) : IO Unit := do
  let ns := (args[0]? >>= String.toNat?).getD 4000
  let lo := Float.log 1e-9
  let hi := Float.log 1e3
  let mut hist : Array Nat := Array.replicate 6 0
  let mut best := 0
  for im in [0:41] do
    let m1 := -0.5 + 4.0 * im.toFloat / 40.0
    let mut rowBest := 0
    for ir in [0:60] do
      let rad := Float.exp (Float.log 10.0 * (-4.0 + 6.0 * ir.toFloat / 59.0))
      for ia in [0:61] do
        let ang := 1.5707963267948966 * ia.toFloat / 60.0
        let (nm, _) := countMax m1 (rad * Float.cos ang) (rad * Float.sin ang) ns lo hi
        hist := hist.modify (min nm 5) (· + 1)
        rowBest := max rowBest nm
        if nm > best then
          best := nm
          IO.println s!"new best {nm}: mu1={m1} |L|={rad} ang={ang}"
    IO.println s!"mu1={m1} (bg {if m1 < 0.0 then "max" else "saddle"}): most maxima {rowBest}"
  IO.println s!"histogram of #maxima: {hist}"
