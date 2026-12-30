/-! # The limiting cone of K at a negative site when Y(a) = 0 (Lean `Float`, evidence only)

The verifier's check of its claim V1 of the sheets report: K misses a punctured disc at a even
when Y(a) = Σ q_k η_k/|a - p_k|³ = 0. Frame a = (0,0), b = (d,0) = (2,0). When Y(a) = 0, along
the direction φ at a: B → B0 = P_ξ(a)/d, A → A(φ) = -P_ξη cot φ - P_ηη - B0 (finite because
E2(a) = -Y(a) = 0), and the Hessian tends to
H_lim(φ) = Hess P(a) - A(φ)(3 e eᵀ - I) - B0 diag(2,-1), e = (cos φ, sin φ).
K reaches a along φ iff H_lim(φ) < 0. Sites are sampled close to a at low
elevation (x in (-1,3), heights 0.018..1.6), the last charge solved for so that Y(a) = 0; 3600
directions per configuration. Usage `limitcone N SEED M` (defaults 100000, 1, 2): prints at most
6 `REACH` lines and the number of configurations whose limiting cone is nonempty. Backs V1.

Written in the fifteenth session; see `README.md` in this directory. Compile from `proofs/` to a
binary under `$TMPDIR`, never in the tree:
`lake env lean -c $TMPDIR/ya.c Max/Hypotheses/PolyMax/Scratch/Maxima/Sheets/LimitCone.lean` and
`leanc -O2 $TMPDIR/ya.c -o $TMPDIR/limitcone` with the pinned toolchain's `leanc`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Sheets.LimitCone

@[inline] def rstep (g : UInt64) : UInt64 :=
  let g := g ^^^ (g >>> 12)
  let g := g ^^^ (g <<< 25)
  g ^^^ (g >>> 27)
@[inline] def rfl01 (g : UInt64) : Float :=
  ((g * 2685821657736338717) >>> 11).toFloat / 9007199254740992.0

end Max.Hypotheses.PolyMax.Scratch.Maxima.Sheets.LimitCone

open Max.Hypotheses.PolyMax.Scratch.Maxima.Sheets.LimitCone in
def main (args : List String) : IO Unit := do
  let n := (args[0]? >>= String.toNat?).getD 100000
  let seed := (args[1]? >>= String.toNat?).getD 1
  let m := (args[2]? >>= String.toNat?).getD 2
  let d := 2.0
  let pi := 3.14159265358979323846
  let mut g : UInt64 := (seed.toUInt64 + 23) * 0x9E3779B97F4A7C15
  let mut reach := 0
  let mut shown := 0
  for _ in [0:n] do
    let mut xs : Array Float := #[]
    let mut ys : Array Float := #[]
    let mut qs : Array Float := #[]
    let mut ya := 0.0
    for k in [0:m] do
      g := rstep g
      let x := -1.0 + 4.0*rfl01 g
      g := rstep g
      let h := Float.exp (-4.0 + 4.5*rfl01 g)
      g := rstep g
      let r := Float.sqrt (x*x + h*h)
      let mut sg := if rfl01 g < 0.5 then 1.0 else -1.0
      g := rstep g
      let mut q := Float.exp (-3.0 + 6.0*rfl01 g)
      if k + 1 == m then
        sg := if ya > 0.0 then -1.0 else 1.0
        q := Float.abs ya*r*r*r/h
      ya := ya + q*sg*h/(r*r*r)
      xs := xs.push x
      ys := ys.push (sg*h)
      qs := qs.push q
    -- derivatives of P at a = (0,0)
    let mut px := 0.0
    let mut pxx := 0.0
    let mut pxy := 0.0
    let mut pyy := 0.0
    for k in [0:m] do
      let dx := 0.0 - xs[k]!
      let dy := 0.0 - ys[k]!
      let r2 := dx*dx + dy*dy
      let r := Float.sqrt r2
      let w := qs[k]!/(r2*r)
      px := px - w*dx
      pxx := pxx + w*(3.0*dx*dx/r2 - 1.0)
      pxy := pxy + w*3.0*dx*dy/r2
      pyy := pyy + w*(3.0*dy*dy/r2 - 1.0)
    let b0 := px/d
    let mut cnt := 0
    let mut phiHit := 0.0
    for i in [0:3600] do
      let phi := 2.0*pi*(i.toFloat + 0.5)/3600.0
      let cph := Float.cos phi
      let sph := Float.sin phi
      let a := -pxy*cph/sph - pyy - b0
      let h11 := pxx - a*(3.0*cph*cph - 1.0) - 2.0*b0
      let h12 := pxy - a*3.0*cph*sph
      let h22 := pyy - a*(3.0*sph*sph - 1.0) + b0
      if h11 + h22 < 0.0 && h11*h22 - h12*h12 > 0.0 then
        cnt := cnt + 1
        phiHit := phi
    if cnt > 0 then
      reach := reach + 1
      if shown < 6 then
        shown := shown + 1
        IO.println (s!" REACH: {cnt} of 3600 directions (e.g. phi={phiHit}); B0={b0};" ++
          s!" sites x={xs} y={ys} q={qs}")
  IO.println (s!"ya-limit: m={m}, {n} configurations with Y(a)=0" ++
    s!" (sites x in (-1,3), heights 0.018..1.6): limiting cone of K at a nonempty in {reach}")
