/-! # Float checks of the coordinate integrals of the sweep (Lean `Float`)

`quadrature SEED N PANELS`: N random parameter sets from the seed SEED, each integral computed
by composite five-point Gauss-Legendre quadrature with PANELS panels per variable (the angle of
the kernel integral by the trapezoid rule with 4 PANELS points). For each planned statement of
`Offplane/Side/Sweep/{Line, Gauss, Mix, Plane}.lean` it prints the largest relative difference
between the quadrature of the literal integrand and the closed form of the statement:

* `quartic_integral`, `root_integral` (Line), also at A = 0 and h = c where the two roots of
  the quartic coincide;
* `sqrt_mul_exp_integral`, `exp_div_sqrt_integral`, `gauss_integral` (Gauss);
* `mix_lintegral` (Mix);
* `kernel_integral` (Plane).

It also checks the antiderivative that section 5.4 of `DERIV.md` gives for the proof of
`quartic_integral`: the factorization of the quartic, the derivative of the antiderivative by
central differences, and its limit at infinity.

Each improper integral is mapped to a bounded box by a substitution that is written out next to
its integrand. The Gaussian integrals are cut where the integrand is below exp(-49) of its
peak. Evidence only. Compile from `proofs/` to a binary under `$TMPDIR`.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Side.Quadrature

def pi : Float := 3.141592653589793

def sq (a : Float) : Float := a * a

def cube (a : Float) : Float := a * a * a

def glNodes : Array Float :=
  #[-0.9061798459386640, -0.5384693101056831, 0.0, 0.5384693101056831, 0.9061798459386640]

def glWeights : Array Float :=
  #[0.2369268850561891, 0.4786286704993665, 0.5688888888888889, 0.4786286704993665,
    0.2369268850561891]

/-- Composite five-point Gauss-Legendre quadrature of f on [lo, hi] with n panels. -/
def gl (f : Float → Float) (lo hi : Float) (n : Nat) : Float := Id.run do
  let w := (hi - lo) / n.toFloat
  let mut acc := 0.0
  for i in [0:n] do
    let mid := lo + (i.toFloat + 0.5) * w
    for k in [0:5] do
      acc := acc + glWeights[k]! * f (mid + 0.5 * w * glNodes[k]!)
  return acc * 0.5 * w

/-- The trapezoid rule of a periodic f on [0, 2π] with n points. -/
def periodic (f : Float → Float) (n : Nat) : Float := Id.run do
  let w := 2.0 * pi / n.toFloat
  let mut acc := 0.0
  for j in [0:n] do
    acc := acc + f ((j.toFloat + 0.5) * w)
  return acc * w

def step (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

/-- A uniform number in [lo, hi] from the state. -/
def uniform (lo hi : Float) : StateM UInt64 Float := do
  let s := step (← get)
  set s
  return lo + (hi - lo) * ((s >>> 11).toFloat / 9007199254740992.0)

def rel (a b : Float) : Float :=
  if a == b then 0.0 else Float.abs (a - b) / (Float.abs a + Float.abs b)

/-- A number in scientific notation with three digits. -/
def sci (x : Float) : String :=
  if x == 0.0 then "0" else
    let e := Float.floor (Float.log10 (Float.abs x))
    let digits := (Float.round (Float.abs x / Float.pow 10.0 e * 100.0)).toUInt64.toNat
    let lead := s!"{digits / 100}.{(digits % 100) / 10}{digits % 10}"
    let tail := if e < 0.0 then s!"e-{(-e).toUInt64.toNat}" else s!"e{e.toUInt64.toNat}"
    (if x < 0.0 then "-" else "") ++ lead ++ tail

/-- `quartic_integral`: the integral over μ > 0 of 2 / (h² μ⁴ + (A + h² + c²) μ² + c²), with
μ = √(c / h) tan θ. -/
def quartic (A c h : Float) (n : Nat) : Float :=
  let s0 := Float.sqrt (c / h)
  gl (fun θ =>
    let μ := s0 * Float.tan θ
    2.0 / (h * h * μ * μ * μ * μ + (A + h * h + c * c) * μ * μ + c * c) *
      (s0 / sq (Float.cos θ))) 0.0 (pi / 2.0) n

/-- `root_integral`: the integral over m > 0 of 1 / (√m ((1 + m) (c² + m h²) + m A)), with
m = (c / h) tan² θ. -/
def root (A c h : Float) (n : Nat) : Float :=
  let s0 := c / h
  gl (fun θ =>
    let t := Float.tan θ
    let m := s0 * t * t
    1.0 / (Float.sqrt m * ((1.0 + m) * (c * c + m * h * h) + m * A)) *
      (2.0 * s0 * t / sq (Float.cos θ))) 0.0 (pi / 2.0) n

/-- The closed form of `quartic_integral`, `root_integral` and `mix_lintegral`. -/
def lineValue (A c h : Float) : Float :=
  pi / (c * Float.sqrt (A + sq (h + c)))

/-- The two roots a ≤ b of the factorization h² (μ² + a²) (μ² + b²) of the quartic of
`quartic_integral`: (D - E) / (2 h) and (D + E) / (2 h) with D = √(A + (h + c)²) and
E = √(A + (h - c)²). -/
def roots (A c h : Float) : Float × Float :=
  let big := Float.sqrt (A + sq (h + c))
  let small := Float.sqrt (A + sq (h - c))
  ((big - small) / (2.0 * h), (big + small) / (2.0 * h))

/-- The antiderivative of the integrand of `quartic_integral` that section 5.4 of `DERIV.md`
gives for A + (h - c)² > 0: 2 / (D E) (arctan(μ / a) / a - arctan(μ / b) / b). -/
def primitive (A c h μ : Float) : Float :=
  let r := roots A c h
  2.0 / (Float.sqrt (A + sq (h + c)) * Float.sqrt (A + sq (h - c))) *
    (Float.atan (μ / r.1) / r.1 - Float.atan (μ / r.2) / r.2)

/-- The three checks of the antiderivative at a point μ: the factorization of the quartic,
the derivative of `primitive` by central differences with one step of Richardson, and the
limit of `primitive` at infinity against the closed form. -/
def primitiveChecks (A c h μ : Float) : Array Float :=
  let r := roots A c h
  let quarticAt := h * h * μ * μ * μ * μ + (A + h * h + c * c) * μ * μ + c * c
  let d (ε : Float) := (primitive A c h (μ + ε) - primitive A c h (μ - ε)) / (2.0 * ε)
  let ε := 1.0e-3 * (if μ < 1.0 then μ else 1.0)
  #[Float.abs (h * h * (μ * μ + r.1 * r.1) * (μ * μ + r.2 * r.2) - quarticAt) / quarticAt,
    Float.abs ((4.0 * d ε - d (2.0 * ε)) / 3.0 - 2.0 / quarticAt) * quarticAt / 2.0,
    Float.abs (2.0 / (Float.sqrt (A + sq (h + c)) * Float.sqrt (A + sq (h - c))) *
      (pi / 2.0) * (1.0 / r.1 - 1.0 / r.2) - lineValue A c h) / lineValue A c h]

/-- `sqrt_mul_exp_integral`: the integral over s > 0 of √s exp(-(s r)), with s = u². -/
def sqrtExp (r : Float) (n : Nat) : Float :=
  gl (fun u =>
    let s := u * u
    Float.sqrt s * Float.exp (-(s * r)) * (2.0 * u)) 0.0 (7.0 / Float.sqrt r) n

/-- `exp_div_sqrt_integral`: the integral over t > 0 of exp(-(t r)) / √t, with t = u². -/
def expSqrt (r : Float) (n : Nat) : Float :=
  gl (fun u =>
    let t := u * u
    Float.exp (-(t * r)) / Float.sqrt t * (2.0 * u)) 0.0 (7.0 / Float.sqrt r) n

/-- `gauss_integral`: the integral over the plane of the product of the two Gaussians, on the
box of half-width 7 / √(s + t) about the point where the exponent is least. -/
def gauss (δ s t a1 a2 b1 b2 : Float) (n : Nat) : Float :=
  let c1 := (s * a1 + t * b1) / (s + t)
  let c2 := (s * a2 + t * b2) / (s + t)
  let half := 7.0 / Float.sqrt (s + t)
  gl (fun w1 =>
    gl (fun w2 =>
      Float.exp (-(s * (sq (δ * w1 - a1) + sq (w2 - a2)) +
        t * (sq (δ * w1 - b1) + sq (w2 - b2))))) (c2 - half) (c2 + half) n)
    ((c1 - half) / δ) ((c1 + half) / δ) n

def gaussValue (δ s t a1 a2 b1 b2 : Float) : Float :=
  pi / (δ * (s + t)) * Float.exp (-(s * t / (s + t) * (sq (a1 - b1) + sq (a2 - b2))))

/-- `mix_lintegral`: the integral over s > 0 and t > 0 of
√s / √t / (s + t) exp(-(s c² + t h² + s t / (s + t) A)), with s = ρ² cos² φ and
t = ρ² sin² φ, whose Jacobian is 4 ρ³ sin φ cos φ. -/
def mix (A c h : Float) (n : Nat) : Float :=
  let least := if c < h then c else h
  gl (fun φ =>
    gl (fun ρ =>
      let s := ρ * ρ * sq (Float.cos φ)
      let t := ρ * ρ * sq (Float.sin φ)
      Float.sqrt s / Float.sqrt t / (s + t) *
        Float.exp (-(s * c * c + t * h * h + s * t / (s + t) * A)) *
          (4.0 * ρ * ρ * ρ * Float.sin φ * Float.cos φ)) 0.0 (7.0 / least) n)
    0.0 (pi / 2.0) n

/-- `kernel_integral`: the integral over the plane of δ c / (2π) over the cube of
√((δ w.1 - a.1)² + (w.2 - a.2)² + c²) and over √((δ w.1 - b.1)² + (w.2 - b.2)² + h²), with
w = ((a.1 + ρ cos φ) / δ, a.2 + ρ sin φ) and ρ = c tan θ, whose Jacobian is
(ρ / δ) c / cos² θ. -/
def kernel (δ c h a1 a2 b1 b2 : Float) (n : Nat) : Float :=
  gl (fun θ =>
    let ρ := c * Float.tan θ
    let jac := ρ / δ * c / sq (Float.cos θ)
    periodic (fun φ =>
      let w1 := (a1 + ρ * Float.cos φ) / δ
      let w2 := a2 + ρ * Float.sin φ
      δ * c / (2.0 * pi) / cube (Float.sqrt (sq (δ * w1 - a1) + sq (w2 - a2) + c * c)) /
        Float.sqrt (sq (δ * w1 - b1) + sq (w2 - b2) + h * h) * jac) (4 * n)) 0.0 (pi / 2.0) n

def kernelValue (c h a1 a2 b1 b2 : Float) : Float :=
  1.0 / Float.sqrt (sq (a1 - b1) + sq (a2 - b2) + sq (c + h))

/-- One random parameter set: the relative differences of the checks, in the order of
`names`. -/
def sample (n : Nat) : StateM UInt64 (Array Float) := do
  let A ← uniform 0.0 20.0
  let c := Float.exp (← uniform (-2.5) 1.5)
  let h := Float.exp (← uniform (-2.5) 1.5)
  let r := Float.exp (← uniform (-3.0) 3.0)
  let δ ← uniform 0.3 3.0
  let s := Float.exp (← uniform (-2.0) 2.0)
  let t := Float.exp (← uniform (-2.0) 2.0)
  let a1 ← uniform (-1.5) 1.5
  let a2 ← uniform (-1.5) 1.5
  let b1 ← uniform (-1.5) 1.5
  let b2 ← uniform (-1.5) 1.5
  let c' ← uniform 0.4 2.0
  let h' ← uniform 0.4 2.0
  let μ := Float.exp (← uniform (-3.0) 3.0)
  let anti := primitiveChecks A c h μ
  return #[rel (quartic A c h n) (lineValue A c h), rel (root A c h n) (lineValue A c h),
    rel (quartic 0.0 c c n) (lineValue 0.0 c c),
    rel (sqrtExp r n) (Float.sqrt pi / (2.0 * cube (Float.sqrt r))),
    rel (expSqrt r n) (Float.sqrt pi / Float.sqrt r),
    rel (gauss δ s t a1 a2 b1 b2 n) (gaussValue δ s t a1 a2 b1 b2),
    rel (mix A c' h' n) (lineValue A c' h'),
    rel (kernel δ c' h' a1 a2 b1 b2 n) (kernelValue c' h' a1 a2 b1 b2),
    anti[0]!, anti[1]!, anti[2]!]

def names : Array String :=
  #["quartic_integral", "root_integral", "quartic_integral, A = 0 and h = c",
    "sqrt_mul_exp_integral", "exp_div_sqrt_integral", "gauss_integral", "mix_lintegral",
    "kernel_integral", "antiderivative of the quartic: factorization",
    "antiderivative of the quartic: derivative (central differences)",
    "antiderivative of the quartic: limit at infinity"]

end Max.Hypotheses.PolyMax.Scratch.Maxima.Side.Quadrature

open Max.Hypotheses.PolyMax.Scratch.Maxima.Side.Quadrature in
def main (args : List String) : IO Unit := do
  let seed := (args.getD 0 "1").toNat!
  let count := (args.getD 1 "20").toNat!
  let panels := (args.getD 2 "200").toNat!
  let mut state : UInt64 := UInt64.ofNat (seed * 2654435761 + 88172645463325252)
  let mut worst : Array Float := Array.replicate names.size 0.0
  for _ in [0:count] do
    let (res, next) := Id.run ((sample panels).run state)
    state := next
    for i in [0:names.size] do
      if worst[i]! < res[i]! then worst := worst.set! i res[i]!
  for i in [0:names.size] do
    IO.println s!"{names[i]!}: largest relative difference {sci worst[i]!}"
  IO.println s!"SUMMARY seed={seed} samples={count} panels={panels}"
