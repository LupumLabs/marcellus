import Mhd.Frontiers.RankOneKypMomentCentralRange

/-! The quadratic is in the seven point displacements, the transverse shift s,
the speed excess r and the price increment d in units of 240. -/

namespace Mhd.RankOneKypMomentRigidity.Continuation.Central

open RankOneKypCollisionBase RankOneKypCostSaturation Survivors Matrix
open scoped RealInnerProductSpace

noncomputable section

structure Params where
  X : ℝ
  Y : ℝ
  Z : ℝ
  P : ℝ
  B : ℝ
  H : ℝ
  K : ℝ
  v : ℝ
  t : ℝ
  a : ℝ
  b : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  j : ℝ
  m : ℝ
  Beta : ℝ
  Ga : ℝ
  D : ℝ
  s : ℝ
  r : ℝ
  d : ℝ

structure Params.Ok (u : Params) : Prop where
  X : Box u.X 34974000 34976000
  Y : Box u.Y 41966000 41967000
  Z : Box u.Z 60781000 60782000
  P : Box u.P 26113000 26114000
  B : Box u.B 30390000 30392000
  H : Box u.H (-13352000) (-13350000)
  K : Box u.K (-4532000) (-4530000)
  v : Box u.v 104680000 104681000
  t : Box u.t 33936000 33937000
  a : Box u.a 207900000 208400000
  b : Box u.b 24600000 24900000
  e : Box u.e 34100000 34300000
  f : Box u.f 180600000 181200000
  g : Box u.g 38100000 38300000
  j : Box u.j 100700000 101000000
  m : Box u.m 527400000 527600000
  Beta : Box u.Beta 95528000 96420000
  Ga : Box u.Ga 103700000 104700000
  D : Box u.D 150000000 151500000
  s : Box u.s (-4000000) 4000000
  r : Box u.r 0 600000
  d : Box u.d 0 1

def cst (n : ℤ) : ℝ := (n : ℝ)/100000000

namespace Params

variable (u : Params)

def q00 : ℝ :=
  ((cst 87500000) + ((cst 241400000) * u.s))

def q01 : ℝ :=
  ((u.t + ((cst 313800000) * (u.s * u.s))) + ((u.s * ((cst 100000000) + (((cst (-100000000)) * u.m) +
    ((cst 313800000) * u.t)))) + ((cst (-100000000)) * (u.m * u.t))))

def q05 : ℝ :=
  (u.t + (((cst 241400000) * (u.s * u.s)) + (u.s * ((cst 100000000) + ((cst 241400000) * u.t)))))

def q06 : ℝ :=
  ((cst 100000000) + ((cst 241400000) * u.s))

def q07 : ℝ :=
  (((u.H + u.Y) + (((cst 482800000) * u.X) + ((cst 241400000) * u.K))) + (((u.s * (((cst 241400000) *
    u.H) + ((cst 313800000) * u.Y))) + ((cst (-100000000)) * (u.Y * u.m))) + (((cst 241400000) * (u.H *
    u.t)) + ((cst 313800000) * (u.Y * u.t)))))

def q11 : ℝ :=
  ((((cst (-12500000)) + (((cst (-100000000)) * u.m) + (u.b * u.v))) + ((u.d * ((((cst (-100000000)) *
    u.Ga) * (u.b * u.v)) + (((cst (-100000000)) * u.Ga) * (u.j * u.v)))) + ((u.j * u.v) + (u.r * ((((cst
    (-100000000)) * u.D) * (u.b * u.v)) + (((cst (-100000000)) * u.D) * (u.j * u.v))))))) + (((u.s *
    ((cst 72400000) + ((cst (-13800000)) * u.v))) + (((cst (-100000000)) * ((u.Y * u.Y) * (u.v * u.v)))
    + ((cst 200000000) * (u.Z * u.v)))) + (((cst 1200000000) * (u.Y * u.v)) + ((((cst 13800000) * u.D) *
    (u.r * (u.s * u.v))) + (((cst 13800000) * u.Ga) * (u.d * (u.s * u.v)))))))

def q12 : ℝ :=
  ((((cst (-800000000)) + ((u.d * ((((cst (-100000000)) * u.Ga) * (u.e * u.v)) + (((cst (-100000000)) *
    u.Ga) * (u.g * (u.t * u.v))))) + (u.e * u.v))) + ((u.r * ((cst 1194792400) + ((((cst (-100000000)) *
    u.D) * (u.e * u.v)) + (((cst (-100000000)) * u.D) * (u.g * (u.t * u.v)))))) + ((u.s * ((((cst
    (-65000000)) * u.v) + (u.g * u.v)) + (((cst 94700000) * (u.t * u.v)) + (((cst 1000000000) * u.Z) *
    (u.t * u.v))))) + ((cst 1000000000) * (u.Z * u.v))))) + ((((cst 94700000) * (u.v * (u.s * u.s))) +
    ((u.d * (u.s * (((cst 65000000) * (u.Ga * u.v)) + ((((cst (-100000000)) * u.Ga) * (u.g * u.v)) +
    (((cst (-94700000)) * u.Ga) * (u.t * u.v)))))) + (u.g * (u.t * u.v)))) + (((u.r * (u.s * (((cst
    65000000) * (u.D * u.v)) + ((((cst (-100000000)) * u.D) * (u.g * u.v)) + (((cst (-94700000)) * u.D)
    * (u.t * u.v)))))) + (((cst 1000000000) * u.Z) * (u.v * (u.t * u.t)))) + ((((cst (-94700000)) * u.D)
    * (u.r * (u.v * (u.s * u.s)))) + (((cst (-94700000)) * u.Ga) * (u.d * (u.v * (u.s * u.s))))))))

def q13 : ℝ :=
  ((cst (-2969200)) * u.r)

def q14 : ℝ :=
  ((cst (-83071600)) * u.r)

def q15 : ℝ :=
  (((cst 400000000) + ((cst (-100000000)) * u.m)) + (((cst (-12133200)) * u.r) + ((cst 72400000) *
    u.s)))

def q16 : ℝ :=
  ((((cst (-60986000)) * u.r) + ((cst 72400000) * (u.s * u.s))) + ((u.s * (((cst (-100000000)) * u.m) +
    ((cst 72400000) * u.t))) + ((cst (-100000000)) * (u.m * u.t))))

def q17 : ℝ :=
  ((((u.X + ((cst 144800000) * u.Y)) + (((cst 72400000) * u.H) + (u.d * (((((cst 65000000) * u.Ga) *
    (u.Z * u.v)) + (((cst 27600000) * u.Ga) * (u.Y * u.v))) + ((((cst (-100000000)) * u.Ga) * (u.Z *
    (u.g * u.v))) + (((cst (-94700000)) * u.Ga) * (u.Z * (u.t * u.v)))))))) + (((u.r * (((((cst
    65000000) * u.D) * (u.Z * u.v)) + (((cst 27600000) * u.D) * (u.Y * u.v))) + ((((cst (-100000000)) *
    u.D) * (u.Z * (u.g * u.v))) + (((cst (-94700000)) * u.D) * (u.Z * (u.t * u.v)))))) + (u.s * (((cst
    72400000) * u.K) + (((cst 313800000) * u.X) + ((cst 94700000) * (u.Z * u.v)))))) + (((cst
    (-100000000)) * (u.K * u.m)) + ((cst (-100000000)) * (u.X * u.m))))) + (((((cst (-27600000)) * (u.Y
    * u.v)) + ((cst (-65000000)) * (u.Z * u.v))) + (((cst 72400000) * (u.K * u.t)) + ((cst 313800000) *
    (u.X * u.t)))) + (((u.Z * (u.g * u.v)) + (((cst 1000000000) * u.t) * (u.v * (u.Z * u.Z)))) + ((((cst
    94700000) * u.Z) * (u.t * u.v)) + ((((cst (-94700000)) * (u.D * u.Z)) * (u.r * (u.s * u.v))) +
    (((cst (-94700000)) * (u.Ga * u.Z)) * (u.d * (u.s * u.v))))))))

def q18 : ℝ :=
  (((((cst (-83071600)) * u.B) + (((cst (-60986000)) * u.K) + ((cst (-12133200)) * u.H))) + ((((cst
    (-2969200)) * u.P) + ((cst 1194792400) * u.Z)) + (((u.Beta * u.D) * ((u.Y * (u.Y * u.Y)) * (u.v *
    (u.v * u.v)))) + (((cst (-100000000)) * u.D) * (u.Z * (u.e * u.v)))))) + (((((cst (-600000000)) *
    u.Beta) * (u.D * ((u.Y * u.Y) * (u.v * u.v)))) + ((((cst (-500000000)) * u.Beta) * (u.D * ((u.Z *
    u.Z) * (u.v * u.v)))) + (((cst (-200000000)) * u.D) * (u.Y * (u.b * u.v))))) + (((((cst
    (-200000000)) * u.D) * (u.Y * (u.j * u.v))) + (((cst (-100000000)) * (u.D * u.Z)) * (u.g * (u.t *
    u.v)))) + ((((cst (-500000000)) * (u.Beta * u.D)) * ((u.Z * u.Z) * ((u.t * u.t) * (u.v * u.v)))) +
    (((cst (-200000000)) * (u.Beta * u.D)) * (u.Y * (u.Z * (u.v * u.v))))))))

def q19 : ℝ :=
  (((((u.Y * (u.Y * u.Y)) * (u.v * (u.v * u.v))) + ((cst (-600000000)) * ((u.Y * u.Y) * (u.v * u.v)))) +
    (((cst (-500000000)) * ((u.Z * u.Z) * (u.v * u.v))) + (((cst (-500000000)) * (u.Z * u.Z)) * ((u.t *
    u.t) * (u.v * u.v))))) + (((((cst (-200000000)) * u.Y) * (u.Z * (u.v * u.v))) + (((cst (-100000000))
    * u.Ga) * (u.Z * (u.e * u.v)))) + ((((cst (-200000000)) * u.Ga) * (u.Y * (u.b * u.v))) + ((((cst
    (-200000000)) * u.Ga) * (u.Y * (u.j * u.v))) + (((cst (-100000000)) * (u.Ga * u.Z)) * (u.g * (u.t *
    u.v)))))))

def q22 : ℝ :=
  (((((cst (-12500000)) + (u.a * u.v)) + ((u.d * ((((cst (-100000000)) * u.Ga) * (u.a * u.v)) + (((cst
    (-100000000)) * u.Ga) * (u.f * (u.v * (u.t * u.t)))))) + (u.r * ((((cst (-100000000)) * u.D) * (u.a
    * u.v)) + (((cst (-100000000)) * u.D) * (u.f * (u.v * (u.t * u.t)))))))) + (((u.s * ((((cst
    33800000) * u.v) + ((cst 24700000) * (u.v * (u.t * u.t)))) + ((((cst (-1200000000)) * u.t) * ((u.Z *
    u.Z) * (u.v * u.v))) + ((((cst 200000000) * u.f) * (u.t * u.v)) + (((cst 2400000000) * u.Z) * (u.t *
    u.v)))))) + ((u.s * u.s) * ((u.f * u.v) + ((cst 49400000) * (u.t * u.v))))) + (((cst 24700000) *
    (u.v * (u.s * (u.s * u.s)))) + (u.d * (u.s * (((cst (-33800000)) * (u.Ga * u.v)) + ((((cst
    (-24700000)) * u.Ga) * (u.v * (u.t * u.t))) + (((cst (-200000000)) * u.Ga) * (u.f * (u.t *
    u.v)))))))))) + ((((u.d * ((u.s * u.s) * ((((cst (-100000000)) * u.Ga) * (u.f * u.v)) + (((cst
    (-49400000)) * u.Ga) * (u.t * u.v))))) + (u.f * (u.v * (u.t * u.t)))) + ((u.r * (u.s * (((cst
    (-33800000)) * (u.D * u.v)) + ((((cst (-24700000)) * u.D) * (u.v * (u.t * u.t))) + (((cst
    (-200000000)) * u.D) * (u.f * (u.t * u.v))))))) + (u.r * ((u.s * u.s) * ((((cst (-100000000)) * u.D)
    * (u.f * u.v)) + (((cst (-49400000)) * u.D) * (u.t * u.v))))))) + (((((cst (-1200000000)) * (u.Z *
    u.Z)) * ((u.t * u.t) * (u.v * u.v))) + (((cst 2400000000) * u.Z) * (u.v * (u.t * u.t)))) + ((((cst
    (-24700000)) * u.D) * (u.r * (u.v * (u.s * (u.s * u.s))))) + (((cst (-24700000)) * u.Ga) * (u.d *
    (u.v * (u.s * (u.s * u.s)))))))))

def q23 : ℝ :=
  (((cst (-3300000000)) + ((u.t * u.t) + ((cst 241400000) * (u.s * (u.s * u.s))))) + (((u.s * (((cst
    (-241400000)) + ((cst 200000000) * u.t)) + (((cst 241400000) * (u.t * u.t)) + (((cst (-2400000000))
    * u.Z) * (u.t * u.v))))) + ((u.s * u.s) * ((cst 100000000) + ((cst 482800000) * u.t)))) + (((cst
    2400000000) * (u.Z * u.v)) + (((cst (-2400000000)) * u.Z) * (u.v * (u.t * u.t))))))

def q24 : ℝ :=
  ((u.m + (((cst 400000000) * (u.r * u.r)) + ((cst 800000000) * u.r))) + ((((cst 72400000) * (u.s * (u.s
    * u.s))) + (u.s * ((cst (-72400000)) + (((cst 72400000) * (u.t * u.t)) + ((cst (-200000000)) * (u.m
    * u.t)))))) + (((u.s * u.s) * (((cst (-100000000)) * u.m) + ((cst 144800000) * u.t))) + ((cst
    (-100000000)) * (u.m * (u.t * u.t))))))

def q27 : ℝ :=
  (((((cst (-316400000)) + (((cst (-241400000)) * u.P) + ((cst (-72400000)) * u.B))) + ((u.d * (((((cst
    600000000) * u.t) * ((u.Z * (u.Z * u.Z)) * (u.v * (u.v * u.v)))) + ((((cst (-67600000)) * u.Ga) *
    (u.Z * u.v)) + (((cst 65000000) * u.Ga) * (u.Y * u.v)))) + (((((cst (-100000000)) * u.Ga) * (u.Y *
    (u.g * u.v))) + (((cst (-94700000)) * u.Ga) * (u.Y * (u.t * u.v)))) + ((((cst (-49400000)) * u.Ga) *
    (u.Z * (u.v * (u.t * u.t)))) + (((cst (-400000000)) * (u.Ga * u.Z)) * (u.f * (u.t * u.v))))))) +
    ((u.r * (((((cst (-67600000)) * u.D) * (u.Z * u.v)) + ((((cst 65000000) * u.D) * (u.Y * u.v)) +
    (((cst (-100000000)) * u.D) * (u.Y * (u.g * u.v))))) + (((((cst (-94700000)) * u.D) * (u.Y * (u.t *
    u.v))) + (((cst (-49400000)) * u.D) * (u.Z * (u.v * (u.t * u.t))))) + ((((cst (-400000000)) * (u.D *
    u.Z)) * (u.f * (u.t * u.v))) + (((cst 600000000) * (u.Beta * u.D)) * (u.t * ((u.Z * (u.Z * u.Z)) *
    (u.v * (u.v * u.v))))))))) + (u.s * ((u.P + (((cst (-100000000)) * (u.B * u.m)) + ((cst 144800000) *
    (u.B * u.t)))) + ((((cst 94700000) * (u.Y * u.v)) + ((cst 482800000) * (u.P * u.t))) + ((((cst
    200000000) * u.Z) * (u.f * u.v)) + (((cst 98800000) * u.Z) * (u.t * u.v))))))))) + ((((u.s * u.s) *
    (((cst 72400000) * u.B) + (((cst 241400000) * u.P) + ((cst 49400000) * (u.Z * u.v))))) + (((cst
    200000000) * (u.P * u.t)) + ((cst (-65000000)) * (u.Y * u.v)))) + ((((cst 67600000) * (u.Z * u.v)) +
    ((cst 72400000) * (u.B * (u.t * u.t)))) + (((cst 241400000) * (u.P * (u.t * u.t))) + (u.Y * (u.g *
    u.v)))))) + ((((u.d * (u.s * ((((cst (-94700000)) * u.Ga) * (u.Y * u.v)) + ((((cst (-200000000)) *
    u.Ga) * (u.Z * (u.f * u.v))) + (((cst (-98800000)) * u.Ga) * (u.Z * (u.t * u.v))))))) + ((u.r * (u.s
    * ((((cst (-94700000)) * u.D) * (u.Y * u.v)) + ((((cst (-200000000)) * u.D) * (u.Z * (u.f * u.v))) +
    (((cst (-98800000)) * u.D) * (u.Z * (u.t * u.v))))))) + (((cst (-1800000000)) * u.t) * ((u.Z * (u.Z
    * u.Z)) * (u.v * u.v))))) + ((((cst (-600000000)) * u.Z) * (u.t * u.v)) + ((((cst (-200000000)) *
    u.B) * (u.m * u.t)) + (((cst 4800000000) * u.t) * (u.v * (u.Z * u.Z)))))) + (((((cst 49400000) *
    u.Z) * (u.v * (u.t * u.t))) + ((((cst 94700000) * u.Y) * (u.t * u.v)) + (((cst (-2400000000)) * u.P)
    * (u.Z * (u.t * u.v))))) + (((((cst 400000000) * u.Z) * (u.f * (u.t * u.v))) + (((cst 1000000000) *
    u.Y) * (u.Z * (u.t * u.v)))) + ((((cst (-49400000)) * (u.D * u.Z)) * (u.r * (u.v * (u.s * u.s)))) +
    (((cst (-49400000)) * (u.Ga * u.Z)) * (u.d * (u.v * (u.s * u.s)))))))))

def q28 : ℝ :=
  ((((cst 235002800) + ((cst 800000000) * u.B)) + (((cst 1194792400) * u.Y) + (((cst 400000000) * (u.B *
    u.r)) + ((u.Beta * u.D) * ((u.Y * u.Y) * (u.v * u.v)))))) + (((((cst (-100000000)) * u.D) * (u.Y *
    (u.e * u.v))) + ((((cst (-200000000)) * u.D) * (u.Z * (u.a * u.v))) + (((cst (-100000000)) * (u.D *
    u.Y)) * (u.g * (u.t * u.v))))) + ((((cst (-1200000000)) * (u.Beta * u.D)) * ((u.Z * u.Z) * ((u.t *
    u.t) * (u.v * u.v)))) + ((((cst (-200000000)) * (u.D * u.Z)) * (u.f * (u.v * (u.t * u.t)))) + (((cst
    1200000000) * (u.Beta * u.D)) * ((u.Z * (u.Z * u.Z)) * ((u.t * u.t) * (u.v * (u.v * u.v)))))))))

def q29 : ℝ :=
  ((((u.Y * u.Y) * (u.v * u.v)) + ((((cst (-1200000000)) * (u.Z * u.Z)) * ((u.t * u.t) * (u.v * u.v))) +
    (((cst 1200000000) * (u.Z * (u.Z * u.Z))) * ((u.t * u.t) * (u.v * (u.v * u.v)))))) + (((((cst
    (-100000000)) * u.Ga) * (u.Y * (u.e * u.v))) + (((cst (-200000000)) * u.Ga) * (u.Z * (u.a * u.v))))
    + ((((cst (-100000000)) * (u.Ga * u.Y)) * (u.g * (u.t * u.v))) + (((cst (-200000000)) * (u.Ga *
    u.Z)) * (u.f * (u.v * (u.t * u.t)))))))

def q33 (_u : Params) : ℝ :=
  (cst 4787500000)

def q34 : ℝ :=
  ((cst (-2000000000)) + (((cst (-800000000)) * u.r) + ((cst (-400000000)) * (u.r * u.r))))

def q37 : ℝ :=
  (((cst 36400000) + (((cst (-241400000)) * u.Z) + (u.s * (u.Z + ((cst 482800000) * (u.Z * u.t)))))) +
    ((((cst 200000000) * (u.Z * u.t)) + ((cst 241400000) * (u.Z * (u.s * u.s)))) + (((cst 241400000) *
    (u.Z * (u.t * u.t))) + (((cst (-2400000000)) * u.t) * (u.v * (u.Z * u.Z))))))

def q38 : ℝ :=
  (((cst 140727600) + (((cst (-800000000)) * u.B) + ((cst (-2969200)) * u.Y))) + (((cst (-400000000)) *
    (u.B * u.r)) + ((((cst (-1200000000)) * u.Beta) * (u.D * ((u.Z * u.Z) * (u.v * u.v)))) + (((cst
    1200000000) * (u.Beta * u.D)) * ((u.Z * u.Z) * ((u.t * u.t) * (u.v * u.v)))))))

def q39 : ℝ :=
  (((cst (-1200000000)) * ((u.Z * u.Z) * (u.v * u.v))) + (((cst 1200000000) * (u.Z * u.Z)) * ((u.t *
    u.t) * (u.v * u.v))))

def q44 (_u : Params) : ℝ :=
  (cst 387500000)

def q47 : ℝ :=
  (((cst 307200000) + (((cst (-72400000)) * u.Z) + (u.s * (((cst (-100000000)) * (u.Z * u.m)) + ((cst
    144800000) * (u.Z * u.t)))))) + (((cst 72400000) * (u.Z * (u.s * u.s))) + (((cst 72400000) * (u.Z *
    (u.t * u.t))) + (((cst (-200000000)) * u.Z) * (u.m * u.t)))))

def q48 : ℝ :=
  (((cst (-404976400)) + ((cst (-800000000)) * u.P)) + (((cst 800000000) * u.Z) + (((cst (-83071600)) *
    u.Y) + (u.r * (((cst (-400000000)) * u.P) + ((cst 400000000) * u.Z))))))

def q55 : ℝ :=
  ((cst 87500000) + ((u.r * u.r) + ((cst 200000000) * u.r)))

def q57 : ℝ :=
  (((cst (-130000000)) + u.X) + (((cst 72400000) * u.Y) + (((cst 241400000) * (u.X * u.s)) + ((cst
    241400000) * (u.X * u.t)))))

def q58 : ℝ :=
  (((cst (-7692000)) + ((cst 400000000) * u.H)) + (((cst (-12133200)) * u.Y) + ((cst 200000000) * (u.H *
    u.r))))

def q66 (_u : Params) : ℝ :=
  (cst 387500000)

def q67 : ℝ :=
  (((cst 189400000) + ((cst 241400000) * u.X)) + (((cst (-100000000)) * (u.Y * u.m)) + (((cst 72400000)
    * (u.Y * u.s)) + ((cst 72400000) * (u.Y * u.t)))))

def q68 : ℝ :=
  ((cst 9223600) + ((cst (-60986000)) * u.Y))

def q77 : ℝ :=
  (((((cst (-40000000)) + (u.P * u.Z)) + ((u.d * ((((cst (-100000000)) * u.Ga) * (u.f * (u.v * (u.Z *
    u.Z)))) + ((((cst (-94700000)) * u.Ga) * (u.Y * (u.Z * u.v))) + (((cst (-49400000)) * u.Ga) * (u.t *
    (u.v * (u.Z * u.Z))))))) + (u.r * ((((cst (-100000000)) * u.D) * (u.f * (u.v * (u.Z * u.Z)))) +
    ((((cst (-94700000)) * u.D) * (u.Y * (u.Z * u.v))) + (((cst (-49400000)) * u.D) * (u.t * (u.v * (u.Z
    * u.Z))))))))) + (((u.s * (((cst 72400000) * (u.B * u.Z)) + (((cst 24700000) * (u.v * (u.Z * u.Z)))
    + ((cst 241400000) * (u.P * u.Z))))) + ((cst 72400000) * (u.K * u.Y))) + (((cst 241400000) * (u.H *
    u.X)) + ((cst 313800000) * (u.X * u.Y))))) + ((((u.f * (u.v * (u.Z * u.Z))) + (((cst (-100000000)) *
    u.B) * (u.Z * u.m))) + ((((cst 144800000) * u.B) * (u.Z * u.t)) + (((cst 49400000) * u.t) * (u.v *
    (u.Z * u.Z))))) + (((((cst 94700000) * u.Y) * (u.Z * u.v)) + (((cst 482800000) * u.P) * (u.Z *
    u.t))) + ((((cst (-24700000)) * (u.D * u.r)) * (u.s * (u.v * (u.Z * u.Z)))) + (((cst (-24700000)) *
    (u.Ga * u.d)) * (u.s * (u.v * (u.Z * u.Z))))))))

def q78 : ℝ :=
  ((((((cst (-33800000)) * u.D) * (u.v * (u.Z * u.Z))) + (((cst 13800000) * u.D) * (u.v * (u.Y * u.Y))))
    + ((((cst (-24700000)) * u.D) * (u.v * ((u.Z * u.Z) * (u.t * u.t)))) + (((cst 65000000) * u.D) *
    (u.Y * (u.Z * u.v))))) + (((((cst (-100000000)) * (u.D * u.Y)) * (u.Z * (u.g * u.v))) + (((cst
    (-200000000)) * (u.D * u.f)) * (u.t * (u.v * (u.Z * u.Z))))) + ((((cst 600000000) * (u.Beta * u.D))
    * (u.t * (((u.Z * u.Z) * (u.Z * u.Z)) * (u.v * (u.v * u.v))))) + (((cst (-94700000)) * (u.D * u.Y))
    * (u.Z * (u.t * u.v))))))

def q79 : ℝ :=
  ((((((cst 600000000) * u.t) * (((u.Z * u.Z) * (u.Z * u.Z)) * (u.v * (u.v * u.v)))) + (((cst
    (-33800000)) * u.Ga) * (u.v * (u.Z * u.Z)))) + ((((cst 13800000) * u.Ga) * (u.v * (u.Y * u.Y))) +
    (((cst (-24700000)) * u.Ga) * (u.v * ((u.Z * u.Z) * (u.t * u.t)))))) + (((((cst 65000000) * u.Ga) *
    (u.Y * (u.Z * u.v))) + (((cst (-100000000)) * (u.Ga * u.Y)) * (u.Z * (u.g * u.v)))) + ((((cst
    (-200000000)) * (u.Ga * u.f)) * (u.t * (u.v * (u.Z * u.Z)))) + (((cst (-94700000)) * (u.Ga * u.Y)) *
    (u.Z * (u.t * u.v))))))

def q88 : ℝ :=
  (((cst 1200000000) + ((u.H * u.H) + ((cst (-400000000)) * (u.B * u.P)))) + (((cst 400000000) * (u.B *
    u.Z)) + ((((cst (-25000000)) * (u.Beta * u.Beta)) * ((u.D * u.D) * (((u.Y * u.Y) * (u.Y * u.Y)) *
    ((u.v * u.v) * (u.v * u.v))))) + (((cst (-300000000)) * ((u.Beta * u.Beta) * (u.D * u.D))) * (((u.Z
    * u.Z) * (u.Z * u.Z)) * ((u.t * u.t) * ((u.v * u.v) * (u.v * u.v))))))))

def q89 : ℝ :=
  ((((cst (-50000000)) * u.Beta) * (u.D * (((u.Y * u.Y) * (u.Y * u.Y)) * ((u.v * u.v) * (u.v * u.v)))))
    + (((cst (-600000000)) * (u.Beta * u.D)) * (((u.Z * u.Z) * (u.Z * u.Z)) * ((u.t * u.t) * ((u.v *
    u.v) * (u.v * u.v))))))

def q99 : ℝ :=
  ((cst 100000000000) + (((cst (-25000000)) * (((u.Y * u.Y) * (u.Y * u.Y)) * ((u.v * u.v) * (u.v *
    u.v)))) + (((cst (-300000000)) * ((u.Z * u.Z) * (u.Z * u.Z))) * ((u.t * u.t) * ((u.v * u.v) * (u.v *
    u.v))))))

def q810 : ℝ :=
  (((((cst (-1000000)) + ((cst 200000000) * (u.H * u.H))) + (((cst (-404976400)) * u.B) + ((cst
    (-7692000)) * u.H))) + ((((cst 9223600) * u.K) + ((cst 140727600) * u.P)) + (((cst 235002800) * u.Z)
    + (u.D * (((((cst (-100000000)) * u.a) * (u.v * (u.Z * u.Z))) + ((((cst (-100000000)) * u.b) * (u.v
    * (u.Y * u.Y))) + (((cst (-100000000)) * u.j) * (u.v * (u.Y * u.Y))))) + ((((cst (-100000000)) *
    u.Y) * (u.Z * (u.e * u.v))) + ((((cst (-100000000)) * u.f) * (u.v * ((u.Z * u.Z) * (u.t * u.t)))) +
    (((cst (-100000000)) * (u.Y * u.Z)) * (u.g * (u.t * u.v)))))))))) + (((((cst (-800000000)) * (u.B *
    u.P)) + ((cst 800000000) * (u.B * u.Z))) + (((cst (-83071600)) * (u.B * u.Y)) + ((cst (-60986000)) *
    (u.K * u.Y)))) + ((((cst (-12133200)) * (u.H * u.Y)) + ((cst (-2969200)) * (u.P * u.Y))) + (((cst
    1194792400) * (u.Y * u.Z)) + (u.Beta * (u.D * (((((cst 50000000) * (((u.Y * u.Y) * (u.Y * u.Y)) *
    (u.v * (u.v * u.v)))) + (((cst (-600000000)) * ((u.Y * (u.Y * u.Y)) * (u.v * u.v))) + ((cst
    300000000) * ((u.Z * u.Z) * (u.v * u.v))))) + (((cst (-70000000)) * ((u.Y * u.Y) * (u.v * u.v))) +
    ((((cst (-100000000)) * u.Z) * ((u.Y * u.Y) * (u.v * u.v))) + (((cst (-1200000000)) * u.P) * ((u.Z *
    u.Z) * (u.v * u.v)))))) + (((((cst (-1200000000)) * (u.Z * (u.Z * u.Z))) * ((u.t * u.t) * (u.v *
    u.v))) + ((((cst (-500000000)) * u.Y) * ((u.Z * u.Z) * (u.v * u.v))) + (((cst 300000000) * (u.Z *
    u.Z)) * ((u.t * u.t) * (u.v * u.v))))) + ((((cst 600000000) * ((u.Z * u.Z) * (u.Z * u.Z))) * ((u.t *
    u.t) * (u.v * (u.v * u.v)))) + ((((cst (-500000000)) * u.Y) * ((u.Z * u.Z) * ((u.t * u.t) * (u.v *
    u.v)))) + (((cst 1200000000) * u.P) * ((u.Z * u.Z) * ((u.t * u.t) * (u.v * u.v))))))))))))))

def q910 : ℝ :=
  (((((cst 336000000) + ((cst 50000000) * (((u.Y * u.Y) * (u.Y * u.Y)) * (u.v * (u.v * u.v))))) + (((cst
    (-600000000)) * ((u.Y * (u.Y * u.Y)) * (u.v * u.v))) + ((cst 300000000) * ((u.Z * u.Z) * (u.v *
    u.v))))) + ((((cst (-70000000)) * ((u.Y * u.Y) * (u.v * u.v))) + (((cst (-100000000)) * u.Z) * ((u.Y
    * u.Y) * (u.v * u.v)))) + ((((cst (-1200000000)) * u.P) * ((u.Z * u.Z) * (u.v * u.v))) + ((((cst
    (-1200000000)) * (u.Z * (u.Z * u.Z))) * ((u.t * u.t) * (u.v * u.v))) + (((cst (-500000000)) * u.Y) *
    ((u.Z * u.Z) * (u.v * u.v))))))) + ((((((cst 300000000) * (u.Z * u.Z)) * ((u.t * u.t) * (u.v *
    u.v))) + (((cst 600000000) * ((u.Z * u.Z) * (u.Z * u.Z))) * ((u.t * u.t) * (u.v * (u.v * u.v))))) +
    ((((cst (-100000000)) * u.Ga) * (u.a * (u.v * (u.Z * u.Z)))) + ((((cst (-100000000)) * u.Ga) * (u.b
    * (u.v * (u.Y * u.Y)))) + (((cst (-100000000)) * u.Ga) * (u.j * (u.v * (u.Y * u.Y))))))) + (((((cst
    (-500000000)) * u.Y) * ((u.Z * u.Z) * ((u.t * u.t) * (u.v * u.v)))) + (((cst 1200000000) * u.P) *
    ((u.Z * u.Z) * ((u.t * u.t) * (u.v * u.v))))) + ((((cst (-100000000)) * (u.Ga * u.Y)) * (u.Z * (u.e
    * u.v))) + ((((cst (-100000000)) * (u.Ga * u.f)) * (u.v * ((u.Z * u.Z) * (u.t * u.t)))) + (((cst
    (-100000000)) * (u.Ga * u.Y)) * ((u.Z * u.g) * (u.t * u.v))))))))

variable {u : Params}

theorem b00 (h : u.Ok) : Box (q00 u) 77840000 97160000 :=
  Box.weaken ((Box.val 87500000).add ((Box.val 241400000).mul h.s)) (by decide +kernel) (by decide +kernel)

theorem b01 (h : u.Ok) : Box (q01 u) (-158470000) (-131690000) :=
  Box.weaken ((h.t.add ((Box.val 313800000).mul (h.s.mul h.s))).add ((h.s.mul ((Box.val 100000000).add
    (((Box.val (-100000000)).mul h.m).add ((Box.val 313800000).mul h.t)))).add ((Box.val
    (-100000000)).mul (h.m.mul h.t)))) (by decide +kernel) (by decide +kernel)

theorem b05 (h : u.Ok) : Box (q05 u) 26270000 41610000 :=
  Box.weaken (h.t.add (((Box.val 241400000).mul (h.s.mul h.s)).add (h.s.mul ((Box.val 100000000).add
    ((Box.val 241400000).mul h.t))))) (by decide +kernel) (by decide +kernel)

theorem b06 (h : u.Ok) : Box (q06 u) 90340000 109660000 :=
  Box.weaken ((Box.val 100000000).add ((Box.val 241400000).mul h.s)) (by decide +kernel) (by decide +kernel)

theorem b07 (h : u.Ok) : Box (q07 u) (-5120000) 2960000 :=
  Box.weaken (((h.H.add h.Y).add (((Box.val 482800000).mul h.X).add ((Box.val 241400000).mul h.K))).add
    (((h.s.mul (((Box.val 241400000).mul h.H).add ((Box.val 313800000).mul h.Y))).add ((Box.val
    (-100000000)).mul (h.Y.mul h.m))).add (((Box.val 241400000).mul (h.H.mul h.t)).add ((Box.val
    313800000).mul (h.Y.mul h.t))))) (by decide +kernel) (by decide +kernel)

theorem b11 (h : u.Ok) : Box (q11 u) 222650000 229360000 :=
  Box.weaken ((((Box.val (-12500000)).add (((Box.val (-100000000)).mul h.m).add (h.b.mul h.v))).add
    ((h.d.mul ((((Box.val (-100000000)).mul h.Ga).mul (h.b.mul h.v)).add (((Box.val (-100000000)).mul
    h.Ga).mul (h.j.mul h.v)))).add ((h.j.mul h.v).add (h.r.mul ((((Box.val (-100000000)).mul h.D).mul
    (h.b.mul h.v)).add (((Box.val (-100000000)).mul h.D).mul (h.j.mul h.v))))))).add (((h.s.mul
    ((Box.val 72400000).add ((Box.val (-13800000)).mul h.v))).add (((Box.val (-100000000)).mul ((h.Y.mul
    h.Y).mul (h.v.mul h.v))).add ((Box.val 200000000).mul (h.Z.mul h.v)))).add (((Box.val
    1200000000).mul (h.Y.mul h.v)).add ((((Box.val 13800000).mul h.D).mul (h.r.mul (h.s.mul h.v))).add
    (((Box.val 13800000).mul h.Ga).mul (h.d.mul (h.s.mul h.v))))))) (by decide +kernel) (by decide +kernel)

theorem b12 (h : u.Ok) : Box (q12 u) (-50270000) (-25180000) :=
  Box.weaken ((((Box.val (-800000000)).add ((h.d.mul ((((Box.val (-100000000)).mul h.Ga).mul (h.e.mul
    h.v)).add (((Box.val (-100000000)).mul h.Ga).mul (h.g.mul (h.t.mul h.v))))).add (h.e.mul h.v))).add
    ((h.r.mul ((Box.val 1194792400).add ((((Box.val (-100000000)).mul h.D).mul (h.e.mul h.v)).add
    (((Box.val (-100000000)).mul h.D).mul (h.g.mul (h.t.mul h.v)))))).add ((h.s.mul ((((Box.val
    (-65000000)).mul h.v).add (h.g.mul h.v)).add (((Box.val 94700000).mul (h.t.mul h.v)).add (((Box.val
    1000000000).mul h.Z).mul (h.t.mul h.v))))).add ((Box.val 1000000000).mul (h.Z.mul h.v))))).add
    ((((Box.val 94700000).mul (h.v.mul (h.s.mul h.s))).add ((h.d.mul (h.s.mul (((Box.val 65000000).mul
    (h.Ga.mul h.v)).add ((((Box.val (-100000000)).mul h.Ga).mul (h.g.mul h.v)).add (((Box.val
    (-94700000)).mul h.Ga).mul (h.t.mul h.v)))))).add (h.g.mul (h.t.mul h.v)))).add (((h.r.mul (h.s.mul
    (((Box.val 65000000).mul (h.D.mul h.v)).add ((((Box.val (-100000000)).mul h.D).mul (h.g.mul
    h.v)).add (((Box.val (-94700000)).mul h.D).mul (h.t.mul h.v)))))).add (((Box.val 1000000000).mul
    h.Z).mul (h.v.mul (h.t.mul h.t)))).add ((((Box.val (-94700000)).mul h.D).mul (h.r.mul (h.v.mul
    (h.s.mul h.s)))).add (((Box.val (-94700000)).mul h.Ga).mul (h.d.mul (h.v.mul (h.s.mul h.s))))))))
    (by decide +kernel) (by decide +kernel)

theorem b13 (h : u.Ok) : Box (q13 u) (-20000) 10000 :=
  Box.weaken ((Box.val (-2969200)).mul h.r) (by decide +kernel) (by decide +kernel)

theorem b14 (h : u.Ok) : Box (q14 u) (-500000) 10000 :=
  Box.weaken ((Box.val (-83071600)).mul h.r) (by decide +kernel) (by decide +kernel)

theorem b15 (h : u.Ok) : Box (q15 u) (-130570000) (-124500000) :=
  Box.weaken (((Box.val 400000000).add ((Box.val (-100000000)).mul h.m)).add (((Box.val (-12133200)).mul
    h.r).add ((Box.val 72400000).mul h.s))) (by decide +kernel) (by decide +kernel)

theorem b16 (h : u.Ok) : Box (q16 u) (-199660000) (-158740000) :=
  Box.weaken ((((Box.val (-60986000)).mul h.r).add ((Box.val 72400000).mul (h.s.mul h.s))).add ((h.s.mul
    (((Box.val (-100000000)).mul h.m).add ((Box.val 72400000).mul h.t))).add ((Box.val (-100000000)).mul
    (h.m.mul h.t)))) (by decide +kernel) (by decide +kernel)

theorem b17 (h : u.Ok) : Box (q17 u) 77310000 91040000 :=
  Box.weaken ((((h.X.add ((Box.val 144800000).mul h.Y)).add (((Box.val 72400000).mul h.H).add (h.d.mul
    (((((Box.val 65000000).mul h.Ga).mul (h.Z.mul h.v)).add (((Box.val 27600000).mul h.Ga).mul (h.Y.mul
    h.v))).add ((((Box.val (-100000000)).mul h.Ga).mul (h.Z.mul (h.g.mul h.v))).add (((Box.val
    (-94700000)).mul h.Ga).mul (h.Z.mul (h.t.mul h.v)))))))).add (((h.r.mul (((((Box.val 65000000).mul
    h.D).mul (h.Z.mul h.v)).add (((Box.val 27600000).mul h.D).mul (h.Y.mul h.v))).add ((((Box.val
    (-100000000)).mul h.D).mul (h.Z.mul (h.g.mul h.v))).add (((Box.val (-94700000)).mul h.D).mul
    (h.Z.mul (h.t.mul h.v)))))).add (h.s.mul (((Box.val 72400000).mul h.K).add (((Box.val 313800000).mul
    h.X).add ((Box.val 94700000).mul (h.Z.mul h.v)))))).add (((Box.val (-100000000)).mul (h.K.mul
    h.m)).add ((Box.val (-100000000)).mul (h.X.mul h.m))))).add (((((Box.val (-27600000)).mul (h.Y.mul
    h.v)).add ((Box.val (-65000000)).mul (h.Z.mul h.v))).add (((Box.val 72400000).mul (h.K.mul h.t)).add
    ((Box.val 313800000).mul (h.X.mul h.t)))).add (((h.Z.mul (h.g.mul h.v)).add (((Box.val
    1000000000).mul h.t).mul (h.v.mul (h.Z.mul h.Z)))).add ((((Box.val 94700000).mul h.Z).mul (h.t.mul
    h.v)).add ((((Box.val (-94700000)).mul (h.D.mul h.Z)).mul (h.r.mul (h.s.mul h.v))).add (((Box.val
    (-94700000)).mul (h.Ga.mul h.Z)).mul (h.d.mul (h.s.mul h.v)))))))) (by decide +kernel) (by decide +kernel)

theorem b18 (h : u.Ok) : Box (q18 u) (-77030000) (-62510000) :=
  Box.weaken (((((Box.val (-83071600)).mul h.B).add (((Box.val (-60986000)).mul h.K).add ((Box.val
    (-12133200)).mul h.H))).add ((((Box.val (-2969200)).mul h.P).add ((Box.val 1194792400).mul h.Z)).add
    (((h.Beta.mul h.D).mul ((h.Y.mul (h.Y.mul h.Y)).mul (h.v.mul (h.v.mul h.v)))).add (((Box.val
    (-100000000)).mul h.D).mul (h.Z.mul (h.e.mul h.v)))))).add (((((Box.val (-600000000)).mul
    h.Beta).mul (h.D.mul ((h.Y.mul h.Y).mul (h.v.mul h.v)))).add ((((Box.val (-500000000)).mul
    h.Beta).mul (h.D.mul ((h.Z.mul h.Z).mul (h.v.mul h.v)))).add (((Box.val (-200000000)).mul h.D).mul
    (h.Y.mul (h.b.mul h.v))))).add (((((Box.val (-200000000)).mul h.D).mul (h.Y.mul (h.j.mul h.v))).add
    (((Box.val (-100000000)).mul (h.D.mul h.Z)).mul (h.g.mul (h.t.mul h.v)))).add ((((Box.val
    (-500000000)).mul (h.Beta.mul h.D)).mul ((h.Z.mul h.Z).mul ((h.t.mul h.t).mul (h.v.mul h.v)))).add
    (((Box.val (-200000000)).mul (h.Beta.mul h.D)).mul (h.Y.mul (h.Z.mul (h.v.mul h.v)))))))) (by decide +kernel) (by decide +kernel)

theorem b19 (h : u.Ok) : Box (q19 u) (-536290000) (-534120000) :=
  Box.weaken (((((h.Y.mul (h.Y.mul h.Y)).mul (h.v.mul (h.v.mul h.v))).add ((Box.val (-600000000)).mul
    ((h.Y.mul h.Y).mul (h.v.mul h.v)))).add (((Box.val (-500000000)).mul ((h.Z.mul h.Z).mul (h.v.mul
    h.v))).add (((Box.val (-500000000)).mul (h.Z.mul h.Z)).mul ((h.t.mul h.t).mul (h.v.mul h.v))))).add
    (((((Box.val (-200000000)).mul h.Y).mul (h.Z.mul (h.v.mul h.v))).add (((Box.val (-100000000)).mul
    h.Ga).mul (h.Z.mul (h.e.mul h.v)))).add ((((Box.val (-200000000)).mul h.Ga).mul (h.Y.mul (h.b.mul
    h.v))).add ((((Box.val (-200000000)).mul h.Ga).mul (h.Y.mul (h.j.mul h.v))).add (((Box.val
    (-100000000)).mul (h.Ga.mul h.Z)).mul (h.g.mul (h.t.mul h.v))))))) (by decide +kernel) (by decide +kernel)

theorem b22 (h : u.Ok) : Box (q22 u) 323400000 368650000 :=
  Box.weaken (((((Box.val (-12500000)).add (h.a.mul h.v)).add ((h.d.mul ((((Box.val (-100000000)).mul
    h.Ga).mul (h.a.mul h.v)).add (((Box.val (-100000000)).mul h.Ga).mul (h.f.mul (h.v.mul (h.t.mul
    h.t)))))).add (h.r.mul ((((Box.val (-100000000)).mul h.D).mul (h.a.mul h.v)).add (((Box.val
    (-100000000)).mul h.D).mul (h.f.mul (h.v.mul (h.t.mul h.t)))))))).add (((h.s.mul ((((Box.val
    33800000).mul h.v).add ((Box.val 24700000).mul (h.v.mul (h.t.mul h.t)))).add ((((Box.val
    (-1200000000)).mul h.t).mul ((h.Z.mul h.Z).mul (h.v.mul h.v))).add ((((Box.val 200000000).mul
    h.f).mul (h.t.mul h.v)).add (((Box.val 2400000000).mul h.Z).mul (h.t.mul h.v)))))).add ((h.s.mul
    h.s).mul ((h.f.mul h.v).add ((Box.val 49400000).mul (h.t.mul h.v))))).add (((Box.val 24700000).mul
    (h.v.mul (h.s.mul (h.s.mul h.s)))).add (h.d.mul (h.s.mul (((Box.val (-33800000)).mul (h.Ga.mul
    h.v)).add ((((Box.val (-24700000)).mul h.Ga).mul (h.v.mul (h.t.mul h.t))).add (((Box.val
    (-200000000)).mul h.Ga).mul (h.f.mul (h.t.mul h.v)))))))))).add ((((h.d.mul ((h.s.mul h.s).mul
    ((((Box.val (-100000000)).mul h.Ga).mul (h.f.mul h.v)).add (((Box.val (-49400000)).mul h.Ga).mul
    (h.t.mul h.v))))).add (h.f.mul (h.v.mul (h.t.mul h.t)))).add ((h.r.mul (h.s.mul (((Box.val
    (-33800000)).mul (h.D.mul h.v)).add ((((Box.val (-24700000)).mul h.D).mul (h.v.mul (h.t.mul
    h.t))).add (((Box.val (-200000000)).mul h.D).mul (h.f.mul (h.t.mul h.v))))))).add (h.r.mul ((h.s.mul
    h.s).mul ((((Box.val (-100000000)).mul h.D).mul (h.f.mul h.v)).add (((Box.val (-49400000)).mul
    h.D).mul (h.t.mul h.v))))))).add (((((Box.val (-1200000000)).mul (h.Z.mul h.Z)).mul ((h.t.mul
    h.t).mul (h.v.mul h.v))).add (((Box.val 2400000000).mul h.Z).mul (h.v.mul (h.t.mul h.t)))).add
    ((((Box.val (-24700000)).mul h.D).mul (h.r.mul (h.v.mul (h.s.mul (h.s.mul h.s))))).add (((Box.val
    (-24700000)).mul h.Ga).mul (h.d.mul (h.v.mul (h.s.mul (h.s.mul h.s))))))))) (by decide +kernel) (by
    decide +kernel)

theorem b23 (h : u.Ok) : Box (q23 u) (-1964350000) (-1910290000) :=
  Box.weaken (((Box.val (-3300000000)).add ((h.t.mul h.t).add ((Box.val 241400000).mul (h.s.mul (h.s.mul
    h.s))))).add (((h.s.mul (((Box.val (-241400000)).add ((Box.val 200000000).mul h.t)).add (((Box.val
    241400000).mul (h.t.mul h.t)).add (((Box.val (-2400000000)).mul h.Z).mul (h.t.mul h.v))))).add
    ((h.s.mul h.s).mul ((Box.val 100000000).add ((Box.val 482800000).mul h.t)))).add (((Box.val
    2400000000).mul (h.Z.mul h.v)).add (((Box.val (-2400000000)).mul h.Z).mul (h.v.mul (h.t.mul
    h.t)))))) (by decide +kernel) (by decide +kernel)

theorem b24 (h : u.Ok) : Box (q24 u) 448970000 489340000 :=
  Box.weaken ((h.m.add (((Box.val 400000000).mul (h.r.mul h.r)).add ((Box.val 800000000).mul h.r))).add
    ((((Box.val 72400000).mul (h.s.mul (h.s.mul h.s))).add (h.s.mul ((Box.val (-72400000)).add
    (((Box.val 72400000).mul (h.t.mul h.t)).add ((Box.val (-200000000)).mul (h.m.mul h.t)))))).add
    (((h.s.mul h.s).mul (((Box.val (-100000000)).mul h.m).add ((Box.val 144800000).mul h.t))).add
    ((Box.val (-100000000)).mul (h.m.mul (h.t.mul h.t)))))) (by decide +kernel) (by decide +kernel)

theorem b27 (h : u.Ok) : Box (q27 u) 17100000 37240000 :=
  Box.weaken (((((Box.val (-316400000)).add (((Box.val (-241400000)).mul h.P).add ((Box.val
    (-72400000)).mul h.B))).add ((h.d.mul (((((Box.val 600000000).mul h.t).mul ((h.Z.mul (h.Z.mul
    h.Z)).mul (h.v.mul (h.v.mul h.v)))).add ((((Box.val (-67600000)).mul h.Ga).mul (h.Z.mul h.v)).add
    (((Box.val 65000000).mul h.Ga).mul (h.Y.mul h.v)))).add (((((Box.val (-100000000)).mul h.Ga).mul
    (h.Y.mul (h.g.mul h.v))).add (((Box.val (-94700000)).mul h.Ga).mul (h.Y.mul (h.t.mul h.v)))).add
    ((((Box.val (-49400000)).mul h.Ga).mul (h.Z.mul (h.v.mul (h.t.mul h.t)))).add (((Box.val
    (-400000000)).mul (h.Ga.mul h.Z)).mul (h.f.mul (h.t.mul h.v))))))).add ((h.r.mul (((((Box.val
    (-67600000)).mul h.D).mul (h.Z.mul h.v)).add ((((Box.val 65000000).mul h.D).mul (h.Y.mul h.v)).add
    (((Box.val (-100000000)).mul h.D).mul (h.Y.mul (h.g.mul h.v))))).add (((((Box.val (-94700000)).mul
    h.D).mul (h.Y.mul (h.t.mul h.v))).add (((Box.val (-49400000)).mul h.D).mul (h.Z.mul (h.v.mul
    (h.t.mul h.t))))).add ((((Box.val (-400000000)).mul (h.D.mul h.Z)).mul (h.f.mul (h.t.mul h.v))).add
    (((Box.val 600000000).mul (h.Beta.mul h.D)).mul (h.t.mul ((h.Z.mul (h.Z.mul h.Z)).mul (h.v.mul
    (h.v.mul h.v))))))))).add (h.s.mul ((h.P.add (((Box.val (-100000000)).mul (h.B.mul h.m)).add
    ((Box.val 144800000).mul (h.B.mul h.t)))).add ((((Box.val 94700000).mul (h.Y.mul h.v)).add ((Box.val
    482800000).mul (h.P.mul h.t))).add ((((Box.val 200000000).mul h.Z).mul (h.f.mul h.v)).add (((Box.val
    98800000).mul h.Z).mul (h.t.mul h.v))))))))).add ((((h.s.mul h.s).mul (((Box.val 72400000).mul
    h.B).add (((Box.val 241400000).mul h.P).add ((Box.val 49400000).mul (h.Z.mul h.v))))).add (((Box.val
    200000000).mul (h.P.mul h.t)).add ((Box.val (-65000000)).mul (h.Y.mul h.v)))).add ((((Box.val
    67600000).mul (h.Z.mul h.v)).add ((Box.val 72400000).mul (h.B.mul (h.t.mul h.t)))).add (((Box.val
    241400000).mul (h.P.mul (h.t.mul h.t))).add (h.Y.mul (h.g.mul h.v)))))).add ((((h.d.mul (h.s.mul
    ((((Box.val (-94700000)).mul h.Ga).mul (h.Y.mul h.v)).add ((((Box.val (-200000000)).mul h.Ga).mul
    (h.Z.mul (h.f.mul h.v))).add (((Box.val (-98800000)).mul h.Ga).mul (h.Z.mul (h.t.mul h.v))))))).add
    ((h.r.mul (h.s.mul ((((Box.val (-94700000)).mul h.D).mul (h.Y.mul h.v)).add ((((Box.val
    (-200000000)).mul h.D).mul (h.Z.mul (h.f.mul h.v))).add (((Box.val (-98800000)).mul h.D).mul
    (h.Z.mul (h.t.mul h.v))))))).add (((Box.val (-1800000000)).mul h.t).mul ((h.Z.mul (h.Z.mul h.Z)).mul
    (h.v.mul h.v))))).add ((((Box.val (-600000000)).mul h.Z).mul (h.t.mul h.v)).add ((((Box.val
    (-200000000)).mul h.B).mul (h.m.mul h.t)).add (((Box.val 4800000000).mul h.t).mul (h.v.mul (h.Z.mul
    h.Z)))))).add (((((Box.val 49400000).mul h.Z).mul (h.v.mul (h.t.mul h.t))).add ((((Box.val
    94700000).mul h.Y).mul (h.t.mul h.v)).add (((Box.val (-2400000000)).mul h.P).mul (h.Z.mul (h.t.mul
    h.v))))).add (((((Box.val 400000000).mul h.Z).mul (h.f.mul (h.t.mul h.v))).add (((Box.val
    1000000000).mul h.Y).mul (h.Z.mul (h.t.mul h.v)))).add ((((Box.val (-49400000)).mul (h.D.mul
    h.Z)).mul (h.r.mul (h.v.mul (h.s.mul h.s)))).add (((Box.val (-49400000)).mul (h.Ga.mul h.Z)).mul
    (h.d.mul (h.v.mul (h.s.mul h.s))))))))) (by decide +kernel) (by decide +kernel)

theorem b28 (h : u.Ok) : Box (q28 u) 502960000 512800000 :=
  Box.weaken ((((Box.val 235002800).add ((Box.val 800000000).mul h.B)).add (((Box.val 1194792400).mul
    h.Y).add (((Box.val 400000000).mul (h.B.mul h.r)).add ((h.Beta.mul h.D).mul ((h.Y.mul h.Y).mul
    (h.v.mul h.v)))))).add (((((Box.val (-100000000)).mul h.D).mul (h.Y.mul (h.e.mul h.v))).add
    ((((Box.val (-200000000)).mul h.D).mul (h.Z.mul (h.a.mul h.v))).add (((Box.val (-100000000)).mul
    (h.D.mul h.Y)).mul (h.g.mul (h.t.mul h.v))))).add ((((Box.val (-1200000000)).mul (h.Beta.mul
    h.D)).mul ((h.Z.mul h.Z).mul ((h.t.mul h.t).mul (h.v.mul h.v)))).add ((((Box.val (-200000000)).mul
    (h.D.mul h.Z)).mul (h.f.mul (h.v.mul (h.t.mul h.t)))).add (((Box.val 1200000000).mul (h.Beta.mul
    h.D)).mul ((h.Z.mul (h.Z.mul h.Z)).mul ((h.t.mul h.t).mul (h.v.mul (h.v.mul h.v))))))))) (by decide +kernel) (by decide +kernel)

theorem b29 (h : u.Ok) : Box (q29 u) (-328290000) (-324250000) :=
  Box.weaken ((((h.Y.mul h.Y).mul (h.v.mul h.v)).add ((((Box.val (-1200000000)).mul (h.Z.mul h.Z)).mul
    ((h.t.mul h.t).mul (h.v.mul h.v))).add (((Box.val 1200000000).mul (h.Z.mul (h.Z.mul h.Z))).mul
    ((h.t.mul h.t).mul (h.v.mul (h.v.mul h.v)))))).add (((((Box.val (-100000000)).mul h.Ga).mul (h.Y.mul
    (h.e.mul h.v))).add (((Box.val (-200000000)).mul h.Ga).mul (h.Z.mul (h.a.mul h.v)))).add ((((Box.val
    (-100000000)).mul (h.Ga.mul h.Y)).mul (h.g.mul (h.t.mul h.v))).add (((Box.val (-200000000)).mul
    (h.Ga.mul h.Z)).mul (h.f.mul (h.v.mul (h.t.mul h.t))))))) (by decide +kernel) (by decide +kernel)

theorem b33 (_h : u.Ok) : Box (q33 u) 4787490000 4787510000 :=
  Box.weaken (Box.val 4787500000) (by decide +kernel) (by decide +kernel)

theorem b34 (h : u.Ok) : Box (q34 u) (-2004820000) (-1999990000) :=
  Box.weaken ((Box.val (-2000000000)).add (((Box.val (-800000000)).mul h.r).add ((Box.val
    (-400000000)).mul (h.r.mul h.r)))) (by decide +kernel) (by decide +kernel)

theorem b37 (h : u.Ok) : Box (q37 u) (-373830000) (-360490000) :=
  Box.weaken (((Box.val 36400000).add (((Box.val (-241400000)).mul h.Z).add (h.s.mul (h.Z.add ((Box.val
    482800000).mul (h.Z.mul h.t)))))).add ((((Box.val 200000000).mul (h.Z.mul h.t)).add ((Box.val
    241400000).mul (h.Z.mul (h.s.mul h.s)))).add (((Box.val 241400000).mul (h.Z.mul (h.t.mul h.t))).add
    (((Box.val (-2400000000)).mul h.t).mul (h.v.mul (h.Z.mul h.Z)))))) (by decide +kernel) (by decide +kernel)

theorem b38 (h : u.Ok) : Box (q38 u) (-733880000) (-717990000) :=
  Box.weaken (((Box.val 140727600).add (((Box.val (-800000000)).mul h.B).add ((Box.val (-2969200)).mul
    h.Y))).add (((Box.val (-400000000)).mul (h.B.mul h.r)).add ((((Box.val (-1200000000)).mul
    h.Beta).mul (h.D.mul ((h.Z.mul h.Z).mul (h.v.mul h.v)))).add (((Box.val 1200000000).mul (h.Beta.mul
    h.D)).mul ((h.Z.mul h.Z).mul ((h.t.mul h.t).mul (h.v.mul h.v))))))) (by decide +kernel) (by decide +kernel)

theorem b39 (h : u.Ok) : Box (q39 u) (-429870000) (-429830000) :=
  Box.weaken (((Box.val (-1200000000)).mul ((h.Z.mul h.Z).mul (h.v.mul h.v))).add (((Box.val
    1200000000).mul (h.Z.mul h.Z)).mul ((h.t.mul h.t).mul (h.v.mul h.v)))) (by decide +kernel) (by
    decide +kernel)

theorem b44 (_h : u.Ok) : Box (q44 u) 387490000 387510000 :=
  Box.weaken (Box.val 387500000) (by decide +kernel) (by decide +kernel)

theorem b47 (h : u.Ok) : Box (q47 u) 38890000 62400000 :=
  Box.weaken (((Box.val 307200000).add (((Box.val (-72400000)).mul h.Z).add (h.s.mul (((Box.val
    (-100000000)).mul (h.Z.mul h.m)).add ((Box.val 144800000).mul (h.Z.mul h.t)))))).add (((Box.val
    72400000).mul (h.Z.mul (h.s.mul h.s))).add (((Box.val 72400000).mul (h.Z.mul (h.t.mul h.t))).add
    (((Box.val (-200000000)).mul h.Z).mul (h.m.mul h.t))))) (by decide +kernel) (by decide +kernel)

theorem b48 (h : u.Ok) : Box (q48 u) (-162510000) (-161650000) :=
  Box.weaken (((Box.val (-404976400)).add ((Box.val (-800000000)).mul h.P)).add (((Box.val
    800000000).mul h.Z).add (((Box.val (-83071600)).mul h.Y).add (h.r.mul (((Box.val (-400000000)).mul
    h.P).add ((Box.val 400000000).mul h.Z)))))) (by decide +kernel) (by decide +kernel)

theorem b55 (h : u.Ok) : Box (q55 u) 87490000 88710000 :=
  Box.weaken ((Box.val 87500000).add ((h.r.mul h.r).add ((Box.val 200000000).mul h.r))) (by decide +kernel) (by decide +kernel)

theorem b57 (h : u.Ok) : Box (q57 u) (-39370000) (-32600000) :=
  Box.weaken (((Box.val (-130000000)).add h.X).add (((Box.val 72400000).mul h.Y).add (((Box.val
    241400000).mul (h.X.mul h.s)).add ((Box.val 241400000).mul (h.X.mul h.t))))) (by decide +kernel) (by
    decide +kernel)

theorem b58 (h : u.Ok) : Box (q58 u) (-66360000) (-66180000) :=
  Box.weaken (((Box.val (-7692000)).add ((Box.val 400000000).mul h.H)).add (((Box.val (-12133200)).mul
    h.Y).add ((Box.val 200000000).mul (h.H.mul h.r)))) (by decide +kernel) (by decide +kernel)

theorem b66 (_h : u.Ok) : Box (q66 u) 387490000 387510000 :=
  Box.weaken (Box.val 387500000) (by decide +kernel) (by decide +kernel)

theorem b67 (h : u.Ok) : Box (q67 u) 61500000 64040000 :=
  Box.weaken (((Box.val 189400000).add ((Box.val 241400000).mul h.X)).add (((Box.val (-100000000)).mul
    (h.Y.mul h.m)).add (((Box.val 72400000).mul (h.Y.mul h.s)).add ((Box.val 72400000).mul (h.Y.mul
    h.t))))) (by decide +kernel) (by decide +kernel)

theorem b68 (h : u.Ok) : Box (q68 u) (-16380000) (-16360000) :=
  Box.weaken ((Box.val 9223600).add ((Box.val (-60986000)).mul h.Y)) (by decide +kernel) (by decide +kernel)

theorem b77 (h : u.Ok) : Box (q77 u) 45120000 51260000 :=
  Box.weaken (((((Box.val (-40000000)).add (h.P.mul h.Z)).add ((h.d.mul ((((Box.val (-100000000)).mul
    h.Ga).mul (h.f.mul (h.v.mul (h.Z.mul h.Z)))).add ((((Box.val (-94700000)).mul h.Ga).mul (h.Y.mul
    (h.Z.mul h.v))).add (((Box.val (-49400000)).mul h.Ga).mul (h.t.mul (h.v.mul (h.Z.mul h.Z))))))).add
    (h.r.mul ((((Box.val (-100000000)).mul h.D).mul (h.f.mul (h.v.mul (h.Z.mul h.Z)))).add ((((Box.val
    (-94700000)).mul h.D).mul (h.Y.mul (h.Z.mul h.v))).add (((Box.val (-49400000)).mul h.D).mul (h.t.mul
    (h.v.mul (h.Z.mul h.Z))))))))).add (((h.s.mul (((Box.val 72400000).mul (h.B.mul h.Z)).add (((Box.val
    24700000).mul (h.v.mul (h.Z.mul h.Z))).add ((Box.val 241400000).mul (h.P.mul h.Z))))).add ((Box.val
    72400000).mul (h.K.mul h.Y))).add (((Box.val 241400000).mul (h.H.mul h.X)).add ((Box.val
    313800000).mul (h.X.mul h.Y))))).add ((((h.f.mul (h.v.mul (h.Z.mul h.Z))).add (((Box.val
    (-100000000)).mul h.B).mul (h.Z.mul h.m))).add ((((Box.val 144800000).mul h.B).mul (h.Z.mul
    h.t)).add (((Box.val 49400000).mul h.t).mul (h.v.mul (h.Z.mul h.Z))))).add (((((Box.val
    94700000).mul h.Y).mul (h.Z.mul h.v)).add (((Box.val 482800000).mul h.P).mul (h.Z.mul h.t))).add
    ((((Box.val (-24700000)).mul (h.D.mul h.r)).mul (h.s.mul (h.v.mul (h.Z.mul h.Z)))).add (((Box.val
    (-24700000)).mul (h.Ga.mul h.d)).mul (h.s.mul (h.v.mul (h.Z.mul h.Z)))))))) (by decide +kernel) (by
    decide +kernel)

theorem b78 (h : u.Ok) : Box (q78 u) (-46500000) (-43770000) :=
  Box.weaken ((((((Box.val (-33800000)).mul h.D).mul (h.v.mul (h.Z.mul h.Z))).add (((Box.val
    13800000).mul h.D).mul (h.v.mul (h.Y.mul h.Y)))).add ((((Box.val (-24700000)).mul h.D).mul (h.v.mul
    ((h.Z.mul h.Z).mul (h.t.mul h.t)))).add (((Box.val 65000000).mul h.D).mul (h.Y.mul (h.Z.mul
    h.v))))).add (((((Box.val (-100000000)).mul (h.D.mul h.Y)).mul (h.Z.mul (h.g.mul h.v))).add
    (((Box.val (-200000000)).mul (h.D.mul h.f)).mul (h.t.mul (h.v.mul (h.Z.mul h.Z))))).add ((((Box.val
    600000000).mul (h.Beta.mul h.D)).mul (h.t.mul (((h.Z.mul h.Z).mul (h.Z.mul h.Z)).mul (h.v.mul
    (h.v.mul h.v))))).add (((Box.val (-94700000)).mul (h.D.mul h.Y)).mul (h.Z.mul (h.t.mul h.v)))))) (by
    decide +kernel) (by decide +kernel)

theorem b79 (h : u.Ok) : Box (q79 u) (-31820000) (-30580000) :=
  Box.weaken ((((((Box.val 600000000).mul h.t).mul (((h.Z.mul h.Z).mul (h.Z.mul h.Z)).mul (h.v.mul
    (h.v.mul h.v)))).add (((Box.val (-33800000)).mul h.Ga).mul (h.v.mul (h.Z.mul h.Z)))).add ((((Box.val
    13800000).mul h.Ga).mul (h.v.mul (h.Y.mul h.Y))).add (((Box.val (-24700000)).mul h.Ga).mul (h.v.mul
    ((h.Z.mul h.Z).mul (h.t.mul h.t)))))).add (((((Box.val 65000000).mul h.Ga).mul (h.Y.mul (h.Z.mul
    h.v))).add (((Box.val (-100000000)).mul (h.Ga.mul h.Y)).mul (h.Z.mul (h.g.mul h.v)))).add
    ((((Box.val (-200000000)).mul (h.Ga.mul h.f)).mul (h.t.mul (h.v.mul (h.Z.mul h.Z)))).add (((Box.val
    (-94700000)).mul (h.Ga.mul h.Y)).mul (h.Z.mul (h.t.mul h.v)))))) (by decide +kernel) (by decide +kernel)

theorem b88 (h : u.Ok) : Box (q88 u) 1229840000 1230400000 :=
  Box.weaken (((Box.val 1200000000).add ((h.H.mul h.H).add ((Box.val (-400000000)).mul (h.B.mul
    h.P)))).add (((Box.val 400000000).mul (h.B.mul h.Z)).add ((((Box.val (-25000000)).mul (h.Beta.mul
    h.Beta)).mul ((h.D.mul h.D).mul (((h.Y.mul h.Y).mul (h.Y.mul h.Y)).mul ((h.v.mul h.v).mul (h.v.mul
    h.v))))).add (((Box.val (-300000000)).mul ((h.Beta.mul h.Beta).mul (h.D.mul h.D))).mul (((h.Z.mul
    h.Z).mul (h.Z.mul h.Z)).mul ((h.t.mul h.t).mul ((h.v.mul h.v).mul (h.v.mul h.v)))))))) (by decide +kernel) (by decide +kernel)

theorem b89 (h : u.Ok) : Box (q89 u) (-19270000) (-18890000) :=
  Box.weaken ((((Box.val (-50000000)).mul h.Beta).mul (h.D.mul (((h.Y.mul h.Y).mul (h.Y.mul h.Y)).mul
    ((h.v.mul h.v).mul (h.v.mul h.v))))).add (((Box.val (-600000000)).mul (h.Beta.mul h.D)).mul
    (((h.Z.mul h.Z).mul (h.Z.mul h.Z)).mul ((h.t.mul h.t).mul ((h.v.mul h.v).mul (h.v.mul h.v)))))) (by
    decide +kernel) (by decide +kernel)

theorem b99 (h : u.Ok) : Box (q99 u) 99993400000 99993410000 :=
  Box.weaken ((Box.val 100000000000).add (((Box.val (-25000000)).mul (((h.Y.mul h.Y).mul (h.Y.mul
    h.Y)).mul ((h.v.mul h.v).mul (h.v.mul h.v)))).add (((Box.val (-300000000)).mul ((h.Z.mul h.Z).mul
    (h.Z.mul h.Z))).mul ((h.t.mul h.t).mul ((h.v.mul h.v).mul (h.v.mul h.v)))))) (by decide +kernel) (by
    decide +kernel)

theorem b810 (h : u.Ok) : Box (q810 u) 7330000 14580000 :=
  Box.weaken (((((Box.val (-1000000)).add ((Box.val 200000000).mul (h.H.mul h.H))).add (((Box.val
    (-404976400)).mul h.B).add ((Box.val (-7692000)).mul h.H))).add ((((Box.val 9223600).mul h.K).add
    ((Box.val 140727600).mul h.P)).add (((Box.val 235002800).mul h.Z).add (h.D.mul (((((Box.val
    (-100000000)).mul h.a).mul (h.v.mul (h.Z.mul h.Z))).add ((((Box.val (-100000000)).mul h.b).mul
    (h.v.mul (h.Y.mul h.Y))).add (((Box.val (-100000000)).mul h.j).mul (h.v.mul (h.Y.mul h.Y))))).add
    ((((Box.val (-100000000)).mul h.Y).mul (h.Z.mul (h.e.mul h.v))).add ((((Box.val (-100000000)).mul
    h.f).mul (h.v.mul ((h.Z.mul h.Z).mul (h.t.mul h.t)))).add (((Box.val (-100000000)).mul (h.Y.mul
    h.Z)).mul (h.g.mul (h.t.mul h.v)))))))))).add (((((Box.val (-800000000)).mul (h.B.mul h.P)).add
    ((Box.val 800000000).mul (h.B.mul h.Z))).add (((Box.val (-83071600)).mul (h.B.mul h.Y)).add
    ((Box.val (-60986000)).mul (h.K.mul h.Y)))).add ((((Box.val (-12133200)).mul (h.H.mul h.Y)).add
    ((Box.val (-2969200)).mul (h.P.mul h.Y))).add (((Box.val 1194792400).mul (h.Y.mul h.Z)).add
    (h.Beta.mul (h.D.mul (((((Box.val 50000000).mul (((h.Y.mul h.Y).mul (h.Y.mul h.Y)).mul (h.v.mul
    (h.v.mul h.v)))).add (((Box.val (-600000000)).mul ((h.Y.mul (h.Y.mul h.Y)).mul (h.v.mul h.v))).add
    ((Box.val 300000000).mul ((h.Z.mul h.Z).mul (h.v.mul h.v))))).add (((Box.val (-70000000)).mul
    ((h.Y.mul h.Y).mul (h.v.mul h.v))).add ((((Box.val (-100000000)).mul h.Z).mul ((h.Y.mul h.Y).mul
    (h.v.mul h.v))).add (((Box.val (-1200000000)).mul h.P).mul ((h.Z.mul h.Z).mul (h.v.mul h.v)))))).add
    (((((Box.val (-1200000000)).mul (h.Z.mul (h.Z.mul h.Z))).mul ((h.t.mul h.t).mul (h.v.mul h.v))).add
    ((((Box.val (-500000000)).mul h.Y).mul ((h.Z.mul h.Z).mul (h.v.mul h.v))).add (((Box.val
    300000000).mul (h.Z.mul h.Z)).mul ((h.t.mul h.t).mul (h.v.mul h.v))))).add ((((Box.val
    600000000).mul ((h.Z.mul h.Z).mul (h.Z.mul h.Z))).mul ((h.t.mul h.t).mul (h.v.mul (h.v.mul
    h.v)))).add ((((Box.val (-500000000)).mul h.Y).mul ((h.Z.mul h.Z).mul ((h.t.mul h.t).mul (h.v.mul
    h.v)))).add (((Box.val 1200000000).mul h.P).mul ((h.Z.mul h.Z).mul ((h.t.mul h.t).mul (h.v.mul
    h.v)))))))))))))) (by decide +kernel) (by decide +kernel)

theorem b910 (h : u.Ok) : Box (q910 u) 38830000 40550000 :=
  Box.weaken (((((Box.val 336000000).add ((Box.val 50000000).mul (((h.Y.mul h.Y).mul (h.Y.mul h.Y)).mul
    (h.v.mul (h.v.mul h.v))))).add (((Box.val (-600000000)).mul ((h.Y.mul (h.Y.mul h.Y)).mul (h.v.mul
    h.v))).add ((Box.val 300000000).mul ((h.Z.mul h.Z).mul (h.v.mul h.v))))).add ((((Box.val
    (-70000000)).mul ((h.Y.mul h.Y).mul (h.v.mul h.v))).add (((Box.val (-100000000)).mul h.Z).mul
    ((h.Y.mul h.Y).mul (h.v.mul h.v)))).add ((((Box.val (-1200000000)).mul h.P).mul ((h.Z.mul h.Z).mul
    (h.v.mul h.v))).add ((((Box.val (-1200000000)).mul (h.Z.mul (h.Z.mul h.Z))).mul ((h.t.mul h.t).mul
    (h.v.mul h.v))).add (((Box.val (-500000000)).mul h.Y).mul ((h.Z.mul h.Z).mul (h.v.mul h.v))))))).add
    ((((((Box.val 300000000).mul (h.Z.mul h.Z)).mul ((h.t.mul h.t).mul (h.v.mul h.v))).add (((Box.val
    600000000).mul ((h.Z.mul h.Z).mul (h.Z.mul h.Z))).mul ((h.t.mul h.t).mul (h.v.mul (h.v.mul
    h.v))))).add ((((Box.val (-100000000)).mul h.Ga).mul (h.a.mul (h.v.mul (h.Z.mul h.Z)))).add
    ((((Box.val (-100000000)).mul h.Ga).mul (h.b.mul (h.v.mul (h.Y.mul h.Y)))).add (((Box.val
    (-100000000)).mul h.Ga).mul (h.j.mul (h.v.mul (h.Y.mul h.Y))))))).add (((((Box.val (-500000000)).mul
    h.Y).mul ((h.Z.mul h.Z).mul ((h.t.mul h.t).mul (h.v.mul h.v)))).add (((Box.val 1200000000).mul
    h.P).mul ((h.Z.mul h.Z).mul ((h.t.mul h.t).mul (h.v.mul h.v))))).add ((((Box.val (-100000000)).mul
    (h.Ga.mul h.Y)).mul (h.Z.mul (h.e.mul h.v))).add ((((Box.val (-100000000)).mul (h.Ga.mul h.f)).mul
    (h.v.mul ((h.Z.mul h.Z).mul (h.t.mul h.t)))).add (((Box.val (-100000000)).mul (h.Ga.mul h.Y)).mul
    ((h.Z.mul h.g).mul (h.t.mul h.v)))))))) (by decide +kernel) (by decide +kernel)

end Params

end
end Mhd.RankOneKypMomentRigidity.Continuation.Central
