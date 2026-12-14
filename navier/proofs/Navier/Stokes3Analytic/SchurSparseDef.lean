/-! The executable part of the sparse Schur replay, without Mathlib.

Everything `verifySparse` of `SchurSparse.lean` evaluates is defined here over `Init` alone: the
sector type, the triples, the pinned `pi`, the record `SchurData` with its witness packing, the
record `SparseData` and the sparse checker `sectorOk`. The definitions are those of the kernel
replay, moved; `SchurSparse.lean` proves them sound. The Mathlib operations they used become
named functions definitionally equal to them (`mulT`, `negT`, `addP`, `nsqT`), and the transverse
axis `bT` of `SchurReplay` becomes `bTz` on triples, equal by `bTz_eq`.

The native checker. Compiled code does not share values: `sectorOk` recomputes the columns, the
digit base and the packed witness for every entry. `sectorOkFast` and `gatesOkFast` compute every
per-sector value once (`let`, or an argument): the merged candidates and groups of every pair, the
columns with their packs, the base, the pair records, the witness packs and each row's
accumulator. The integer arithmetic is the same; `sectorOk_eq_fast` and `gatesOk_eq_fast` of
`SchurSparse.lean` are the equalities. The executable `schurcheck` runs them. -/

namespace Navier.Stokes3Analytic.EnergyBasis

/-- The two parity sectors: real parts `x` (cosine) and imaginary parts `y` (sine). -/
inductive Sector
  | cosine
  | sine
  deriving DecidableEq, Repr

end Navier.Stokes3Analytic.EnergyBasis

namespace Navier.Stokes3Analytic.SchurReplay

open EnergyBasis

/-! ### Triples -/

/-- Integer triples, the emitted modes. -/
abbrev Z3 := Int × Int × Int

/-- Rational triples, the emitted amplitudes. -/
abbrev Q3 := Rat × Rat × Rat

/-- Integer dot product of triples. -/
def dot3 (a b : Z3) : Int := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- `a . q` for an integer `a` and a rational `q`. -/
def qdot (a : Z3) (q : Q3) : Rat := a.1 * q.1 + a.2.1 * q.2.1 + a.2.2 * q.2.2

/-- `|q|^2`. -/
def qsq (q : Q3) : Rat := q.1 * q.1 + q.2.1 * q.2.1 + q.2.2 * q.2.2

/-- The integers `-B, ..., B`. -/
def ints (B : Nat) : List Int := List.map (fun i : Nat => (i : Int) - (B : Int)) (List.range (2 * B + 1))

/-- `7 ∣ adj K t`, the membership test of `support.rs` on the fixture lattice. -/
def Module (t : Z3) : Prop :=
  (7 : Int) ∣ -t.1 + 5 * t.2.1 + 3 * t.2.2 ∧ (7 : Int) ∣ 2 * t.1 - 3 * t.2.1 + t.2.2 ∧
    (7 : Int) ∣ 3 * t.1 - t.2.1 - 2 * t.2.2

instance (t : Z3) : Decidable (Module t) := by unfold Module; infer_instance

/-! ### The pinned `pi` -/

/-- Mathlib's `Real.pi_gt_d20`. -/
def piLo : Rat := 314159265358979323846 / 10 ^ 20

/-- Mathlib's `Real.pi_lt_d20`. -/
def piHi : Rat := 314159265358979323847 / 10 ^ 20

/-! ### The data -/

/-- The emitted certificate data: wave scale, scalars, sine rows `(l, v)` with upper roots of
`|n(l)|^2` and `|v|^2`, low representatives, signed high columns and the witness rows
`(E, c)` of both sectors, `C_ik = c_k 2^E`. -/
structure SchurData where
  D : Nat
  c : Z3
  ν : Rat
  α : Rat
  Hs : Rat
  d : Rat
  N : Rat
  Fhi : Int
  Flo : Int
  box : Nat × Nat × Nat
  rows : List (Z3 × Q3)
  roots : List (Rat × Rat)
  reps : List Z3
  columns : List Z3
  cosine : List (Int × List Int)
  sine : List (Int × List Int)

/-! ### Witness packing -/

/-- Entry `(j, t)` of witness rows, zero outside. -/
def ent (W : List (Int × List Int)) (j t : Nat) : Int := (W.getD j (0, [])).2.getD t 0

/-- One Horner step on every packed column: `acc_t ↦ (c_t + o) + X acc_t`. -/
def stepPack (o X : Nat) : List Int → List Nat → List Nat
  | _, [] => []
  | [], a :: acc => (o + X * a) :: stepPack o X [] acc
  | c :: row, a :: acc => ((c + o).toNat + X * a) :: stepPack o X row acc

/-- The packed columns `sum_j (c_jt + o) X^j`, `t < n`. -/
def packs (o X n : Nat) (W : List (Int × List Int)) : List Nat :=
  W.foldr (fun r acc => stepPack o X r.2 acc) (List.replicate n 0)

/-- `(sum_t c_t^+ P_t, sum_t c_t^- P_t)` for a row `c` and packed columns `P`. -/
def accum : List Int → List Nat → Nat × Nat
  | c :: row, P :: ps =>
    if 0 ≤ c then ((accum row ps).1 + c.toNat * P, (accum row ps).2)
    else ((accum row ps).1, (accum row ps).2 + (-c).toNat * P)
  | _, _ => (0, 0)

/-- `sum_t c_st c_s't` from the packed columns: digit `s'` of the two halves of row `s`, less the
offset; `pk` is `packs o X n W`, passed once per sector. -/
def cdotPk (W : List (Int × List Int)) (o X : Nat) (pk : List Nat) (s s' : Nat) : Int :=
  (((accum (W.getD s (0, [])).2 pk).1 / X ^ s' % X : Nat) : Int) -
    (((accum (W.getD s (0, [])).2 pk).2 / X ^ s' % X : Nat) : Int) -
    (o : Int) * (W.getD s (0, [])).2.sum

namespace SchurData

variable (S : SchurData)

/-- The witness of a sector. -/
def wit : Sector → List (Int × List Int)
  | .cosine => S.cosine
  | .sine => S.sine

/-- Real coordinates of one sector. -/
def dim : Nat := 2 * S.reps.length

/-- The packing offset `o = max |c|`. -/
def offset (σ : Sector) : Nat := ((S.wit σ).map fun r => (r.2.map Int.natAbs).foldr max 0).foldr max 0

/-- The packing base `X = 2^B`. -/
def base (σ : Sector) : Nat := 2 ^ (Nat.log2 (2 * S.dim * S.offset σ * S.offset σ) + 1)

/-- Shape and packing bounds of a sector's witness. -/
def packOk (σ : Sector) : Bool :=
  decide ((S.wit σ).length = S.dim) &&
    (S.wit σ).all (fun r => decide (r.2.length ≤ S.dim ∧ ∀ c ∈ r.2, c.natAbs ≤ S.offset σ)) &&
    decide (2 * S.dim * S.offset σ * S.offset σ < S.base σ)

end SchurData

end Navier.Stokes3Analytic.SchurReplay

namespace Navier.Stokes3Analytic.SchurSparse

open EnergyBasis SchurReplay SchurReplay.SchurData

/-! ### Mathlib's triple operations, by name -/

/-- `a b` componentwise, Mathlib's `a * b` on triples. -/
def mulT (a b : Z3) : Z3 := (a.1 * b.1, a.2.1 * b.2.1, a.2.2 * b.2.2)

/-- `-a`, Mathlib's `-a` on triples. -/
def negT (a : Z3) : Z3 := (-a.1, -a.2.1, -a.2.2)

/-- `a + b`, Mathlib's `a + b` on triples. -/
def addT (a b : Z3) : Z3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- `a + b` on pairs of triples. -/
def addP (a b : Z3 × Z3) : Z3 × Z3 := (addT a.1 b.1, addT a.2 b.2)

/-- `|n(t)|^2 = |c t|^2`, `SchurData.nsq`. -/
def nsqT (c t : Z3) : Int := dot3 (mulT c t) (mulT c t)

/-- `n × b` on triples. -/
def cross3 (a b : Z3) : Z3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

/-- The first transverse axis `n_j e_(j+1) - n_(j+1) e_j`, `j` the first index of largest
`|n_j|`. -/
def firstT (n : Z3) : Z3 :=
  if n.1.natAbs < n.2.1.natAbs then
    (if n.2.1.natAbs < n.2.2.natAbs then (n.2.2, 0, -n.1) else (0, -n.2.2, n.2.1))
  else (if n.1.natAbs < n.2.2.natAbs then (n.2.2, 0, -n.1) else (-n.2.1, n.1, 0))

/-- The transverse axis `a` of the pair `r` with wave scale `c`: `b1`, `b2 = n × b1`. -/
def bTz (c r : Z3) (a : Fin 2) : Z3 :=
  let n := mulT c r
  if a = 0 then firstT n else cross3 n (firstT n)

/-! ### Integer comparisons by constructors -/

/-- `a < b` on integers, by constructors. -/
def ltZ : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.blt a b
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc a, .negSucc b => Nat.blt b a

/-- `a = b` on integers, by constructors. -/
def eqZ : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

/-- `a + b` on the natural primitives. -/
def zadd : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (Nat.add a b)
  | .ofNat a, .negSucc b =>
    if Nat.blt a (Nat.succ b) then .negSucc (Nat.sub b a) else .ofNat (Nat.sub a (Nat.succ b))
  | .negSucc a, .ofNat b =>
    if Nat.blt b (Nat.succ a) then .negSucc (Nat.sub a b) else .ofNat (Nat.sub b (Nat.succ a))
  | .negSucc a, .negSucc b => .negSucc (Nat.succ (Nat.add a b))

/-- `-a` on the natural primitives. -/
def zneg : Int → Int
  | .ofNat 0 => .ofNat 0
  | .ofNat (Nat.succ n) => .negSucc n
  | .negSucc n => .ofNat (Nat.succ n)

/-- `a - b`. -/
def zsub (a b : Int) : Int := zadd a (zneg b)

/-- `a b` on the natural primitives. -/
def zmul : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (Nat.mul a b)
  | .ofNat a, .negSucc b => zneg (.ofNat (Nat.mul a (Nat.succ b)))
  | .negSucc a, .ofNat b => zneg (.ofNat (Nat.mul (Nat.succ a) b))
  | .negSucc a, .negSucc b => .ofNat (Nat.mul (Nat.succ a) (Nat.succ b))

/-- `a / b` (floor for `b > 0`) on the natural primitives. -/
def zdiv : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (Nat.div a b)
  | .negSucc _, .ofNat 0 => 0
  | .negSucc a, .ofNat (Nat.succ b) => .negSucc (Nat.div a (Nat.succ b))
  | a, b => a / b

/-- `a + b` on triples. -/
def add3z (a b : Z3) : Z3 := (zadd a.1 b.1, zadd a.2.1 b.2.1, zadd a.2.2 b.2.2)

/-- `a - b` on triples. -/
def sub3z (a b : Z3) : Z3 := (zsub a.1 b.1, zsub a.2.1 b.2.1, zsub a.2.2 b.2.2)

/-- `-a` on triples. -/
def neg3z (a : Z3) : Z3 := (zneg a.1, zneg a.2.1, zneg a.2.2)

/-- `c a` componentwise on triples. -/
def mul3z (c a : Z3) : Z3 := (zmul c.1 a.1, zmul c.2.1 a.2.1, zmul c.2.2 a.2.2)

/-- `a . b` on triples. -/
def dot3z (a b : Z3) : Int := zadd (zadd (zmul a.1 b.1) (zmul a.2.1 b.2.1)) (zmul a.2.2 b.2.2)

/-- Lexicographic `<` on triples. -/
def lt3 (a b : Z3) : Bool :=
  ltZ a.1 b.1 || (eqZ a.1 b.1 && (ltZ a.2.1 b.2.1 || (eqZ a.2.1 b.2.1 && ltZ a.2.2 b.2.2)))

/-- Equality of triples. -/
def eq3 (a b : Z3) : Bool := eqZ a.1 b.1 && (eqZ a.2.1 b.2.1 && eqZ a.2.2 b.2.2)

/-- `Positive` on triples. -/
def pos3 (q : Z3) : Bool :=
  ltZ 0 q.1 || (eqZ q.1 0 && (ltZ 0 q.2.1 || (eqZ q.2.1 0 && ltZ 0 q.2.2)))

/-! ### Lists -/

/-- Merge by `lt`, with fuel. -/
def mergeF {α : Type} (lt : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | n + 1, x :: xs, y :: ys =>
    if lt y x then y :: mergeF lt n (x :: xs) ys else x :: mergeF lt n xs (y :: ys)

/-- One round of pairwise merges. -/
def mergePairs {α : Type} (lt : α → α → Bool) : List (List α) → List (List α)
  | a :: b :: rest => mergeF lt (a.length + b.length) a b :: mergePairs lt rest
  | ls => ls

/-- Balanced merge of many lists, `n` rounds. -/
def mergeAll {α : Type} (lt : α → α → Bool) : Nat → List (List α) → List α
  | 0, ls => ls.flatten
  | _ + 1, [] => []
  | _ + 1, [l] => l
  | n + 1, ls => mergeAll lt n (mergePairs lt ls)

/-- Strictly increasing keys. -/
def strict {α : Type} (key : α → Z3) : List α → Bool
  | a :: b :: rest => lt3 (key a) (key b) && strict key (b :: rest)
  | _ => true

/-- Nondecreasing keys. -/
def nondec {α : Type} (key : α → Z3) : List α → Bool
  | a :: b :: rest => !lt3 (key b) (key a) && nondec key (b :: rest)
  | _ => true

/-- The pairs `(x, y)` with equal keys, `xs` nondecreasing and `ys` strict, with fuel. -/
def joinF {α β : Type} (kx : α → Z3) (ky : β → Z3) : Nat → List α → List β → List (α × β)
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | _ + 1, _ :: _, [] => []
  | n + 1, x :: xs, y :: ys =>
    if lt3 (kx x) (ky y) then joinF kx ky n xs (y :: ys)
    else if lt3 (ky y) (kx x) then joinF kx ky n (x :: xs) ys
    else (x, y) :: joinF kx ky n xs (y :: ys)

/-! ### Rows, pairs and candidates -/

/-- `t v` on triples. -/
def smul3 (t : Int) (v : Z3) : Z3 := (zmul t v.1, zmul t v.2.1, zmul t v.2.2)

/-- A centre row: frequency `l`, wave `n = c l`, `v = w / δ`, `|n|^2`, `4 D δ`. -/
structure RowD where
  l : Z3
  n : Z3
  w : Z3
  δ : Nat
  N : Int
  d4 : Int

/-- The integer form of a row. -/
def toRowD (c : Z3) (D : Nat) (r : Z3 × Q3) : RowD :=
  let δ := Nat.lcm r.2.1.den (Nat.lcm r.2.2.1.den r.2.2.2.den)
  ⟨r.1, mulT c r.1, (r.2.1.num * ((δ / r.2.1.den : Nat) : Int), r.2.2.1.num * ((δ / r.2.2.1.den : Nat) : Int),
    r.2.2.2.num * ((δ / r.2.2.2.den : Nat) : Int)), δ, dot3 (mulT c r.1) (mulT c r.1), 4 * (D : Int) * δ⟩

/-- A row seen from a low pair with wave `n_p` and axes `b0`, `b1`: `α_a = n . b_a`,
`β_a = b_a . w`, `U_a = α_a w + β_a n`, `n_p . U_a`, `n . U_a` and `n_p . n`. -/
structure PR where
  row : RowD
  α0 : Int
  α1 : Int
  β0 : Int
  β1 : Int
  U0 : Z3
  U1 : Z3
  A0 : Int
  A1 : Int
  B0 : Int
  B1 : Int
  m : Int

/-- The row seen from a pair. -/
def mkPR (np b0 b1 : Z3) (row : RowD) : PR :=
  let α0 := dot3z row.n b0
  let α1 := dot3z row.n b1
  let β0 := dot3z b0 row.w
  let β1 := dot3z b1 row.w
  let U0 := add3z (smul3 α0 row.w) (smul3 β0 row.n)
  let U1 := add3z (smul3 α1 row.w) (smul3 β1 row.n)
  ⟨row, α0, α1, β0, β1, U0, U1, dot3z np U0, dot3z np U1, dot3z row.n U0, dot3z row.n U1,
    dot3z np row.n⟩

/-- A candidate `q = s1 r + s2 l`, its row, `|n(q)|^2` and `n(q)`. -/
structure Cand where
  q : Z3
  s1 : Bool
  s2 : Bool
  pr : PR
  N : Int
  nq : Z3

/-- `x` or `-x`. -/
def sg (s : Bool) (x : Int) : Int := if s then x else zneg x

/-- The candidate `s1 r + s2 l` of a pair with `|n_p|^2 = Np`. -/
def mkCand (c : Z3) (Np : Int) (q : Z3) (s1 s2 : Bool) (pr : PR) : Cand :=
  ⟨q, s1, s2, pr, zadd (zadd Np pr.row.N) (zmul 2 (sg (s1 == s2) pr.m)), mul3z c q⟩

/-- `floor (x / d)` for `d > 0`. -/
def fl (x d : Int) : Int := zdiv x d

/-- `ceil (x / d)` for `d > 0`. -/
def ce (x d : Int) : Int := zneg (zdiv (zneg x) d)

/-- `U_a`, `n_p . U_a`, `n . U_a`. -/
def PR.ua (x : PR) (a : Fin 2) : Z3 × Int × Int := if a = 0 then (x.U0, x.A0, x.B0) else (x.U1, x.A1, x.B1)

/-- The projected cross value of a candidate on axis `a`, `2^s (N U - n (n . U)) / (4 D δ N)`
floored. -/
def cvalA (sc : Int) (x : Cand) (a : Fin 2) : Z3 :=
  let u := x.pr.ua a
  let t := zadd (sg x.s1 u.2.1) (sg x.s2 u.2.2)
  let den := zmul x.pr.row.d4 x.N
  (fl (zmul sc (zsub (zmul x.N u.1.1) (zmul x.nq.1 t))) den,
    fl (zmul sc (zsub (zmul x.N u.1.2.1) (zmul x.nq.2.1 t))) den,
    fl (zmul sc (zsub (zmul x.N u.1.2.2) (zmul x.nq.2.2 t))) den)

/-- The sector sign of a candidate: `1` (cosine) or the sign of `r` (sine). -/
def sgnS (σ : Sector) (s1 : Bool) : Int := match σ with
  | .cosine => 1
  | .sine => if s1 then 1 else -1

/-- Both axes of a candidate's cross value in sector `σ`. -/
def cval (σ : Sector) (sc : Int) (x : Cand) : Z3 × Z3 :=
  (smul3 (sgnS σ x.s1) (cvalA sc x 0), smul3 (sgnS σ x.s1) (cvalA sc x 1))

/-- A group: mode, both axes of the summed value, count. -/
abbrev Grp := Z3 × (Z3 × Z3) × Nat

/-- Groups of consecutive equal modes, summed in sector `σ`. -/
def groupsF (σ : Sector) (sc : Int) : Grp → List Cand → List Grp
  | g, [] => [g]
  | g, x :: xs => if eq3 g.1 x.q then groupsF σ sc (g.1, addP g.2.1 (cval σ sc x), g.2.2 + 1) xs
    else g :: groupsF σ sc (x.q, cval σ sc x, 1) xs

/-- A column: mode and its entries `(pair, value)`. -/
abbrev Col := Z3 × List (Nat × (Z3 × Z3))

/-- Runs of equal modes. -/
def runsF : Col → List (Nat × Grp) → List Col
  | c, [] => [c]
  | c, x :: xs => if eq3 c.1 x.2.1 then runsF (c.1, (x.1, x.2.2.1) :: c.2) xs
    else c :: runsF (x.2.1, [(x.1, x.2.2.1)]) xs

/-- Component `a` of a triple. -/
def comp (v : Z3) : Fin 3 → Int := fun a => match a with
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2

/-- `|a| + |b| + |c|`. -/
def abs3 (v : Z3) : Nat := v.1.natAbs + v.2.1.natAbs + v.2.2.natAbs

/-- `max a b` by natural subtraction, so the kernel reduces both arguments to literals once. -/
def nmax (a b : Nat) : Nat := a + (b - a)

/-- `max (|a|, |b|, |c|)`. -/
def max3 (v : Z3) : Nat := nmax v.1.natAbs (nmax v.2.1.natAbs v.2.2.natAbs)

/-- The axis-`a` value of a group. -/
def gv (g : Grp) (a : Fin 2) : Z3 := if a = 0 then g.2.1.1 else g.2.1.2

/-- The positive part of an integer. -/
def pos (z : Int) : Nat := z.toNat

/-- The negative part of an integer. -/
def neg (z : Int) : Nat := (-z).toNat

/-- `0 ≤ x`, by constructors. -/
def nonnegZ (x : Int) : Bool := !ltZ x 0

/-- `floor (x y)`. -/
def mulLo (x : Int) (y : Rat) : Int := fl (x * y.num) y.den

/-- `ceil (x y)`. -/
def mulHi (x : Int) (y : Rat) : Int := ce (x * y.num) y.den

/-- Lower end of `x t`, `x ≥ x_lo`, `0 ≤ lo ≤ t ≤ hi`. -/
def ivLo : Int → Rat → Rat → Int
  | .ofNat n, lo, _ => mulLo (.ofNat n) lo
  | .negSucc n, _, hi => mulLo (.negSucc n) hi

/-- Upper end of `x t`, `x ≤ x_hi`, `0 ≤ lo ≤ t ≤ hi`. -/
def ivHi : Int → Rat → Rat → Int
  | .ofNat n, _, hi => mulHi (.ofNat n) hi
  | .negSucc n, lo, _ => mulHi (.negSucc n) lo

/-- `gdot (ε_s1, phase q)` at `q = ± r'` (`true`: `+`). -/
def gam (σ : Sector) (s1 sgn : Bool) : Int := match σ with
  | .cosine => 1
  | .sine => sg (s1 == sgn) 1

/-- `β_a` of a row seen from a pair. -/
def beta (x : PR) (a : Fin 2) : Int := if a = 0 then x.β0 else x.β1

/-- `cdotPk` from the accumulator `acc` and the sum `rs` of row `s`. -/
def cdotAcc (acc : Nat × Nat) (o X : Nat) (rs : Int) (s' : Nat) : Int :=
  ((acc.1 / X ^ s' % X : Nat) : Int) - ((acc.2 / X ^ s' % X : Nat) : Int) - (o : Int) * rs

/-! ### The sparse data -/

/-- The emitted data: as `SchurData` without the columns. -/
structure SparseData where
  D : Nat
  c : Z3
  ν : Rat
  α : Rat
  Hs : Rat
  d : Rat
  N : Rat
  Fhi : Int
  Flo : Int
  box : Nat × Nat × Nat
  rows : List (Z3 × Q3)
  roots : List (Rat × Rat)
  reps : List Z3
  cosine : List (Int × List Int)
  sine : List (Int × List Int)

/-- Precision of the cross factor. -/
def prec : Nat := 64

/-- An odd constant (`⌊2^64 / φ⌋`) added to every scale and base: the kernel hashes a natural
literal by its low 64 bits, and multiples of `2^64` would all collide in its caches. -/
def qmix : Nat := 11400714819323198485

/-- The cross factor scale `2^s + q`. -/
def sc0 : Int := ((2 ^ prec + qmix : Nat) : Int)

namespace SparseData

variable (S : SparseData)

/-- The `SchurData` of the gates, without columns. -/
abbrev toSchur : SchurData :=
  ⟨S.D, S.c, S.ν, S.α, S.Hs, S.d, S.N, S.Fhi, S.Flo, S.box, S.rows, S.roots, S.reps, [],
    S.cosine, S.sine⟩

/-- Low pairs. -/
abbrev k : Nat := S.reps.length

/-- The integer rows. -/
def rowsD : List RowD := S.rows.map (toRowD S.c S.D)

/-- The axes of pair `p`. -/
def ax (p : Fin S.k) (a : Fin 2) : Z3 := bTz S.c (S.reps.get p) a

/-- The rows seen from pair `p`. -/
def prs (p : Fin S.k) : List PR :=
  S.rowsD.map (mkPR (mulT S.c (S.reps.get p)) (S.ax p 0) (S.ax p 1))

/-- `|n_p|^2`. -/
def np2 (p : Fin S.k) : Int := nsqT S.c (S.reps.get p)

/-- The four streams `r + l`, `r - l` (reversed), `-r + l`, `-r - l` (reversed), merged. -/
def merged (p : Fin S.k) : List Cand :=
  let r := S.reps.get p
  let A := (S.prs p).map fun x => mkCand S.c (S.np2 p) (add3z r x.row.l) true true x
  let B := ((S.prs p).map fun x => mkCand S.c (S.np2 p) (sub3z r x.row.l) true false x).reverse
  let C := (S.prs p).map fun x => mkCand S.c (S.np2 p) (add3z (neg3z r) x.row.l) false true x
  let E := ((S.prs p).map fun x =>
    mkCand S.c (S.np2 p) (sub3z (neg3z r) x.row.l) false false x).reverse
  let lt := fun x y : Cand => lt3 x.q y.q
  mergeF lt (A.length + B.length + C.length + E.length)
    (mergeF lt (A.length + B.length) A B) (mergeF lt (C.length + E.length) C E)

/-- High: `|n(q)|^2 > F_lo`. -/
def high (x : Cand) : Bool := ltZ S.Flo x.N

/-- Every candidate is low (`≤ F_hi`) or high. -/
def gapOk (p : Fin S.k) : Bool :=
  (S.merged p).all fun x => !ltZ S.Fhi x.N || ltZ S.Flo x.N

/-- The positive high groups of pair `p` in sector `σ`. -/
def groups (σ : Sector) (p : Fin S.k) : List Grp :=
  match (S.merged p).filter fun x => S.high x && pos3 x.q with
  | [] => []
  | x :: xs => groupsF σ sc0 (x.q, cval σ sc0 x, 1) xs

/-- The low candidates of pair `p`. -/
def low (p : Fin S.k) : List Cand := (S.merged p).filter fun x => !S.high x

/-- The signed representatives `(± r_p, p, sign)`, sorted. -/
def sreps : List (Z3 × Nat × Bool) :=
  mergeAll (fun x y => lt3 x.1 y.1) S.k ((List.finRange S.k).flatMap fun p =>
    [[(S.reps.get p, p.1, true)], [(negT (S.reps.get p), p.1, false)]])

/-- The low candidates of `p` at some `± r_p'`. -/
def lowHits (p : Fin S.k) : List (Cand × (Z3 × Nat × Bool)) :=
  joinF (fun x : Cand => x.q) (fun y : Z3 × Nat × Bool => y.1) ((S.low p).length + S.sreps.length)
    (S.low p) S.sreps

/-- The hits of `p` at `± r_p'`, for every `p'`, with the sign. -/
def srow (p : Fin S.k) : List (List (Cand × Bool)) :=
  (List.range S.k).map fun p' =>
    ((S.lowHits p).filter fun m => Nat.beq m.2.2.1 p').map fun m => (m.1, m.2.2.2)

/-! ### Columns and packs -/

/-- All groups of sector `σ`, merged by mode. -/
def global (σ : Sector) : List (Nat × Grp) :=
  mergeAll (fun x y => lt3 x.2.1 y.2.1) S.k
    ((List.finRange S.k).map fun p => (S.groups σ p).map fun g => (p.1, g))

/-- The columns of sector `σ`. -/
def cols (σ : Sector) : List Col :=
  match S.global σ with
  | [] => []
  | x :: xs => runsF (x.2.1, [(x.1, x.2.2.1)]) xs

/-- The packing offset: the largest cross value. -/
def gmax (σ : Sector) : Nat :=
  ((S.global σ).map fun x => nmax (max3 x.2.2.1.1) (max3 x.2.2.1.2)).foldl nmax 0

/-- `ρ`, the absolute row sum of the cross factor of `(p, a)`. -/
def rho (σ : Sector) (p : Fin S.k) (a : Fin 2) : Nat :=
  ((S.groups σ p).map fun g => abs3 (gv g a)).sum

/-- The positive high candidates of pair `p`. -/
def hcount (σ : Sector) (p : Fin S.k) : Nat := ((S.groups σ p).map fun g => g.2.2).sum

/-- The largest `ρ`. -/
def rhoMax (σ : Sector) : Nat :=
  ((List.finRange S.k).map fun p => nmax (S.rho σ p 0) (S.rho σ p 1)).foldl nmax 0

/-- Digit bits `B`: `2^B > 2 ρ o`. -/
def bits (σ : Sector) : Nat := Nat.log2 (2 * S.rhoMax σ * S.gmax σ) + 1

/-- The digit base `X = 2^B + q`. -/
def X (σ : Sector) : Nat := 2 ^ S.bits σ + qmix

/-- The offset of every digit, `o sum_(j < n) X^j`. -/
def oall (σ : Sector) : Nat := ((List.range (2 * S.k)).map fun j => S.gmax σ * S.X σ ^ j).sum

/-- The pack of component `a` of a column: `sum_j (G_j + o) X^j`. -/
def pack (σ : Sector) (c : Col) (a : Fin 3) : Nat :=
  ((S.oall σ : Int) + (c.2.map fun e => comp e.2.1 a * ((S.X σ ^ (2 * e.1) : Nat) : Int) +
    comp e.2.2 a * ((S.X σ ^ (2 * e.1 + 1) : Nat) : Int)).sum).toNat

/-- The matched groups and columns of pair `p`. -/
def hitsJ (σ : Sector) (p : Fin S.k) : List (Grp × Col) :=
  joinF (fun g : Grp => g.1) (fun c : Col => c.1) ((S.groups σ p).length + (S.cols σ).length)
    (S.groups σ p) (S.cols σ)

/-- `sum_k G_sk^+ pack_k` of coordinate `(p, a)`. -/
def accP (σ : Sector) (p : Fin S.k) (a : Fin 2) : Nat :=
  ((S.hitsJ σ p).map fun m => pos (comp (gv m.1 a) 0) * S.pack σ m.2 0 +
    pos (comp (gv m.1 a) 1) * S.pack σ m.2 1 + pos (comp (gv m.1 a) 2) * S.pack σ m.2 2).sum

/-- `sum_k G_sk^- pack_k` of coordinate `(p, a)`. -/
def accN (σ : Sector) (p : Fin S.k) (a : Fin 2) : Nat :=
  ((S.hitsJ σ p).map fun m => neg (comp (gv m.1 a) 0) * S.pack σ m.2 0 +
    neg (comp (gv m.1 a) 1) * S.pack σ m.2 1 + neg (comp (gv m.1 a) 2) * S.pack σ m.2 2).sum

/-- The signed sum of the matched values of `(p, a)`. -/
def msum (σ : Sector) (p : Fin S.k) (a : Fin 2) : Int :=
  ((S.hitsJ σ p).map fun m => comp (gv m.1 a) 0 + comp (gv m.1 a) 1 + comp (gv m.1 a) 2).sum

/-! ### Pairs and the residual -/

/-- What a row of the residual needs of one pair. -/
structure PInfo (S : SparseData) where
  p : Fin S.k
  r : Z3
  b0 : Z3
  b1 : Z3
  accP0 : Nat
  accN0 : Nat
  accP1 : Nat
  accN1 : Nat
  msum0 : Int
  msum1 : Int
  rho0 : Nat
  rho1 : Nat
  hc : Nat
  srow : List (List (Cand × Bool))

/-- The record of pair `p` in sector `σ`. -/
def mkP (σ : Sector) (p : Fin S.k) : PInfo S :=
  ⟨p, S.reps.get p, S.ax p 0, S.ax p 1, S.accP σ p 0, S.accN σ p 0, S.accP σ p 1, S.accN σ p 1,
    S.msum σ p 0, S.msum σ p 1, S.rho σ p 0, S.rho σ p 1, S.hcount σ p, S.srow p⟩

/-- The pairs of sector `σ`. -/
def pinfos (σ : Sector) : List (PInfo S) := (List.finRange S.k).map (S.mkP σ)

/-- The coordinates of sector `σ`. -/
def coords (σ : Sector) : List (PInfo S × Fin 2) := (S.pinfos σ).flatMap fun P => [(P, 0), (P, 1)]

variable {S}

/-- Axis `a` of a pair. -/
def PInfo.b (P : PInfo S) (a : Fin 2) : Z3 := if a = 0 then P.b0 else P.b1

/-- The positive accumulator of axis `a`. -/
def PInfo.accP (P : PInfo S) (a : Fin 2) : Nat := if a = 0 then P.accP0 else P.accP1

/-- The negative accumulator of axis `a`. -/
def PInfo.accN (P : PInfo S) (a : Fin 2) : Nat := if a = 0 then P.accN0 else P.accN1

/-- The matched sum of axis `a`. -/
def PInfo.msum (P : PInfo S) (a : Fin 2) : Int := if a = 0 then P.msum0 else P.msum1

/-- `ρ` of axis `a`. -/
def PInfo.rho (P : PInfo S) (a : Fin 2) : Nat := if a = 0 then P.rho0 else P.rho1

variable (S)

/-- The residual scale `R = sc0^2`. -/
def sc : Int := sc0 * sc0

/-- The coupling `(d - α)⁻¹`. -/
def gap : Rat := (S.d - S.α)⁻¹

/-- The coordinate index `2 p + a`. -/
def cidx (x : PInfo S × Fin 2) : Nat := 2 * x.1.p.1 + x.2.1

/-- `2 (G Gᵀ)_ij` from the digits; the factor `2` is the pair `± q`. -/
def gr (σ : Sector) (i j : PInfo S × Fin 2) : Int :=
  2 * (((i.1.accP i.2 / S.X σ ^ S.cidx j % S.X σ : Nat) : Int) -
    ((i.1.accN i.2 / S.X σ ^ S.cidx j % S.X σ : Nat) : Int) - (S.gmax σ : Int) * i.1.msum i.2)

/-- The cross error `2 (2 ρ_i + 2 ρ_j + 6 H_p)`. -/
def err (i j : PInfo S × Fin 2) : Int :=
  2 * (2 * (i.1.rho i.2 : Int) + 2 * (j.1.rho j.2 : Int) + 6 * (i.1.hc : Int))

/-- One direction of the strain: hits of the pair of `i` at the pair of `j`. -/
def strainB (σ : Sector) (i j : PInfo S × Fin 2) (up : Bool) : Int :=
  ((i.1.srow.getD j.1.p.1 []).map fun h =>
    (if up then ce else fl) (sc * (gam σ h.1.s1 h.2 * dot3 h.1.pr.row.n (j.1.b j.2) *
      beta h.1.pr i.2)) h.1.pr.row.d4).sum

/-- The viscous diagonal `2 ν |n_p|^2 |b|^2 / D^2`. -/
def visc (i : PInfo S × Fin 2) : Rat :=
  2 * S.ν * (nsqT S.c i.1.r : Rat) * (dot3 (i.1.b i.2) (i.1.b i.2) : Rat) / (S.D : Rat) ^ 2

/-- The Gram diagonal `2 |b|^2`. -/
def gramD (i : PInfo S × Fin 2) : Rat := 2 * (dot3 (i.1.b i.2) (i.1.b i.2) : Rat)

/-- Whether two coordinates agree. -/
def same (i j : PInfo S × Fin 2) : Bool := Nat.beq (S.cidx i) (S.cidx j)

/-- The coefficient of `pi^2`, lower, at scale `R`. -/
def aLo (σ : Sector) (i j : PInfo S × Fin 2) : Int :=
  (if S.same i j then mulLo sc (S.visc i) else 0) -
    mulHi (S.gr σ i j + S.err i j) S.gap

/-- The coefficient of `pi^2`, upper. -/
def aHi (σ : Sector) (i j : PInfo S × Fin 2) : Int :=
  (if S.same i j then mulHi sc (S.visc i) else 0) -
    mulLo (S.gr σ i j - S.err i j) S.gap

/-- The coefficient of `pi`, lower or upper. -/
def bB (σ : Sector) (i j : PInfo S × Fin 2) (up : Bool) : Int :=
  S.strainB σ i j up + S.strainB σ j i up

/-- The constant coefficient, lower. -/
def eLo (i j : PInfo S × Fin 2) : Int := if S.same i j then -mulHi sc (S.α * S.gramD i) else 0

/-- The constant coefficient, upper. -/
def eHi (i j : PInfo S × Fin 2) : Int := if S.same i j then -mulLo sc (S.α * S.gramD i) else 0

/-- The Schur entry, lower, at scale `R`. -/
def mLo (σ : Sector) (i j : PInfo S × Fin 2) : Int :=
  ivLo (S.aLo σ i j) (piLo ^ 2) (piHi ^ 2) + ivLo (S.bB σ i j false) piLo piHi + S.eLo i j

/-- The Schur entry, upper. -/
def mHi (σ : Sector) (i j : PInfo S × Fin 2) : Int :=
  ivHi (S.aHi σ i j) (piLo ^ 2) (piHi ^ 2) + ivHi (S.bB σ i j true) piLo piHi + S.eHi i j

/-- The witness digit base `2^B + q > 2 n o^2`. -/
def wbase (σ : Sector) : Nat :=
  2 ^ (Nat.log2 (2 * S.toSchur.dim * S.toSchur.offset σ * S.toSchur.offset σ) + 1) + qmix

/-- `2 R sum_t c_it c_jt` of the witness rows of `i` and `j`. -/
def kc (σ : Sector) (i j : PInfo S × Fin 2) : Int :=
  2 * cdotPk (S.toSchur.wit σ) (S.toSchur.offset σ) (S.wbase σ)
      (packs (S.toSchur.offset σ) (S.wbase σ) S.toSchur.dim (S.toSchur.wit σ)) (S.cidx i) (S.cidx j) *
    sc

/-- The exponent `E_i + E_j`. -/
def kex (σ : Sector) (i j : PInfo S × Fin 2) : Int :=
  ((S.toSchur.wit σ).getD (S.cidx i) (0, [])).1 + ((S.toSchur.wit σ).getD (S.cidx j) (0, [])).1

/-- `R (2 C Cᵀ)_ij`, lower: exact when `E_i + E_j ≥ 0`, else floored. -/
def kLo (σ : Sector) (i j : PInfo S × Fin 2) : Int :=
  if nonnegZ (S.kex σ i j) then S.kc σ i j * ((2 ^ (S.kex σ i j).toNat : Nat) : Int)
  else fl (S.kc σ i j) ((2 ^ (-S.kex σ i j).toNat : Nat) : Int)

/-- `R (2 C Cᵀ)_ij`, upper. -/
def kHi (σ : Sector) (i j : PInfo S × Fin 2) : Int :=
  if nonnegZ (S.kex σ i j) then S.kc σ i j * ((2 ^ (S.kex σ i j).toNat : Nat) : Int)
  else ce (S.kc σ i j) ((2 ^ (-S.kex σ i j).toNat : Nat) : Int)

/-- Gershgorin dominance of row `i` of sector `σ`, against the enclosed `2 C Cᵀ`. -/
def rowOk (σ : Sector) (i : PInfo S × Fin 2) : Bool :=
  decide (((S.coords σ).map fun j => if S.same j i then 0 else
      ((nmax (S.mLo σ i j - S.kHi σ i j).natAbs (S.mHi σ i j - S.kLo σ i j).natAbs : Nat) : Int)).sum ≤
    S.mLo σ i i - S.kHi σ i i)

/-- Sorted small groups, sorted low candidates, sorted columns and representatives. -/
def shapeOk (σ : Sector) : Bool :=
  (List.finRange S.k).all (fun p => strict (fun g : Grp => g.1) (S.groups σ p) &&
    (S.groups σ p).all (fun g => decide (g.2.2 ≤ 2)) && nondec (fun x : Cand => x.q) (S.low p)) &&
  strict (fun c : Col => c.1) (S.cols σ) && strict (fun y : Z3 × Nat × Bool => y.1) S.sreps

/-- One sector: the witness shape, the shape checks and every row. -/
def sectorOk (σ : Sector) : Bool :=
  S.toSchur.packOk σ && S.shapeOk σ && (S.coords σ).all (S.rowOk σ)


/-! ### The native checker

The same arithmetic as `sectorOk`, with every value shared across pairs, entries or rows computed
once. -/

/-- `merged` with the integer rows `R` passed. -/
def mergedW (R : List RowD) (p : Fin S.k) : List Cand :=
  let r := S.reps.get p
  let P := R.map (mkPR (mulT S.c r) (S.ax p 0) (S.ax p 1))
  let np := S.np2 p
  let A := P.map fun x => mkCand S.c np (add3z r x.row.l) true true x
  let B := (P.map fun x => mkCand S.c np (sub3z r x.row.l) true false x).reverse
  let C := P.map fun x => mkCand S.c np (add3z (neg3z r) x.row.l) false true x
  let E := (P.map fun x => mkCand S.c np (sub3z (neg3z r) x.row.l) false false x).reverse
  let lt := fun x y : Cand => lt3 x.q y.q
  mergeF lt (A.length + B.length + C.length + E.length)
    (mergeF lt (A.length + B.length) A B) (mergeF lt (C.length + E.length) C E)

/-- `groups` of the merged candidates `M`. -/
def groupsW (σ : Sector) (M : List Cand) : List Grp :=
  match M.filter fun x => S.high x && pos3 x.q with
  | [] => []
  | x :: xs => groupsF σ sc0 (x.q, cval σ sc0 x, 1) xs

/-- Every pair with its merged candidates and its groups in sector `σ`. -/
def pairsW (σ : Sector) (R : List RowD) : List (Fin S.k × List Cand × List Grp) :=
  (List.finRange S.k).map fun p => let M := S.mergedW R p; (p, M, S.groupsW σ M)

/-- `global` from the pairs. -/
def globalW (P : List (Fin S.k × List Cand × List Grp)) : List (Nat × Grp) :=
  mergeAll (fun x y => lt3 x.2.1 y.2.1) S.k (P.map fun x => x.2.2.map fun g => (x.1.1, g))

/-- `cols` from the global groups. -/
def colsW : List (Nat × Grp) → List Col
  | [] => []
  | x :: xs => runsF (x.2.1, [(x.1, x.2.2.1)]) xs

/-- `gmax` from the global groups. -/
def gmaxW (gl : List (Nat × Grp)) : Nat :=
  (gl.map fun x => nmax (max3 x.2.2.1.1) (max3 x.2.2.1.2)).foldl nmax 0

/-- `rho` of groups `G`. -/
def rhoW (G : List Grp) (a : Fin 2) : Nat := (G.map fun g => abs3 (gv g a)).sum

/-- `hcount` of groups `G`. -/
def hcountW (G : List Grp) : Nat := (G.map fun g => g.2.2).sum

/-- `rhoMax` from the pairs. -/
def rhoMaxW (P : List (Fin S.k × List Cand × List Grp)) : Nat :=
  (P.map fun x => nmax (rhoW x.2.2 0) (rhoW x.2.2 1)).foldl nmax 0

/-- `oall` at base `X` and offset `g`. -/
def oallW (X g : Nat) : Nat := ((List.range (2 * S.k)).map fun j => g * X ^ j).sum

/-- `pack` at base `X` and total offset `oall`. -/
def packW (X oall : Nat) (c : Col) (a : Fin 3) : Nat :=
  ((oall : Int) + (c.2.map fun e => comp e.2.1 a * ((X ^ (2 * e.1) : Nat) : Int) +
    comp e.2.2 a * ((X ^ (2 * e.1 + 1) : Nat) : Int)).sum).toNat

/-- A column with its three packs. -/
abbrev PCol := Col × Nat × Nat × Nat

/-- The columns with their packs, each computed once. -/
def packedW (X oall : Nat) (CL : List Col) : List PCol :=
  CL.map fun c => (c, packW X oall c 0, packW X oall c 1, packW X oall c 2)

/-- `hitsJ` against the packed columns. -/
def hitsW (G : List Grp) (CP : List PCol) : List (Grp × PCol) :=
  joinF (fun g : Grp => g.1) (fun c : PCol => c.1.1) (G.length + CP.length) G CP

/-- `accP` from the hits. -/
def accPW (H : List (Grp × PCol)) (a : Fin 2) : Nat :=
  (H.map fun m => pos (comp (gv m.1 a) 0) * m.2.2.1 + pos (comp (gv m.1 a) 1) * m.2.2.2.1 +
    pos (comp (gv m.1 a) 2) * m.2.2.2.2).sum

/-- `accN` from the hits. -/
def accNW (H : List (Grp × PCol)) (a : Fin 2) : Nat :=
  (H.map fun m => neg (comp (gv m.1 a) 0) * m.2.2.1 + neg (comp (gv m.1 a) 1) * m.2.2.2.1 +
    neg (comp (gv m.1 a) 2) * m.2.2.2.2).sum

/-- `msum` from the hits. -/
def msumW (H : List (Grp × PCol)) (a : Fin 2) : Int :=
  (H.map fun m => comp (gv m.1 a) 0 + comp (gv m.1 a) 1 + comp (gv m.1 a) 2).sum

/-- `srow` from the merged candidates `M` and the signed representatives `sr`. -/
def srowW (sr : List (Z3 × Nat × Bool)) (M : List Cand) : List (List (Cand × Bool)) :=
  let L := M.filter fun x => !S.high x
  let H := joinF (fun x : Cand => x.q) (fun y : Z3 × Nat × Bool => y.1) (L.length + sr.length) L sr
  (List.range S.k).map fun p' => (H.filter fun m => Nat.beq m.2.2.1 p').map fun m => (m.1, m.2.2.2)

/-- `mkP` from a pair, the packed columns and the signed representatives. -/
def mkPW (CP : List PCol) (sr : List (Z3 × Nat × Bool)) (x : Fin S.k × List Cand × List Grp) :
    PInfo S :=
  let H := hitsW x.2.2 CP
  ⟨x.1, S.reps.get x.1, S.ax x.1 0, S.ax x.1 1, accPW H 0, accNW H 0, accPW H 1, accNW H 1,
    msumW H 0, msumW H 1, rhoW x.2.2 0, rhoW x.2.2 1, hcountW x.2.2, S.srowW sr x.2.1⟩

/-- `shapeOk` from the pairs, the columns and the signed representatives. -/
def shapeW (P : List (Fin S.k × List Cand × List Grp)) (CL : List Col)
    (sr : List (Z3 × Nat × Bool)) : Bool :=
  P.all (fun x => strict (fun g : Grp => g.1) x.2.2 && x.2.2.all (fun g => decide (g.2.2 ≤ 2)) &&
    nondec (fun x : Cand => x.q) (x.2.1.filter fun x => !S.high x)) &&
  strict (fun c : Col => c.1) CL && strict (fun y : Z3 × Nat × Bool => y.1) sr

/-- `gr` at base `X` and offset `g`. -/
def grW (X g : Nat) (i j : PInfo S × Fin 2) : Int :=
  2 * (((i.1.accP i.2 / X ^ S.cidx j % X : Nat) : Int) -
    ((i.1.accN i.2 / X ^ S.cidx j % X : Nat) : Int) - (g : Int) * i.1.msum i.2)

/-- `aLo` at base `X`, offset `g` and coupling `gap`. -/
def aLoW (X g : Nat) (gap : Rat) (i j : PInfo S × Fin 2) : Int :=
  (if S.same i j then mulLo sc (S.visc i) else 0) - mulHi (S.grW X g i j + S.err i j) gap

/-- `aHi` at base `X`, offset `g` and coupling `gap`. -/
def aHiW (X g : Nat) (gap : Rat) (i j : PInfo S × Fin 2) : Int :=
  (if S.same i j then mulHi sc (S.visc i) else 0) - mulLo (S.grW X g i j - S.err i j) gap

/-- `mLo` at base `X`, offset `g` and coupling `gap`. -/
def mLoW (σ : Sector) (X g : Nat) (gap : Rat) (i j : PInfo S × Fin 2) : Int :=
  ivLo (S.aLoW X g gap i j) (piLo ^ 2) (piHi ^ 2) + ivLo (S.bB σ i j false) piLo piHi + S.eLo i j

/-- `mHi` at base `X`, offset `g` and coupling `gap`. -/
def mHiW (σ : Sector) (X g : Nat) (gap : Rat) (i j : PInfo S × Fin 2) : Int :=
  ivHi (S.aHiW X g gap i j) (piLo ^ 2) (piHi ^ 2) + ivHi (S.bB σ i j true) piLo piHi + S.eHi i j

/-- `kLo` from `kc` and `kex`. -/
def kLoW (kc kx : Int) : Int :=
  if nonnegZ kx then kc * ((2 ^ kx.toNat : Nat) : Int) else fl kc ((2 ^ (-kx).toNat : Nat) : Int)

/-- `kHi` from `kc` and `kex`. -/
def kHiW (kc kx : Int) : Int :=
  if nonnegZ kx then kc * ((2 ^ kx.toNat : Nat) : Int) else ce kc ((2 ^ (-kx).toNat : Nat) : Int)

/-- `rowOk` with the shared values passed and the accumulator of row `i` computed once. -/
def rowOkW (σ : Sector) (X g : Nat) (gap : Rat) (W : List (Int × List Int)) (o wb : Nat)
    (pk : List Nat) (co : List (PInfo S × Fin 2)) (i : PInfo S × Fin 2) : Bool :=
  let ri := W.getD (S.cidx i) (0, [])
  let acc := accum ri.2 pk
  let rs := ri.2.sum
  let kcx := fun j : PInfo S × Fin 2 =>
    (2 * cdotAcc acc o wb rs (S.cidx j) * sc, ri.1 + (W.getD (S.cidx j) (0, [])).1)
  let kii := kcx i
  decide ((co.map fun j => if S.same j i then 0 else
      let k := kcx j
      ((nmax (S.mLoW σ X g gap i j - kHiW k.1 k.2).natAbs
        (S.mHiW σ X g gap i j - kLoW k.1 k.2).natAbs : Nat) : Int)).sum ≤
    S.mLoW σ X g gap i i - kHiW kii.1 kii.2)

/-- `sectorOk` with every shared value computed once. -/
def sectorOkFast (σ : Sector) : Bool :=
  let P := S.pairsW σ S.rowsD
  let gl := S.globalW P
  let CL := colsW gl
  let g := gmaxW gl
  let X := 2 ^ (Nat.log2 (2 * S.rhoMaxW P * g) + 1) + qmix
  let CP := packedW X (S.oallW X g) CL
  let sr := S.sreps
  let co := (P.map (S.mkPW CP sr)).flatMap fun P => [(P, 0), (P, 1)]
  let W := S.toSchur.wit σ
  let o := S.toSchur.offset σ
  let wb := 2 ^ (Nat.log2 (2 * S.toSchur.dim * o * o) + 1) + qmix
  let gap := S.gap
  S.toSchur.packOk σ && S.shapeW P CL sr &&
    co.all (S.rowOkW σ X g gap W o wb (packs o wb S.toSchur.dim W) co)

end SparseData

/-! ### The native gates -/

/-- The representative of a triple, `repT` of `SchurReplay`. -/
def repTz (t : Z3) : Z3 := if pos3 t then t else negT t

namespace SparseData

variable (S : SparseData)

/-- `scalarsOk` of `SchurReplay`. -/
def scalarsOkF : Bool :=
  decide (0 < S.D ∧ S.c.1 * 2 = 2 * (S.D : Int) ∧ S.c.2.1 * 3 = 2 * (S.D : Int) ∧
    S.c.2.2 * 5 = 2 * (S.D : Int) ∧ 0 ≤ S.ν ∧ 0 ≤ S.N ∧ 0 < S.α ∧
    S.d ≤ S.ν * S.N ^ 2 - S.Hs / 2 ∧ S.α < S.d ∧ 0 ≤ S.Fhi ∧
    (S.Fhi : Rat) * piHi ^ 2 ≤ ((S.D : Rat) * S.N) ^ 2 ∧
    ((S.D : Rat) * S.N) ^ 2 < ((S.Flo : Rat) + 1) * piLo ^ 2)

/-- `repsOk` of `SchurReplay`. -/
def repsOkF : Bool :=
  S.reps.all (fun t => decide (t ≠ (0, 0, 0)) && pos3 t) && decide S.reps.Nodup

/-- `rowsOk` of `SchurReplay`. -/
def rowsOkF : Bool :=
  S.rows.all (fun r => decide (r.1 ≠ (0, 0, 0) ∧ qdot (mulT S.c r.1) r.2 = 0)) &&
    decide ((S.rows.map Prod.fst).Pairwise fun a b => a ≠ b ∧ a ≠ negT b)

/-- `rootsOk` of `SchurReplay`. -/
def rootsOkF : Bool :=
  decide (S.roots.length = S.rows.length) &&
    (S.rows.zip S.roots).all (fun x => decide (0 ≤ x.2.1 ∧ (nsqT S.c x.1.1 : Rat) ≤ x.2.1 ^ 2 ∧
      0 ≤ x.2.2 ∧ qsq x.1.2 ≤ x.2.2 ^ 2)) &&
    decide (piHi / S.D * (S.roots.map fun s => s.1 * s.2).sum ≤ S.Hs)

/-- `completeOk` of `SchurReplay`. -/
def completeOkF : Bool :=
  decide (S.Flo < S.c.1 ^ 2 * ((S.box.1 : Int) + 1) ^ 2 ∧
    S.Flo < S.c.2.1 ^ 2 * ((S.box.2.1 : Int) + 1) ^ 2 ∧
    S.Flo < S.c.2.2 ^ 2 * ((S.box.2.2 : Int) + 1) ^ 2) &&
  (ints S.box.1).all fun x => (ints S.box.2.1).all fun y => (ints S.box.2.2).all fun z =>
    decide (Module (x, y, z) → (x, y, z) ≠ (0, 0, 0) → nsqT S.c (x, y, z) ≤ S.Flo →
      repTz (x, y, z) ∈ S.reps)

/-- `gatesOk` with the integer rows computed once. -/
def gatesOkFast : Bool :=
  let R := S.rowsD
  S.scalarsOkF && S.repsOkF && S.rowsOkF && S.rootsOkF && S.completeOkF &&
    S.reps.all (fun r => decide (nsqT S.c r ≤ S.Flo)) &&
    (List.finRange S.k).all fun p => (S.mergedW R p).all fun x => !ltZ S.Fhi x.N || ltZ S.Flo x.N

end SparseData

end Navier.Stokes3Analytic.SchurSparse
