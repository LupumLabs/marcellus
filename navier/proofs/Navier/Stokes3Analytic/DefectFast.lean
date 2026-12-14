import Navier.Stokes3Analytic.DefectRef
import Navier.Stokes3Analytic.DefectLimb

/-! The fast checker of the per-cell Bernstein defect bound, without Mathlib.

`buildFrame B` is the Lean `Frame::new` of `kernel.rs`: the preflight refuses no rows, `2 R >=
2^32`, a zero row, `3 |n_a| >= 2^28` on a row, a box above `2^26` points and, beyond `kernel.rs`,
a row that is not a positive representative (`positive`, the sign convention of `bernstein.rs`).
The frame admits at most `2^24` pairs and `2^15` outputs. Near the pair limit, an unordered-row
count checks the budget before allocating the dense box. The box of reach `2 max |l_a|` numbers
distinct rows, then admitted pair sums in the order of `pairsL`, stopping at either limit.
A second pass over the admitted pairs puts each into the bucket of its output
(`bucket`), and `rowsOf` gives each output its row (or `R`). The frame keeps the record, the waves
of the signed inputs as words and, per output, its frequency, its row and its pairs (`OutF`,
`PairE` with two `UInt32` fields). `buildFrame` returns the frame only when its checks pass
(`Frame.ok`): `look` inverts the numbering on the outputs, every row lands on an output that
names it, an output with a row names that row, one without has a pair, and every pair lands on
an output with its sum. These checks, not the construction, carry `DefectFastSound.lean`.

Per cell `decodeCell` reads the `21 R` mantissas with `rdI64` and splits `y = ± C(6, k) m` into
three limbs per component (`split3`). Per output `dvecLoop` forms the four limbs of `d = n(q) . y_p`
for every pair and `i < 7` (`dot4`), and `slotLoop` sums, for one `j` and the three components at
once, `d_(p,q,i) y_(q,j-i,a)` over the pairs and `j - 6 <= i <= min j 6`: a first-order
tail-recursive loop whose eighteen column words are explicit `UInt64` parameters, flushed into
`Int` (`fold6`) after every `K = 1560` pairs, as `21 K 2^48 < 2^63`. The projection, `T`, `E` and
the 13 sums follow `checkCellRef`, except that the rounded slot bound is `slotUF`, the same
`ceil (2^32 slotBound)` over the integer common denominator of `slotPoly` and the pinned `pi`
(so at least `slotU`), and the outputs come in the frame's order. The preflight also asks `h > 0`
and `sigma > 0`, the checks `|n(l)|^2 > 0` per output. The bytes are the record's own
(`F.record.bytes`, the buffer `decode` was given), so no lemma ties `decode`'s output to its input.
`cellSumsFast` gives the six `pi`-free sums of `cellSumsRef`. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

/-! ### The frame -/

/-- Rust's total retained pair limit. -/
def defectPairLimit : Nat := 2 ^ 24

/-- Rust's total output row limit. -/
def defectOutputLimit : Nat := 2 ^ 15

/-- An ordered signed pair. -/
structure PairE where
  p : UInt32
  q : UInt32
  deriving Inhabited

/-- The packed pair. -/
def mkPair (pq : Nat × Nat) : PairE := ⟨pq.1.toUInt32, pq.2.toUInt32⟩

/-- An output: its frequency, its row (`R` when none) and its pairs. -/
structure OutF where
  key : Z3
  row : Nat
  pairs : Array PairE
  deriving Inhabited

/-- The cell-independent data. -/
structure Frame where
  record : BRecord
  waves : Array W3
  outs : Array OutF

/-- The dense box `|l_a| <= r_a`. -/
structure Box where
  r0 : Nat
  r1 : Nat
  r2 : Nat

/-- The number of points. -/
def Box.size (bx : Box) : Nat := (2 * bx.r0 + 1) * (2 * bx.r1 + 1) * (2 * bx.r2 + 1)

/-- The position of `l`, or `none` outside the box. -/
def Box.pos (bx : Box) (l : Z3) : Option Nat :=
  if l.1.natAbs ≤ bx.r0 ∧ l.2.1.natAbs ≤ bx.r1 ∧ l.2.2.natAbs ≤ bx.r2 then
    some (((l.1 + bx.r0).toNat * (2 * bx.r1 + 1) + (l.2.1 + bx.r1).toNat) * (2 * bx.r2 + 1) +
      (l.2.2 + bx.r2).toNat)
  else none

/-- Number a candidate within the output limit. The dense table holds `1 + o`
at the position of output `o`. Input rows must each have a fresh position. -/
def number (bx : Box) (st : Array Nat × Array Z3) (l : Z3) (inputRow : Bool) :
    Option (Array Nat × Array Z3) := do
  let ps ← bx.pos l
  let (tbl, ks) := st
  if tbl.getD ps 0 != 0 then
    if inputRow then none else some st
  else if defectOutputLimit ≤ ks.size then none
  else some (tbl.set! ps (ks.size + 1), ks.push l)

/-- The output of `l` by the table. -/
def look (bx : Box) (tbl : Array Nat) (l : Z3) : Nat :=
  match bx.pos l with
  | some ps => tbl.getD ps 0 - 1
  | none => 0

/-- The words of a wave. -/
def mkW (n : Z3) : W3 := ⟨wrap n.1, wrap n.2.1, wrap n.2.2⟩

namespace BRecord

variable (B : BRecord)

/-- Twice the largest `|l_a|` over the rows. -/
def reach (a : Nat) : Nat := B.rows.foldl (fun m l => max m (2 * (cmp l a).natAbs)) 0

/-- The box of the pair sums. -/
def box : Box := ⟨B.reach 0, B.reach 1, B.reach 2⟩

/-- The sum of an ordered signed pair. -/
def pkey (pq : Nat × Nat) : Z3 := add3 (B.sig pq.1) (B.sig pq.2)

/-- A fold over the admitted pairs, in the order of `pairsL`. -/
def pairFold {α : Type} (f : α → Nat × Nat → α) (init : α) : α :=
  (List.range (2 * B.R)).foldl (fun acc p =>
    (List.range (2 * B.R)).foldl (fun acc q => if B.pairOk p q then f acc (p, q) else acc) acc) init

/-- Count unordered nonparallel input-row pairs only when the row count can
exceed the budget. For such a pair, opposite sign choices yield opposite
nonzero sums and exactly two positive sums. Both orderings are retained,
so each unordered pair contributes four entries to `pairsL`. -/
def pairInventoryFits : Bool :=
  if 2 * B.R * (B.R - 1) ≤ defectPairLimit then true else
    ((List.range B.R).foldlM (m := Option) (fun count p =>
      (List.range' (p + 1) (B.R - (p + 1))).foldlM (fun count q =>
        if parallel (B.row p) (B.row q) then some count
        else if defectPairLimit ≤ count then none
        else some (count + 4)) count) 0).isSome

/-- Retain keys and a pair tally after `buildFrame` checks the preflight,
leaving pair storage to the second pass of a successfully numbered frame. -/
private def numberFrame : Option (Array Nat × Array Z3) := do
  if recordRowLimit < B.R then none else
  if !B.pairInventoryFits then none else
  let bx := B.box
  let input ← B.rows.toList.foldlM (fun st l => number bx st l true) (Array.replicate bx.size 0, #[])
  let indices := List.range (2 * B.R)
  let (output, _) ← indices.foldlM (fun st p =>
    indices.foldlM (fun (numbering, count) q =>
      if B.pairOk p q then
        if defectPairLimit ≤ count then none else
        (number bx numbering (B.pkey (p, q)) false).map fun next => (next, count + 1)
      else some (numbering, count)) st) (input, 0)
  pure output

/-- Put a pair into the bucket of its output, checking that the output has its sum. -/
def bucket (lk : Z3 → Nat) (ks : Array Z3) (st : Array (Array PairE) × Bool) (pq : Nat × Nat) :
    Array (Array PairE) × Bool :=
  match st with
  | (bk, ok) =>
    let l := B.pkey pq
    let o := lk l
    (bk.modify o (·.push (mkPair pq)), ok && decide (o < ks.size) && decide (ks.getD o (0, 0, 0) = l))

/-- The row of each of `n` outputs, `R` when none. -/
def rowsOf (lk : Z3 → Nat) (n : Nat) : Array Nat :=
  (List.range B.R).foldl (fun a r => a.set! (lk (B.row r)) r) (Array.replicate n B.R)

/-- The preflight. -/
def pre : Bool :=
  decide (0 < B.R) && decide (2 * B.R < 4294967296) &&
    B.rows.all (fun l => decide (l ≠ (0, 0, 0)) &&
      (List.range 3).all fun b => decide (3 * (cmp (wave l) b).natAbs < 268435456)) &&
    decide (B.box.size ≤ 67108864) && decide (0 < B.h) && decide (0 < sigmaQ B.e B.d) &&
    B.rows.all positive

end BRecord

/-- The checks of a frame, for the output map `lk`. -/
def Frame.ok (F : Frame) (lk : Z3 → Nat) : Bool :=
  (List.range F.outs.size).all (fun o => decide (lk (F.outs.getD o default).key = o)) &&
    (List.range F.record.R).all (fun r =>
      decide (lk (F.record.row r) < F.outs.size) && decide ((F.outs.getD (lk (F.record.row r)) default).row = r)) &&
    F.outs.all fun e => decide (0 < nn e.key) &&
      if e.row < F.record.R then decide (F.record.row e.row = e.key) else decide (0 < e.pairs.size)

/-- The frame of a record, or `none` on a failed preflight or check. -/
def buildFrame (B : BRecord) : Option Frame :=
  if B.pre then
    match B.numberFrame with
    | none => none
    | some (table, ks) =>
      let lk := look B.box table
      let bo := B.pairFold (B.bucket lk ks) (Array.replicate ks.size #[], true)
      let ri := B.rowsOf lk ks.size
      let outs := Array.ofFn (n := ks.size) fun o => (⟨ks[o], ri.getD o B.R, bo.1.getD o #[]⟩ : OutF)
      let F : Frame := ⟨B, Array.ofFn (n := 2 * B.R) fun i => mkW (wave (B.sig i)), outs⟩
      if bo.2 && F.ok lk then some F else none
  else none

/-! ### The cell -/

/-- The mantissas and the limbs of `y` per component of one cell. -/
structure Cell where
  ms : Array Int
  y0 : Array L3
  y1 : Array L3
  y2 : Array L3

/-- The mantissa of control `6 c + k`, row `r`, component `a`, by the word reader. -/
def mantW (B : ByteArray) (R : BRecord) (c k r a : Nat) : Int :=
  sval (rdI64 B (R.ctrl + 8 * (3 * ((6 * c + k) * R.R + r) + a)))

/-- The limbs of `y_(i,k,b)` at `7 i + k`. -/
def yLimbs (R : BRecord) (ms : Array Int) (b : Nat) : Array L3 :=
  Array.ofFn (n := 14 * R.R) fun x =>
    split3 (R.sgn (x.1 / 7) * (b6 (x.1 % 7) * ms.getD (21 * R.base (x.1 / 7) + 7 * b + x.1 % 7) 0))

/-- Cell `c`: the mantissa of row `r`, component `a`, control `k` at `21 r + 7 a + k`. -/
def decodeCell (B : @& ByteArray) (R : BRecord) (c : Nat) : Cell :=
  let ms := Array.ofFn (n := 21 * R.R) fun x => mantW B R c (x.1 % 7) (x.1 / 21) (x.1 / 7 % 3)
  ⟨ms, yLimbs R ms 0, yLimbs R ms 1, yLimbs R ms 2⟩

/-- The limbs of `d = n . y_p` at limb row `b = 7 p + i`. -/
def dent (n : W3) (C : @& Cell) (b : Nat) : D4 :=
  dot4 n (C.y0.getD b default) (C.y1.getD b default) (C.y2.getD b default)

/-- `acc` followed by the limbs of `d_(p,q,i)` of pairs `t, t + 1, ...`, at `7 t + i`. -/
def dvecLoop (W : @& Array W3) (C : @& Cell) (P : @& Array PairE) (t : Nat) (acc : Array D4) :
    Array D4 :=
  if t < P.size then
    let e := P.getD t default
    let n := W.getD e.q.toNat default
    let b := 7 * e.p.toNat
    dvecLoop W C P (t + 1) (((((((acc.push (dent n C b)).push (dent n C (b + 1))).push
      (dent n C (b + 2))).push (dent n C (b + 3))).push (dent n C (b + 4))).push
        (dent n C (b + 5))).push (dent n C (b + 6)))
  else acc
termination_by P.size - t

/-- The limbs of `d_(p,q,i)` of pair `t` at `7 t + i`. -/
def dvec (W : @& Array W3) (C : @& Cell) (P : @& Array PairE) : Array D4 :=
  dvecLoop W C P 0 (Array.emptyWithCapacity (7 * P.size))

/-! ### The slot loop -/

/-- Pairs per flush window. -/
def K : Nat := 1560

/-- The value of six columns. -/
@[inline] def fold6 (c0 c1 c2 c3 c4 c5 : UInt64) : Int :=
  sval c0 + 16777216 * sval c1 + 281474976710656 * sval c2 + 4722366482869645213696 * sval c3 +
    79228162514264337593543950336 * sval c4 + 1329227995784915872903807060280344576 * sval c5

/-- The three sums `Z_(j,a)` of an output: `z_a` plus the columns `a0..a5`, `b0..b5`, `c0..c5`
plus `sum d_(t,i) y_(q_t, j - i, a)` over the rest of pair `t` (limb rows `di < de`, `yi` the
row of `y`) and the pairs after it, for `i` from `lo` to `hi`; `w` pairs are in the window. -/
def slotLoop (D : @& Array D4) (Y0 Y1 Y2 : @& Array L3) (P : @& Array PairE) (j lo hi t di de yi w : Nat)
    (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c0 c1 c2 c3 c4 c5 : UInt64) (z0 z1 z2 : Int) :
    Int × Int × Int :=
  if di < de then
    let d := D.getD di default
    let u := Y0.getD yi default
    let v := Y1.getD yi default
    let x := Y2.getD yi default
    slotLoop D Y0 Y1 Y2 P j lo hi t (di + 1) de (yi - 1) w
      (a0 + d.l0 * u.l0) (a1 + d.l0 * u.l1 + d.l1 * u.l0) (a2 + d.l0 * u.l2 + d.l1 * u.l1 + d.l2 * u.l0)
      (a3 + d.l1 * u.l2 + d.l2 * u.l1 + d.l3 * u.l0) (a4 + d.l2 * u.l2 + d.l3 * u.l1) (a5 + d.l3 * u.l2)
      (b0 + d.l0 * v.l0) (b1 + d.l0 * v.l1 + d.l1 * v.l0) (b2 + d.l0 * v.l2 + d.l1 * v.l1 + d.l2 * v.l0)
      (b3 + d.l1 * v.l2 + d.l2 * v.l1 + d.l3 * v.l0) (b4 + d.l2 * v.l2 + d.l3 * v.l1) (b5 + d.l3 * v.l2)
      (c0 + d.l0 * x.l0) (c1 + d.l0 * x.l1 + d.l1 * x.l0) (c2 + d.l0 * x.l2 + d.l1 * x.l1 + d.l2 * x.l0)
      (c3 + d.l1 * x.l2 + d.l2 * x.l1 + d.l3 * x.l0) (c4 + d.l2 * x.l2 + d.l3 * x.l1) (c5 + d.l3 * x.l2)
      z0 z1 z2
  else if t + 1 < P.size then
    let db := 7 * (t + 1)
    let yi' := 7 * (P.getD (t + 1) default).q.toNat + j - lo
    if w + 1 < K then
      slotLoop D Y0 Y1 Y2 P j lo hi (t + 1) (db + lo) (db + hi + 1) yi' (w + 1)
        a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c0 c1 c2 c3 c4 c5 z0 z1 z2
    else
      slotLoop D Y0 Y1 Y2 P j lo hi (t + 1) (db + lo) (db + hi + 1) yi' 0
        0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (z0 + fold6 a0 a1 a2 a3 a4 a5)
        (z1 + fold6 b0 b1 b2 b3 b4 b5) (z2 + fold6 c0 c1 c2 c3 c4 c5)
  else (z0 + fold6 a0 a1 a2 a3 a4 a5, z1 + fold6 b0 b1 b2 b3 b4 b5, z2 + fold6 c0 c1 c2 c3 c4 c5)
termination_by (P.size - t, de - di)

/-- `(Z_(j,0), Z_(j,1), Z_(j,2))` of an output, from its `dvec`. -/
def slotZ (D : @& Array D4) (C : @& Cell) (P : @& Array PairE) (j : Nat) : Int × Int × Int :=
  if 0 < P.size then
    slotLoop D C.y0 C.y1 C.y2 P j (j - 6) (min j 6) 0 (j - 6) (min j 6 + 1)
      (7 * (P.getD 0 default).q.toNat + j - (j - 6)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  else (0, 0, 0)

/-! ### Outputs and the verdict -/

/-- `T` of the output with row `r`. -/
def tF (R : BRecord) (C : Cell) (r j a : Nat) : Int :=
  if r < R.R then derivL (fun k => C.ms.getD (21 * r + 7 * a + k) 0) j else 0

/-- `E` of the output with row `r`. -/
def eF (R : BRecord) (C : Cell) (r j a : Nat) : Int :=
  if r < R.R then elevL (fun k => C.ms.getD (21 * r + 7 * a + k) 0) j - b12 j * R.mant 0 0 r a
  else 0

/-- `(Zp, T, E)` of an output, `j`-major, as `slots`. -/
def outSlots (F : @& Frame) (C : @& Cell) (o : @& OutF) : List (List (Int × Int × Int)) :=
  let D := dvec F.waves C o.pairs
  let l := o.key
  let w := wave l
  let n2 := nn l
  (List.range 13).map fun j =>
    let r := slotZ D C o.pairs j
    let zs := [r.1, r.2.1, r.2.2]
    let zn := sumR 3 fun b => cmp w b * zs.getD b 0
    (List.range 3).map fun a => (n2 * zs.getD a 0 - cmp w a * zn, tF F.record C o.row j a, eF F.record C o.row j a)

/-- `pi`'s pinned numerators: `piLo = PL/10^20`, `piHi = (PL + 1)/10^20`. -/
def piL : Nat := 314159265358979323846

/-- The integer form of `slotBound (slotPoly h σ n2 x)` over the common denominator `M`, for
`h = hn/hd`, `σ = sn/sd`: the bound is `(|cA T + cB Zp + cG E| + cZ |Zp| + cE |E|)/M`. -/
structure SlotK where
  cA : Int
  cB : Int
  cG : Int
  cZ : Nat
  cE : Nat
  M : Nat

/-- The constants of an output with `|n|^2 = n2`. -/
def slotK (h σ : Rat) (n2 : Nat) : SlotK :=
  let hn := h.num.toNat
  let sn := σ.num.toNat
  ⟨((6 * h.den * σ.den * 15 * n2 * 4500 * 10 ^ 40 : Nat) : Int),
    ((sn * piL * hn * 4500 * 10 ^ 20 : Nat) : Int), ((n2 * n2 * piL * piL * hn * σ.den * 15 : Nat) : Int),
    sn * hn * 4500 * 10 ^ 20, 2 * n2 * n2 * (piL + 1) * hn * σ.den * 15,
    hn * σ.den * 15 * n2 * 4500 * 10 ^ 40⟩

/-- `ceil (2^32 bound)` by integers: `(2^32 N + M - 1)/M`, at least `slotU`. -/
def slotUF (k : SlotK) (x : Int × Int × Int) : Nat :=
  let N := (k.cA * x.2.1 + k.cB * x.1 + k.cG * x.2.2).natAbs + k.cZ * x.1.natAbs + k.cE * x.2.2.natAbs
  (4294967296 * N + k.M - 1) / k.M

/-- The 13 sums `sum_a U^2` of one output. -/
def outU (h σ : Rat) (l : Z3) (sl : List (List (Int × Int × Int))) : List Nat :=
  let k := slotK h σ (nn l).toNat
  (List.range 13).map fun j => ((sl.getD j []).map fun x => slotUF k x ^ 2).sum

/-- The 13 sums `sum_(l, a) U^2` of cell `c`. -/
def cellAcc (F : @& Frame) (c : Nat) : List Nat :=
  let C := decodeCell F.record.bytes F.record c
  let σ := sigmaQ F.record.e F.record.d
  F.outs.foldl (fun acc o => List.zipWith (· + ·) acc (outU F.record.h σ o.key (outSlots F C o)))
    (List.replicate 13 0)

/-- The verdict of `checkCellRef` from the 13 sums. -/
def cellVerdict (R : BRecord) (c : Nat) (acc : List Nat) : Bool :=
  let σ := sigmaQ R.e R.d
  let ε := R.epsC c
  decide (c < R.cells) && decide (0 ≤ ε) && R.solOk c &&
    (List.range 13).all fun j =>
      decide (2 * problem.vol * (σ * σ) * ((acc.getD j 0 : Nat) : Rat) ≤
        ε * ε * ((b12 j : Rat) * (b12 j : Rat)) * (2 : Rat) ^ 64)

/-- The fast checker of cell `c`. -/
def checkCellFast (F : @& Frame) (c : Nat) : Bool :=
  if c < F.record.cells then cellVerdict F.record c (cellAcc F c) else false

/-- The six `pi`-free sums of `cellSumsRef`, by the fast slots. -/
def cellSumsFast (F : @& Frame) (c : Nat) : List (Rat × Rat × Rat × Rat × Rat × Rat) :=
  let C := decodeCell F.record.bytes F.record c
  let tb := F.outs.toList.map fun o => (o.key, outSlots F C o)
  (List.range 13).map fun j =>
    tb.foldl (fun acc ls =>
      let n2 : Rat := nn ls.1
      (ls.2.getD j []).foldl (fun acc x =>
        let z : Rat := x.1
        let t : Rat := x.2.1
        let e : Rat := x.2.2
        (acc.1 + z * z / (n2 * n2), acc.2.1 + z * t / n2, acc.2.2.1 + z * e,
          acc.2.2.2.1 + t * t, acc.2.2.2.2.1 + t * e * n2, acc.2.2.2.2.2 + e * e * (n2 * n2))) acc)
      (0, 0, 0, 0, 0, 0)

end Navier.Stokes3Analytic.BernsteinDefect

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.checkCellFast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.checkCellFast

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.buildFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.buildFrame
