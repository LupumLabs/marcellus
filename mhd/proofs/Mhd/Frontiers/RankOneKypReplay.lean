/-! Small reflective checker for cost-indexed covers. All grid calculations reduce in the kernel. -/

namespace Mhd.RankOneKypReplay

structure Span where
  lo : Nat
  hi : Nat

def Span.add (p q : Span) : Span := ⟨p.lo + q.lo, p.hi + q.hi⟩
def Span.sub (p q : Span) : Span := ⟨p.lo - q.hi, p.hi - q.lo⟩
def Span.scale (p : Span) (k : Nat) : Span := ⟨p.lo * k, p.hi * k⟩
def Span.mul (p q : Span) : Span := ⟨p.lo * q.lo, p.hi * q.hi⟩
def Span.sq (p : Span) := p.mul p
def pt (n : Nat) : Span := ⟨n, n⟩

/-- An enclosure for a difference. Split into positive and negative parts
before squaring so a cell crossing zero keeps a zero lower bound. -/
structure Signed where
  pos : Span
  neg : Span

def Signed.plus (x : Signed) := x.pos.sub x.neg
def Signed.minus (x : Signed) := x.neg.sub x.pos
def Signed.sq (x : Signed) := x.plus.sq.add x.minus.sq
def Signed.mul (x : Signed) (w : Span) : Signed := ⟨x.plus.mul w, x.minus.mul w⟩

def Signed.add (x y : Signed) : Signed := ⟨x.pos.add y.pos, x.neg.add y.neg⟩
def Signed.sub (x y : Signed) : Signed := ⟨x.pos.add y.neg, x.neg.add y.pos⟩
def lift (x : Span) : Signed := ⟨x, pt 0⟩

/-- Grid units are 1/10000. V and T are translated by 5000 and 5000. -/
structure Box where
  a : Span
  b : Span
  r : Span
  x : Span
  z : Span
  v : Span
  t : Span

def Box.y (c : Box) := (pt 5000).sub c.t
def Box.w (c : Box) : Signed := ⟨c.v, pt 5000⟩
def Box.g (c : Box) := (c.r.mul ((pt 70000).sub (c.r.scale 5))).scale 3

/-- The corresponding diagonals sum to U and V. Nonnegativity bounds
each diagonal by the smaller of its own ceiling and the shared one. A shared
ceiling below the floor of a diagonal leaves no value. -/
def minor (x y z u v : Signed) : Bool :=
  decide (x.pos.hi < x.neg.lo) || decide (y.pos.hi < y.neg.lo) ||
    decide (u.pos.hi < u.neg.lo) || decide (v.pos.hi < v.neg.lo) ||
    decide (u.plus.hi < x.plus.lo) || decide (v.plus.hi < y.plus.lo) ||
    decide (min x.plus.hi u.plus.hi * min y.plus.hi v.plus.hi < z.sq.lo)

def coupled (cap : Nat) (c : Box) (r : Span) (x y z : Signed) : Bool :=
  let rz := (r.mul c.z).scale (10000000 * cap)
  let u := Signed.mk rz ((pt (500000000000000 * cap)).add (c.g.mul (c.z.sq.add c.w.sq)))
  let v := Signed.mk (pt (700000000000000 * cap)) (rz.add ((c.g.mul c.y.sq).scale 2))
  minor x y z u v

/-- Clearing by cap · 10000⁴ / 40 removes the division in the penalty. -/
def check14 (cap : Nat) (c : Box) (r : Span) : Bool :=
  let d := (Signed.mk (c.z.scale 10000) (c.a.mul c.x)).mul (r.scale (1000 * cap))
  let x := d.sub (lift ((pt (250000000000000 * cap)).add (c.g.mul c.z.sq)))
  let y := Signed.mk (pt (350000000000000 * cap))
    ((((c.b.mul c.y).mul r).scale (1000 * cap)).add (c.g.mul c.y.sq))
  let e := (Signed.mk (c.b.mul c.z) (c.y.scale 10000)).sub (c.w.mul c.a)
  let z := (e.mul (r.scale (500 * cap))).add (lift (c.g.mul (c.z.mul c.y)))
  coupled cap c r x y z

def check23 (cap : Nat) (c : Box) (r : Span) : Bool :=
  let x := Signed.mk (((c.a.mul c.x).mul r).scale (1000 * cap))
    ((pt (250000000000000 * cap)).add (c.g.mul c.w.sq))
  let d := (Signed.mk (c.z.scale 10000) (c.b.mul c.y)).mul (r.scale (1000 * cap))
  let y := (Signed.mk (pt (350000000000000 * cap)) (c.g.mul c.y.sq)).sub d
  let e := (Signed.mk (c.a.mul c.z) (c.x.scale 10000)).sub (c.w.mul c.b)
  let z := (e.mul (r.scale (500 * cap))).add (c.w.mul (c.g.mul c.y))
  coupled cap c r x y z

def budget (cap : Nat) (c : Box) : Bool :=
  let yz := c.r.mul (c.z.sq.add c.w.sq)
  decide (100000000000000 * cap < ((c.r.mul (yz.add (c.y.sq.scale 20000))).scale 3).lo)

def leaf (cap : Nat) (c : Box) (d : Nat) : Bool :=
  match d with
  | 7 => check14 cap c ⟨10000, 10000⟩
  | 8 => check23 cap c ⟨10000, 10000⟩
  | 9 => check14 cap c c.r
  | 10 => check23 cap c c.r
  | 11 => budget cap c
  | _ => false

def Span.half (p : Span) (high : Bool) : Span :=
  let cut := (p.lo + p.hi) / 2
  if high then ⟨cut, p.hi⟩ else ⟨p.lo, cut⟩

def child (c : Box) (d : Nat) (high : Bool) : Box :=
  match d with
  | 0 => {c with a := c.a.half high}
  | 1 => {c with b := c.b.half high}
  | 2 => {c with r := c.r.half high}
  | 3 => {c with x := c.x.half high}
  | 4 => {c with z := c.z.half high}
  | 5 => {c with v := c.v.half high}
  | _ => {c with t := c.t.half high}

/-- Read one subtree from the low end of a hexadecimal word. Digits 0..6
are midpoint splits, 7..11 are leaves. Zero signals failure. -/
def replay (cap : Nat) : Nat → Box → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, c, n =>
    let d := n % 16
    if d < 7 then
      let k := replay cap fuel (child c d false) (n / 16)
      if k = 0 then 0 else replay cap fuel (child c d true) k
    else if leaf cap c d then n / 16 else 0

/-- Bound the cost of each conversion by joining independently checked subtrees. -/
inductive Covered (cap : Nat) : Box → Prop
  | chunk {c} (word : Nat) (checked : replay cap 48 c word = 1) : Covered cap c
  | split {c} (axis : Nat) (low : Covered cap (child c axis false))
      (high : Covered cap (child c axis true)) : Covered cap c

def root : Box :=
  ⟨⟨2500, 22500⟩, ⟨3000, 22500⟩, ⟨10000, 14000⟩, ⟨1000, 10000⟩,
    ⟨5000, 7000⟩, ⟨0, 10000⟩, ⟨0, 4400⟩⟩

end Mhd.RankOneKypReplay
