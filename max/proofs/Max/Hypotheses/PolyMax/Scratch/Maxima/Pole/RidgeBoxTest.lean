import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxRange

/-! # An interval test for a six-site angular equation

Use one pole, with index 2. Keep the other five terms separate to avoid
the cancellation of the pole against itself in the angular derivative.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxTest

open RidgeBoxRange

set_option autoImplicit false

/-- The two coordinates and the charge of one site. -/
structure Site (α : Type) where
  a : α
  c : α
  q : α

/-- Angular field, its two derivatives, and the horizontal component of the field. -/
structure Row (α : Type) where
  b : α
  dx : α
  dy : α
  f : α

instance {α : Type} [Add α] : Add (Row α) :=
  ⟨fun r s => ⟨r.b + s.b, r.dx + s.dx, r.dy + s.dy, r.f + s.f⟩⟩

def radius {α : Type} [Add α] [Mul α] [Sub α] (x y : α) (p : Site α) : α :=
  (x - p.a) * (x - p.a) + (y - p.c) * (y - p.c)

/-- One summand. The centre of rotation is (h,k). -/
def term {α : Type} [Add α] [Mul α] [Sub α] (inv sqr : α → α)
    (x y h k : α) (p : Site α) : Row α :=
  let u := x - p.a
  let v := y - p.c
  let R := inv (radius x y p)
  let w := p.q * (R * sqr R)
  let L := (x - h) * (k - p.c) + (k - y) * (h - p.a)
  let D := (L + L + L) * R
  ⟨w * L, w * (k - p.c - u * D), w * (p.a - h - v * D), w * u⟩

/-- Sum of the five sites other than the pole. -/
def total {α : Type} [Add α] (f : Fin 6 → Row α) : Row α :=
  f 0 + f 1 + f 3 + f 4 + f 5

def bracket (n : ℤ) : Band := ⟨n, n + 1⟩

/-- Scaled integer enclosures of the six sites and charges. -/
def data : Fin 6 → Site Band :=
  ![⟨bracket 668473753, bracket (-1336947508), bracket (-3076846414)⟩,
    ⟨bracket 2141307691, bracket 214130769, bracket (-6688802551)⟩,
    ⟨bracket (-1183624301), bracket 753215463, bracket 509652550⟩,
    ⟨bracket 3507512934, bracket (-1753756468), bracket 30505649166⟩,
    ⟨bracket 14118851522, bracket (-9883196066), bracket 91434257720⟩,
    ⟨bracket 14609509454, bracket (-9739672970), bracket 90790924505⟩]

def xBounds : Band := ⟨-32768, 402653184⟩
def yBounds : Band := ⟨-100663296, 100663296⟩

def valid (X Y : Band) (i : Fin 6) : Bool :=
  decide (0 < (radius X Y (data i)).lo)

/-- Certify positive angular and vertical derivatives, positivity of
the recovered charge and the three relevant boundary tests. -/
def good (X Y : Band) : Bool :=
  let h := (data 2).a
  let k := (data 2).c
  let r := fun i => term recip root X Y h k (data i)
  let z := total r
  valid X Y 0 && valid X Y 1 && valid X Y 2 &&
  valid X Y 3 && valid X Y 4 && valid X Y 5 &&
  decide (0 < z.dy.lo) && decide (0 < ((k - Y) * z.dx + (X - h) * z.dy).lo) &&
  decide (z.f.hi < 0) &&
  (decide (yBounds.lo < Y.lo) || decide (z.b.hi < 0)) &&
  (decide (Y.hi < yBounds.hi) || decide (0 < z.b.lo)) &&
  (decide (X.hi < xBounds.hi) || decide (z.b.hi < 0) || decide (0 < z.b.lo) ||
    decide ((z.f + (r 2).f).hi < 0))

def lower (X : Band) : Band := ⟨X.lo, (X.lo + X.hi) / 2⟩
def upper (X : Band) : Band := ⟨(X.lo + X.hi) / 2, X.hi⟩

/-- Subdivide along a longer edge, stopping when all tests pass.
The natural number bounds the depth of any branch. -/
def check : ℕ → Band → Band → Bool
  | 0, X, Y => good X Y
  | n + 1, X, Y =>
    good X Y ||
      if Y.hi - Y.lo < X.hi - X.lo then
        check n (lower X) Y && check n (upper X) Y
      else
        check n X (lower Y) && check n X (upper Y)

private theorem subdivide {x : ℝ} {X : Band} (hx : Covers X x) :
    Covers (lower X) x ∨ Covers (upper X) x := by
  rcases le_total (x * scale) (((X.lo + X.hi) / 2 : ℤ) : ℝ) with h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr ⟨h, hx.2⟩

theorem check_sound {x y : ℝ} {n : ℕ} {X Y : Band}
    (h : check n X Y = true) (hx : Covers X x) (hy : Covers Y y) :
    ∃ A B : Band, Covers A x ∧ Covers B y ∧ good A B = true := by
  induction n generalizing X Y with
  | zero => exact ⟨X, Y, hx, hy, h⟩
  | succ n ih =>
    rw [check, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨X, Y, hx, hy, h⟩
    split at h <;> rw [Bool.and_eq_true] at h
    · exact (subdivide hx).elim (fun l => ih h.1 l hy) (fun r => ih h.2 r hy)
    · exact (subdivide hy).elim (ih h.1 hx) (ih h.2 hx)

private theorem check_x {X Y : Band} {n : ℕ} (w : Y.hi - Y.lo < X.hi - X.lo)
    (l : check n (lower X) Y = true) (r : check n (upper X) Y = true) :
    check (n + 1) X Y = true := by
  rw [check, if_pos w, l, r, Bool.and_true, Bool.or_true]

private theorem check_y {X Y : Band} {n : ℕ} (w : ¬ Y.hi - Y.lo < X.hi - X.lo)
    (l : check n X (lower Y) = true) (r : check n X (upper Y) = true) :
    check (n + 1) X Y = true := by
  rw [check, if_neg w, l, r, Bool.and_true, Bool.or_true]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 4096 in
theorem certified : check 20 xBounds yBounds = true := by
  apply check_x (by decide) <;> apply check_x (by decide) <;> apply check_y (by decide)
  all_goals apply check_x (by decide) <;> apply check_y (by decide)
  all_goals as_aux_lemma => decide +kernel

end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxTest
