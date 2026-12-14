import Max.Arithmetic.FourLogMinors

/-!
. Saturate two integral generators of a rational plane.

Split off the primitive part of the first column using a Bézout row.
Project the second into the kernel of that row and split once more.
The two positive factors multiply to the original six-minor content.
-/

namespace Max.Arithmetic.FourLogSaturation

open FourLogProjection FourLogDescent FourLogMinors

set_option autoImplicit false

/-- Membership after clearing a common denominator. -/
def InPlane (p q z : Vector4) : Prop :=
  ∃ n x y : ℤ, n ≠ 0 ∧ ∀ i, n * z i = combine p q x y i

def Independent (p q : Vector4) : Prop := ∃ i j, minor p q i j ≠ 0

instance (p q : Vector4) : Decidable (Independent p q) := by
  unfold Independent
  infer_instance

variable {p q z : Vector4}

/-- Coordinate maps on the saturated plane, with a triangular factorization
of the original columns. The factors need not be units. -/
structure Basis (p q : Vector4) where
  u : Vector4
  v : Vector4
  a : Vector4
  b : Vector4
  inverse : LeftInverse u v a b
  triangular : ∃ g k : ℕ, ∃ t : ℤ, 0 < g ∧ 0 < k ∧
    (∀ i, p i = g * u i) ∧ (∀ i, q i = t * u i + k * v i)

private def divisor (z : Vector4) : ℕ :=
  Nat.gcd (Int.gcd (z 0) (z 1)) (Int.gcd (z 2) (z 3))

private def bezout (z : Vector4) : Vector4 :=
  let l := Int.gcd (z 0) (z 1)
  let r := Int.gcd (z 2) (z 3)
  let x := Int.gcdA l r
  let y := Int.gcdB l r
  ![x * Int.gcdA (z 0) (z 1), x * Int.gcdB (z 0) (z 1),
    y * Int.gcdA (z 2) (z 3), y * Int.gcdB (z 2) (z 3)]

private theorem bezout_spec (z : Vector4) : dot (bezout z) z = divisor z := by
  let l := Int.gcd (z 0) (z 1)
  let r := Int.gcd (z 2) (z 3)
  change dot (bezout z) z = (Int.gcd (l : ℤ) r : ℤ)
  rw [Int.gcd_eq_gcd_ab]
  have pair (a b w : ℤ) :
      w * Int.gcdA a b * a + w * Int.gcdB a b * b = (Int.gcd a b : ℤ) * w := by
    rw [Int.gcd_eq_gcd_ab]
    ring
  exact congrArg₂ (· + ·) (pair (z 0) (z 1) (Int.gcdA l r))
    (pair (z 2) (z 3) (Int.gcdB l r))

private theorem divisor_dvd (z : Vector4) (i : Fin 4) : (divisor z : ℤ) ∣ z i := by
  have l := Int.natCast_dvd_natCast.mpr
    (Nat.gcd_dvd_left (Int.gcd (z 0) (z 1)) (Int.gcd (z 2) (z 3)))
  have r := Int.natCast_dvd_natCast.mpr
    (Nat.gcd_dvd_right (Int.gcd (z 0) (z 1)) (Int.gcd (z 2) (z 3)))
  fin_cases i
  · exact l.trans (Int.gcd_dvd_left _ _)
  · exact l.trans (Int.gcd_dvd_right _ _)
  · exact r.trans (Int.gcd_dvd_left _ _)
  · exact r.trans (Int.gcd_dvd_right _ _)

private theorem divisor_pos (hz : z ≠ 0) : 0 < divisor z := by
  apply Nat.pos_of_ne_zero
  intro h
  apply hz
  funext i
  have hd := divisor_dvd z i
  rw [h, Nat.cast_zero] at hd
  exact zero_dvd_iff.mp hd

private structure Line (z : Vector4) where
  dir : Vector4
  row : Vector4
  split : ∀ i, z i = divisor z * dir i
  unit : dot row dir = 1

private def line (z : Vector4) (hz : z ≠ 0) : Line z :=
  let d := divisor z
  let w : Vector4 := fun i => z i / (d : ℤ)
  let u := packed (w 0) (w 1) (w 2) (w 3)
  have split (i) : z i = divisor z * u i := by
    rw [show u = w from packed_eq w]
    exact (Int.mul_ediv_cancel' (divisor_dvd z i)).symm
  ⟨u, bezout z, split, by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (divisor_pos hz).ne')
    rw [mul_one]
    refine Eq.trans ?_ (bezout_spec z)
    generalize bezout z = a
    unfold dot
    rw [split 0, split 1, split 2, split 3]
    ring⟩

private theorem first_ne (ind : Independent p q) : p ≠ 0 := by
  rintro rfl
  obtain ⟨i, j, h⟩ := ind
  simp [minor] at h

private def residual (l : Line p) (q : Vector4) : Vector4 :=
  let k := dot l.row q
  fun i => q i - k * l.dir i

private theorem residual_ne (ind : Independent p q) (l : Line p) : residual l q ≠ 0 := by
  intro he
  obtain ⟨i, j, h⟩ := ind
  have hq (i) : q i = dot l.row q * l.dir i := sub_eq_zero.mp (congrFun he i)
  apply h
  rw [minor, hq i, hq j, l.split i, l.split j]
  ring

private theorem row_zero (l : Line p) (r : Line (residual l q)) (ind : Independent p q) :
    dot l.row r.dir = 0 := by
  have he : dot l.row (residual l q) = 0 := by
    calc
      _ = dot l.row q - dot l.row q * dot l.row l.dir := by simp only [dot, residual]; ring
      _ = 0 := by rw [l.unit, mul_one, sub_self]
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (divisor_pos (residual_ne ind l)).ne')
  rw [mul_zero, ← he]
  unfold dot
  rw [r.split 0, r.split 1, r.split 2, r.split 3]
  ring

/-- The second dual row is corrected to vanish on the first direction. -/
def saturate (p q : Vector4) (ind : Independent p q) : Basis p q :=
  let l := line p (first_ne ind)
  let r := line (residual l q) (residual_ne ind l)
  let b := combine r.row l.row 1 (-dot r.row l.dir)
  have hb (w : Vector4) : dot b w = dot r.row w - dot r.row l.dir * dot l.row w := by
    unfold b dot combine
    ring
  have hz := row_zero l r ind
  ⟨l.dir, r.dir, l.row, b,
    ⟨l.unit, hz, by rw [hb, l.unit, mul_one, sub_self], by rw [hb, hz, mul_zero, sub_zero, r.unit]⟩,
    divisor p, divisor (residual l q), dot l.row q,
    divisor_pos (first_ne ind), divisor_pos (residual_ne ind l), l.split, fun i => by
      rw [← r.split, residual]; ring⟩

theorem Basis.primitive (s : Basis p q) : content s.u s.v = 1 :=
  content_eq_one_iff.mpr ⟨s.a, s.b, s.inverse⟩

/-- Primitive Plücker coordinates, preserving the input orientation. -/
theorem Basis.minor_eq (s : Basis p q) (i j : Fin 4) :
    minor p q i j = content p q * minor s.u s.v i j := by
  obtain ⟨g, k, t, _, _, hp, hq⟩ := s.triangular
  have he (i j : Fin 4) : minor p q i j = ((g * k : ℕ) : ℤ) * minor s.u s.v i j := by
    simp only [minor, hp, hq, Nat.cast_mul]
    ring
  have hc : content p q = (g * k) * content s.u s.v := by
    simp only [content, he, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
  rw [hc, s.primitive, mul_one, he]

/-- All integral points in the input rational plane have exact coordinates. -/
theorem Basis.coordinates (s : Basis p q) (hz : InPlane p q z) :
    z = combine s.u s.v (dot s.a z) (dot s.b z) := by
  obtain ⟨n, x, y, hn, h⟩ := hz
  obtain ⟨g, k, t, _, _, hp, hq⟩ := s.triangular
  apply s.inverse.saturated z (x := x * g + y * t) (y := y * k) hn
  intro i
  rw [h, combine, hp, hq, combine]
  ring

theorem Basis.contains (s : Basis p q) (x y : ℤ) : InPlane p q (combine s.u s.v x y) := by
  obtain ⟨g, k, t, hg, hk, hp, hq⟩ := s.triangular
  refine ⟨(g : ℤ) * k, k * x - t * y, g * y, by positivity, fun i => ?_⟩
  rw [combine, combine, hp, hq]
  ring

theorem Basis.span_iff (s : Basis p q) :
    InPlane p q z ↔ ∃ x y, z = combine s.u s.v x y := by
  refine ⟨fun hz => ⟨_, _, s.coordinates hz⟩, ?_⟩
  rintro ⟨x, y, rfl⟩
  exact s.contains x y

/-- Integral combinations in a saturated frame scale the six-minor gcd
by the absolute determinant of their coefficient matrix. -/
theorem content_combine (p q : Vector4) (a b c d : ℤ) :
    content (combine p q a b) (combine p q c d) = (a * d - b * c).natAbs * content p q := by
  have he (i j) : minor (combine p q a b) (combine p q c d) i j =
      (a * d - b * c) * minor p q i j := by unfold minor combine; ring
  simp only [content, he, Int.natAbs_mul, Nat.gcd_mul_left]

/-- The lattice equality needed by a consumer binding a basis to its source. -/
def Spans (p q u v : Vector4) : Prop := ∀ z, InPlane p q z ↔ ∃ x y, z = combine u v x y

theorem spans_of_content {u v : Vector4} (ind : Independent p q)
    (hu : InPlane p q u) (hv : InPlane p q v) (hc : content u v = 1) :
    Spans p q u v := by
  let s := saturate p q ind
  obtain ⟨a, b, rfl⟩ := s.span_iff.mp hu
  obtain ⟨c, d, rfl⟩ := s.span_iff.mp hv
  obtain ⟨r, t, hi⟩ := content_eq_one_iff.mp hc
  rw [content_combine, s.primitive, mul_one] at hc
  have hn : a * d - b * c ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  intro z
  rw [s.span_iff]
  constructor
  · rintro ⟨x, y, rfl⟩
    refine ⟨_, _, hi.saturated _ (x := d * x - c * y) (y := a * y - b * x) hn ?_⟩
    intro i
    simp only [combine]
    ring
  · rintro ⟨x, y, rfl⟩
    refine ⟨x * a + y * c, x * b + y * d, ?_⟩
    funext i
    simp only [combine]
    ring

/-- Cramer's test works at any nonzero minor of the raw inputs. -/
theorem inPlane_iff {i j : Fin 4} (pivot : minor p q i j ≠ 0) :
    InPlane p q z ↔ ∀ k, minor p q i j * z k +
      minor p q j k * z i + minor p q k i * z j = 0 := by
  constructor
  · rintro ⟨n, x, y, hn, h⟩ k
    apply mul_left_cancel₀ hn
    simp only [mul_add, mul_left_comm n (minor _ _ _ _), h, mul_zero]
    unfold minor combine
    ring
  · intro h
    refine ⟨_, z i * q j - z j * q i, p i * z j - p j * z i, pivot, fun k => ?_⟩
    have hk := h k
    unfold minor at hk
    unfold minor combine
    linarith

/-- The raw generators need only be independent. No supplied saturation
or left inverse is needed to pass from fiber differences to a basis. -/
theorem of_small_image {q : ℕ} {A : Type*} [DecidableEq A] (π : Vector4 → A)
    (h : (images q π).card < q ^ 3) :
    ∃ p r, FiberDifference q π p ∧ FiberDifference q π r ∧ Nonempty (Basis p r) := by
  obtain ⟨p, r, hp, hr, ind⟩ := independent_differences π h
  exact ⟨p, r, hp, hr, ⟨saturate p r ind⟩⟩

/-- Clear each generator separately. Scaling one column has no effect on
the intended rational subspace. -/
def clear (a : Fin 4 → ℚ) : Vector4 :=
  let d := Finset.univ.lcm fun i => (a i).den
  fun i => (a i).num * (d / (a i).den : ℕ)

private theorem clear_spec (a : Fin 4 → ℚ) :
    ∃ d : ℚ, d ≠ 0 ∧ ∀ i, (clear a i : ℚ) = d * a i := by
  let d := Finset.univ.lcm fun i => (a i).den
  have hd : d ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i _ => (a i).den_ne_zero
  refine ⟨d, Nat.cast_ne_zero.mpr hd, fun i => ?_⟩
  have hi : (a i).den ∣ d := Finset.dvd_lcm (Finset.mem_univ i)
  have he : ((a i).den : ℚ) * ((d / (a i).den : ℕ) : ℚ) = d := by
    exact_mod_cast Nat.mul_div_cancel' hi
  unfold clear
  push_cast
  rw [← Rat.den_mul_eq_num]
  change _ * ((d / (a i).den : ℕ) : ℚ) = _
  exact (mul_right_comm _ _ _).trans (congrArg (· * a i) he)

theorem inPlane_clear_iff (a b : Fin 4 → ℚ) :
    InPlane (clear a) (clear b) z ↔
      ∃ x y : ℚ, ∀ i, (z i : ℚ) = x * a i + y * b i := by
  obtain ⟨d, hd, ha⟩ := clear_spec a
  obtain ⟨e, he, hb⟩ := clear_spec b
  constructor
  · rintro ⟨n, x, y, hn, h⟩
    refine ⟨x * d / n, y * e / n, fun i => ?_⟩
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      eq_div_iff (Int.cast_ne_zero.mpr hn), mul_comm, mul_assoc (x : ℚ), mul_assoc (y : ℚ),
      ← ha, ← hb]
    exact_mod_cast h i
  · rintro ⟨x, y, h⟩
    let r := x / d
    let t := y / e
    refine ⟨(r.den : ℤ) * t.den, r.num * t.den, t.num * r.den, by positivity, fun i => ?_⟩
    apply Int.cast_injective (α := ℚ)
    unfold combine
    push_cast
    rw [ha, hb, h, ← Rat.den_mul_eq_num, ← Rat.den_mul_eq_num t,
      ← div_mul_cancel₀ x hd, ← div_mul_cancel₀ y he]
    change _ * (r * d * a i + t * e * b i) = _
    ring

-- Clearing these two fractional directions leaves an index-six lattice.
-- Its saturation has no unit minor and the second direction is a shear.
#guard
  let p := clear ![(4 : ℚ) / 5, 6 / 5, 0, 0]
  let q := clear ![(2 : ℚ) / 7, 3 / 7, 6 / 7, 9 / 7]
  let c : Vector4 := ![-4, -6, 6, 9]
  if h : Independent p q then
    let s := saturate p q h
    content p q == 6 && content s.u s.v == 1 &&
      dot s.a c == -2 && dot s.b c == 3 &&
      (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
        (minor s.u s.v i j).natAbs != 1
  else false

end Max.Arithmetic.FourLogSaturation
