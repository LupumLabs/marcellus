import Max.Arithmetic.Farey

/-!. Normalize the two denominators without losing either physical
column sign or the order in the replay certificate. -/

namespace Max.Arithmetic.Farey

open FourLogProjection FourLogDescent FourLogMinors FourLogProducer FourLogSeed

set_option autoImplicit false

private lemma sign_abs (r : Bool) : (Lift.sign r).natAbs = 1 := by cases r <;> rfl

private lemma sign_ne (r : Bool) : Lift.sign r ≠ 0 := by cases r <;> decide

private lemma sign_cancel (r : Bool) (a : ℤ) : Lift.sign r * (Lift.sign r * a) = a := by
  cases r <;> simp [Lift.sign]

private lemma sign_mul (r : Bool) (a b : ℤ) :
    Lift.sign r * a * (Lift.sign r * b) = a * b := by
  cases r <;> simp [Lift.sign]

private lemma sign_det (r s : Bool) {a b d e : ℤ} (det : (a * e - b * d).natAbs = 1) :
    (Lift.sign r * b * (Lift.sign s * d) - Lift.sign r * a * (Lift.sign s * e)).natAbs = 1 := by
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Lift.sign r) a, ← mul_sub,
    ← neg_sub, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_mul, sign_abs, sign_abs, det]

private lemma positive {b : ℤ} (hb : b ≠ 0) : ∃ r, 0 < Lift.sign r * b := by
  rcases lt_or_gt_of_ne hb with h | h
  · exact ⟨true, by simpa [Lift.sign] using h⟩
  · exact ⟨false, by simpa [Lift.sign] using h⟩

private lemma coordinates {a b d e x y : ℤ} (det : b * d - a * e = 1)
    (ex : x * a + y * d = 1) (ey : x * b + y * e = 0) : x = -e ∧ y = b := by
  constructor
  · calc
      x = x * (b * d - a * e) := by rw [det, mul_one]
      _ = d * (x * b + y * e) - e * (x * a + y * d) := by ring
      _ = -e := by rw [ex, ey]; ring
  · calc
      y = y * (b * d - a * e) := by rw [det, mul_one]
      _ = b * (x * a + y * d) - a * (x * b + y * e) := by ring
      _ = b := by rw [ex, ey]; ring

variable {p q c : Vector4}

theorem normalize {t : Terms} (s : Seed p q c) (ht : Candidate p q c t) :
    ∃ n : Node, n.Adj ∧ ∃ l, n.terms c s.mate l = t := by
  obtain ⟨a, b, d, e, hu, hv, det, ex, ey⟩ := s.parameters ht
  have hb : b ≠ 0 := by
    intro hz
    have he : e = 0 := by simpa [hz, ht.second] using ey
    simp [hz, he] at det
  have he : e ≠ 0 := by
    intro hz
    simp [hz, hb, ht.first] at ey
  obtain ⟨r, hr⟩ := positive hb
  obtain ⟨w, hw⟩ := positive he
  let X := Lift.sign r
  let Y := Lift.sign w
  have fx : X * t.x * (X * a) + Y * t.y * (Y * d) = 1 := by
    rwa [sign_mul, sign_mul]
  have fy : X * t.x * (X * b) + Y * t.y * (Y * e) = 0 := by
    rwa [sign_mul, sign_mul]
  have hd := sign_det r w det
  rcases show X * b * (Y * d) - X * a * (Y * e) = 1 ∨
      Y * e * (X * a) - Y * d * (X * b) = 1 by
    unfold X Y
    rw [mul_comm (Lift.sign w * e), mul_comm (Lift.sign w * d)]
    omega with h | h
  · obtain ⟨hx, hy⟩ := coordinates h fx fy
    refine ⟨⟨X * a, X * b, Y * d, Y * e⟩, ⟨hr, hw, h⟩, ⟨r, w, false⟩, ?_⟩
    simp only [Node.terms, Bool.false_eq_true, ↓reduceIte, X, Y, sign_cancel, ← hu, ← hv]
    rw [← hx, ← hy, sign_cancel, sign_cancel]
  · obtain ⟨hy, hx⟩ := coordinates h ((add_comm _ _).trans fx) ((add_comm _ _).trans fy)
    refine ⟨⟨Y * d, Y * e, X * a, X * b⟩, ⟨hw, hr, h⟩, ⟨w, r, true⟩, ?_⟩
    simp only [Node.terms, ↓reduceIte, Terms.swap, X, Y, sign_cancel, ← hu, ← hv]
    rw [← hx, ← hy, sign_cancel, sign_cancel]

theorem Node.candidate {n : Node} (s : Seed p q c) (hn : n.Adj) (l : Lift) :
    Candidate p q c (n.terms c s.mate l) := by
  obtain ⟨hb, he, det⟩ := hn
  let X := Lift.sign l.negU
  let Y := Lift.sign l.negV
  let t : Terms := ⟨combine c s.mate (X * n.a) (X * n.b),
    combine c s.mate (Y * n.d) (Y * n.e), X * -n.e, Y * n.b⟩
  have cert : Candidate p q c t := by
    refine s.candidate (a := X * n.a) (b := X * n.b) (d := Y * n.d) (e := Y * n.e)
      rfl rfl ?_ ?_ ?_ ?_ ?_
    · exact sign_det l.negU l.negV (a := n.b) (b := n.a) (d := n.e) (e := n.d)
        (by rw [det]; rfl)
    · change X * -n.e ≠ 0
      exact mul_ne_zero (sign_ne _) (neg_ne_zero.mpr he.ne')
    · change Y * n.b ≠ 0
      exact mul_ne_zero (sign_ne _) hb.ne'
    · change X * -n.e * (X * n.a) + Y * n.b * (Y * n.d) = 1
      rw [sign_mul, sign_mul]
      linarith only [det]
    · change X * -n.e * (X * n.b) + Y * n.b * (Y * n.e) = 0
      rw [sign_mul, sign_mul]
      ring
  have ok : Fits p q c (max t.x.natAbs t.y.natAbs) t := ⟨cert, le_rfl⟩
  change Candidate p q c (if l.swap then t.swap else t)
  split
  · exact ok.swap.1
  · exact cert

/-- The signed ordered minors depend on the lift and the coefficient determinant. -/
theorem Node.minor_terms (n : Node) (c m : Vector4) (r : Lift) (i j : Fin 4) :
    minor (n.terms c m r).u (n.terms c m r).v i j =
      (if r.swap then 1 else -1) * Lift.sign r.negU * Lift.sign r.negV *
        (n.b * n.d - n.a * n.e) * minor c m i j := by
  unfold terms
  split <;> simp only [minor, Terms.swap, combine] <;> ring

end Max.Arithmetic.Farey
