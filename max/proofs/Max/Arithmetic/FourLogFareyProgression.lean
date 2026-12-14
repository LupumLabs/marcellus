import Max.Arithmetic.FareyPaths
import Max.Arithmetic.FourLogFareyMinimum

/-! The denominator gate and price on a primary or sibling progression. -/

namespace Max.Arithmetic.Farey

open FourLogProjection FourLogDescent FourLogProducer

set_option autoImplicit false

/-- The moving column has coordinates (r + k p, e + k a). Its companion
is the step on a primary line and the preceding column on a sibling line. -/
structure Progression (l : Line) where
  p : ℤ
  a : ℤ
  r : ℤ
  e : ℤ
  sibling : Bool
  step : 0 < a
  unit : (a * r - e * p).natAbs = 1
  bounded : ∀ (E : ℕ) (k : ℤ), (l.eval k).Bounded E ↔
    (if sibling then a else 0) < e + k * a ∧ a ≤ E ∧ e + k * a ≤ E
  price : ∀ (c m : Vector4) (h : Fin 4 → ℕ) (lift : Lift) (k : ℤ),
    ((l.eval k).terms c m lift).product h =
      cost h (if sibling then combine c m (r + k * p) (e + k * a) - combine c m p a
              else combine c m p a) *
      cost h (combine c m (r + k * p) (e + k * a))

private lemma terms_product (n : Node) (c m : Vector4) (h : Fin 4 → ℕ) (lift : Lift) :
    (n.terms c m lift).product h =
      cost h (combine c m n.a n.b) * cost h (combine c m n.d n.e) := by
  rw [← canonical_product]
  simp [Node.terms, Lift.sign, Terms.product]

private lemma combine_sub (c m : Vector4) (x y p a : ℤ) :
    combine c m x y - combine c m p a = combine c m (x - p) (y - a) := by
  funext i
  simp only [combine, Pi.sub_apply]
  ring

theorem paths_progression {r s : ℤ} {l : Line} (hl : l ∈ paths r s) :
    Nonempty (Progression l) := by
  obtain ⟨n, ⟨hb, he, det⟩, d, hd, child⟩ := paths_child hl
  rcases hd with rfl | rfl
  · have hu : (n.b * (n.a + n.d) - (n.b + n.e) * n.a).natAbs = 1 := by
      rw [show n.b * (n.a + n.d) - (n.b + n.e) * n.a = n.b * n.d - n.a * n.e by ring, det]
      rfl
    rcases child with rfl | rfl
    · refine ⟨⟨n.a, n.b, n.a + n.d, n.b + n.e, false, hb, hu, ?_, ?_⟩⟩
      · intro E k
        simp [Line.eval, Node.left, Node.Bounded]
        omega
      · intro c m h lift k
        simp [terms_product, Line.eval, Node.left]
    · refine ⟨⟨n.a, n.b, n.a + n.d, n.b + n.e, true, hb, hu, ?_, ?_⟩⟩
      · intro E k
        simp [Line.eval, Node.right, Node.Bounded]
        omega
      · intro c m h lift k
        simp [terms_product, Line.eval, Node.right, combine_sub, add_sub_right_comm, Nat.mul_comm]
  · have hu : (n.e * (n.a + n.d) - (n.b + n.e) * n.d).natAbs = 1 := by
      rw [show n.e * (n.a + n.d) - (n.b + n.e) * n.d = -(n.b * n.d - n.a * n.e) by ring, det]
      rfl
    rcases child with rfl | rfl
    · refine ⟨⟨n.d, n.e, n.a + n.d, n.b + n.e, true, he, hu, ?_, ?_⟩⟩
      · intro E k
        simp [Line.eval, Node.left, Node.Bounded]
        omega
      · intro c m h lift k
        simp [terms_product, Line.eval, Node.left, combine_sub, add_sub_right_comm]
    · refine ⟨⟨n.d, n.e, n.a + n.d, n.b + n.e, false, he, hu, ?_, ?_⟩⟩
      · intro E k
        simp [Line.eval, Node.right, Node.Bounded]
        omega
      · intro c m h lift k
        simp [terms_product, Line.eval, Node.right, Nat.mul_comm]

end Max.Arithmetic.Farey
