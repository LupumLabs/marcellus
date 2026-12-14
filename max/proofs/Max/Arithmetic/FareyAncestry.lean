import Max.Arithmetic.Farey

/-! Strip induction for adjacent fractions with positive denominators. -/

namespace Max.Arithmetic.Farey

set_option autoImplicit false

/-- Subtract the column with smaller denominator to recover the parent. -/
theorem Node.Adj.inductionOn {P : Node → Prop} {n : Node} (hn : n.Adj)
    (strip : ∀ k, P (Node.strip k))
    (left : ∀ m : Node, m.Adj → P m → P m.left)
    (right : ∀ m : Node, m.Adj → P m → P m.right) : P n := by
  obtain ⟨hb, he, det⟩ := hn
  rcases lt_trichotomy n.b n.e with h | h | h
  · let m : Node := ⟨n.a, n.b, n.d - n.a, n.e - n.b⟩
    have hm : m.Adj := by
      refine ⟨hb, sub_pos.mpr h, ?_⟩
      dsimp [m]
      rw [← det]
      ring
    have eq : m.left = n := by simp [m, Node.left]
    exact eq ▸ left m hm (inductionOn hm strip left right)
  · have prod : n.b * (n.d - n.a) = 1 := by
      rw [← h] at det
      rw [← det]
      ring
    have one := Int.eq_one_of_mul_eq_one_right hb.le prod
    have eq : Node.strip n.a = n := by
      rw [one, one_mul] at prod
      change Node.mk n.a 1 (n.a + 1) 1 = ⟨n.a, n.b, n.d, n.e⟩
      congr 1 <;> omega
    exact eq ▸ strip n.a
  · let m : Node := ⟨n.a - n.d, n.b - n.e, n.d, n.e⟩
    have hm : m.Adj := by
      refine ⟨sub_pos.mpr h, he, ?_⟩
      dsimp [m]
      rw [← det]
      ring
    have eq : m.right = n := by simp [m, Node.right]
    exact eq ▸ right m hm (inductionOn hm strip left right)
termination_by (n.b + n.e).toNat
decreasing_by all_goals omega

end Max.Arithmetic.Farey
