import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanContact

/-! # Exact equality cases for the coupled test

For a nonaxial second mark the only zeros on the ratio cylinder are the
anchor and the two prescribed contacts, except when both marked ratios
are one. In that exceptional case the entire circle of ratio one vanishes.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanUnique

open SpanPoly SpanSupport SpanSquares SpanContact
open SegmentSquares (Data raw)

set_option autoImplicit false
noncomputable section

variable {w : Data} {r s u v t x y a b : ℝ}

theorem adj_zero (hr : 0 < r) (ht : 0 < t) (eq : adj r t a b = 0) : a = 0 ∧ b = 0 := by
  have e : (X r t).val * adj r t a b =
      (Q r t).val * a ^ 2 + ((Z r t).val * a + (X r t).val * b) ^ 2 := by
    rw [Q_eq,adj]
    ring
  have g : 0 < (X r t).val := mul_pos (T_pos hr) (SegmentSupport.U_pos hr ht)
  have na : a = 0 := by
    by_contra ne
    rw [eq,mul_zero] at e
    exact (add_pos_of_pos_of_nonneg (mul_pos (SpanCheck.Q_pos hr ht)
      (sq_pos_of_ne_zero ne)) (sq_nonneg _)).ne e
  subst a
  simpa [adj,g.ne'] using eq

private theorem isolated (h : Contact w r s u v) (hr : 0 < r) (ht : 0 < t)
    (unit : x ^ 2 + y ^ 2 = 1) (hy : y ≠ 0) (eq : raw w r t x y = 0) : t = s := by
  by_contra ne
  have e := squares w hr ht unit
  rw [eq,mul_zero,mul_zero] at e
  have g := sub_pos.mpr (h.bound t ht ne)
  have p := SpanCheck.Q_pos hr ht
  have f := sq_pos_of_ne_zero hy
  exact (add_pos_of_nonneg_of_pos (adj_nonnegative hr ht _ _) (by positivity)).ne e

theorem rows (h : Contact w r s u v) (hr : 0 < r) (hs : 0 < s)
    (unit : x ^ 2 + y ^ 2 = 1) (eq : raw w r s x y = 0) :
    left w r s x y = 0 ∧ right w r s x y = 0 := by
  have e := squares w hr hs unit
  rw [eq,h.touch,sub_self,mul_zero,mul_zero,mul_zero,zero_mul,add_zero] at e
  exact adj_zero hr hs e.symm

private theorem same (unit : x ^ 2 + y ^ 2 = 1) (uv : u ^ 2 + v ^ 2 = 1)
    (hy : y ≠ 0) (hv : v ≠ 0) (e : v * (1 + x) = y * (1 + u)) : x = u ∧ y = v := by
  have ne : 1 + x ≠ 0 := by
    intro n
    have j : x = -1 := by linarith
    rw [j] at unit
    nlinarith [sq_pos_of_ne_zero hy]
  have d : v * (1 - x) = y * (1 - u) := by
    apply mul_left_cancel₀ (mul_ne_zero hv ne)
    conv_rhs => lhs; rw [e]
    linear_combination -v ^ 2 * unit + y ^ 2 * uv
  have eq : y = v := by linarith
  subst y
  exact ⟨by linarith [mul_left_cancel₀ hv e],rfl⟩

private theorem marked (h : Contact w r s u v) (hr : 0 < r) (hs : 0 < s)
    (unit : x ^ 2 + y ^ 2 = 1) (uv : u ^ 2 + v ^ 2 = 1) (hy : y ≠ 0) (hv : v ≠ 0)
    (eq : raw w r s x y = 0) : (x = u ∧ y = v) ∨ (s = 1 ∧ r = 1) := by
  obtain ⟨a,b⟩ := rows h hr hs unit eq
  have c := h.first
  have d := h.second
  unfold left top at a c
  unfold right bottom at b d
  have hQ := (SpanCheck.Q_pos hr hs).ne'
  rw [Q_eq] at hQ
  by_cases i : s = 1
  · by_cases j : s = r
    · exact Or.inr ⟨i,j.symm.trans i⟩
    have f : v * q r s x = y * q r s u := by
      apply mul_left_cancel₀ hQ
      linear_combination (Z r s).val * (v * a - y * c) + (X r s).val * (v * b - y * d)
    have g : v * (1 + -x) = y * (1 + -u) := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr j)
      unfold q at f
      linear_combination f
    have z := same (x := -x) (u := -u) (by rwa [neg_sq]) (by rwa [neg_sq]) hy hv g
    exact Or.inl ⟨neg_injective z.1,z.2⟩
  have f : v * p s x = y * p s u := by
    apply mul_left_cancel₀ hQ
    linear_combination (Y r s).val * (v * a - y * c) + (Z r s).val * (v * b - y * d)
  left
  apply same unit uv hy hv
  apply mul_left_cancel₀ (sub_ne_zero.mpr i)
  unfold p at f
  linear_combination f

/-- When both contacts have ratio one, the whole corresponding circle is forced
for this coupled test. -/
theorem whole (h : Contact w 1 1 u v) (hv : v ≠ 0) (unit : x ^ 2 + y ^ 2 = 1) :
    raw w 1 1 x y = 0 := by
  have a := h.first
  have b := h.second
  simp [left,right,top,bottom,p,q,hv,(T_pos one_pos).ne'] at a b
  have e := squares w one_pos one_pos unit
  have nz := (SpanCheck.Q_pos one_pos one_pos).ne'
  simpa [h.touch,adj,left,right,top,bottom,p,q,a,b,nz,(T_pos one_pos).ne'] using e

/-- Exact zero set on the ratio cylinder, including all coincident ratios. -/
theorem zero_iff (h : Contact w r s u v) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (unit : x ^ 2 + y ^ 2 = 1) (uv : u ^ 2 + v ^ 2 = 1) (hv : v ≠ 0) :
    raw w r t x y = 0 ↔
      (t = 1 ∧ x = 1 ∧ y = 0) ∨ (t = r ∧ x = -1 ∧ y = 0) ∨
      (t = s ∧ x = u ∧ y = v) ∨ (t = 1 ∧ r = 1 ∧ s = 1) := by
  constructor
  · intro eq
    by_cases hy : y = 0
    · subst y
      have f : x = 1 ∨ x = -1 := by
        apply or_iff_not_imp_left.mpr
        intro ne
        have g : (x - 1) * (x + 1) = 0 := by linarith
        linarith [(mul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr ne)]
      rcases f with rfl | rfl
      · have e : (t - 1) ^ 2 * (SegmentPoly.U r t).val = 0 := by
          simpa [raw,SegmentSquares.above] using eq
        have a := (mul_eq_zero.mp e).resolve_right (SegmentSupport.U_pos hr ht).ne'
        exact Or.inl ⟨by nlinarith,rfl,rfl⟩
      have e : (t - r) ^ 2 * (SegmentPoly.V r t).val = 0 := by
        simpa [raw,SegmentSquares.below] using eq
      have a := (mul_eq_zero.mp e).resolve_right (SegmentSupport.V_pos hr ht).ne'
      exact Or.inr (Or.inl ⟨by nlinarith,rfl,rfl⟩)
    have et := isolated h hr ht unit hy eq
    subst t
    rcases marked h hr hs unit uv hy hv eq with a | ⟨a,b⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,a⟩))
    exact Or.inr (Or.inr (Or.inr ⟨a,b,a⟩))
  rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
  · simp [raw,SegmentSquares.above]
  · exact SegmentContact.axial _ _
  · exact h.zero hr hs uv
  exact whole h hv unit

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanUnique
