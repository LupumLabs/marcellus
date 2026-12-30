import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankRoots
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Jet

/-! # A common linear map on four source forces must be triangular

Use observations at zero and (1,0). If the second force equals M times
the first at a site z, put t = ‖z−(1,0)‖/‖z‖. The adjugate of I−t³ M
gives the site coordinates up to a common determinant. The resulting norm
identity holds even when the determinant vanishes. Two sites with the same
ratio then force the lower-left entry of M to vanish.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankMap

open Jet
set_option autoImplicit false
noncomputable section

structure Mat where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def det (M : Mat) := M.a * M.d - M.b * M.c

def denom (M : Mat) (t : ℝ) := 1 - (M.a + M.d) * t ^ 3 + det M * t ^ 6

/-- The paired force equations with denominators cleared and the metric retained. -/
structure Law (M : Mat) (z : V) (t : ℝ) : Prop where
  pos : 0 < t
  away : 0 < z.1 ^ 2 + z.2 ^ 2
  dist : (z.1 - 1) ^ 2 + z.2 ^ 2 = t ^ 2 * (z.1 ^ 2 + z.2 ^ 2)
  first : z.1 - 1 = t ^ 3 * (M.a * z.1 + M.b * z.2)
  second : z.2 = t ^ 3 * (M.c * z.1 + M.d * z.2)

variable {M : Mat} {z z' : V} {t : ℝ}

theorem adjugate (h : Law M z t) :
    denom M t * z.1 = 1 - M.d * t ^ 3 ∧ denom M t * z.2 = M.c * t ^ 3 := by
  unfold denom det
  constructor
  · linear_combination (1-M.d*t^3) * h.first + M.b*t^3 * h.second
  linear_combination M.c*t^3 * h.first + (1-M.a*t^3) * h.second

theorem norm (h : Law M z t) :
    t ^ 4 * ((M.a*z.1 + M.b*z.2)^2 + (M.c*z.1 + M.d*z.2)^2) = z.1^2 + z.2^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 h.pos.ne')
  calc
    _ = (t ^ 3 * (M.a*z.1 + M.b*z.2))^2 + (t ^ 3 * (M.c*z.1 + M.d*z.2))^2 := by ring
    _ = _ := by rw [← h.first,← h.second,h.dist]

theorem equation (h : Law M z t) :
    det M ^ 2 * t^10 + (-2 * M.a * det M) * t^7 + (-(M.c^2+M.d^2)) * t^6 +
      (M.a^2+M.c^2) * t^4 + (2*M.d) * t^3 - 1 = 0 := by
  obtain ⟨x,y⟩ := adjugate h
  have eq : t^4 * ((M.a * (denom M t * z.1) + M.b * (denom M t * z.2))^2 +
      (M.c * (denom M t * z.1) + M.d * (denom M t * z.2))^2) =
      (denom M t * z.1)^2 + (denom M t * z.2)^2 := by
    linear_combination (denom M t)^2 * norm h
  rw [x,y] at eq
  unfold det
  linear_combination eq

theorem unique (hc : M.c ≠ 0) (h : Law M z t) (k : Law M z' t) : z = z' := by
  obtain ⟨x,y⟩ := adjugate h
  obtain ⟨x',y'⟩ := adjugate k
  have d : denom M t ≠ 0 :=
    left_ne_zero_of_mul (y.trans_ne (mul_ne_zero hc (pow_ne_zero 3 h.pos.ne')))
  exact Prod.ext (mul_left_cancel₀ d (x.trans x'.symm)) (mul_left_cancel₀ d (y.trans y'.symm))

/-- Distinctness of four sites rules out a nonzero lower-left entry. -/
theorem triangular {p : Fin 4 → V} {r : Fin 4 → ℝ}
    (inj : Function.Injective p) (h : ∀ i, Law M (p i) (r i)) (hd : det M ≠ 0) :
    M.c = 0 := by
  by_contra ne
  have neg : -(M.c ^ 2 + M.d ^ 2) < 0 :=
    neg_neg_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ne) (sq_nonneg _))
  have pos : 0 < M.a ^ 2 + M.c ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ne)
  apply SmallRankRoots.collision (sq_pos_of_ne_zero hd) neg pos
    (fun i => (h i).pos) (fun i => equation (h i))
  intro i j eq
  exact inj (unique ne (h i) (eq.symm ▸ h j))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankMap
