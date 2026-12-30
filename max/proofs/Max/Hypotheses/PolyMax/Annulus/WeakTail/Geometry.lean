import Max.Hypotheses.PolyMax.Annulus.WeakTail.Scale

/-! # Separation of small balls at distinct sites -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakTail

open Finset Metric Electrostatics WeakCore Conditioned.WeakSite
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {o i j : Fin n} {M : ℝ} {x y : Space}

def patch (p : Fin n → Space) (M : ℝ) (i : Fin n) := closedBall (p i) (1/(8*M))

theorem close (scale : Scale p o M) (hx : x ∈ patch p M i) :
    8*M*dist x (p i) ≤ 1 := by
  have pm := scale.pos
  exact (mul_comm _ _).le.trans ((le_div_iff₀ (by positivity)).mp (mem_closedBall.mp hx))

theorem inside (scale : Scale p o M) (hx : x ∈ patch p M i) : ‖x‖ ≤ 2*M := by
  have pm := scale.pos
  have le : 1/(8*M) ≤ M := (div_le_iff₀ (by positivity)).mpr (by nlinarith [scale.large])
  rw [two_mul]
  simpa [dist_eq_norm] using (dist_triangle x (p i) 0).trans
    (add_le_add ((mem_closedBall.mp hx).trans le) (show dist (p i) 0 ≤ M by
      simpa using scale.sites i))

theorem away (scale : Scale p o M) (hx : x ∈ patch p M i) (ne : j ≠ i) :
    1/(2*M) < dist x (p j) := by
  have pm := scale.pos
  have sep := Survival.pair_separation pm.le scale.mark ne.symm
  have tri := mul_le_mul_of_nonneg_left (dist_triangle (p i) x (p j)) pm.le
  rw [dist_comm (p i) x] at tri
  rw [div_lt_iff₀ (by positivity)]
  linarith only [sep,tri,close scale hx]

theorem other (scale : Scale p o M) (hx : x ∈ patch p M i) (ne : j ≠ i) : x ≠ p j :=
  dist_pos.mp ((div_pos zero_lt_one (mul_pos two_pos scale.pos)).trans (away scale hx ne))

theorem apart (scale : Scale p o M) (hx : x ∈ patch p M i) (hy : y ∈ patch p M j)
    (ne : i ≠ j) : 1 ≤ 2*M * ‖x-y‖ := by
  have pm := scale.pos
  have sep := Survival.pair_separation pm.le scale.mark ne
  have tri := mul_le_mul_of_nonneg_left (dist_triangle (p i) x (p j)) pm.le
  have step := mul_le_mul_of_nonneg_left (dist_triangle x y (p j)) pm.le
  rw [dist_comm (p i) x] at tri
  rw [← dist_eq_norm]
  linarith only [sep,tri,step,close scale hx,close scale hy]

theorem disjoint (scale : Scale p o M) (hx : x ∈ patch p M i) (hy : x ∈ patch p M j) :
    i = j := by
  by_contra ne
  have h := apart scale hx hy ne
  norm_num at h

end
end Max.Hypotheses.PolyMax.Annulus.WeakTail
