import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.CentralCheck
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Schur

/-! # Semidefiniteness along the entire compact ray

With h = r² and z = k², the common mixed factor is w = krv. Both strict
Schur inequalities propagate from z = h through the open interval. Continuity
of the quadratic form supplies the missing point k = 0 without requiring a
strict inequality there.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.CentralBlock

open PackedBox CentralPoly CentralCheck Filter Topology

set_option autoImplicit false
noncomputable section

variable {h u v z w r k : ℝ}

/-- The shifted matrix with its mixed coordinate left unsquared. -/
def matrix (h u z w : ℝ) : Schur.Block :=
  ⟨X h u z, Y h u z, w * Z h u z, -U h u z, -w * V h u z, F h u z⟩

theorem determinant_eq (e : w ^ 2 = scale h u z) :
    Schur.det (matrix h u z w) = det h u z := by
  simp only [Schur.det, matrix, det, ← e]
  ring

theorem pivot_eq (e : w ^ 2 = scale h u z) :
    Schur.pivot (matrix h u z w) = pivot h u z := by
  simp only [Schur.pivot, matrix, pivot, ← e]
  ring

private theorem continuous_control (h u : ℝ) :
    Continuous (fun z => min (F h u z) (pivot h u z)) := by
  unfold pivot X Y F U V shift scale even lin cross flat
  fun_prop

/-- Strict Schur inequalities on the open interval. -/
theorem control (p : Inside h u) (lo : 0 < z) (hi : z < 1) :
    0 < min (F h u z) (pivot h u z) := by
  have anchor := lt_min (last_pos p) (pivot_pos p)
  by_contra! loss
  obtain ⟨s, hs, eq⟩ := isPreconnected_Ioo.intermediate_value
    (show z ∈ Set.Ioo (0 : ℝ) 1 from ⟨lo, hi⟩)
    (show h ∈ Set.Ioo (0 : ℝ) 1 from ⟨p.lo, p.hi⟩)
    (continuous_control h u).continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨loss, anchor.le⟩)
  have hat : 0 < 1 - u ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr p.right) (sub_pos.mpr p.left)]
  have e := Real.sq_sqrt (show 0 ≤ scale h u s from (mul_pos (mul_pos p.lo hs.1) hat).le)
  have d := determinant p hs.1 hs.2
  have zero := Schur.boundary (d.1.trans_eq (determinant_eq e).symm)
    (by rw [pivot_eq e]; exact eq)
  rw [determinant_eq e] at zero
  have same := d.2 zero
  subst s
  exact anchor.ne' eq

theorem good (p : Inside h u) (lo : 0 < z) (hi : z < 1) (e : w ^ 2 = scale h u z) :
    Schur.Good (matrix h u z w) := by
  rw [Schur.Good, pivot_eq e, ← lt_min_iff]
  exact control p lo hi

private theorem punctured (p : Inside (r ^ 2) u) (circle : u ^ 2 + v ^ 2 = 1)
    (nk : k ≠ 0) (bound : k ^ 2 < 1) (x y t : ℝ) :
    0 ≤ Schur.form (matrix (r ^ 2) u (k ^ 2) (k * r * v)) x y t := by
  have lo := sq_pos_of_ne_zero nk
  have e : (k * r * v) ^ 2 = scale (r ^ 2) u (k ^ 2) := by
    unfold scale
    rw [show 1 - u ^ 2 = v ^ 2 by linarith]
    ring
  exact Schur.form_nonneg (good p lo bound e)
    ((determinant p lo bound).1.trans_eq (determinant_eq e).symm) x y t

/-- Positive semidefiniteness includes both contacts and the anchor. -/
theorem nonneg (p : Inside (r ^ 2) u) (circle : u ^ 2 + v ^ 2 = 1)
    (bound : k ^ 2 < 1) (x y t : ℝ) :
    0 ≤ Schur.form (matrix (r ^ 2) u (k ^ 2) (k * r * v)) x y t := by
  by_cases nk : k ≠ 0
  · exact punctured p circle nk bound x y t
  rw [not_ne_iff.mp nk]
  have cont : Continuous (fun k => Schur.form
      (matrix (r ^ 2) u (k ^ 2) (k * r * v)) x y t) := by
    simp only [Schur.form, matrix, X, Y, Z, U, V, F, shift, even, odd, lin, cross, flat]
    fun_prop
  refine ge_of_tendsto (cont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 from one_pos))] with s hs hi
  have lo : 0 < s := hs
  have top : s < 1 := hi
  exact punctured p circle lo.ne' (by nlinarith) x y t

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.CentralBlock
