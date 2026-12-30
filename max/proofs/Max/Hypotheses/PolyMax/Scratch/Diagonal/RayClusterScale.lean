import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterJac
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterHessian
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLengths

/-! # Locating a critical point by two derivative scales

The first derivative excludes domination by a collapsed inner cluster.
The second excludes domination by distant exterior charges. A point
passing both tests consequently lies within a bounded dyadic distance
of an intersite separation or the mass crossover of a fixed prefix.
Neither test involves the magnitude of the field itself.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterScale

open Electrostatics Resolution Resolution.BranchCuspImplicit Resolution.SplitScale
open RaySplit RayCrossover RayLengths RayClusterHessian Conditioned Finset

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x c : Space} {C A B S e : ℝ} {s : Finset (Fin n)}

structure Visible (p : Fin n → Space) (q : Fin n → ℝ) (x : Space)
    (L : ℕ) (C : ℝ) : Prop where
  linear : slope p q x ≤ 2^L * ‖J p q x‖
  second : C * slope p q x ≤ 2^L * (gap p x * ‖H p q x‖)

theorem absorb (sp : 0 < S) (ep : 0 ≤ e)
    (la : A ≤ 65536*S) (lb : B ≤ 65536*S)
    (shift : min A B ≤ e * max A B)
    (linear : S ≤ 2^L * (1920*e*A + 5*B))
    (second : S ≤ 2^L * (A + 2*e*S)) :
    1 ≤ 2^(L+27) * e := by
  have fee := shift.trans (mul_le_mul_of_nonneg_left (max_le la lb) ep)
  rw [pow_add]
  apply le_of_mul_le_mul_right _ sp
  rw [one_mul]
  have pay : 0 ≤ 2^L * (e*S) := by positivity
  rcases le_total A B with h|h
  · rw [min_eq_left h] at fee
    linarith only [second,mul_le_mul_of_nonneg_left fee
      (show (0:ℝ) ≤ 2^L by positivity),pay]
  rw [min_eq_right h] at fee
  linarith only [linear,mul_le_mul_of_nonneg_left fee
    (show (0:ℝ) ≤ 2^L by positivity),mul_le_mul_of_nonneg_left la
    (show 0 ≤ 2^L * e by positivity),pay]

theorem price (cp : 0 < C) (cap : Cap C) (crit : Discriminant.critical p q x)
    (active : ∃ i, q i ≠ 0) (vis : Visible p q x L C) (h : Layout p x c s)
    (he : gap p x = dist x c) (ep : 0 ≤ e)
    (all : ∀ j, tail (dist x c) (dist c (p j)) ≤ e)
    (cutoff : tail (dist x c) (cut 3 (load q s) (grade p q c s)) ≤ e) :
    1 ≤ 2^(L+27) * e := by
  have rp := h.pos
  apply absorb (mul_pos rp (slope_pos active crit.1)) ep (inner h q).2 (outer h q).2
    (cubic rp (load_nonneg ..) (grade_nonneg ..) cutoff)
  · have live := mul_le_mul_of_nonneg_left vis.linear rp.le
    rw [mul_left_comm,J] at live
    exact live.trans (mul_le_mul_of_nonneg_left (RayClusterJac.bound crit h all)
      (by positivity))
  have high := vis.second
  rw [he] at high
  have gain := mul_le_mul_of_nonneg_left high rp.le
  have loss := mul_le_mul_of_nonneg_left (RayClusterHessian.bound (q := q) cap cp.le h ep all)
    (show (0:ℝ) ≤ 2^L by positivity)
  apply le_of_mul_le_mul_left _ cp
  linarith only [gain,loss]

theorem locate (cp : 0 < C) (cap : Cap C) (crit : Discriminant.critical p q x)
    (active : ∃ i, q i ≠ 0) (vis : Visible p q x L C) :
    ∃ (i : Fin n) (u : Index n), gap p x = dist x (p i) ∧
      1 ≤ 2^(L+27) * tail (gap p x) (lengths p q i u) := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (fun j => dist x (p j))
  change gap p x = dist x (p i) at hi
  obtain ⟨j,h⟩ := layout (crit.1 i) (fun k => hi ▸ nearest p x k)
  let value (u : Index n) := tail (dist x (p i)) (lengths p q i u)
  obtain ⟨u,_,maximal⟩ := exists_max_image univ value ⟨(i,0),mem_univ _⟩
  refine ⟨i,u,hi,?_⟩
  rw [hi]
  exact price cp cap crit active vis h hi (RayCrossover.nonneg h.pos.le (RayLengths.nonneg ..))
    (fun k => maximal (k,0) (mem_univ _)) (maximal (j,1) (mem_univ _))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterScale
