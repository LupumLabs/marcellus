import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixCube
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSizes

/-! # A four-base minor at the uniform schedule

Clearing the common pivot multiplies each trivariate interpolation row
by the pivot to its additive degree. The alternative is a relation of
height at most the cube of the side length.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixFour

open SixMatrix SixRows

set_option autoImplicit false
noncomputable section

variable {γ : Roots 3} {c : Keys 3} {n H K L q : ℕ}

def k (r : Row K L) (i : Fin 3) := r.2.1 i

theorem row (pivot : c (Fin.last 3) ≠ 0) (γ : Roots 3) (r : Row K L) (m : Input 3) :
    value γ c (k r) r.1.val m =
      (c (Fin.last 3) : ℚ) ^ (∑ i, k r i) * SixCube.column γ c m r := by
  have nz : (c (Fin.last 3) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr pivot
  have e (i : Fin 3) :
      (coord c m i : ℚ) = c (Fin.last 3) * SixCube.point c m i := by
    simp only [coord, SixCube.point, SixProjection.phi_apply, SixProjection.cast,
      SixProjection.last, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    field_simp
  simp only [value, e, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [mul_assoc, Fin.prod_univ_three]
  rfl

theorem shape (pos : 0 < K) {e : Row K L → Input 3} (bound : ∀ r i, e r i < 3 * q + L) :
    Shape 3 K L (3 * q + L) k (fun r : Row K L => r.1.val) e := by
  have h := count K L
  refine ⟨?_, ?_, fun i => ?_, fun i => i.1.isLt, fun r i => (bound r i).le⟩
  · rw [h, pow_succ, sq]
    linarith [Nat.zero_le (L * K ^ 2), Nat.zero_le (L * K)]
  · have x : (K + 1) * (K + 2) ≤ 2 * K * (3 * K) :=
      Nat.mul_le_mul (by omega) (by omega)
    linarith only [Nat.mul_le_mul_left (L * K) x, h]
  rw [Fin.sum_univ_three]
  exact i.2.2

theorem selected (pivot : c (Fin.last 3) ≠ 0) (pos : 0 < K)
    (h : SixCube.Selected K L q γ c) : Selected K L (3 * q + L) γ c := by
  obtain ⟨e, size, det⟩ := h
  let v (i : Row K L) := (c (Fin.last 3) : ℚ) ^ (∑ j, k i j)
  let A := Matrix.of fun (i j : Row K L) => SixCube.column γ c (e j) i
  have nz : ∏ i, v i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ =>
    pow_ne_zero _ (Int.cast_ne_zero.mpr pivot)
  apply SixMatrix.selected (shape pos size)
  have eq : (Matrix.of fun i j => value γ c (k i) i.1.val (e j)) =
      Matrix.of fun i j => v i * A i j := by
    ext i j
    exact row pivot _ _ _
  rw [eq, Matrix.det_mul_column]
  exact mul_ne_zero nz det

open SixSchedule in
theorem alternative (hn : 16 ≤ n) (hh : 0 < H) (pivot : c (Fin.last 3) ≠ 0)
    (pos : ∀ i, 0 < γ i) (ne : γ 0 ≠ 1) :
    Selected (SixSchedule.K n H) (SixSchedule.L n) (R n H) γ c ∨
      SixProjection.Short c (SixSchedule.q n H ^ 3) := by
  have h := SixCube.alternative pivot pos ne (SixSizes.square hn hh) (SixSizes.cube hn hh)
    (SixSizes.fourth hn hh)
  exact h.imp_left (selected pivot ((Lpos hn).trans_le (Klarge n hh)))

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixFour
