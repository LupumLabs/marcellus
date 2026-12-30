import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirPoly

/-! # Signed inverse-cube tail at the unsigned slope scale

For a center x and an observation y take η with 4 dist(x,y) ≤ η g,
where g is any common lower distance at x. One power of the relative
displacement pays the far-source loss between the inverse-square
field scale and g times the inverse-cube slope. The remaining powers
control the truncation. Neither the sign nor the farthest radius enters.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirTail

open Electrostatics Conditioned RayPruneReservoirPoly
set_option autoImplicit false
noncomputable section

variable {x y a : Space} {g η : ℝ}

theorem radii (gp : 0 < g) (nearest : g ≤ dist x a) (small : η ≤ 1)
    (close : 4 * dist x y ≤ η*g) :
    dist y a ≤ 2 * dist x a ∧ 0 < dist y a ∧
    |defect x y a| ≤ 4 * dist x y / dist x a * (3/4) := by
  have le := close.trans (mul_le_of_le_one_left gp.le small)
  have rp := gp.trans_le nearest
  have tri := dist_triangle x y a
  have rev := dist_triangle_left y a x
  have b : dist y a ≤ 2 * dist x a := by linarith
  refine ⟨b,by linarith,?_⟩
  have diff : |dist x a - dist y a| ≤ dist x y := by
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have bound := mul_le_mul diff
    (show dist x a + dist y a ≤ 3 * dist x a by linarith)
    (by positivity) dist_nonneg
  rw [← abs_of_nonneg (show 0 ≤ dist x a + dist y a by positivity),← abs_mul,
    mul_comm (dist x a - dist y a),← sq_sub_sq] at bound
  have id : defect x y a = (dist x a ^ 2 - dist y a ^ 2) / dist x a ^ 2 := by
    rw [defect,sub_div,div_self (by positivity)]
  rw [id,abs_div,
    abs_of_pos (by positivity : 0 < dist x a ^ 2),div_le_iff₀ (by positivity)]
  apply bound.trans_eq
  field_simp

theorem scalar (gp : 0 < g) (nearest : g ≤ dist x a) (small : η ≤ 1)
    (close : 4 * dist x y ≤ η*g) (N : ℕ) :
    |InvCube.value (defect x y a) - InvCube.truncation (N+1) (defect x y a)| *
      dist y a ≤ 16 * η^(N+1) * g := by
  have rp := gp.trans_le nearest
  obtain ⟨le,_,bound⟩ := radii gp nearest small close
  have ep : 0 ≤ η := nonneg_of_mul_nonneg_left
    ((show 0 ≤ 4 * dist x y by positivity).trans close) gp
  let r := 4 * dist x y / dist x a
  have low : 0 ≤ r := by unfold r; positivity
  have cmp : r ≤ η := (div_le_iff₀ rp).mpr
    (close.trans (mul_le_mul_of_nonneg_left nearest ep))
  have tail := InvCube.tail_bound_abs (N+1)
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) low (cmp.trans small) bound
  have val : InvCube.value (3/4) = 8 := by
    have sq : Real.sqrt (1-3/4) = 1/2 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [InvCube.value,sq]
    norm_num
  rw [val,pow_succ] at tail
  apply (mul_le_mul tail le dist_nonneg (by positivity)).trans
  calc
    _ = 16 * r^N * (4 * dist x y) := by unfold r; field_simp; ring
    _ ≤ 16 * η^N * (η*g) := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ low cmp N) (by norm_num))
      close (by positivity) (by positivity)
    _ = _ := by rw [pow_succ]; ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirTail
