import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCompass

/-! # Lifting the radial derivative through the fourth measurement

The reconstruction applies before projection onto the direction
plane, up to one multiple of the field. If the radial reading is
constant the corresponding residual is identically zero at the point,
so the totalized inverse is valid there as well.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDisplace

open Electrostatics RayAdjugate RayCoordinate RayLog RayRatio RayCompass
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {e B k : ℝ} {w : Space} (C : Frame p q x) (i : Fin n) (u : RayLengths.Index n)

theorem divide (e0 : 0 ≤ e) (b : 0 ≤ B) (low : ‖w‖ ≤ e * B) :
    e • e⁻¹ • w = w ∧ ‖e⁻¹ • w‖ ≤ B := by
  rcases e0.eq_or_lt with eq|pos
  · subst e
    rw [zero_mul] at low
    rw [norm_le_zero_iff.mp low,smul_zero,smul_zero,norm_zero]
    exact ⟨rfl,b⟩
  rw [smul_inv_smul₀ pos.ne',norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),
    inv_mul_le_iff₀ pos]
  exact ⟨rfl,low⟩

def diff (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i : Fin n) (k : ℝ) :=
  fderiv ℝ (field p q) x (x-p i) - k • field p q x

def vector (k : ℝ) : Axis → Space
  | none => (power C i u)⁻¹ • diff p q x i k
  | some h => fderiv ℝ (field p q) x (coord p x C.k i • basis h)

theorem radial (b : 0 ≤ B)
    (low : ‖diff p q x i k‖ ≤
      524288 * RayCrossover.tail (dist x (p i)) (RayLengths.lengths p q i u) * B) :
    power C i u • vector C i u k none = diff p q x i k ∧
      ‖vector C i u k none‖ ≤ 4194304 * B := by
  apply divide (nonneg C i u) (by positivity)
  linarith only [low,mul_le_mul_of_nonneg_right (high C i u) b]

theorem bound (off : ∀ j, x ≠ p j) (b : 0 ≤ B)
    (slope : dist x (p i) * Conditioned.slope p q x ≤ B)
    (low : ‖diff p q x i k‖ ≤
      524288 * RayCrossover.tail (dist x (p i)) (RayLengths.lengths p q i u) * B)
    (l : Axis) : ‖vector C i u k l‖ ≤ 4194304 * B := by
  cases l with
  | none => exact (radial C i u b low).2
  | some h =>
    rw [vector,fderiv_field off]
    apply (Conditioned.WeakSite.jacobian_bound q off _).trans
    rw [norm_smul,Real.norm_eq_abs,basis,OrthonormalBasis.norm_eq_one,mul_one]
    have nn : 0 ≤ Conditioned.slope p q x := Finset.sum_nonneg fun j _ => by positivity
    linarith only [slope,b,mul_le_mul_of_nonneg_right (upper C i) nn]

theorem lift (live : q i ≠ 0) (b : 0 ≤ B)
    (low : ‖diff p q x i k‖ ≤
      524288 * RayCrossover.tail (dist x (p i)) (RayLengths.lengths p q i u) * B)
    (v : Space) :
    fderiv ℝ (field p q) x v - rate C i v • k • field p q x =
      ∑ l, fderiv ℝ (read (readings p q (choose C i u) l)) x v • vector C i u k l := by
  have h := congrArg (fderiv ℝ (field p q) x) (recover C i live v)
  rw [map_sum,map_sub,map_smul] at h
  simp only [map_smul] at h
  rw [Fintype.sum_option,RayCompass.derivative,mul_comm (power C i u),mul_smul,
    (radial C i u b low).1]
  change _ = _ + ∑ j, ds C i j v • fderiv ℝ (field p q) x (coord p x C.k i • basis j)
  simp only [map_smul]
  rw [h,diff,smul_sub]
  abel

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDisplace
