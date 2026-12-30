import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplit
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeKelvinDisk

/-! # A forbidden disk at the near pole in every split configuration

When a lower maximum exists, an upper maximum X and the sole upper pole K
must satisfy 2 dist(X,K)² > height(X) height(K), using signed unit heights.
In the upper half-plane this excludes the hyperbolic disk of radius log 2
about K. Equivalently, inversion about K places every upper maximum within
three radii of the inverted wall centre.

The proof retains a sharper bound with the actual lower maximum and a far
source. For any number of near labels the disk test applies to at least one
of them at each upper maximum.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitDisk

open EuclideanGeometry Ridge RidgeFar DefectBasic RidgeKelvinDisk
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {o e X Y K P : Space}

/-- The lower open side maps strictly inside the wall sphere. -/
theorem inside (near : 0 < ⟪e, K - o⟫) (dn : ⟪e, Y - o⟫ < 0) :
    dist (inversion K 1 Y) (center K o e) < radius K o e := by
  have ne : Y ≠ K := fun eq => near.not_ge (eq ▸ dn.le)
  rw [← sq_lt_sq₀ dist_nonneg (radius_pos near).le, ← sub_neg, excess near ne]
  exact div_neg_of_neg_of_pos dn (mul_pos near (pow_pos (dist_pos.mpr ne) 2))

theorem radius_eq (near : 0 < ⟪e, K - o⟫) : radius K o e = ‖e‖ / (2 * ⟪e, K - o⟫) := by
  rw [radius, center, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg
    (by positivity), inv_mul_eq_div]

/-- Inversion at K converts the distance reversal into an ordinary distance comparison. -/
theorem closer (off : X ≠ K) (out : Y ≠ K) (pk : P ≠ K) (yp : Y ≠ P)
    (lt : dist X P / dist Y P < dist X K / dist Y K) :
    dist (inversion K 1 X) (inversion K 1 P) <
      dist (inversion K 1 Y) (inversion K 1 P) := by
  rw [dist_inversion_inversion off pk, dist_inversion_inversion out pk, one_pow]
  have hx := dist_pos.mpr off
  have hy := dist_pos.mpr out
  have hp := dist_pos.mpr pk
  have h := dist_pos.mpr yp
  field_simp at lt ⊢
  linarith

/-- A reversed pair forces the upper image into a shell whose thickness is
at most twice the distance of the far image from the centre. -/
theorem shell (near : 0 < ⟪e, K - o⟫) (far : ⟪e, P - o⟫ < 0)
    (off : X ≠ K) (out : Y ≠ K) (yp : Y ≠ P)
    (lt : dist X P / dist Y P < dist X K / dist Y K) :
    dist (inversion K 1 X) (center K o e) <
      dist (inversion K 1 Y) (center K o e) + 2 * dist (inversion K 1 P) (center K o e) := by
  have pk : P ≠ K := fun eq => near.not_ge (eq ▸ far.le)
  have c := closer off out pk yp lt
  have h := dist_triangle (inversion K 1 X) (inversion K 1 P) (center K o e)
  have h' := dist_triangle (inversion K 1 Y) (center K o e) (inversion K 1 P)
  rw [dist_comm (center K o e)] at h'
  linarith only [c,h,h']

/-- Geometric form of the disk exclusion before imposing the physical source signs. -/
theorem forbidden (near : 0 < ⟪e, K - o⟫) (off : X ≠ K)
    (bound : dist (inversion K 1 X) (center K o e) < 3 * radius K o e) :
    ⟪e, X - o⟫ * ⟪e, K - o⟫ < 2 * ‖e‖ ^ 2 * dist X K ^ 2 := by
  have hx := dist_pos.mpr off
  have le := pow_lt_pow_left₀ bound dist_nonneg (by decide : 2 ≠ 0)
  have gap : dist (inversion K 1 X) (center K o e) ^ 2 - radius K o e ^ 2 <
      8 * radius K o e ^ 2 := by linarith only [le]
  rw [excess near off, radius_eq near] at gap
  field_simp at gap
  linarith

/-- A pair of opposite observations and a reversed near/far pair imply the disk bound. -/
theorem separation (near : 0 < ⟪e, K - o⟫) (far : ⟪e, P - o⟫ < 0)
    (dn : ⟪e, Y - o⟫ < 0) (off : X ≠ K) (out : Y ≠ K) (yp : Y ≠ P)
    (lt : dist X P / dist Y P < dist X K / dist Y K) :
    ⟪e, X - o⟫ * ⟪e, K - o⟫ < 2 * ‖e‖ ^ 2 * dist X K ^ 2 := by
  apply forbidden near off
  linarith only [shell near far off out yp lt, inside near dn, inside near far]

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l k : Fin n}
  {v : Space} {b : ℝ}

/-- Every maximum opposite Y avoids the pole disk for at least one near label. -/
theorem witness (f : Frame p i l v e b) (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j)
    (mx : Maximum p q v b X) (my : Maximum p q v b Y)
    (up : 0 < ⟪e, X - p i⟫) (dn : ⟪e, Y - p i⟫ < 0) :
    ∃ k, 0 < q k ∧ 0 < ⟪e, p k - p i⟫ ∧
      ⟪e, X - p i⟫ * ⟪e, p k - p i⟫ < 2 * ‖e‖ ^ 2 * dist X (p k) ^ 2 := by
  obtain ⟨k,j,qk,_,near,far,lt⟩ := RidgeSplit.reversal f pos mx my up dn
  have off := (Challenge.mem_iff.mp mx.1).1
  have out := (Challenge.mem_iff.mp my.1).1
  exact ⟨k,qk,near,separation near far dn (off k) (out k) (out j) lt⟩

/-- In the one-near case the disk is common to all possible upper maxima. -/
theorem single (s : Single p q i l k v e b) (mx : Maximum p q v b X)
    (my : Maximum p q v b Y) (up : 0 < ⟪e, X - p i⟫) (dn : ⟪e, Y - p i⟫ < 0) :
    ⟪e, X - p i⟫ * ⟪e, p k - p i⟫ < 2 * ‖e‖ ^ 2 * dist X (p k) ^ 2 := by
  obtain ⟨j,_,far,lt⟩ := RidgeSplit.single s mx my up dn
  have off := (Challenge.mem_iff.mp mx.1).1
  have out := (Challenge.mem_iff.mp my.1).1
  exact separation s.near far dn (off k) (out k) (out j) lt

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeSplitDisk
