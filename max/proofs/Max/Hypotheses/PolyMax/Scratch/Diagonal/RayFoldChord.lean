import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldMixed

/-! # A lower bound for the central derivative on every critical chord

The unit kernel directions at the endpoints need no coherent choice
as functions of position. Only an interior zero of one mixed scalar
derivative is used. There is no sign assumption on the projected
quadratic form in either transverse direction.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldChord

open Electrostatics Conditioned Resolution Resolution.SplitScale Resolution.BranchCuspImplicit
open RayFoldSignal RayFoldAxis RayFoldMixed Metric Set NormedSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c e x y : Space} {C : ℝ}

structure Data (p : Fin n → Space) (q : Fin n → ℝ) (c : Space)
    (L : ℕ) (C : ℝ) (e : Space) : Prop where
  signal : Signal p q c L C e
  active : ∃ i, q i ≠ 0
  off : ∀ i, c ≠ p i
  variation : ∀ z, dist c z ≤ reach p c L →
    8*‖H p q z - H p q c‖ ≤ cubic p q c e

theorem inside (off : ∀ i, c ≠ p i) (hx : x ∈ closedBall c (reach p c L)) :
    ∀ i, x ≠ p i := by
  rw [mem_closedBall,dist_comm] at hx
  exact off_near off (show dist c x ≤ 2*reach p c L by linarith [reach_pos off L])

theorem central (h : Data p q c L C e)
    (hx : x ∈ closedBall c (reach p c L)) (hy : y ∈ closedBall c (reach p c L))
    (cx : Discriminant.critical p q x) (cy : Discriminant.critical p q y) (nz : y ≠ x) :
    slope p q c * dist x y ≤ 2^L * ‖J p q c (y-x)‖ := by
  have seg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      x + t • (y-x) ∈ closedBall c (reach p c L) := by
    apply (convex_closedBall ..).segment_subset hx hy
    rw [segment_eq_image']
    exact ⟨t,ht,rfl⟩
  have clear : RayExposeChord.Clear p x y := fun t ht => inside h.off (seg t ht)
  obtain ⟨a,ax,da⟩ := tilt h.active h.off h.signal (by rwa [dist_comm]) cx
  obtain ⟨b,by',db⟩ := tilt h.active h.off h.signal (by rwa [dist_comm]) cy
  obtain ⟨t,ht,null⟩ := RayExposeChord.mixed (q := q) clear ax.2 by'.2
  let w := x + t • (y-x)
  have near : dist c w ≤ reach p c L := by
    rw [dist_comm]
    exact seg t (Ioo_subset_Icc_self ht)
  let v := normalize (y-x)
  have unit : ‖v‖ = 1 := norm_normalize (sub_ne_zero.mpr nz)
  have vanish : ⟪a,H p q w v b⟫ = 0 := by
    simp only [w,v,NormedSpace.normalize,map_smul,_root_.smul_apply,
      real_inner_smul_right,null,mul_zero]
  have short := approximate h.signal (h.variation w near) ax.1 by'.1 unit da db vanish
  have cost := (width h.signal).trans (mul_le_mul_of_nonneg_left
    (stretch h.off h.signal unit short) (by positivity))
  have scale : ‖J p q c v‖ * dist x y = ‖J p q c (y-x)‖ := by
    rw [dist_comm,dist_eq_norm,mul_comm,← Real.norm_of_nonneg (norm_nonneg (y-x)),
      ← norm_smul,← map_smul,show ‖y-x‖ • v = y-x from norm_smul_normalize _]
  exact (mul_le_mul_of_nonneg_right cost dist_nonneg).trans_eq (by rw [mul_assoc,scale])

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldChord
