import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldPhysical

/-! # A fold comparison ball using only derivative inequalities

The old level k records a nonzero cubic and a simple kernel. It need
not determine either of the two physical scales used here. The spatial
radius R and stretch g are controlled directly by the derivatives on
the specified ball, without the unsigned slope.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentLocal

open Electrostatics Resolution.BranchCuspImplicit RayNormal RayFoldSignal
open Set Metric
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {n k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c e x y : Space} {R g M : ℝ}

structure Control (p : Fin n → Space) (q : Fin n → ℝ) (c e : Space)
    (k : ℕ) (R g M : ℝ) : Prop where
  signal : Signal p q c k 1 e
  rp : 0 < R
  gp : 0 < g
  mp : 0 ≤ M
  width : 4*g ≤ angle p q c e * ‖J p q c‖
  small : 16*R*M ≤ g
  off : ∀ x ∈ closedBall c R, ∀ i, x ≠ p i
  bound : ∀ x ∈ closedBall c R, ‖H p q x‖ ≤ M
  variation : ∀ x ∈ closedBall c R, 8*‖H p q x - H p q c‖ ≤ cubic p q c e

theorem lipschitz (h : Control p q c e k R g M)
    (hx : x ∈ closedBall c R) (hy : y ∈ closedBall c R) :
    ‖J p q y - J p q x‖ ≤ M * dist y x := by
  rw [dist_eq_norm]
  exact (convex_closedBall c R).norm_image_sub_le_of_norm_fderiv_le
    (f := J p q) (fun z hz => (analyticAt_field (h.off z hz) q).fderiv.differentiableAt)
    h.bound hx hy

theorem center (h : Control p q c e k R g M) (hx : x ∈ closedBall c R) :
    16*‖J p q x - J p q c‖ ≤ g := by
  have a := (lipschitz h (mem_closedBall_self h.rp.le) hx).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) h.mp)
  linarith only [a,h.small]

theorem taylor (h : Control p q c e k R g M)
    (hx : x ∈ closedBall c R) (hy : y ∈ closedBall c R) :
    ‖field p q y - field p q x - J p q x (y-x)‖ ≤ M * dist x y ^ 2 := by
  let S := closedBall c R ∩ closedBall x (dist x y)
  let f (z : Space) := field p q z - J p q x z
  have der (z) (hz : z ∈ S) : HasFDerivAt f (J p q z - J p q x) z :=
    (analyticAt_field (h.off z hz.1) q).differentiableAt.hasFDerivAt.sub
      (J p q x).hasFDerivAt
  have b (z) (hz : z ∈ S) : ‖fderiv ℝ f z‖ ≤ M * dist x y := by
    rw [(der z hz).fderiv]
    exact (lipschitz h hx hz.1).trans (mul_le_mul_of_nonneg_left hz.2 h.mp)
  have t := ((convex_closedBall c R).inter (convex_closedBall x (dist x y)))
    |>.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (der z hz).differentiableAt) b
      (show x ∈ S from ⟨hx,mem_closedBall_self dist_nonneg⟩)
      (show y ∈ S from ⟨hy,mem_closedBall.mpr (dist_comm ..).le⟩)
  rw [← dist_eq_norm y x,dist_comm y x] at t
  rw [map_sub,show field p q y - field p q x - (J p q x y - J p q x x) = f y - f x by
    unfold f; abel,sq,← mul_assoc]
  exact t

theorem tilt (h : Control p q c e k R g M) (hx : x ∈ closedBall c R)
    (crit : Discriminant.critical p q x) :
    ∃ a, Axis p q x a ∧ ‖a-e‖ ≤ angle p q c e := by
  have off := h.off c (mem_closedBall_self h.rp.le)
  have jp : 0 < ‖J p q c‖ := pos_of_mul_pos_right
    ((mul_pos (by norm_num) h.gp).trans_le h.width) (pos h.signal).le
  have cap (a) (axis : Axis p q x a) (sign : 0 ≤ ⟪a,e⟫) : ‖a-e‖ ≤ angle p q c e := by
    have v := (J p q x - J p q c).le_opNorm a
    rw [_root_.sub_apply,show J p q x a = 0 from axis.2,zero_sub,norm_neg,axis.1,mul_one] at v
    apply le_of_mul_le_mul_left _ jp
    apply (RayFoldAxis.gain off h.signal.axis axis.1 sign).trans
    linarith only [v,h.width,center h hx,h.gp]
  obtain ⟨a,axis⟩ := exists_axis crit
  rcases le_total 0 ⟪a,e⟫ with positive|negative
  · exact ⟨a,axis,cap a axis positive⟩
  have alt : Axis p q x (-a) := ⟨(norm_neg _).trans axis.1,by rw [map_neg,axis.2,neg_zero]⟩
  exact ⟨-a,alt,cap _ alt (by rw [inner_neg_left]; exact neg_nonneg.mpr negative)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentLocal
