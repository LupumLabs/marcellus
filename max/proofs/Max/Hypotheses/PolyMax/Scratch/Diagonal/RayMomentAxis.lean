import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentFull

/-! # Perturbing an ordinary critical point across different arrays

Control of the first two spatial derivatives suffices. The new kernel
axis is chosen separately at each observation. The cubic here is
absolute, with no positivity requirement on a transverse quadratic form
and no assumption on the field value or the bias direction.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentAxis

open Electrostatics Resolution.BranchCuspImplicit Resolution.BranchCuspTensor
open RayFoldSignal RayNormal Metric Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {P : Fin m → Space} {Q : Fin m → ℝ} {x y e : Space}

structure Ordinary (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) : Prop where
  off : ∀ i, x ≠ p i
  axis : Axis p q x e
  live : 0 < ‖J p q x‖
  simple : 0 < cubic p q x e

theorem turn (h : Ordinary p q x e) (crit : Discriminant.critical P Q y) :
    ∃ a, Axis P Q y a ∧ ‖J p q x‖ * ‖a-e‖ ≤ 2 * ‖J P Q y - J p q x‖ := by
  have bound (a) (v : Axis P Q y a) (pos : 0 ≤ ⟪a,e⟫) :
      ‖J p q x‖ * ‖a-e‖ ≤ 2 * ‖J P Q y - J p q x‖ := by
    have up := (J P Q y - J p q x).le_opNorm a
    rw [_root_.sub_apply,show J P Q y a = 0 from v.2,zero_sub,norm_neg,v.1,mul_one] at up
    exact (RayFoldAxis.gain h.off h.axis v.1 pos).trans
      (mul_le_mul_of_nonneg_left up (by norm_num))
  obtain ⟨a,v⟩ := exists_axis crit
  rcases le_total 0 ⟪a,e⟫ with pos|neg
  · exact ⟨a,v,bound a v pos⟩
  have w : Axis P Q y (-a) := ⟨(norm_neg _).trans v.1,by rw [map_neg,v.2,neg_zero]⟩
  exact ⟨-a,w,bound _ w (by rw [inner_neg_left]; exact neg_nonneg.mpr neg)⟩

theorem stable (h : Ordinary p q x e) :
    ∃ δ > 0, ∀ (m : ℕ) (P : Fin m → Space) (Q : Fin m → ℝ) (y : Space),
      Discriminant.critical P Q y → ‖J P Q y - J p q x‖ < δ → ‖H P Q y - H p q x‖ < δ →
        ‖J p q x‖ / 2 ≤ ‖J P Q y‖ ∧ ‖H P Q y‖ ≤ ‖H p q x‖ + 1 ∧
          ∃ a, Axis P Q y a ∧ cubic p q x e / 2 ≤ cubic P Q y a := by
  let κ : Bilinear × Space → ℝ := fun z => |⟪z.2,z.1 z.2 z.2⟫|
  have ck : Continuous κ := by unfold κ; fun_prop
  obtain ⟨r,rp,ok⟩ := (Metric.eventually_nhds_iff (x := (H p q x,e))).mp <|
    ck.continuousAt.eventually (lt_mem_nhds
      (show cubic p q x e / 2 < κ (H p q x,e) from half_lt_self h.simple))
  have jp := h.live
  refine ⟨min (min 1 r) (min (‖J p q x‖/2) (‖J p q x‖*r/2)),by positivity,?_⟩
  intro m P Q y crit j k
  obtain ⟨_,u,v⟩ := lt_min_iff.mp j |>.imp_right lt_min_iff.mp
  obtain ⟨⟨w,g⟩,_⟩ := lt_min_iff.mp k |>.imp_left lt_min_iff.mp
  refine ⟨?_,?_,?_⟩
  · linarith only [u,abs_le.mp (abs_norm_sub_norm_le (J P Q y) (J p q x)) |>.1]
  · linarith only [w,abs_le.mp (abs_norm_sub_norm_le (H P Q y) (H p q x)) |>.2]
  obtain ⟨a,axis,angle⟩ := turn h crit
  refine ⟨a,axis,(ok (y := (H P Q y,a)) ?_).le⟩
  rw [Prod.dist_eq,max_lt_iff]
  refine ⟨?_,?_⟩
  · change dist (H P Q y) (H p q x) < r
    rw [dist_eq_norm (H P Q y) (H p q x)]
    exact g
  change dist a e < r
  rw [dist_eq_norm]
  apply lt_of_mul_lt_mul_left _ jp.le
  linarith only [angle,v]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentAxis
