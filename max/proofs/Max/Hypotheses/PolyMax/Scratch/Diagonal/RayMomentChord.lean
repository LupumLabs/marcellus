import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentLocal

/-! # Absolute angular charge on a derivative-controlled fold patch

The mean value argument compares two critical positions on the
whole chord. This pays also for sheets meeting the ray tangentially
and makes no lower bound assumption on the value of the field.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentChord

open Electrostatics Resolution.BranchCuspImplicit RayNormal RayMomentLocal
open RayFoldMixed RayFoldSlim RayAtlas Set Metric NormedSpace
open scoped RealInnerProductSpace ENNReal

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c e x y a : Space} {R g M : ℝ} {S : Set Space}

theorem central (h : Control p q c e k R g M)
    (hx : x ∈ closedBall c R) (hy : y ∈ closedBall c R)
    (cx : Discriminant.critical p q x) (cy : Discriminant.critical p q y) (nz : y ≠ x) :
    4*g * dist x y ≤ ‖J p q c (y-x)‖ := by
  have seg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : x + t • (y-x) ∈ closedBall c R := by
    apply (convex_closedBall ..).segment_subset hx hy
    rw [segment_eq_image']
    exact ⟨t,ht,rfl⟩
  have clear : RayExposeChord.Clear p x y := fun t ht => h.off _ (seg t ht)
  obtain ⟨a,ax,da⟩ := tilt h hx cx
  obtain ⟨b,by',db⟩ := tilt h hy cy
  obtain ⟨t,ht,null⟩ := RayExposeChord.mixed (q := q) clear ax.2 by'.2
  let v := normalize (y-x)
  have unit : ‖v‖ = 1 := norm_normalize (sub_ne_zero.mpr nz)
  have vanish : ⟪a,H p q (x+t • (y-x)) v b⟫ = 0 := by
    simp only [v,NormedSpace.normalize,map_smul,_root_.smul_apply,
      real_inner_smul_right,null,mul_zero]
  have short := approximate h.signal (h.variation _ (seg t (Ioo_subset_Icc_self ht)))
    ax.1 by'.1 unit da db vanish
  have cost := h.width.trans
    (stretch (h.off c (mem_closedBall_self h.rp.le)) h.signal unit short)
  apply (mul_le_mul_of_nonneg_right cost (dist_nonneg (x := x) (y := y))).trans_eq
  rw [dist_comm,dist_eq_norm,mul_comm,← Real.norm_of_nonneg (norm_nonneg (y-x)),
    ← norm_smul,← map_smul,show ‖y-x‖ • v = y-x from norm_smul_normalize _]

theorem lower (h : Control p q c e k R g M)
    (hx : x ∈ closedBall c R) (hy : y ∈ closedBall c R)
    (cx : Discriminant.critical p q x) (cy : Discriminant.critical p q y) :
    g * dist x y ≤ ‖field p q x - field p q y‖ := by
  by_cases nz : y = x
  · simp [nz]
  have a := norm_le_norm_sub_add (J p q c (y-x)) (J p q x (y-x))
  rw [norm_sub_rev,← _root_.sub_apply] at a
  have u := (J p q x - J p q c).le_opNorm (y-x)
  rw [← dist_eq_norm y x,dist_comm y x] at u
  have b := norm_le_norm_sub_add (J p q x (y-x)) (field p q y - field p q x)
  rw [norm_sub_rev,norm_sub_rev (field p q y)] at b
  have width : dist x y ≤ 2*R := by
    linarith only [mem_closedBall.mp hx,mem_closedBall.mp hy,dist_triangle x c y,dist_comm c y]
  have nn : 0 ≤ dist x y := dist_nonneg
  linarith only [central h hx hy cx cy nz,a,b,u,taylor h hx hy,
    mul_le_mul_of_nonneg_right (center h hx) nn,
    mul_le_mul_of_nonneg_right width (mul_nonneg h.mp nn),
    mul_le_mul_of_nonneg_right h.small nn,mul_nonneg h.gp.le nn]

theorem normal (h : Control p q c e k R g M)
    (hx : x ∈ closedBall c R) (hy : y ∈ closedBall c R) (axis : Axis p q x a) :
    16*R * |⟪field p q x-field p q y,a⟫| ≤ g * dist x y^2 := by
  have u := abs_real_inner_le_norm a (field p q y - field p q x - J p q x (y-x))
  rw [axis.1,one_mul,inner_sub_right,RayExposeChord.left (h.off x hx) axis.2,
    sub_zero,real_inner_comm] at u
  have eq : ⟪field p q y-field p q x,a⟫ = -⟪field p q x-field p q y,a⟫ := by
    rw [← inner_neg_left,neg_sub]
  rw [eq,abs_neg] at u
  refine (mul_le_mul_of_nonneg_left (u.trans (taylor h hx hy))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) h.rp.le)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.small (sq_nonneg _)

theorem patch (h : Control p q c e k R g M) (sub : S ⊆ closedBall c R)
    (crit : ∀ x ∈ S, Discriminant.critical p q x) :
    ∃ i, Slim p q S i (16*R) g := by
  obtain ⟨i,pick⟩ := RayFoldAxis.largest h.signal.axis.1
  refine ⟨i,mul_pos (by norm_num) h.rp,h.gp,?_,?_,?_⟩
  · intro x hx y hy
    linarith only [mem_closedBall.mp (sub hx),mem_closedBall.mp (sub hy),
      dist_triangle x c y,dist_comm c y]
  · intro x hx y hy
    exact lower h (sub hx) (sub hy) (crit x hx) (crit y hy)
  intro x hx
  obtain ⟨a,axis,small⟩ := tilt h (sub hx) (crit x hx)
  exact ⟨a,axis,RayFoldAxis.broad h.signal pick small,fun _ hy =>
    normal h (sub hx) (sub hy) axis⟩

theorem mass (h : Control p q c e k R g M) (legal : S ⊆ Domain p q) (A : Atlas S) :
    RaySpatial.mass p q A (closedBall c R) ≤ 24576 := by
  rw [RaySpatial.apply A legal measurableSet_closedBall]
  obtain ⟨i,slim⟩ := patch h (S := S ∩ closedBall c R) inter_subset_right
    (fun _ hx => (legal hx.1).1)
  have ms : MeasurableSet S := A.cover ▸ MeasurableSet.iUnion A.measurable
  exact charge slim (inter_subset_left.trans legal)
    (RayIntegral.trim A inter_subset_left (ms.inter measurableSet_closedBall))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentChord
