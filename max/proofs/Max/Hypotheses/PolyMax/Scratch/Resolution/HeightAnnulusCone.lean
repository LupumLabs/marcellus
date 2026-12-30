import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusOuter

/-! # Confinement to the two axial cones

The exterior field at an equilibrium has the size of the suppressed
inner field. Subtract the small centre value and apply the transverse
inverse to its first-order expansion. In an aligned frame the positive
half of the annulus therefore lies inside the Laurent test region.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusCone

open HeightAnnulusOuter HeightLaurentWeight HeightLaurentCount HeightMomentFrame
open Electrostatics Conditioned BranchChartPlane Finset
open BranchCone (perp)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p r : Fin n → Space} {q w : Fin n → ℝ} {c x : Space}
  {U T β : ℝ} {D : Space →L[ℝ] Space}

theorem suppressed (h : Mask p q c U r w) (up : 0 < U) (lo : 8*U ≤ dist x c)
    (root : Equilibrium p q x) : ‖field r w x‖ ≤ U * interior p q c U := by
  rw [← sub_zero (field r w x),← root.2,field,field,← sum_sub_distrib,
    HeightLaurentWeight.interior,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [innerWeight]
  split
  · rename_i near
    have bound : U ≤ dist x (p i) := by linarith [dist_triangle_right x c (p i)]
    have pos := up.trans_le bound
    rw [weight,weight,h.zero i near,zero_div,zero_smul,zero_sub,norm_neg,norm_smul,
      Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos pos,← dist_eq_norm]
    field_simp
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ up.le bound 2) (abs_nonneg (q i))
  rename_i far
  simp [weight,(h.same i far).1,(h.same i far).2]

theorem approximate (h : Regime p q c U T β r w L) (hi : dist x c ≤ T) :
    ‖field r w x - field r w c - fderiv ℝ (field r w) c (x-c)‖ ≤
      slope r w c * dist x c * (512*β) := by
  have up := h.tp
  have bp := h.bp
  have bd : dist x c / (T/β) ≤ β := by
    rwa [div_le_iff₀ (by positivity),mul_div_cancel₀ _ bp.ne']
  have close : dist c x ≤ T/β/2 := by
    rw [dist_comm]
    rw [div_le_iff₀ (by positivity)] at bd
    linarith only [bd,mul_le_mul_of_nonneg_right h.tiny
      (show 0 ≤ T/β by positivity),show 0 ≤ T/β by positivity]
  have rem := field_remainder (q := w) (show 0 < T/β by positivity)
    (p := r) (fun i => (div_le_iff₀' bp).mpr (h.far i)) close
  rw [dist_comm] at rem
  exact rem.trans (mul_le_mul_of_nonneg_left (by linarith only [bd])
    (mul_nonneg h.positive.le dist_nonneg))

theorem direction (h : Regime p q c U T β r w L) (root : Equilibrium p q x)
    (lo : 8*U ≤ dist x c) (hi : dist x c ≤ T) :
    ‖fderiv ℝ (field r w) c (x-c)‖ ≤ 514 * β * slope r w c * dist x c := by
  let v := field r w x - field r w c
  let a := fderiv ℝ (field r w) c (x-c)
  have bd : ‖v‖ ≤ U * (β * slope r w c) + β * U * slope r w c :=
    (norm_sub_le ..).trans (add_le_add ((suppressed h.toMask h.up lo root).trans
      (mul_le_mul_of_nonneg_left h.weak h.up.le)) h.small)
  have tri := norm_sub_le v (v-a)
  rw [sub_sub_cancel] at tri
  have weak : U ≤ dist x c := by linarith [h.up]
  have rem : ‖v-a‖ ≤ _ := approximate h hi
  change ‖a‖ ≤ _
  linarith only [tri,rem,bd,mul_le_mul_of_nonneg_left weak
    (mul_nonneg h.bp.le h.positive.le)]

theorem narrow (h : Regime p q c U T β r w L) (root : Equilibrium p q x)
    (inv : Inverse r w c axis L D) (lo : 8*U ≤ dist x c) (hi : dist x c ≤ T) :
    ‖perp axis (x-c)‖ ≤ dist x c/4096 := by
  have b := inv.bound (fderiv ℝ (field r w) c (x-c))
  rw [inv.left] at b
  have lim := b.trans (mul_le_mul_of_nonneg_left (direction h root lo hi) (by positivity))
  apply le_of_mul_le_mul_left _ h.positive
  linarith only [lim,mul_le_mul_of_nonneg_right h.price
    (mul_nonneg h.positive.le (dist_nonneg (x := x) (y := c))),
    mul_nonneg h.positive.le (dist_nonneg (x := x) (y := c))]

theorem region (h : Regime p q c U T β r w L) (root : Equilibrium p q x)
    (inv : Inverse r w c axis L D) (lo : 8*U ≤ dist x c) (hi : 8*dist x c ≤ T)
    (sign : 0 ≤ (x-c) 0) : Region c U T 2 x := by
  let s := (x-c) 0
  have le : s ≤ dist x c := by
    rw [dist_eq_norm]
    exact (le_abs_self s).trans (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ _)
  have small := narrow h root inv lo (by linarith [dist_nonneg (x := x) (y := c)])
  have sep : dist x c ≤ 2*s := by
    have tri := norm_add_le (perp axis (x-c)) (⟪axis,x-c⟫ • axis)
    rw [show perp axis (x-c) + ⟪axis,x-c⟫ • axis = x-c by unfold perp; abel,
      ← dist_eq_norm,norm_smul,Real.norm_eq_abs,
      show ⟪axis,x-c⟫ = s by simp [HeightMomentFrame.axis,s,EuclideanSpace.inner_single_left],
      abs_of_nonneg sign,show ‖axis‖ = 1 by simp [HeightMomentFrame.axis]] at tri
    linarith only [tri,small,show 0 ≤ s from sign]
  have sp : 0 < s := by linarith [h.up]
  refine ⟨s,s⁻¹ • (x-c),sp,?_,?_,by norm_num; linarith,by norm_num; linarith,?_⟩
  · simp only [PiLp.smul_apply,smul_eq_mul]
    exact inv_mul_cancel₀ sp.ne'
  · intro k nk
    have bd : |(x-c) k| ≤ dist x c/4096 := by
      have b := (PiLp.norm_apply_le (perp axis (x-c)) k).trans small
      simpa [perp,HeightMomentFrame.axis,nk] using b
    rw [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos sp,inv_mul_le_iff₀ sp]
    linarith
  rw [smul_inv_smul₀ sp.ne',add_sub_cancel]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusCone
