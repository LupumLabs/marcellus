import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayLog

/-! # Four scalar readings per source

The derivative of the field, modulo a multiple of the field, is an
exact sum of scalar differentials times vectors. Every vector costs at
most twelve times the largest physical inverse-square amplitude.
No lower bound on a normalized charge or on a radius ratio is used.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRelative

open Electrostatics RayAdjugate RayRatio RayCoordinate RayLog Conditioned.WeakSite Finset
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  (C : Frame p q x) (i : Fin n)

theorem vector_le (off : ∀ i, x ≠ p i) (h : Fin 3) :
    ‖vector C i h‖ ≤ 4 * amp p q x i := by
  have one := jacobian_bound (p := fun _ : Fin 1 => p i) (x := x)
    (fun _ => q i) (fun _ => off i) (coord p x C.k i • basis h)
  have le : ‖vector C i h‖ ≤ 4 * (|q i| / dist x (p i)^3 * ‖coord p x C.k i • basis h‖) := by
    simpa only [jacobian_apply,Conditioned.slope,Fin.sum_univ_one,vector,
      derivative_apply,← dist_eq_norm] using one
  apply le.trans
  rw [norm_smul,Real.norm_eq_abs,basis,OrthonormalBasis.norm_eq_one,mul_one]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (mul_le_mul_of_nonneg_left (upper C i) (by positivity : 0 ≤ |q i| / dist x (p i)^3)).trans
  have nz := dist_ne_zero.mpr (off i)
  unfold amp
  exact le_of_eq (by field_simp)

theorem weight_le (off : ∀ i, x ≠ p i) (live : ∀ j, q j ≠ 0) :
    ‖RayLog.weight C i‖ ≤ 2 * size p q x C.k C.a := by
  have t := ratio_ne C i live
  have pos : 0 ≤ size p q x C.k C.a := by unfold size; positivity
  rw [RayLog.weight,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
    norm_source _ (sub_ne_zero.mpr (off i)),← dist_eq_norm]
  apply (mul_le_mul_of_nonneg_left (compare C i off).1 (by positivity :
    0 ≤ 2 / |ratio C i|)).trans
  rw [← RayCoordinate.square C i live,← sq_abs]
  calc
    _ = 2 * (|ratio C i| * size p q x C.k C.a) := by
      have nz := abs_ne_zero.mpr t
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left pos
      (ratio_le C i live)) (by norm_num)

abbrev Label (n : ℕ) := Fin n × Option (Fin 3)

def slot : Label n → Index n
  | (j,none) => link C j
  | (j,some h) => side C j h

def vectorAt : Label n → Space
  | (j,none) => RayLog.weight C j
  | (j,some h) => vector C j h

theorem valid (live : ∀ j, q j ≠ 0) (l : Label n) :
    Valid (table p q (slot C l)) x := by
  rcases l with ⟨j,_|h⟩
  · exact link_ok C j live
  exact side_ok C j (live j) h

theorem bound (off : ∀ j, x ≠ p j) (live : ∀ j, q j ≠ 0) {B : ℝ}
    (cap : ∀ j, amp p q x j ≤ B) (l : Label n) :
    ‖vectorAt C l‖ ≤ 12 * B := by
  rcases l with ⟨j,_|h⟩
  · rw [vectorAt]
    linarith only [weight_le C j off live,(compare C C.a off).2,cap C.a,norm_nonneg
      (RayLog.weight C j)]
  rw [vectorAt]
  linarith only [vector_le C j off h,cap j,norm_nonneg (vector C j h)]

theorem expand (off : ∀ j, x ≠ p j) (live : ∀ j, q j ≠ 0) (v : Space) :
    fderiv ℝ (field p q) x v + (2 * rate C C.a v) • field p q x =
      ∑ l : Label n, fderiv ℝ (read (table p q (slot C l))) x v • vectorAt C l := by
  rw [fderiv_field off,jacobian_apply,field,smul_sum,← sum_add_distrib,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_option]
  simpa only [slot,vectorAt,ds,dt,source,derivative_apply,Electrostatics.weight,
    ← dist_eq_norm] using site C j live v

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRelative
