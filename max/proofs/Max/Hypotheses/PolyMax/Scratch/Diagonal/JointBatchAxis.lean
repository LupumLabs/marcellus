import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceMap

/-! # A tidal matrix for collinear forces

The error is linear in the transverse force, with inverse
distance as the only dimensional factor.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchAxis

open Electrostatics Conditioned SignSpread EventModel JointMixedTideStep JointMixedLinear
open JointMixedSliceMap Finset
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {e x : Space}

def transverse (e : Space) : Space →ₗ[ℝ] Space where
  toFun v := v - ⟪e,v⟫ • e
  map_add' a b := by simp [inner_add_right,add_smul]; abel
  map_smul' t a := by simp [real_inner_smul_right,mul_smul,smul_sub]

def side (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (i : Fin n) :=
  transverse e (weight p q x i • (x-p i))

def axis (e : Space) (s : ℝ) : Mat :=
  Matrix.of fun u v => s * ((if u = v then 1 else 0) - 3 * e u * e v)

theorem projection (he : ‖e‖ = 1) (w : Space) : ‖transverse e w‖ ≤ 2 * ‖w‖ := by
  change ‖w - ⟪e,w⟫ • e‖ ≤ _
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,he]
  have h := abs_real_inner_le_norm e w
  rw [he] at h
  linarith only [h]

theorem det (he : ‖e‖ = 1) (s : ℝ) : (axis e s).det = -2*s^3 := by
  have eq := real_inner_self_eq_norm_sq e
  rw [he] at eq
  simp only [PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three,pow_two] at eq
  calc
    _ = s^3*(1-3*(e 0^2+e 1^2+e 2^2)) := by
      simp only [axis,Matrix.of_apply,Matrix.det_fin_three]
      norm_num [Axis,Fin.ext_iff]
      ring
    _ = _ := by rw [pow_two (e 0),pow_two (e 1),pow_two (e 2),eq]; ring

theorem bound (he : ‖e‖ = 1) (s : ℝ) (u v : Axis) : |axis e s u v| ≤ 4*|s| := by
  have hu := (coord_le u e).trans_eq he
  have hv := (coord_le v e).trans_eq he
  have hi : |if u = v then (1:ℝ) else 0| ≤ 1 := by split <;> norm_num
  rw [axis,Matrix.of_apply,abs_mul,mul_comm 4]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  exact (add_le_add hi (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 3))
    hv (abs_nonneg _) (by norm_num))).trans_eq (by norm_num)

private theorem tilted (he : ‖e‖ = 1) (w : Space) (u v : Axis) :
    |w u * w v - ‖w‖^2 * e u * e v| ≤ 3*‖w‖*‖transverse e w‖ := by
  let c := ⟪e,w⟫
  let r := transverse e w
  have hc : |c| ≤ ‖w‖ := by simpa only [he,one_mul] using abs_real_inner_le_norm e w
  have ht : |‖w‖^2-c^2| ≤ ‖w‖*‖r‖ := by
    have a : ⟪w,r⟫ = ‖w‖^2-c^2 := by
      change ⟪w,w - c • e⟫ = _
      rw [inner_sub_right,real_inner_self_eq_norm_sq,real_inner_smul_right,
        real_inner_comm e w,pow_two c]
    exact a ▸ abs_real_inner_le_norm w r
  have hr (i : Axis) : r i = w i - c * e i := by
    change (w - c • e) i = _
    simp
  have hu := (coord_le u e).trans_eq he
  have hv := (coord_le v e).trans_eq he
  rw [show w u*w v-‖w‖^2*e u*e v =
      r u*w v+c*e u*r v-(‖w‖^2-c^2)*e u*e v by rw [hr,hr]; ring]
  refine (abs_sub ..).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  simp only [abs_mul]
  calc
    _ ≤ ‖r‖*‖w‖+‖w‖*1*‖r‖+‖w‖*‖r‖*1*1 := by gcongr <;> apply coord_le
    _ = _ := by dsimp only [r]; ring

theorem site (he : ‖e‖ = 1) (off : ∀ i, x ≠ p i) (q : Fin n → ℝ)
    (i : Fin n) (u v : Axis) :
    dist x (p i) * |term x (p i) (q i) u v - axis e (weight p q x i) u v| ≤
      9 * ‖side p q x e i‖ := by
  have hd := dist_pos.mpr (off i)
  have h := tilted he (x-p i) u v
  rw [← dist_eq_norm] at h
  have a : term x (p i) (q i) u v - axis e (weight p q x i) u v =
      -(3*weight p q x i/dist x (p i)^2) *
        ((x-p i) u*(x-p i) v-dist x (p i)^2*e u*e v) := by
    rw [term,tidal,r2,axis,Matrix.of_apply,Electrostatics.weight]
    field_simp
    ring
  rw [a,abs_mul,abs_neg,abs_div,abs_pow,abs_of_pos hd,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<3),side,map_smul,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) hd.le).trans_eq ?_
  field_simp
  ring

def total (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) := ∑ i, weight p q x i

theorem size (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    |total p q x| ≤ slope p q x := by
  refine (abs_sum_le_sum_abs ..).trans_eq ?_
  simp [Conditioned.slope,Electrostatics.weight,abs_div,abs_of_nonneg dist_nonneg]

theorem approximation (he : ‖e‖ = 1) (off : ∀ i, x ≠ p i) (q : Fin n → ℝ)
    {g : ℝ} (nn : 0 ≤ g) (le : ∀ i, g ≤ dist x (p i)) (u v : Axis) :
    g * |J p q x u v - axis e (total p q x) u v| ≤ 9 * ∑ i, ‖side p q x e i‖ := by
  have eq : axis e (total p q x) u v = ∑ i, axis e (weight p q x i) u v := by
    simp only [total,axis,Matrix.of_apply,sum_mul]
  rw [eq,entry,← sum_sub_distrib,mul_sum]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) nn).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_right (le i) (abs_nonneg _)).trans (site he off q i u v)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchAxis
