import Navier.Analysis.ShearFourierFormSpace
import Navier.Analysis.ShearFourierShift

/-!
# Plane modes in the three-dimensional form domain

A trajectory is supported on the plane of zero streamwise frequency.
A single arbitrary coefficient is first projected, then averaged with
its reflected copy at the negative wave number. Each atom therefore
belongs to the real form domain, including at the deleted mean.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

theorem waveFreq_plane (k : K) : waveFreq (0, k) = freq k := by simp [waveFreq, freq]

theorem weight_plane (k : K) : weight (0, k) = d k := by simp [weight, d]

theorem form_proj (x : Form) (k : K) : proj k (x.val (0, k)) = x.val (0, k) := by
  by_cases hk : k = 0
  · subst k
    change proj 0 (x.val 0) = x.val 0
    rw [form_mean, map_zero]
  apply proj_eq_self hk
  rw [← waveFreq_plane]
  exact form_div _ _

variable {T : ℝ}

private theorem summable_plane {F : Wave → ℝ} (hz : ∀ l, l.1 ≠ 0 → F l = 0)
    (hs : Summable fun k : K => F (0, k)) : Summable F := by
  have hi : Function.Injective (fun k : K => ((0, k) : Wave)) :=
    fun _ _ h => congrArg Prod.snd h
  refine (hi.summable_iff ?_).mp hs
  exact fun l hl => hz l fun h => hl ⟨l.2, Prod.ext h.symm rfl⟩

theorem insert_mem (s : Icc (0 : ℝ) T) (y : Trajectory T) :
    (fun l : Wave => if l.1 = 0 then coeff l.2 y.val s else 0) ∈ formSpace := by
  have hy : Hermitian y.val := y.property.1
  have ht : Transverse y.val := y.property.2
  have hs : Summable fun k => ‖y.val k‖^2 := by
    simpa using ((lp.memℓp y.val).of_exponent_ge
      (by norm_num : (1 : ENNReal) ≤ 2)).summable (by norm_num)
  have hle (k : K) : ‖coeff k y.val s‖ ≤ ‖coeff k y.val‖ :=
    (coeff k y.val).norm_coe_le_norm s
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l
    by_cases hl : l.1 = 0 <;> simp [hl, hy.coeff_apply]
  · simpa using (ht.coeff_apply 0 s).symm
  · rintro ⟨a, k⟩
    by_cases ha : a = 0
    · subst a
      simpa only [waveFreq_plane, ht.coeff_apply, if_true] using freq_proj k (coeff k y.val s)
    simp [ha]
  · apply summable_plane (fun l hl => by simp [hl])
    simp only [if_true]
    exact hs.of_nonneg_of_le (fun _ => sq_nonneg _) fun k =>
      pow_le_pow_left₀ (norm_nonneg _) ((hle k).trans (coeff_le k y.val)) _
  · apply summable_plane (fun l hl => by simp [hl])
    simp only [if_true, weight_plane]
    refine hs.of_nonneg_of_le (fun k => mul_nonneg (d_nonneg _) (sq_nonneg _)) fun k => ?_
    have hk : d k ≤ wt k ^ 2 := by
      by_cases h : k = 0
      · simp [h, d, wt]
      exact (wt_sq h).symm.le
    rw [← coeff_norm k y.val, mul_pow, mul_comm _ (wt k ^ 2)]
    exact mul_le_mul hk (pow_le_pow_left₀ (norm_nonneg _) (hle k) _) (sq_nonneg _) (sq_nonneg _)

/-- Insert a streamwise-independent field at time s into the full form domain. -/
def insert (s : Icc (0 : ℝ) T) : Trajectory T →ₗ[ℝ] Form where
  toFun y := ⟨_, insert_mem s y⟩
  map_add' x y := by
    apply Subtype.ext
    funext l
    change (if l.1 = 0 then coeff l.2 (x.val + y.val) s else 0) =
      (if l.1 = 0 then coeff l.2 x.val s else 0) + (if l.1 = 0 then coeff l.2 y.val s else 0)
    split <;> simp
  map_smul' c y := by
    apply Subtype.ext
    funext l
    change (if l.1 = 0 then coeff l.2 (c • y.val) s else 0) =
      c • (if l.1 = 0 then coeff l.2 y.val s else 0)
    split <;> simp

theorem insert_apply (s : Icc (0 : ℝ) T) (y : Trajectory T) (l : Wave) :
    (insert s y).val l = if l.1 = 0 then coeff l.2 y.val s else 0 := rfl

private def signed (k : K) (z : Vec) (l : Wave) : Vec :=
  (1 / 2 : ℝ) • ((if l = (0, k) then proj k z else 0) +
    (if l = (0, -k) then reflect (proj k z) else 0))

private theorem signed_mem (k : K) (z : Vec) : signed k z ∈ formSpace := by
  have off (l : Wave) (hl : l ∉ ({(0, k), (0, -k)} : Finset Wave)) : signed k z l = 0 := by
    simp at hl
    simp [signed, hl]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l
    simp [signed, neg_eq_iff_eq_neg]
    split_ifs <;> simp [reflect_twice, add_comm]
  · by_cases hk : k = 0
    · simp [hk, signed]
    simp [signed, hk, Prod.ext_iff, Ne.symm hk]
  · intro l
    unfold signed
    rw [inner_smul_right_eq_smul, inner_add_right]
    have hz (j : K) (w : Vec) :
        ⟪waveFreq l, if l = (0, j) then proj j w else 0⟫_ℂ = 0 := by
      split
      · subst l; rw [waveFreq_plane, freq_proj]
      exact inner_zero_right _
    rw [proj_reflect, hz, hz, add_zero, smul_zero]
  · exact summable_of_ne_finset_zero fun l hl => by rw [off l hl]; simp
  · exact summable_of_ne_finset_zero fun l hl => by rw [off l hl]; simp

/-- A real mode pair, with half the coefficient assigned to each sign. -/
def atom (k : K) : Vec →ₗ[ℝ] Form where
  toFun z := ⟨_, signed_mem k z⟩
  map_add' x y := by
    apply Subtype.ext
    funext l
    change signed k (x + y) l = signed k x l + signed k y l
    unfold signed
    split_ifs <;> simp [smul_add, add_add_add_comm]
  map_smul' c x := by
    apply Subtype.ext
    funext l
    change signed k (c • x) l = c • signed k x l
    unfold signed
    rw [map_smul, map_smul, smul_comm c (1 / 2 : ℝ)]
    congr 1
    split_ifs <;> simp [smul_add]

theorem atom_apply (k : K) (z : Vec) (l : Wave) :
    (atom k z).val l = (1 / 2 : ℝ) • ((if l = (0, k) then proj k z else 0) +
      (if l = (0, -k) then reflect (proj k z) else 0)) := rfl

@[simp] theorem atom_zero : atom 0 = 0 := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  funext l
  simp [atom_apply]

theorem reflect_inner_complex (x y : Vec) :
    ⟪reflect x, reflect y⟫_ℂ = star ⟪x, y⟫_ℂ := by
  simp [PiLp.inner_apply, RCLike.inner_apply, reflect_apply]

theorem real_inner_vec (x y : Vec) : ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  simp only [PiLp.inner_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => real_inner_eq_re_inner ℂ (x i) (y i)

theorem reflect_inner (x y : Vec) : ⟪reflect x, reflect y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [real_inner_vec, real_inner_vec, reflect_inner_complex, Complex.star_def, Complex.conj_re]

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.form_proj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.form_proj

/-- info: 'Navier.Shear.Nonlinear.Fourier.insert_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.insert_mem

/-- info: 'Navier.Shear.Nonlinear.Fourier.insert_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.insert_apply

/-- info: 'Navier.Shear.Nonlinear.Fourier.atom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.atom_apply

/-- info: 'Navier.Shear.Nonlinear.Fourier.atom_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.atom_zero

/-- info: 'Navier.Shear.Nonlinear.Fourier.reflect_inner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.reflect_inner
