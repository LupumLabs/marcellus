import Max.Hypotheses.PolyMax.Cauchy
import Max.Hypotheses.PolyMax.Challenge.Bound

/-! # A regular endpoint in every orthant

Place all sites on one axis, with the origin separating the signs.
At a zero the signed first moment along the axis is strictly positive.
The total inverse-cube weight cannot vanish there.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Path

open Electrostatics Finset Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q b : Fin n → ℝ} {x e : Space}

theorem signed_heights (q : Fin n → ℝ) (active : ∀ i, q i ≠ 0) :
    ∃ b : Fin n → ℝ, Function.Injective b ∧ ∀ i, 0 < q i * b i := by
  let b := fun i => if 0 < q i then (i.val : ℝ) + 1 else -((i.val : ℝ) + 1)
  have magn (i : Fin n) : |b i| = (i.val : ℝ) + 1 := by
    unfold b
    split <;> simp only [abs_neg, abs_of_pos (show 0 < (i.val : ℝ) + 1 by positivity)]
  refine ⟨b,fun i j eq => ?_,fun i => ?_⟩
  · apply Fin.ext
    have h := magn i
    rw [eq,magn] at h
    exact_mod_cast (add_right_cancel h).symm
  unfold b
  split
  · exact mul_pos (by assumption) (by positivity)
  · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.mp (by assumption)) (active i))
      (by exact neg_neg_of_pos (by positivity))

private theorem axial (hn : 0 < n) (unit : ‖e‖ = 1)
    (axis : ∀ i, p i = b i • e) (sign : ∀ i, 0 < q i * b i)
    (eq : Equilibrium p q x) :
    (∑ i, weight p q x i) ≠ 0 ∧ ∃ t : ℝ, x = t • e := by
  let S := ∑ i, weight p q x i
  let T := ∑ i, weight p q x i * b i
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have pos : 0 < T := by
    apply sum_pos _ univ_nonempty
    intro i _
    rw [weight,div_mul_eq_mul_div]
    exact div_pos (sign i) (pow_pos (dist_pos.mpr (eq.1 i)) _)
  have u : e ≠ 0 := norm_ne_zero_iff.mp (by simp [unit])
  have h : S • x = T • e := by
    have f := eq.2
    simp only [field,axis,smul_sub,smul_smul,sum_sub_distrib,← sum_smul,sub_eq_zero] at f
    exact f
  have ne : S ≠ 0 := by
    intro zero
    rw [zero,zero_smul] at h
    exact smul_ne_zero pos.ne' u h.symm
  refine ⟨ne,S⁻¹*T,?_⟩
  rw [mul_smul,← h,inv_smul_smul₀ ne]

private theorem axial_slope (unit : ‖e‖ = 1) (axis : ∀ i, p i = b i • e)
    {t : ℝ} (away : ∀ i, t • e ≠ p i) (q : Fin n → ℝ) (v : Space) :
    jacobian p q (t • e) v =
      (∑ i, weight p q (t • e) i) • (v - (3 * ⟪e,v⟫) • e) := by
  rw [jacobian_apply,sum_smul]
  refine sum_congr rfl fun i _ => ?_
  have disp : t • e - p i = (t - b i) • e := by rw [axis,sub_smul]
  have sq : dist (t • e) (p i) ^ 2 = (t - b i)^2 := by
    rw [dist_eq_norm,disp,norm_smul,unit,mul_one,Real.norm_eq_abs,sq_abs]
  rw [disp,real_inner_smul_left,smul_smul,smul_sub,smul_smul,weight]
  congr 2
  have hd := dist_pos.mpr (away i)
  field_simp
  rw [sq]

private theorem regular_of_weight (unit : ‖e‖ = 1) (axis : ∀ i, p i = b i • e)
    {t : ℝ} (eq : Equilibrium p q (t • e))
    (nz : ∑ i, weight p q (t • e) i ≠ 0) : Nondegenerate p q (t • e) := by
  refine ⟨eq,?_⟩
  rw [fderiv_field eq.1]
  suffices inj : Function.Injective (jacobian p q (t • e)) from
    ⟨inj,(LinearMap.injective_iff_surjective (f := (jacobian p q (t • e)).toLinearMap)).mp inj⟩
  suffices ker : LinearMap.ker (jacobian p q (t • e)).toLinearMap = ⊥ from
    LinearMap.ker_eq_bot.mp ker
  refine LinearMap.ker_eq_bot'.mpr fun v hv => ?_
  change jacobian p q (t • e) v = 0 at hv
  rw [axial_slope unit axis eq.1] at hv
  have along := sub_eq_zero.mp ((smul_eq_zero.mp hv).resolve_left nz)
  have h := congrArg (fun w => ⟪e,w⟫) along
  simp only [real_inner_smul_right,real_inner_self_eq_norm_sq,unit,one_pow,mul_one] at h
  rw [along,show ⟪e,v⟫ = 0 by linarith,mul_zero,zero_smul]

/-- On the axis a nonzero linear term is automatically invertible. -/
theorem axial_regular (unit : ‖e‖ = 1) (axis : ∀ i, p i = b i • e)
    {t : ℝ} (eq : Equilibrium p q (t • e))
    (first : iteratedFDeriv ℝ 1 (field p q) (t • e) ≠ 0) : Nondegenerate p q (t • e) := by
  apply regular_of_weight unit axis eq
  intro zero
  apply first
  ext v : 1
  rw [iteratedFDeriv_one_apply,fderiv_field eq.1,axial_slope unit axis eq.1,
    zero,zero_smul,ContinuousMultilinearMap.zero_apply]

theorem signed_line_regular (hn : 0 < n) (unit : ‖e‖ = 1)
    (axis : ∀ i, p i = b i • e) (sign : ∀ i, 0 < q i * b i)
    (eq : Equilibrium p q x) : Nondegenerate p q x := by
  obtain ⟨nz,t,rfl⟩ := axial hn unit axis sign eq
  exact regular_of_weight unit axis eq nz

theorem signed_line (hn : 0 < n) (active : ∀ i, q i ≠ 0)
    (unit : ‖e‖ = 1) (axis : ∀ i, p i = b i • e)
    (inj : Function.Injective b) (sign : ∀ i, 0 < q i * b i) :
    Function.Injective p ∧ (∀ x, Equilibrium p q x → Nondegenerate p q x) ∧
      (equilibria q p).encard ≤ ((n-1 : ℕ) : ℕ∞) := by
  have u : e ≠ 0 := norm_ne_zero_iff.mp (by simp [unit])
  have hp : Function.Injective p := by
    intro i j eq
    rw [axis,axis] at eq
    exact inj (smul_left_injective ℝ u eq)
  have col : Collinear ℝ (range p) := by
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨0,e,?_⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨b i,by simp [axis]⟩
  have reg (x) (eq : Equilibrium p q x) := signed_line_regular hn unit axis sign eq
  exact ⟨hp,reg,(encard_mono (le_isolated _ fun x hx =>
    mem_nondegenerate_iff.mpr (reg x (mem_iff.mp hx)))).trans
      (Cauchy.collinear_isolated_encard hn hp active col)⟩

end
end Max.Hypotheses.PolyMax.Challenge.Path
